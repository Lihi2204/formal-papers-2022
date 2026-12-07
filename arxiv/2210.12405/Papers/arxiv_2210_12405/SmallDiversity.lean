module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anna A. Taranenko, "Multidimensional threshold matrices and extremal matrices of order 2",
arXiv:2210.12405 (v1), https://arxiv.org/abs/2210.12405. Original paper copyright (c) 2022 Anna A.
Taranenko, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original author is implied.
See README.md. -/

public import Papers.arxiv_2210_12405.CoverDiversity
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Matrices of Order 2 and Diversity 2

Formalization of Theorem `\label{div2char}` (lines 339–423) and the Section 3 Corollary
(line 425) of Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of
order $2$* (`arXiv:2210.12405v3`), building on `Papers.arxiv_2210_12405.CoverDiversity`.

## Main declarations

- `twoBlockWeights`, `twoWeightCover`, `IsDivTwoArith`, `div2char_rat`, `div2char_real`,
  `deficiency_twoWeightCover_eq_inv_q`, `hasUniqueOptimalCover_twoWeightCover`,
  `cover_properties_of_hasDiversity_le_two`, `isDivTwoArith_one_three_two_one_three`,
  `witness_divTwo_one_three`, `counterexample_div2char_unreduced`.

## Source correspondence

Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*,
`arXiv:2210.12405v3`, Section 3 (`\label{diversec}`, lines 339–426):
- Theorem `\label{div2char}` (lines 339–423): `twoBlockWeights`, `twoWeightCover`,
  `IsDivTwoArith`, `div2char_rat`, `div2char_real`, `deficiency_twoWeightCover_eq_inv_q`,
  `counterexample_div2char_unreduced`.
- Corollary on Conjectures `\label{uniquecon}`, and `\label{defcon}` for
  diversity at most $2$ (line 425): `hasUniqueOptimalCover_twoWeightCover`,
  `cover_properties_of_hasDiversity_le_two`, `isDivTwoArith_one_three_two_one_three`,
  `witness_divTwo_one_three`.

## Formalization Notes

In `arXiv:2210.12405v3`, Theorem `\label{div2char}` (line 343) writes $x = p / q$ and $y = s / q$
without stating in the theorem statement that $q$ is the least common denominator of $x$ and $y$
(introduced on line 394 of the proof: "Let $q \in \mathbb{N}$ be the minimal number such that
$x = p / q$, $y = s / q$"); for an unreduced common-denominator triple such as
$(t_x, t_y, p, s, q) = (1, 3, 4, 2, 6)$, `twoWeightCover` is optimal for its extremal matrix yet
$\gcd(p, s) = 2 \ne 1$, $t_x p + t_y s \ne 2 q - 1$, and $\delta = 1 / 3 \ne 1 / q$
(`counterexample_div2char_unreduced`). `div2char_rat` includes `Nat.Coprime (Nat.gcd p s) q`, and
`div2char_real` characterizes arbitrary real $1 > x > y > 0$ directly. In the forward proof (line
418), dividing the first and third equations of the single-layer system gives
$(t_x - r_x) / r_x = 1 - \delta$ rather than $r_x / (t_x - r_x) = 1 - \delta$; here the
single-layer case is ruled out directly via self-duality at antipodal layers.
-/

@[expose] public section

namespace Papers.arxiv_2210_12405

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private lemma sum_ite_const {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (∑ x ∈ s, if p x then c else 0) = ((s.filter p).card : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-! ### Extremal matrices of order 2 and diversity 2 -/

/-- Essential-weight vector consisting of `t_x` copies of `x` followed by `t_y` copies of `y`. -/
def twoBlockWeights (t_x t_y : ℕ) (x y : ℝ) : Fin (t_x + t_y) → ℝ :=
  Fin.addCases (fun _ ↦ x) (fun _ ↦ y)

lemma twoBlockWeights_def (t_x t_y : ℕ) (x y : ℝ) :
    twoBlockWeights t_x t_y x y = Fin.addCases (fun _ ↦ x) (fun _ ↦ y) := rfl

@[simp, grind =] lemma twoBlockWeights_castAdd (t_x t_y : ℕ) (x y : ℝ) (a : Fin t_x) :
    twoBlockWeights t_x t_y x y (Fin.castAdd t_y a) = x := by simp [twoBlockWeights]

@[simp, grind =] lemma twoBlockWeights_natAdd (t_x t_y : ℕ) (x y : ℝ) (b : Fin t_y) :
    twoBlockWeights t_x t_y x y (Fin.natAdd t_x b) = y := by simp [twoBlockWeights]

/-- Essential-weight cover table placing `x` on the first `t_x` directions and `y` on the last
`t_y` directions. -/
def twoWeightCover (t_x t_y : ℕ) (x y : ℝ) : Fin (t_x + t_y) → Fin 2 → ℝ :=
  essentialCover (twoBlockWeights t_x t_y x y)

lemma twoWeightCover_def (t_x t_y : ℕ) (x y : ℝ) :
    twoWeightCover t_x t_y x y = essentialCover (twoBlockWeights t_x t_y x y) := rfl

@[simp, grind =] lemma twoWeightCover_apply (t_x t_y : ℕ) (x y : ℝ)
    (k : Fin (t_x + t_y)) (j : Fin 2) :
    twoWeightCover t_x t_y x y k j = if j = 1 then twoBlockWeights t_x t_y x y k else 0 := rfl

private lemma coverWeight_twoWeightCover (t_x t_y : ℕ) (x y : ℝ) :
    coverWeight (twoWeightCover t_x t_y x y) = (t_x : ℝ) * x + (t_y : ℝ) * y := by
  rw [twoWeightCover_def, coverWeight_essentialCover, Fin.sum_univ_add]; simp

private lemma coverEntryWeight_twoWeightCover (t_x t_y : ℕ) (x y : ℝ)
    (α : Fin (t_x + t_y) → Fin 2) :
    coverEntryWeight (twoWeightCover t_x t_y x y) α =
      (xCount t_x t_y α : ℝ) * x + (yCount t_x t_y α : ℝ) * y := by
  rw [coverEntryWeight_def, Fin.sum_univ_add]
  simp only [twoWeightCover_apply, twoBlockWeights_castAdd, twoBlockWeights_natAdd,
    sum_ite_const, xCount_def, yCount_def]

private lemma multiMatrixOfWeights_twoWeightRat_iff {t_x t_y p s q : ℕ} (hq : 0 < q)
    (α : Fin (t_x + t_y) → Fin 2) :
    multiMatrixOfWeights (twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q)) α = true ↔
      q ≤ xCount t_x t_y α * p + yCount t_x t_y α * s := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_twoWeightCover,
    show (xCount t_x t_y α : ℝ) * ((p : ℝ) / q) + (yCount t_x t_y α : ℝ) * ((s : ℝ) / q) =
      ((xCount t_x t_y α * p + yCount t_x t_y α * s : ℕ) : ℝ) / (q : ℝ) by push_cast; ring,
    le_div_iff₀ hq_pos, one_mul]; exact_mod_cast Iff.rfl

/-- Arithmetic characterization of two-block rational essential weights $x = p / q$ (multiplicity
$t_x$) and $y = s / q$ (multiplicity $t_y$) defining an optimal hyperplane cover of an extremal
order-$2$ matrix. -/
def IsDivTwoArith (t_x t_y p s q : ℕ) : Prop :=
  Nat.Coprime p s ∧ t_x * p + t_y * s = 2 * q - 1 ∧
    ∃ (r_x r_y l_x l_y i : ℕ), r_x < l_x ∧ l_x ≤ t_x ∧ l_y < r_y ∧ r_y ≤ t_y ∧ 1 ≤ i ∧
      l_x = r_x + i * s ∧ r_y = l_y + i * p ∧
      (r_x < s ∨ t_y < r_y + p) ∧ (t_x < l_x + s ∨ l_y < p) ∧
      r_x * p + r_y * s = q ∧ l_x * p + l_y * s = q

lemma isDivTwoArith_def (t_x t_y p s q : ℕ) :
    IsDivTwoArith t_x t_y p s q =
      (Nat.Coprime p s ∧ t_x * p + t_y * s = 2 * q - 1 ∧
        ∃ (r_x r_y l_x l_y i : ℕ), r_x < l_x ∧ l_x ≤ t_x ∧ l_y < r_y ∧ r_y ≤ t_y ∧ 1 ≤ i ∧
          l_x = r_x + i * s ∧ r_y = l_y + i * p ∧
          (r_x < s ∨ t_y < r_y + p) ∧ (t_x < l_x + s ∨ l_y < p) ∧
          r_x * p + r_y * s = q ∧ l_x * p + l_y * s = q) := rfl

@[simp, grind =] lemma isDivTwoArith_iff {t_x t_y p s q : ℕ} :
    IsDivTwoArith t_x t_y p s q ↔
      Nat.Coprime p s ∧ t_x * p + t_y * s = 2 * q - 1 ∧
        ∃ (r_x r_y l_x l_y i : ℕ), r_x < l_x ∧ l_x ≤ t_x ∧ l_y < r_y ∧ r_y ≤ t_y ∧ 1 ≤ i ∧
          l_x = r_x + i * s ∧ r_y = l_y + i * p ∧
          (r_x < s ∨ t_y < r_y + p) ∧ (t_x < l_x + s ∨ l_y < p) ∧
          r_x * p + r_y * s = q ∧ l_x * p + l_y * s = q := .rfl

private lemma divTwo_det_eq {p s q r_x r_y l_x l_y i : ℕ}
    (hlx_eq : l_x = r_x + i * s) (hry_eq : r_y = l_y + i * p) (hr_q : r_x * p + r_y * s = q) :
    (r_y : ℝ) * l_x - (r_x : ℝ) * l_y = (i : ℝ) * q := by
  have hlx_r : (l_x : ℝ) = r_x + i * s := by exact_mod_cast hlx_eq
  have hry_r : (r_y : ℝ) = l_y + i * p := by exact_mod_cast hry_eq
  have hr_r : (r_x : ℝ) * p + (r_y : ℝ) * s = q := by exact_mod_cast hr_q
  linear_combination (r_y : ℝ) * hlx_r + (r_x : ℝ) * hry_r + (i : ℝ) * hr_r

private lemma int_combo_pos {P S X Y u v : ℤ} (hP : 1 ≤ P) (hS : 1 ≤ S) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (heq : u * P + v * S = 1) (hside : u ≤ -1 ∨ 1 ≤ v) : 0 < X * v - Y * u := by
  have huv : u ≤ 0 ∧ 1 ≤ v := by
    rcases hside with hu | hv
    · refine ⟨by omega, ?_⟩
      have := mul_le_mul_of_nonneg_right hu (by omega : (0 : ℤ) ≤ P)
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_right (show v ≤ 0 by omega) (by omega : (0 : ℤ) ≤ S); omega
    · refine ⟨?_, hv⟩
      have := mul_le_mul_of_nonneg_right hv (by omega : (0 : ℤ) ≤ S)
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (by omega : (0 : ℤ) ≤ P); omega
  have : 1 ≤ X * v := by calc (1 : ℤ) = 1 * 1 := by ring
                            _ ≤ X * v := mul_le_mul hX huv.2 (by omega) (by omega)
  have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ Y by omega) huv.1; omega

private lemma divTwo_extremal_and_polyplex {t_x t_y p s q : ℕ}
    (hs : 0 < s) (hsp : s < p) (hpq : p < q) (hpar : IsDivTwoArith t_x t_y p s q) :
    let Λ := twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q); let A := multiMatrixOfWeights Λ
    IsExtremalMultiMatrix A ∧ IsOptimalHyperplaneCover A Λ ∧
      ∃ r_x r_y l_x l_y i : ℕ, r_x < l_x ∧ l_x ≤ t_x ∧ l_y < r_y ∧ r_y ≤ t_y ∧ 1 ≤ i ∧
        l_x = r_x + i * s ∧ r_y = l_y + i * p ∧ r_x * p + r_y * s = q ∧ l_x * p + l_y * s = q ∧
        ∃ K : (Fin (t_x + t_y) → Fin 2) → ℝ, IsOptimalPolyplex A K ∧
          polyplexWeight K = 2 - 1 / (q : ℝ) ∧
          (∀ k, ∑ α ∈ multiHyperplane (t_x + t_y) 2 k 0, K α = 1 - 1 / (q : ℝ)) ∧
          (∀ α ∈ layerSet t_x t_y r_x r_y, 0 < K α) ∧
          (∀ α ∈ layerSet t_x t_y l_x l_y, 0 < K α) ∧
          (∀ α ∈ layerSet t_x t_y (r_x + s) (r_y - p), 0 < K α) := by
  intro Λ A
  obtain ⟨_, htot, r_x, r_y, l_x, l_y, i, hrl_x, hlx_le, hlr_y, hry_le, hi,
    hlx_eq, hry_eq, hr_edge, hl_edge, hr_q, hl_q⟩ := isDivTwoArith_iff.mp hpar
  have htx : 1 ≤ t_x := (by omega); have hty : 1 ≤ t_y := (by omega)
  have hq : 0 < q := (by omega); have hp_le_ry : p ≤ r_y := by
    have := Nat.le_mul_of_pos_left p hi; omega
  have htx_pos : (0 : ℝ) < t_x := by exact_mod_cast htx
  have hty_pos : (0 : ℝ) < t_y := by exact_mod_cast hty
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  have hA_sd : BooleanFunction.IsSelfDualBool (boolFunOfOrderTwo (t_x + t_y) A) := by
    rw [isSelfDualBool_boolFunOfOrderTwo_iff']; intro α
    have hsum := (weightedCount_add_flipAntipode t_x t_y p s α).trans htot
    cases hα : A α
    · have hlt : ¬ q ≤ xCount t_x t_y α * p + yCount t_x t_y α * s := fun h ↦
        Bool.false_ne_true (hα.symm.trans ((multiMatrixOfWeights_twoWeightRat_iff hq α).mpr h))
      exact (multiMatrixOfWeights_twoWeightRat_iff hq _).mpr (by omega)
    · have hge := (multiMatrixOfWeights_twoWeightRat_iff hq α).mp hα
      cases hanti : A (flipAntipode α)
      · rfl
      · have := (multiMatrixOfWeights_twoWeightRat_iff hq _).mp hanti; omega
  have hΛ_nn : ∀ k, 0 ≤ twoBlockWeights t_x t_y ((p : ℝ) / q) ((s : ℝ) / q) k :=
    Fin.addCases (fun _ ↦ by simp only [twoBlockWeights_castAdd]; positivity)
      (fun _ ↦ by simp only [twoBlockWeights_natAdd]; positivity)
  have hA_extr : IsExtremalMultiMatrix A := isExtremalMultiMatrix_order_two_iff.mpr
    ⟨hA_sd, (isThresholdMultiMatrix_order_two_iff_isLinearThreshold (by omega)).mp
      (isThresholdMultiMatrix_iff.mpr ⟨Λ, essentialCover_nonneg hΛ_nn, rfl⟩)⟩
  have htot_z : (t_x : ℤ) * p + (t_y : ℤ) * s = 2 * (q : ℤ) - 1 := by omega
  have hr_z : (r_x : ℤ) * p + (r_y : ℤ) * s = q := by exact_mod_cast hr_q
  have hl_z : (l_x : ℤ) * p + (l_y : ℤ) * s = q := by exact_mod_cast hl_q
  have his := Nat.le_mul_of_pos_left s hi; have hip := Nat.le_mul_of_pos_left p hi
  have hr_num : 0 < (r_y : ℝ) * t_x - (r_x : ℝ) * t_y := by
    have := int_combo_pos (P := p) (S := s) (X := t_x) (Y := t_y)
      (u := 2 * (r_x : ℤ) - t_x) (v := 2 * (r_y : ℤ) - t_y)
      (by omega) (by omega) (by omega) (by omega) (by linarith)
      (by rcases hr_edge with h | h <;> [left; right] <;> omega)
    have : 2 * ((r_y : ℤ) * t_x - (r_x : ℤ) * t_y) =
        (t_x : ℤ) * (2 * r_y - t_y) - (t_y : ℤ) * (2 * r_x - t_x) := by ring
    exact_mod_cast (show (0 : ℤ) < (r_y : ℤ) * t_x - (r_x : ℤ) * t_y by omega)
  have hl_num : 0 < (l_x : ℝ) * t_y - (l_y : ℝ) * t_x := by
    have := int_combo_pos (P := s) (S := p) (X := t_y) (Y := t_x)
      (u := 2 * (l_y : ℤ) - t_y) (v := 2 * (l_x : ℤ) - t_x)
      (by omega) (by omega) (by omega) (by omega) (by linarith)
      (by rcases hl_edge with h | h <;> [right; left] <;> omega)
    have : 2 * ((l_x : ℤ) * t_y - (l_y : ℤ) * t_x) =
        (t_y : ℤ) * (2 * l_x - t_x) - (t_x : ℤ) * (2 * l_y - t_y) := by ring
    exact_mod_cast (show (0 : ℤ) < (l_x : ℤ) * t_y - (l_y : ℤ) * t_x by omega)
  let A_I := ((l_x : ℝ) * t_y - l_y * t_x) / ((i : ℝ) * q)
  let A_J := ((r_y : ℝ) * t_x - r_x * t_y) / ((i : ℝ) * q)
  have hAI_pos : 0 < A_I := div_pos hl_num (mul_pos hi_pos hq_pos)
  have hAJ_pos : 0 < A_J := div_pos hr_num (mul_pos hi_pos hq_pos)
  let ε := min A_I A_J / 2; have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let B_I := A_I - (((i : ℝ) - 1) / (i : ℝ)) * ε; let B_J := A_J - (1 / (i : ℝ)) * ε
  have hBI_pos : 0 < B_I := by
    have := mul_le_mul_of_nonneg_right ((div_le_one hi_pos).mpr (by linarith : (i : ℝ) - 1 ≤ i))
      hε_pos.le
    dsimp only [B_I, ε] at *; linarith [min_le_left A_I A_J]
  have hBJ_pos : 0 < B_J := by
    have := mul_le_mul_of_nonneg_right
      ((div_le_one hi_pos).mpr (by exact_mod_cast hi : (1 : ℝ) ≤ i)) hε_pos.le
    dsimp only [B_J, ε] at *; linarith [min_le_right A_I A_J]
  have hmq : (r_x + s) * p + (r_y - p) * s = q := by
    have : (r_y - p) * s + p * s = r_y * s := by rw [← Nat.add_mul, Nat.sub_add_cancel hp_le_ry]
    have : (r_x + s) * p = r_x * p + s * p := Nat.add_mul _ _ _
    have : s * p = p * s := mul_comm s p; omega
  have hlx_r : (l_x : ℝ) = r_x + i * s := by exact_mod_cast hlx_eq
  have hry_r : (r_y : ℝ) = l_y + i * p := by exact_mod_cast hry_eq
  have hmy_r : ((r_y - p : ℕ) : ℝ) = r_y - p := Nat.cast_sub hp_le_ry
  have htot_r : (t_x : ℝ) * p + (t_y : ℝ) * s = 2 * (q : ℝ) - 1 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) htot
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)] at h; push_cast at h; exact h
  have hdet := divTwo_det_eq hlx_eq hry_eq hr_q
  let K : (Fin (t_x + t_y) → Fin 2) → ℝ := fun α ↦ weightedLayer t_x t_y r_x r_y B_I α +
    weightedLayer t_x t_y l_x l_y B_J α + weightedLayer t_x t_y (r_x + s) (r_y - p) ε α
  have hK_wt : polyplexWeight K = 2 - 1 / (q : ℝ) := by
    rw [polyplexWeight_def]; dsimp only [K]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, weightedLayer_sum_univ (by omega) hry_le,
      weightedLayer_sum_univ hlx_le (by omega), weightedLayer_sum_univ (by omega) (by omega)]
    dsimp only [B_I, B_J, A_I, A_J]; field_simp [hi_pos.ne', hq_pos.ne']
    linear_combination (t_y : ℝ) * hlx_r + (t_x : ℝ) * hry_r + (i : ℝ) * htot_r
  have hK_hyp1 : ∀ k : Fin (t_x + t_y), ∑ α ∈ multiHyperplane (t_x + t_y) 2 k 1, K α = 1 :=
    Fin.addCases
      (fun u ↦ by
        dsimp only [K]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          weightedLayer_sum_hyp htx (by omega) hry_le _ _
            (mul_card_layerSet_filter_castAdd _ _ _ _ u),
          weightedLayer_sum_hyp htx hlx_le (by omega) _ _
            (mul_card_layerSet_filter_castAdd _ _ _ _ u),
          weightedLayer_sum_hyp htx (by omega) (by omega) _ _
            (mul_card_layerSet_filter_castAdd _ _ _ _ u)]
        dsimp only [B_I, B_J, A_I, A_J]; push_cast
        field_simp [htx_pos.ne', hi_pos.ne', hq_pos.ne']
        linear_combination (t_x : ℝ) * hdet - (ε * q) * hlx_r)
      (fun v ↦ by
        dsimp only [K]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          weightedLayer_sum_hyp hty (by omega) hry_le _ _
            (mul_card_layerSet_filter_natAdd _ _ _ _ v),
          weightedLayer_sum_hyp hty hlx_le (by omega) _ _
            (mul_card_layerSet_filter_natAdd _ _ _ _ v),
          weightedLayer_sum_hyp hty (by omega) (by omega) _ _
            (mul_card_layerSet_filter_natAdd _ _ _ _ v)]
        dsimp only [B_I, B_J, A_I, A_J]; rw [hmy_r]
        field_simp [hty_pos.ne', hi_pos.ne', hq_pos.ne']
        linear_combination (t_y : ℝ) * hdet + (ε * q) * hry_r)
  have hK_hyp0 : ∀ k, ∑ α ∈ multiHyperplane (t_x + t_y) 2 k 0, K α = 1 - 1 / (q : ℝ) := fun k ↦ by
    have hsum' := sum_multiHyperplane k K
    rw [Fin.sum_univ_two, hK_hyp1 k, ← polyplexWeight_def, hK_wt] at hsum'; linarith
  have hnot : ∀ {a b : ℕ} (α : Fin (t_x + t_y) → Fin 2),
      a * p + b * s = q → A α = false → α ∉ layerSet t_x t_y a b := fun α hab hα hm ↦ by
    obtain ⟨hx, hy⟩ := mem_layerSet_iff.mp hm
    exact Bool.false_ne_true
      (hα.symm.trans ((multiMatrixOfWeights_twoWeightRat_iff hq α).mpr (by rw [hx, hy, hab])))
  have hK_poly : IsPolyplex A K := isPolyplex_iff.mpr
    ⟨fun α ↦ add_nonneg (add_nonneg (weightedLayer_nonneg hBI_pos.le α)
        (weightedLayer_nonneg hBJ_pos.le α)) (weightedLayer_nonneg hε_pos.le α),
      fun α hα ↦ by
        dsimp only [K]; rw [weightedLayer_of_notMem (hnot α hr_q hα),
          weightedLayer_of_notMem (hnot α hl_q hα), weightedLayer_of_notMem (hnot α hmq hα)]; ring,
      fun k j ↦ by rcases fin2_cases j with rfl | rfl
                   · rw [hK_hyp0 k]; linarith [div_pos zero_lt_one hq_pos]
                   · rw [hK_hyp1 k]⟩
  have hΛ_cov := isHyperplaneCover_essentialCover hΛ_nn
  have hΛ_wt : coverWeight Λ = 2 - 1 / (q : ℝ) := by
    rw [coverWeight_twoWeightCover]; field_simp [hq_pos.ne']; linarith
  have hwl_pos : ∀ {a b : ℕ} {c : ℝ}, a ≤ t_x → b ≤ t_y → 0 < c →
      ∀ α ∈ layerSet t_x t_y a b, 0 < weightedLayer t_x t_y a b c α :=
    fun {a b c} ha hb hc α hα ↦ by
      have hcard : (0 : ℝ) < (layerSet t_x t_y a b).card := by
        exact_mod_cast card_layerSet_pos ha hb
      simp only [weightedLayer_apply, hα, ↓reduceIte]; exact div_pos hc hcard
  refine ⟨hA_extr, isOptimalHyperplaneCover_iff.mpr ⟨hΛ_cov, fun Λ' hΛ' ↦ by
      rw [hΛ_wt, ← hK_wt]; exact polyplexWeight_le_coverWeight hK_poly hΛ'⟩,
    r_x, r_y, l_x, l_y, i, hrl_x, hlx_le, hlr_y, hry_le, hi, hlx_eq, hry_eq, hr_q, hl_q, K,
    isOptimalPolyplex_iff.mpr ⟨hK_poly, fun K' hK' ↦ by
      rw [hK_wt, ← hΛ_wt]; exact polyplexWeight_le_coverWeight hK' hΛ_cov⟩, hK_wt, hK_hyp0,
    fun α hα ↦ by linarith [hwl_pos (by omega) hry_le hBI_pos α hα,
      weightedLayer_nonneg hBJ_pos.le (a := l_x) (b := l_y) α,
      weightedLayer_nonneg hε_pos.le (a := r_x + s) (b := r_y - p) α],
    fun α hα ↦ by linarith [hwl_pos hlx_le (by omega) hBJ_pos α hα,
      weightedLayer_nonneg hBI_pos.le (a := r_x) (b := r_y) α,
      weightedLayer_nonneg hε_pos.le (a := r_x + s) (b := r_y - p) α],
    fun α hα ↦ by linarith [hwl_pos (by omega) (by omega) hε_pos α hα,
      weightedLayer_nonneg hBI_pos.le (a := r_x) (b := r_y) α,
      weightedLayer_nonneg hBJ_pos.le (a := l_x) (b := l_y) α]⟩

private lemma exists_two_tight_pairs_of_twoWeightCover {t_x t_y : ℕ} {x y : ℝ}
    (htx : 1 ≤ t_x) (hty : 1 ≤ t_y) (hy0 : 0 < y) (hx0 : 0 < x)
    (hA : IsExtremalMultiMatrix (multiMatrixOfWeights (twoWeightCover t_x t_y x y)))
    (hΛ : IsOptimalHyperplaneCover (multiMatrixOfWeights (twoWeightCover t_x t_y x y))
      (twoWeightCover t_x t_y x y)) :
    ∃ a₁ b₁ a₂ b₂ : ℕ, a₁ ≤ t_x ∧ b₁ ≤ t_y ∧ a₂ ≤ t_x ∧ b₂ ≤ t_y ∧
      (a₁ : ℝ) * x + (b₁ : ℝ) * y = 1 ∧ (a₂ : ℝ) * x + (b₂ : ℝ) * y = 1 ∧
      (a₁, b₁) ≠ (a₂, b₂) := by
  obtain ⟨K, hK⟩ := exists_isOptimalPolyplex hA.one_le_dim _
  have hx_cov : ∀ u : Fin t_x, 0 < twoWeightCover t_x t_y x y (Fin.castAdd t_y u) 1 :=
    fun _ ↦ by simpa using hx0
  have hy_cov : ∀ v : Fin t_y, 0 < twoWeightCover t_x t_y x y (Fin.natAdd t_x v) 1 :=
    fun _ ↦ by simpa using hy0
  obtain ⟨α₀, hKα₀⟩ := exists_pos_of_sum_hyperplane_eq_one hK.isPolyplex.nonneg
    (sum_multiHyperplane_eq_one_of_isOptimal_of_pos hΛ hK (hx_cov ⟨0, htx⟩))
  let a₁ := xCount t_x t_y α₀; let b₁ := yCount t_x t_y α₀
  have h1 : (a₁ : ℝ) * x + (b₁ : ℝ) * y = 1 := by
    rw [← coverEntryWeight_twoWeightCover]
    exact coverEntryWeight_eq_one_of_isOptimal_of_pos hΛ hK hKα₀
  by_contra hno; push Not at hno
  have huniq : ∀ α, K α ≠ 0 → xCount t_x t_y α = a₁ ∧ yCount t_x t_y α = b₁ := fun α hne ↦ by
    have hce : (xCount t_x t_y α : ℝ) * x + (yCount t_x t_y α : ℝ) * y = 1 := by
      rw [← coverEntryWeight_twoWeightCover]
      exact coverEntryWeight_eq_one_of_isOptimal_of_pos hΛ hK
        (lt_of_le_of_ne (hK.isPolyplex.nonneg α) hne.symm)
    have hp := hno a₁ b₁ (xCount t_x t_y α) (yCount t_x t_y α) (xCount_le _ _ _)
      (yCount_le _ _ _) (xCount_le _ _ _) (yCount_le _ _ _) h1 hce
    exact ⟨(Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
  have hblock : ∀ (m : ℕ) (f : Fin m → Fin (t_x + t_y)) (c : ℕ),
      (∀ u, 0 < twoWeightCover t_x t_y x y (f u) 1) →
      (∀ α, K α ≠ 0 → (Finset.univ.filter fun u : Fin m ↦ α (f u) = 1).card = c) →
      (c : ℝ) * polyplexWeight K = m := fun m f c hpos hcnt ↦ by
    have hlhs : ∑ u, ∑ α ∈ multiHyperplane (t_x + t_y) 2 (f u) 1, K α = (m : ℝ) := by
      have hall : ∀ u, ∑ α ∈ multiHyperplane (t_x + t_y) 2 (f u) 1, K α = 1 :=
        fun u ↦ sum_multiHyperplane_eq_one_of_isOptimal_of_pos hΛ hK (hpos u)
      simp [hall]
    rw [← hlhs]
    calc (c : ℝ) * polyplexWeight K = ∑ α, (c : ℝ) * K α := by
            rw [polyplexWeight_def, Finset.mul_sum]
      _ = ∑ α, ((Finset.univ.filter fun u ↦ α (f u) = 1).card : ℝ) * K α :=
          Finset.sum_congr rfl fun α _ ↦ by
            rcases eq_or_ne (K α) 0 with h0 | hne <;> [simp [h0]; rw [hcnt α hne]]
      _ = ∑ α, ∑ u, if α (f u) = 1 then K α else 0 :=
          Finset.sum_congr rfl fun α _ ↦ (sum_ite_const _ _ _).symm
      _ = ∑ u, ∑ α, if α (f u) = 1 then K α else 0 := Finset.sum_comm
      _ = ∑ u, ∑ α ∈ multiHyperplane (t_x + t_y) 2 (f u) 1, K α := by
          simp [multiHyperplane_def, Finset.sum_filter]
  have hW_lt : polyplexWeight K < 2 := by
    have hdef := hA.deficiency_pos; rw [hK.deficiency_eq] at hdef; norm_num at hdef; linarith
  have hlt_two : ∀ {m c : ℕ}, 1 ≤ m → (c : ℝ) * polyplexWeight K = m → m < 2 * c :=
    fun {m c} hm heq ↦ by
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by
        have : (m : ℝ) = 0 := by rw [← heq, h0]; simp
        exact absurd (Nat.cast_eq_zero.mp this) (by omega)
      have hc_r : (0 : ℝ) < c := by exact_mod_cast hc0
      exact_mod_cast (show (m : ℝ) < ((2 * c : ℕ) : ℝ) by
        push_cast; rw [← heq]; linarith [mul_lt_mul_of_pos_left hW_lt hc_r])
  have htx_lt := hlt_two htx (hblock t_x (Fin.castAdd t_y) a₁ hx_cov fun α hne ↦ (huniq α hne).1)
  have hty_lt := hlt_two hty (hblock t_y (Fin.natAdd t_x) b₁ hy_cov fun α hne ↦ (huniq α hne).2)
  obtain ⟨α, hα⟩ := Finset.card_pos.mp (card_layerSet_pos (xCount_le _ _ _) (Nat.sub_le t_y b₁))
  obtain ⟨hαx, hαy⟩ := mem_layerSet_iff.mp hα
  have hα_f : multiMatrixOfWeights (twoWeightCover t_x t_y x y) α = false := by
    rw [multiMatrixOfWeights_apply_eq_false_iff, coverEntryWeight_twoWeightCover, hαx, hαy]
    have hlt_r : ((t_y - b₁ : ℕ) : ℝ) < (b₁ : ℝ) := by exact_mod_cast (show t_y - b₁ < b₁ by omega)
    linarith [mul_lt_mul_of_pos_right hlt_r hy0]
  have hanti_f : multiMatrixOfWeights (twoWeightCover t_x t_y x y) (flipAntipode α) = false := by
    rw [multiMatrixOfWeights_apply_eq_false_iff, coverEntryWeight_twoWeightCover,
      show xCount t_x t_y (flipAntipode α) = t_x - a₁ by
        have := xCount_add_flipAntipode t_x t_y α; omega,
      show yCount t_x t_y (flipAntipode α) = b₁ by
        have := yCount_add_flipAntipode t_x t_y α; have := yCount_le t_x t_y α₀; omega]
    have hlt_r : ((t_x - a₁ : ℕ) : ℝ) < (a₁ : ℝ) := by exact_mod_cast (show t_x - a₁ < a₁ by omega)
    linarith [mul_lt_mul_of_pos_right hlt_r hx0]
  have hsd := isSelfDualBool_boolFunOfOrderTwo_iff'.mp
    (isExtremalMultiMatrix_order_two_iff.mp hA).1 α
  rw [hα_f, hanti_f] at hsd; exact Bool.noConfusion hsd

private lemma exists_bezout_nat {p s : ℕ} (hs : 0 < s) (hp : 0 < p) (hcop : Nat.Coprime p s) :
    ∃ u v : ℕ, u < s ∧ 1 ≤ v ∧ v ≤ p ∧ v * s = u * p + 1 := by
  by_cases hs1 : s = 1
  · subst hs1; exact ⟨0, 1, by omega, le_rfl, hp, by simp⟩
  · have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p s + (s : ℤ) * Nat.gcdB p s := by
      have h := Nat.gcd_eq_gcd_ab p s; rw [hcop.gcd_eq_one] at h; exact_mod_cast h
    have hs_z : (0 : ℤ) < s := by exact_mod_cast hs
    let u_z : ℤ := (-Nat.gcdA p s) % (s : ℤ); let u : ℕ := u_z.toNat
    have hu_cast : (u : ℤ) = u_z := Int.toNat_of_nonneg (Int.emod_nonneg _ hs_z.ne')
    have hu_lt_z : u_z < s := Int.emod_lt_of_pos _ hs_z
    have hdvd_z : (s : ℤ) ∣ (u : ℤ) * p + 1 :=
      ⟨Nat.gcdB p s - (p : ℤ) * ((-Nat.gcdA p s) / (s : ℤ)), by
        rw [hu_cast, show u_z = -Nat.gcdA p s - (s : ℤ) * ((-Nat.gcdA p s) / (s : ℤ)) from
          Int.emod_def _ _]; linear_combination hbez⟩
    obtain ⟨v, hv⟩ := (Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_z) : s ∣ u * p + 1)
    have hv_eq : v * s = u * p + 1 := by linarith
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hv_eq; omega
    have hv_le : v ≤ p := Nat.le_of_mul_le_mul_right (by
      have := Nat.mul_le_mul_right p (show u ≤ s - 1 by omega)
      have : (s - 1) * p + p = s * p := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left p hs)]
      have : s * p = p * s := mul_comm s p; omega) hs
    exact ⟨u, v, by omega, hv_pos, hv_le, hv_eq⟩

/-- **Rational lowest-common-denominator characterization of diversity-$2$ covers**: for
$0 < s < p < q$ with $\gcd(\gcd(p, s), q) = 1$ and $t_x, t_y \ge 1$, the two-weight cover with
$t_x$ weights $p / q$ and $t_y$ weights $s / q$ defines an extremal order-$2$ matrix $A$ for which
it is an optimal hyperplane cover if and only if `IsDivTwoArith t_x t_y p s q`. -/
theorem div2char_rat {t_x t_y p s q : ℕ} (htx : 1 ≤ t_x) (hty : 1 ≤ t_y)
    (hs : 0 < s) (hsp : s < p) (hpq : p < q) (hred : Nat.Coprime (Nat.gcd p s) q) :
    (IsExtremalMultiMatrix
        (multiMatrixOfWeights (twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q))) ∧
      IsOptimalHyperplaneCover
        (multiMatrixOfWeights (twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q)))
        (twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q))) ↔
      IsDivTwoArith t_x t_y p s q := by
  have hq : 0 < q := (by omega); have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨fun ⟨hA, hΛ⟩ ↦ ?_, fun hpar ↦ by
    obtain ⟨h1, h2, _⟩ := divTwo_extremal_and_polyplex hs hsp hpq hpar; exact ⟨h1, h2⟩⟩
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, h1, h2, hne⟩ :=
    exists_two_tight_pairs_of_twoWeightCover htx hty (div_pos (by exact_mod_cast hs) hq_pos)
      (div_pos (by exact_mod_cast (by omega : 0 < p)) hq_pos) hA hΛ
  have hq_of : ∀ {a b : ℕ}, (a : ℝ) * ((p : ℝ) / q) + (b : ℝ) * ((s : ℝ) / q) = 1 →
      a * p + b * s = q := fun {a b} h ↦ by
    exact_mod_cast (show ((a * p + b * s : ℕ) : ℝ) = (q : ℝ) by
      push_cast; field_simp [hq_pos.ne'] at h; linarith)
  have hq1 := hq_of h1; have hq2 := hq_of h2
  have hcop : Nat.Coprime p s := Nat.dvd_one.mp (hred.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (by
    rw [← hq1]; exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left p s) a₁)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right p s) b₁)))
  let T := (Finset.range (t_x + 1) ×ˢ Finset.range (t_y + 1)).filter fun ab ↦
    ab.1 * p + ab.2 * s = q
  have hT_iff : ∀ a b, (a, b) ∈ T ↔ a ≤ t_x ∧ b ≤ t_y ∧ a * p + b * s = q := fun a b ↦ by
    simp [T, Nat.lt_succ_iff, and_assoc]
  have hmem1 := (hT_iff _ _).mpr ⟨ha₁, hb₁, hq1⟩; have hmem2 := (hT_iff _ _).mpr ⟨ha₂, hb₂, hq2⟩
  have hT_ne : (T.image Prod.fst).Nonempty := ⟨a₁, Finset.mem_image_of_mem Prod.fst hmem1⟩
  obtain ⟨⟨r_x, r_y⟩, hr_mem, hr_min⟩ := Finset.mem_image.mp (Finset.min'_mem _ hT_ne)
  obtain ⟨⟨l_x, l_y⟩, hl_mem, hl_max⟩ := Finset.mem_image.mp (Finset.max'_mem _ hT_ne)
  dsimp only at hr_min hl_max
  obtain ⟨_, hr_y_le, hr_q⟩ := (hT_iff _ _).mp hr_mem
  obtain ⟨hl_x_le, _, hl_q⟩ := (hT_iff _ _).mp hl_mem
  have hrx_le : ∀ {a b}, (a, b) ∈ T → r_x ≤ a := fun {a _} hm ↦
    hr_min ▸ Finset.min'_le _ a (Finset.mem_image_of_mem Prod.fst hm)
  have hle_lx : ∀ {a b}, (a, b) ∈ T → a ≤ l_x := fun {a _} hm ↦
    hl_max ▸ Finset.le_max' _ a (Finset.mem_image_of_mem Prod.fst hm)
  have ha_ne : a₁ ≠ a₂ := fun heq ↦ by
    have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_right hs (by rw [heq] at hq1; linarith)
    exact hne (Prod.ext heq hb_eq)
  have hrl_x : r_x < l_x := by
    have := hrx_le hmem1; have := hrx_le hmem2; have := hle_lx hmem1; have := hle_lx hmem2; omega
  have hlr_y : l_y < r_y := Nat.lt_of_mul_lt_mul_right (show l_y * s < r_y * s by
    have := Nat.mul_lt_mul_of_pos_right hrl_x (by omega : 0 < p); omega)
  have hdiff_eq : (l_x - r_x) * p = (r_y - l_y) * s := by
    have : (l_x - r_x) * p + r_x * p = l_x * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hrl_x.le]
    have : (r_y - l_y) * s + l_y * s = r_y * s := by rw [← Nat.add_mul, Nat.sub_add_cancel hlr_y.le]
    omega
  obtain ⟨i, hi_eq⟩ := hcop.symm.dvd_of_dvd_mul_right ⟨r_y - l_y, by rw [hdiff_eq, mul_comm]⟩
  rw [mul_comm] at hi_eq
  have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hi_eq; omega
  have hlx_eq : l_x = r_x + i * s := (by omega)
  have hry_eq : r_y = l_y + i * p := by
    have := Nat.eq_of_mul_eq_mul_right hs
      (show (r_y - l_y) * s = (i * p) * s by rw [← hdiff_eq, hi_eq]; ring); omega
  have hr_edge : r_x < s ∨ t_y < r_y + p := by
    by_contra h; push Not at h
    have := hrx_le ((hT_iff (r_x - s) (r_y + p)).mpr ⟨by omega, by omega, by
      have : (r_x - s) * p + s * p = r_x * p := by rw [← Nat.add_mul, Nat.sub_add_cancel h.1]
      have : (r_y + p) * s = r_y * s + p * s := Nat.add_mul _ _ _
      have : s * p = p * s := mul_comm s p; omega⟩)
    omega
  have hl_edge : t_x < l_x + s ∨ l_y < p := by
    by_contra h; push Not at h
    have := hle_lx ((hT_iff (l_x + s) (l_y - p)).mpr ⟨by omega, by omega, by
      have : (l_y - p) * s + p * s = l_y * s := by rw [← Nat.add_mul, Nat.sub_add_cancel h.2]
      have : (l_x + s) * p = l_x * p + s * p := Nat.add_mul _ _ _
      have : s * p = p * s := mul_comm s p; omega⟩)
    omega
  have htot : t_x * p + t_y * s = 2 * q - 1 := by
    obtain ⟨K, hK⟩ := exists_isOptimalPolyplex hA.one_le_dim _
    have hdef_pos := hA.deficiency_pos
    rw [hK.deficiency_eq, polyplexWeight_eq_coverWeight_of_optimal hΛ hK,
      coverWeight_twoWeightCover] at hdef_pos
    have hlt_2q : t_x * p + t_y * s < 2 * q := by
      exact_mod_cast (show ((t_x * p + t_y * s : ℕ) : ℝ) < ((2 * q : ℕ) : ℝ) by
        push_cast; norm_num at hdef_pos; field_simp [hq_pos.ne'] at hdef_pos; linarith)
    by_contra hne_tot
    obtain ⟨u, v, hu_lt, hv_pos, hv_le, hv_eq⟩ := exists_bezout_nat hs (by omega) hcop
    have := Nat.le_mul_of_pos_left s hi_pos; have := Nat.le_mul_of_pos_left p hi_pos
    have hgq : (r_x + u) * p + (r_y - v) * s = q - 1 := by
      have : (r_y - v) * s + v * s = r_y * s := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have : (r_x + u) * p = r_x * p + u * p := Nat.add_mul _ _ _; omega
    obtain ⟨α, hα⟩ := Finset.card_pos.mp
      (card_layerSet_pos (by omega : r_x + u ≤ t_x) (by omega : r_y - v ≤ t_y))
    obtain ⟨hαx, hαy⟩ := mem_layerSet_iff.mp hα
    have hf_iff : ∀ β : Fin (t_x + t_y) → Fin 2,
        multiMatrixOfWeights (twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q)) β = false ↔
          xCount t_x t_y β * p + yCount t_x t_y β * s < q := fun β ↦ by
      rw [Bool.eq_false_iff, ne_eq, multiMatrixOfWeights_twoWeightRat_iff hq β, not_le]
    have hα_f := (hf_iff α).mpr (by rw [hαx, hαy, hgq]; omega)
    have hanti_f : multiMatrixOfWeights (twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q))
        (flipAntipode α) = false := (hf_iff _).mpr (by
      have hsum := weightedCount_add_flipAntipode t_x t_y p s α; rw [hαx, hαy, hgq] at hsum; omega)
    have hsd := isSelfDualBool_boolFunOfOrderTwo_iff'.mp
      (isExtremalMultiMatrix_order_two_iff.mp hA).1 α
    rw [hα_f, hanti_f] at hsd; exact Bool.noConfusion hsd
  exact isDivTwoArith_iff.mpr ⟨hcop, htot, r_x, r_y, l_x, l_y, i,
    hrl_x, hl_x_le, hlr_y, hr_y_le, hi_pos, hlx_eq, hry_eq, hr_edge, hl_edge, hr_q, hl_q⟩

/-- **Arbitrary-real characterization of diversity-$2$ covers**: without assuming rationality of
$x, y$, a two-weight cover with $1 > x > y > 0$ and multiplicities $t_x, t_y \ge 1$ is an optimal
cover of its extremal order-$2$ threshold matrix if and only if $x = p / q$ and $y = s / q$ for
integers $0 < s < p < q$ satisfying `IsDivTwoArith t_x t_y p s q`. -/
theorem div2char_real {t_x t_y : ℕ} {x y : ℝ} (htx : 1 ≤ t_x) (hty : 1 ≤ t_y)
    (hy0 : 0 < y) (hyx : y < x) (hx1 : x < 1) :
    (IsExtremalMultiMatrix (multiMatrixOfWeights (twoWeightCover t_x t_y x y)) ∧
      IsOptimalHyperplaneCover (multiMatrixOfWeights (twoWeightCover t_x t_y x y))
        (twoWeightCover t_x t_y x y)) ↔
      ∃ p s q : ℕ, 0 < s ∧ s < p ∧ p < q ∧ x = (p : ℝ) / q ∧ y = (s : ℝ) / q ∧
        IsDivTwoArith t_x t_y p s q := by
  refine ⟨fun ⟨hA, hΛ⟩ ↦ ?_, fun ⟨p, s, q, hs, hsp, hpq, hx, hy, hpar⟩ ↦ by
    subst hx hy
    have hred : Nat.Coprime (Nat.gcd p s) q := by
      rw [(isDivTwoArith_iff.mp hpar).1.gcd_eq_one]; exact Nat.coprime_one_left q
    exact (div2char_rat htx hty hs hsp hpq hred).mpr hpar⟩
  obtain ⟨a₁, b₁, a₂, b₂, _, _, _, _, h1, h2, hne⟩ :=
    exists_two_tight_pairs_of_twoWeightCover htx hty hy0 (hy0.trans hyx) hA hΛ
  have ha_ne : a₁ ≠ a₂ := fun heq ↦ by
    have hb : (b₁ : ℝ) = (b₂ : ℝ) := by
      rw [heq] at h1; exact mul_right_cancel₀ hy0.ne' (by linarith)
    exact hne (Prod.ext heq (by exact_mod_cast hb))
  obtain ⟨c₁, d₁, c₂, d₂, hc, hd, heq1, heq2⟩ : ∃ c₁ d₁ c₂ d₂ : ℕ, c₁ < c₂ ∧ d₂ < d₁ ∧
      (c₁ : ℝ) * x + (d₁ : ℝ) * y = 1 ∧ (c₂ : ℝ) * x + (d₂ : ℝ) * y = 1 := by
    have hord : ∀ {u₁ v₁ u₂ v₂ : ℕ}, u₁ < u₂ → (u₁ : ℝ) * x + (v₁ : ℝ) * y = 1 →
        (u₂ : ℝ) * x + (v₂ : ℝ) * y = 1 → v₂ < v₁ := fun {u₁ v₁ u₂ v₂} hu hu1 hu2 ↦ by
      have hur : (u₁ : ℝ) < u₂ := by exact_mod_cast hu
      have hlt : (v₂ : ℝ) * y < (v₁ : ℝ) * y := by
        linarith [mul_lt_mul_of_pos_right hur (hy0.trans hyx)]
      exact_mod_cast lt_of_mul_lt_mul_right hlt hy0.le
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · exact ⟨a₁, b₁, a₂, b₂, hlt, hord hlt h1 h2, h1, h2⟩
    · exact ⟨a₂, b₂, a₁, b₁, hgt, hord hgt h2 h1, h2, h1⟩
  let P₀ := d₁ - d₂; let S₀ := c₂ - c₁; let Q₀ := c₂ * d₁ - c₁ * d₂
  have hcd : c₁ * d₂ < c₂ * d₁ := Nat.mul_lt_mul_of_lt_of_lt hc hd
  have hQ₀_pos : 0 < Q₀ := Nat.sub_pos_of_lt hcd
  have hQ₀_r : (Q₀ : ℝ) = (c₂ : ℝ) * d₁ - (c₁ : ℝ) * d₂ := by
    rw [Nat.cast_sub hcd.le]; push_cast; rfl
  have hQ₀_pos_r : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀_pos
  have hx_eq₀ : x = (P₀ : ℝ) / Q₀ := by
    rw [eq_div_iff hQ₀_pos_r.ne', Nat.cast_sub hd.le, hQ₀_r]
    linear_combination (d₁ : ℝ) * heq2 - (d₂ : ℝ) * heq1
  have hy_eq₀ : y = (S₀ : ℝ) / Q₀ := by
    rw [eq_div_iff hQ₀_pos_r.ne', Nat.cast_sub hc.le, hQ₀_r]
    linear_combination (c₂ : ℝ) * heq1 - (c₁ : ℝ) * heq2
  let g := Nat.gcd (Nat.gcd P₀ S₀) Q₀; have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hQ₀_pos
  let p := P₀ / g; let s := S₀ / g; let q := Q₀ / g
  have hp_mul : g * p = P₀ :=
    Nat.mul_div_cancel' (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hs_mul : g * s = S₀ :=
    Nat.mul_div_cancel' (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hq_mul : g * q = Q₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left (hq_mul.symm ▸ hQ₀_pos)
  have hg_r : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hx_eq : x = (p : ℝ) / q := by
    rw [hx_eq₀, ← hp_mul, ← hq_mul]; push_cast; exact mul_div_mul_left _ _ hg_r
  have hy_eq : y = (s : ℝ) / q := by
    rw [hy_eq₀, ← hs_mul, ← hq_mul]; push_cast; exact mul_div_mul_left _ _ hg_r
  have hq_pos_r : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hs_pos : 0 < s := by
    exact_mod_cast (show (0 : ℝ) < s by rwa [hy_eq, div_pos_iff_of_pos_right hq_pos_r] at hy0)
  have hsp : s < p := by
    exact_mod_cast (show (s : ℝ) < p by
      rwa [hx_eq, hy_eq, div_lt_div_iff_of_pos_right hq_pos_r] at hyx)
  have hpq : p < q := by
    exact_mod_cast (show (p : ℝ) < q by rwa [hx_eq, div_lt_one hq_pos_r] at hx1)
  have hred : Nat.Coprime (Nat.gcd p s) q := Nat.eq_of_mul_eq_mul_left hg_pos (by
    rw [mul_one, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, hp_mul, hs_mul, hq_mul])
  rw [hx_eq, hy_eq] at hA hΛ
  exact ⟨p, s, q, hs_pos, hsp, hpq, hx_eq, hy_eq,
    (div2char_rat htx hty hs_pos hsp hpq hred).mp ⟨hA, hΛ⟩⟩

/-- **Deficiency formula for diversity $2$**: every diversity-$2$ extremal matrix satisfying
`IsDivTwoArith t_x t_y p s q` with $0 < s < p < q$ has deficiency $1 / q$. -/
theorem deficiency_twoWeightCover_eq_inv_q {t_x t_y p s q : ℕ}
    (hs : 0 < s) (hsp : s < p) (hpq : p < q) (hpar : IsDivTwoArith t_x t_y p s q) :
    deficiency (multiMatrixOfWeights (twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q))) =
      1 / (q : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, K, hK_opt, hK_wt, _⟩ :=
    divTwo_extremal_and_polyplex hs hsp hpq hpar
  rw [hK_opt.deficiency_eq, hK_wt]; norm_num

private lemma eq_one_of_dvd_of_dvd_two_mul_sub_one (d : ℕ) {q : ℕ} (hq : 0 < q)
    (hd1 : d ∣ q) (hd2 : d ∣ 2 * q - 1) : d = 1 :=
  Nat.dvd_one.mp (by
    have hsub := Nat.dvd_sub (dvd_mul_of_dvd_right hd1 2) hd2
    rwa [show 2 * q - (2 * q - 1) = 1 by omega] at hsub)

/-- **Unique optimal cover for diversity $2$**: every diversity-$2$ extremal matrix satisfying
`IsDivTwoArith t_x t_y p s q` with $0 < s < p < q$ has a unique optimal hyperplane cover. -/
theorem hasUniqueOptimalCover_twoWeightCover {t_x t_y p s q : ℕ}
    (hs : 0 < s) (hsp : s < p) (hpq : p < q) (hpar : IsDivTwoArith t_x t_y p s q) :
    HasUniqueOptimalCover
      (multiMatrixOfWeights (twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q))) := by
  have htot := (isDivTwoArith_iff.mp hpar).2.1
  obtain ⟨_, hΛ_opt, r_x, r_y, l_x, l_y, i, hrl_x, hlx_le, hlr_y, hry_le, hi,
    hlx_eq, hry_eq, hr_q, hl_q, K, hK_opt, _, hK_hyp0, hK_I, hK_J, hK_M⟩ :=
    divTwo_extremal_and_polyplex hs hsp hpq hpar
  have htx : 1 ≤ t_x := (by omega); have hty : 1 ≤ t_y := (by omega)
  have hq : 0 < q := (by omega); have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  refine ⟨twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q), hΛ_opt, fun Λ' hΛ' ↦ ?_⟩
  have h0 : ∀ k : Fin (t_x + t_y), Λ' k 0 = 0 := fun k ↦
    eq_zero_of_isOptimalHyperplaneCover_of_sum_multiHyperplane_ne_one hK_opt
      (by rw [hK_hyp0 k]; linarith [div_pos zero_lt_one hq_pos]) hΛ'
  have htight : ∀ {a b : ℕ}, (∀ α ∈ layerSet t_x t_y a b, 0 < K α) →
      ∀ α ∈ layerSet t_x t_y a b, coverEntryWeight Λ' α = 1 :=
    fun hpos α hα ↦ coverEntryWeight_eq_one_of_isOptimal_of_pos hΛ' hK_opt (hpos α hα)
  have hconst_x : ∀ u₁ u₂ : Fin t_x, Λ' (Fin.castAdd t_y u₁) 1 = Λ' (Fin.castAdd t_y u₂) 1 := by
    by_cases hrx0 : 0 < r_x
    · exact const_xBlock_of_tight_layer hrx0 (by omega) hry_le h0 (htight hK_I)
    · by_cases hlxt : l_x < t_x
      · exact const_xBlock_of_tight_layer (by omega) hlxt (by omega) h0 (htight hK_J)
      · by_cases hi2 : 2 ≤ i
        · have := Nat.mul_le_mul_right s hi2; have := Nat.mul_le_mul_right p hi2
          exact const_xBlock_of_tight_layer (by omega) (by omega) (by omega) h0 (htight hK_M)
        · have hi1 : i = 1 := (by omega); have hrx0' : r_x = 0 := (by omega)
          have htx_s : t_x = s := by rw [hi1, one_mul, hrx0', zero_add] at hlx_eq; omega
          have hs1 := eq_one_of_dvd_of_dvd_two_mul_sub_one s hq
            ⟨r_y, by rw [hrx0', zero_mul, zero_add] at hr_q; linarith⟩
            ⟨p + t_y, by rw [← htot, htx_s]; ring⟩
          intro u₁ u₂; congr 2; ext; omega
  have hconst_y : ∀ v₁ v₂ : Fin t_y, Λ' (Fin.natAdd t_x v₁) 1 = Λ' (Fin.natAdd t_x v₂) 1 := by
    by_cases hly0 : 0 < l_y
    · exact const_yBlock_of_tight_layer hlx_le hly0 (by omega) h0 (htight hK_J)
    · by_cases hryt : r_y < t_y
      · exact const_yBlock_of_tight_layer (by omega) (by omega) hryt h0 (htight hK_I)
      · by_cases hi2 : 2 ≤ i
        · have := Nat.mul_le_mul_right s hi2; have := Nat.mul_le_mul_right p hi2
          exact const_yBlock_of_tight_layer (by omega) (by omega) (by omega) h0 (htight hK_M)
        · have hi1 : i = 1 := (by omega); have hly0' : l_y = 0 := (by omega)
          have hty_p : t_y = p := by rw [hi1, one_mul, hly0', zero_add] at hry_eq; omega
          have hp1 := eq_one_of_dvd_of_dvd_two_mul_sub_one p hq
            ⟨l_x, by rw [hly0', zero_mul, add_zero] at hl_q; linarith⟩
            ⟨t_x + s, by rw [← htot, hty_p]; ring⟩
          omega
  let x' := Λ' (Fin.castAdd t_y ⟨0, htx⟩) 1; let y' := Λ' (Fin.natAdd t_x ⟨0, hty⟩) 1
  have hΛ'_eq : Λ' = twoWeightCover t_x t_y x' y' := by
    ext k j; rcases fin2_cases j with rfl | rfl
    · simp [h0 k]
    · exact Fin.addCases (fun u ↦ by simp [x', hconst_x u ⟨0, htx⟩])
        (fun v ↦ by simp [y', hconst_y v ⟨0, hty⟩]) k
  have hlin' : ∀ {a b : ℕ}, a ≤ t_x → b ≤ t_y → (∀ α ∈ layerSet t_x t_y a b, 0 < K α) →
      (a : ℝ) * x' + (b : ℝ) * y' = 1 := fun ha hb hpos ↦ by
    obtain ⟨α, hα⟩ := Finset.card_pos.mp (card_layerSet_pos ha hb)
    have h := htight hpos α hα
    rwa [hΛ'_eq, coverEntryWeight_twoWeightCover, (mem_layerSet_iff.mp hα).1,
      (mem_layerSet_iff.mp hα).2] at h
  have hlin₀ : ∀ {a b : ℕ}, a * p + b * s = q →
      (a : ℝ) * ((p : ℝ) / q) + (b : ℝ) * ((s : ℝ) / q) = 1 := fun {a b} hab ↦ by
    have : (a : ℝ) * p + (b : ℝ) * s = q := by exact_mod_cast hab
    field_simp [hq_pos.ne']; linarith
  have hr_eq' := hlin' (by omega) hry_le hK_I; have hl_eq' := hlin' hlx_le (by omega) hK_J
  have hr_orig := hlin₀ hr_q; have hl_orig := hlin₀ hl_q
  have hdet_ne : (r_y : ℝ) * l_x - (r_x : ℝ) * l_y ≠ 0 := by
    rw [divTwo_det_eq hlx_eq hry_eq hr_q]; exact (mul_pos hi_pos hq_pos).ne'
  have hx'_eq : x' = (p : ℝ) / q := sub_eq_zero.mp ((mul_eq_zero.mp
    (show ((r_y : ℝ) * l_x - (r_x : ℝ) * l_y) * (x' - (p : ℝ) / q) = 0 by
      linear_combination (r_y : ℝ) * hl_eq' - (l_y : ℝ) * hr_eq' - (r_y : ℝ) * hl_orig +
        (l_y : ℝ) * hr_orig)).resolve_left hdet_ne)
  have hy'_eq : y' = (s : ℝ) / q := sub_eq_zero.mp ((mul_eq_zero.mp
    (show ((r_y : ℝ) * l_x - (r_x : ℝ) * l_y) * (y' - (s : ℝ) / q) = 0 by
      linear_combination (l_x : ℝ) * hr_eq' - (r_x : ℝ) * hl_eq' - (l_x : ℝ) * hr_orig +
        (r_x : ℝ) * hl_orig)).resolve_left hdet_ne)
  rw [hΛ'_eq, hx'_eq, hy'_eq]

/-- **Conjectures for diversity at most $2$**: every extremal matrix $A$ of order $2$ and diversity
at most $2$ satisfies all three conjectures (`HasUniqueOptimalCover`,
`OptimalCoversAreDeficiencyMultiples`, and `HasUnitFractionDeficiency`). -/
theorem cover_properties_of_hasDiversity_le_two {d : ℕ} {A : (Fin d → Fin 2) → Bool}
    (hA : IsExtremalMultiMatrix A) {m : ℕ} (hm : m ≤ 2) (hdiv : HasDiversity A m) :
    HasUniqueOptimalCover A ∧ OptimalCoversAreDeficiencyMultiples A ∧
      HasUnitFractionDeficiency A := by
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := (by omega)
  rcases hm_cases with rfl | rfl | rfl
  · exfalso; obtain ⟨Λ, _, _, hcard⟩ := hasDiversity_iff.mp hdiv
    exact absurd hcard (Finset.card_pos.mpr ⟨essentialWeightsOfCover Λ ⟨0, hA.one_le_dim⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩).ne'
  · exact cover_properties_of_hasDiversity_one hA hdiv
  · obtain ⟨B, w, hAB, hw_pos, hw_card, hB_opt, hB_eq⟩ := hdiv.exists_equiv_essentialCover hA
    have hB_extr := hAB.isExtremalMultiMatrix_iff.mp hA
    rw [hAB.hasUniqueOptimalCover_iff, hAB.optimalCoversAreDeficiencyMultiples_iff,
      hAB.hasUnitFractionDeficiency_iff]
    obtain ⟨a, b, hab, himg⟩ := Finset.card_eq_two.mp hw_card
    obtain ⟨x, y, hyx, hxy_img⟩ : ∃ x y : ℝ, y < x ∧ Finset.univ.image w = {x, y} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨b, a, hlt, by rw [himg, Finset.pair_comm]⟩
      · exact ⟨a, b, hgt, himg⟩
    obtain ⟨k_x, _, hkx⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image w by rw [hxy_img]; simp)
    obtain ⟨k_y, _, hky⟩ := Finset.mem_image.mp (show y ∈ Finset.univ.image w by rw [hxy_img]; simp)
    have hy0 : 0 < y := hky ▸ hw_pos k_y
    have hx1 : x < 1 := by
      by_contra hx_ge; push Not at hx_ge
      have hne_k : k_x ≠ k_y := fun h ↦ hyx.ne (by rw [← hky, ← hkx, h])
      let w₀ : Fin d → ℝ := fun k ↦ if k = k_x then 1 else 0
      have hΛ₀_cov : IsHyperplaneCover B (essentialCover w₀) := isHyperplaneCover_iff.mpr
        ⟨essentialCover_nonneg fun _ ↦ by dsimp only [w₀]; split_ifs <;> norm_num, fun α hα ↦ by
          have hαx : α k_x = 1 := by
            rcases fin2_cases (α k_x) with hkx0 | hkx1
            · exfalso
              have hanti_t : B (flipAntipode α) = true := by
                rw [hB_eq, multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_def]
                calc (1 : ℝ) ≤ x := hx_ge
                  _ = essentialCover w k_x (flipAntipode α k_x) := by
                      simp [flipAntipode_apply, hkx0, hkx]
                  _ ≤ ∑ k : Fin d, essentialCover w k (flipAntipode α k) :=
                      Finset.single_le_sum (fun k _ ↦ essentialCover_nonneg
                        (fun i ↦ (hw_pos i).le) k _) (Finset.mem_univ k_x)
              have hsd := isSelfDualBool_boolFunOfOrderTwo_iff'.mp
                (isExtremalMultiMatrix_order_two_iff.mp hB_extr).1 α
              rw [hα, hanti_t] at hsd; exact Bool.noConfusion hsd
            · exact hkx1
          rw [coverEntryWeight_essentialCover]; simp [w₀, hαx]⟩
      have hΛ₀_wt : coverWeight (essentialCover w₀) = 1 := by
        rw [coverWeight_essentialCover]; simp [w₀]
      have hpair_le : x + y ≤ coverWeight (essentialCover w) := by
        rw [coverWeight_essentialCover, ← hkx, ← hky, ← Finset.sum_pair hne_k]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ (hw_pos k).le
      linarith [hB_opt.2 (essentialCover w₀) hΛ₀_cov]
    have htwo : ∀ (t_x t_y : ℕ) (e : Fin (t_x + t_y) ≃ Fin d), 1 ≤ t_x → 1 ≤ t_y →
        (∀ a : Fin t_x, w (e (Fin.castAdd t_y a)) = x) →
        (∀ b : Fin t_y, w (e (Fin.natAdd t_x b)) = y) →
        HasUniqueOptimalCover B ∧ OptimalCoversAreDeficiencyMultiples B ∧
          HasUnitFractionDeficiency B := fun t_x t_y e htx hty hw_x hw_y ↦ by
      have hd : t_x + t_y = d := by simpa using Fintype.card_congr e
      subst hd; let C := reindexMultiMatrix e.symm (fun _ ↦ Equiv.refl (Fin 2)) B
      have hCB : IsMultiMatrixEquiv C B :=
        isMultiMatrixEquiv_iff.mpr ⟨e.symm, fun _ ↦ Equiv.refl _, rfl⟩
      have hcov_eq : reindexCoverEquiv e.symm (fun _ ↦ Equiv.refl (Fin 2)) (essentialCover w) =
          twoWeightCover t_x t_y x y := by
        ext k j
        change (if j = 1 then w (e k) else 0) = if j = 1 then twoBlockWeights t_x t_y x y k else 0
        exact Fin.addCases (fun a ↦ by simp [hw_x a]) (fun b ↦ by simp [hw_y b]) k
      have hC_extr := hCB.isExtremalMultiMatrix_iff.mpr hB_extr
      have hC_opt : IsOptimalHyperplaneCover C (twoWeightCover t_x t_y x y) := by
        rw [← hcov_eq]
        exact (isOptimalHyperplaneCover_reindexCoverEquiv_iff e.symm (fun _ ↦ Equiv.refl _) B
          _).mpr hB_opt
      have hC_eq := hC_extr.eq_multiMatrixOfWeights_of_isOptimalHyperplaneCover hC_opt
      rw [hC_eq] at hC_extr hC_opt
      obtain ⟨p, s, q, hs, hsp, hpq, hx, hy, hpar⟩ :=
        (div2char_real htx hty hy0 hyx hx1).mp ⟨hC_extr, hC_opt⟩
      subst hx hy
      rw [← hCB.hasUniqueOptimalCover_iff, ← hCB.optimalCoversAreDeficiencyMultiples_iff,
        ← hCB.hasUnitFractionDeficiency_iff, hC_eq]
      have huniq := hasUniqueOptimalCover_twoWeightCover hs hsp hpq hpar
      have hdef := deficiency_twoWeightCover_eq_inv_q hs hsp hpq hpar
      refine ⟨huniq, fun Λ' hΛ' k j ↦ ?_, ⟨q, by omega, hdef⟩⟩
      have hEq : Λ' = twoWeightCover t_x t_y ((p : ℝ) / q) ((s : ℝ) / q) := by
        obtain ⟨_, _, h0⟩ := hasUniqueOptimalCover_iff.mp huniq
        exact (h0 Λ' hΛ').trans (h0 _ hC_opt).symm
      rw [hEq, hdef, twoWeightCover_apply]; split_ifs
      · exact Fin.addCases (fun _ ↦ ⟨(p : ℤ), by simp [div_eq_mul_inv]⟩)
          (fun _ ↦ ⟨(s : ℤ), by simp [div_eq_mul_inv]⟩) k
      · exact ⟨0, by simp⟩
    let S_x := (Finset.univ : Finset (Fin d)).filter fun k ↦ w k = x
    let S_y := (Finset.univ : Finset (Fin d)).filter fun k ↦ w k = y
    have hmem_xy : ∀ k : Fin d, w k = x ∨ w k = y := fun k ↦ by
      have hk : w k ∈ ({x, y} : Finset ℝ) := hxy_img ▸ Finset.mem_image_of_mem w (Finset.mem_univ k)
      simpa using hk
    let e_part : ({k : Fin d // k ∈ S_x} ⊕ {k : Fin d // k ∈ S_y}) ≃ Fin d :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun k ↦ if h : w k = x then
            Sum.inl ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩⟩
          else Sum.inr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hmem_xy k).resolve_left h⟩⟩
        left_inv := fun z ↦ by
          rcases z with ⟨k, hk⟩ | ⟨k, hk⟩
          · simp [(Finset.mem_filter.mp hk).2]
          · have hne : w k ≠ x := by rw [(Finset.mem_filter.mp hk).2]; exact hyx.ne
            simp [hne]
        right_inv := fun _ ↦ by dsimp only; split_ifs <;> rfl }
    let e : Fin (S_x.card + S_y.card) ≃ Fin d :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr S_x.equivFin.symm S_y.equivFin.symm).trans e_part)
    exact htwo S_x.card S_y.card e
      (Finset.card_pos.mpr ⟨k_x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx⟩⟩)
      (Finset.card_pos.mpr ⟨k_y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hky⟩⟩)
      (fun a ↦ by
        rw [show e (Fin.castAdd S_y.card a) = (S_x.equivFin.symm a).1 by
          simp [e, e_part, ← finSumFinEquiv_apply_left]]
        exact (Finset.mem_filter.mp (S_x.equivFin.symm a).2).2)
      (fun b ↦ by
        rw [show e (Fin.natAdd S_x.card b) = (S_y.equivFin.symm b).1 by
          simp [e, e_part, ← finSumFinEquiv_apply_right]]
        exact (Finset.mem_filter.mp (S_y.equivFin.symm b).2).2)

/-- Concrete diversity-$2$ arithmetic witness $(t_x, t_y, p, s, q) = (1, 3, 2, 1, 3)$. -/
theorem isDivTwoArith_one_three_two_one_three : IsDivTwoArith 1 3 2 1 3 := by
  rw [isDivTwoArith_iff]
  refine ⟨by decide, by decide, 0, 3, 1, 1, 1, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, Or.inl (by omega), Or.inl (by omega), by omega, by omega⟩

/-- Concrete non-degenerate intended-domain witness of diversity $2$: the $4$-dimensional order-$2$
matrix with essential weights $(2/3, 1/3, 1/3, 1/3)$ is extremal, has `twoWeightCover` as its
unique optimal cover, has diversity $2$ and deficiency $1/3$, and satisfies all three conjecture
properties. -/
theorem witness_divTwo_one_three :
    let Λ := twoWeightCover 1 3 ((2 : ℝ) / 3) ((1 : ℝ) / 3)
    let A := multiMatrixOfWeights Λ
    IsExtremalMultiMatrix A ∧ IsOptimalHyperplaneCover A Λ ∧ HasDiversity A 2 ∧
      deficiency A = 1 / 3 ∧ HasUniqueOptimalCover A ∧
      OptimalCoversAreDeficiencyMultiples A ∧ HasUnitFractionDeficiency A := by
  intro Λ A; have hpar := isDivTwoArith_one_three_two_one_three
  have hpair := (div2char_rat (t_x := 1) (t_y := 3) (p := 2) (s := 1) (q := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr hpar
  have hcast : twoWeightCover 1 3 (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
      (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = Λ := by dsimp only [Λ]; norm_num
  rw [hcast] at hpair
  have hew : ∀ k : Fin (1 + 3),
      essentialWeightsOfCover Λ k = twoBlockWeights 1 3 ((2 : ℝ) / 3) ((1 : ℝ) / 3) k := fun k ↦ by
    dsimp only [Λ]
    exact essentialWeightsOfCover_essentialCover
      (Fin.addCases (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)) k
  have hdiv : HasDiversity A 2 := by
    refine hasDiversity_iff.mpr ⟨Λ, hpair.2, fun k ↦ by
      rw [hew]; exact Fin.addCases (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) k, ?_⟩
    have himg : Finset.univ.image (essentialWeightsOfCover Λ) =
        ({(2 : ℝ) / 3, (1 : ℝ) / 3} : Finset ℝ) := by
      ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hew]
      refine ⟨fun ⟨k, hk⟩ ↦ Fin.addCases (m := 1) (n := 3)
          (motive := fun k ↦ twoBlockWeights 1 3 ((2 : ℝ) / 3) ((1 : ℝ) / 3) k = r →
            r = 2 / 3 ∨ r = 1 / 3)
          (fun a h ↦ Or.inl (by rw [twoBlockWeights_castAdd] at h; exact h.symm))
          (fun b h ↦ Or.inr (by rw [twoBlockWeights_natAdd] at h; exact h.symm)) k hk,
        fun hr ↦ ?_⟩
      rcases hr with rfl | rfl
      · exact ⟨Fin.castAdd 3 0, twoBlockWeights_castAdd _ _ _ _ _⟩
      · exact ⟨Fin.natAdd 1 0, twoBlockWeights_natAdd _ _ _ _ _⟩
    rw [himg, Finset.card_pair (by norm_num)]
  have hdef : deficiency A = 1 / 3 := by
    have h := deficiency_twoWeightCover_eq_inv_q (t_x := 1) (t_y := 3) (p := 2) (s := 1) (q := 3)
      (by decide) (by decide) (by decide) hpar
    rw [hcast] at h; simpa using h
  obtain ⟨huniq, hmult, hunit⟩ := cover_properties_of_hasDiversity_le_two hpair.1 le_rfl hdiv
  exact ⟨hpair.1, hpair.2, hdiv, hdef, huniq, hmult, hunit⟩

/-- **Counterexample to unreduced common-denominator triples**: at
$(t_x, t_y, p, s, q) = (1, 3, 4, 2, 6)$ (representing $(x, y) = (2 / 3, 1 / 3)$ without the
minimal common-denominator hypothesis $\gcd(\gcd(p, s), q) = 1$), `twoWeightCover` defines an
extremal order-$2$ matrix of diversity $2$ for which it is the unique optimal hyperplane cover,
yet $\gcd(p, s) = 2 \ne 1$, $t_x p + t_y s = 10 \ne 2 q - 1$, and $\delta = 1 / 3 \ne 1 / q$. -/
theorem counterexample_div2char_unreduced :
    let Λ := twoWeightCover 1 3 (((4 : ℕ) : ℝ) / (6 : ℕ)) (((2 : ℕ) : ℝ) / (6 : ℕ))
    let A := multiMatrixOfWeights Λ
    IsExtremalMultiMatrix A ∧ IsOptimalHyperplaneCover A Λ ∧ HasDiversity A 2 ∧
      ¬ IsDivTwoArith 1 3 4 2 6 ∧ deficiency A ≠ 1 / ((6 : ℕ) : ℝ) := by
  intro Λ A
  obtain ⟨hextr, hopt, hdiv, hdef, _, _, _⟩ := witness_divTwo_one_three
  have hΛ_eq : Λ = twoWeightCover 1 3 ((2 : ℝ) / 3) ((1 : ℝ) / 3) := by
    dsimp only [Λ]; norm_num
  have hA_eq : A = multiMatrixOfWeights (twoWeightCover 1 3 ((2 : ℝ) / 3) ((1 : ℝ) / 3)) := by
    dsimp only [A]; rw [hΛ_eq]
  refine ⟨hA_eq ▸ hextr, hA_eq ▸ hΛ_eq ▸ hopt, hA_eq ▸ hdiv, fun h ↦ ?_, ?_⟩
  · exact absurd (isDivTwoArith_iff.mp h).1 (by decide)
  · rw [hA_eq, hdef]; norm_num

end Papers.arxiv_2210_12405
