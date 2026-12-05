module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.RecurrenceCoeffs
public import Papers.arxiv_2211_04858.TypeIConvolution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type I Multiple Orthogonal Polynomials: Connection Formula and Recurrence Relations

Formalizes Section 2.3 of Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal polynomials
associated with the exponential integral"* (`arXiv:2211.04858`), proved under standard Lean axioms:

1. **Type I connection formula**: relates `F_{n,m-1}^{(I)}`, `F_{n-1,m}^{(I)}`, and `F_{n,m}^{(I)}`
   on `(0, ∞)` via real Mellin transform uniqueness (`eqOn_Ioi_of_realMellin_eq`), and identifies
   the connection coefficient with `c_{n-1,m} - d_{n,m-1}` via `nnrrC_pred_sub_nnrrD_pred`.
2. **Nearest-neighbor recurrence relations (`\label{NNRR_coeff}`,
   `\eqref{NNRR_I_1}`–`\eqref{NNRR_I_2}`)**:
   proves the first nearest-neighbor recurrence relation via the Mellin transform identity
   (`realMellin_typeINormFun`, `nnrrA_eq_partial_fraction`) and deduces the second nearest-neighbor
   recurrence relation from the first relation and the connection formula, for both `typeINormFun`
   and normalized type I MOP tuples `typeIFun`.

## Main declarations

* `typeINormFun_connection`, `typeINormFun_connection_eq_nnrr`, `typeIFun_connection`,
  `typeIFun_connection_eq_nnrr`.
* `typeINormFun_nnrr_first`, `typeINormFun_nnrr_second`, `typeIFun_nnrr_first`,
  `typeIFun_nnrr_second`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 2.3, Proposition (lines 345–364): `typeINormFun_connection`, `typeIFun_connection`,
    `typeINormFun_connection_eq_nnrr`, `typeIFun_connection_eq_nnrr`.
  - Section 2.3, Theorem `\label{NNRR_coeff}`, `\eqref{NNRR_I_1}`–`\eqref{NNRR_I_2}`
    (lines 369–439): `typeINormFun_nnrr_first`, `typeINormFun_nnrr_second`,
    `typeIFun_nnrr_first`, `typeIFun_nnrr_second`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter MeasureTheory Polynomial Set
open scoped Nat

/-! ### Private Mellin and Normalization-Constant Ratio Helpers -/

section Helpers

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_pred_cast {r : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (ascPochhammer ℝ k).eval r =
      (ascPochhammer ℝ (k - 1)).eval r * (r + ((k - 1 : ℕ) : ℝ)) := by
  have h := ascPochhammer_succ_eval (k - 1) r
  rwa [Nat.sub_add_cancel hk] at h

private lemma factorial_pred_cast {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
  have h : k = (k - 1) + 1 := by omega
  conv_lhs => rw [h, Nat.factorial_succ, Nat.cast_mul]
  congr 1; exact_mod_cast h.symm

private lemma neg_one_pow_pred {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
  have h : k = (k - 1) + 1 := by omega
  conv_rhs => rw [h, pow_succ]
  ring

private lemma typeINormConst_pred_right {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    typeINormConst α ν n (m - 1) =
      -(((n + m - 1 : ℕ) : ℝ) * (((n + m - 1 : ℕ) : ℝ) + α) *
          (((n + m - 1 : ℕ) : ℝ) + α + ν)) /
        ((((n + 2 * m : ℕ) : ℝ) + α + ν - 2) * (((n + 2 * m : ℕ) : ℝ) + α + ν - 1)) *
        typeINormConst α ν n m := by
  set N : ℕ := n + m - 1 with hN_def
  have hN : 1 ≤ N := by omega
  have hn2m : 3 ≤ n + 2 * m := by omega
  have hidx1 : n + (m - 1) - 1 = N - 1 := by omega
  have hidx2 : n + 2 * (m - 1) - 1 = n + 2 * m - 3 := by omega
  have hsign := neg_one_pow_pred hN
  have hfac := factorial_pred_cast hN
  have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  have hp1 : (ascPochhammer ℝ N).eval (α + 1) =
      (ascPochhammer ℝ (N - 1)).eval (α + 1) * ((N : ℝ) + α) := by
    rw [ascPochhammer_pred_cast hN]; congr 1; linarith
  have hp2 : (ascPochhammer ℝ N).eval (α + ν + 1) =
      (ascPochhammer ℝ (N - 1)).eval (α + ν + 1) * ((N : ℝ) + α + ν) := by
    rw [ascPochhammer_pred_cast hN]; congr 1; linarith
  have hp3a := ascPochhammer_pred_cast (r := α + ν + 1) (by omega : 1 ≤ n + 2 * m - 1)
  have hp3b := ascPochhammer_pred_cast (r := α + ν + 1) (by omega : 1 ≤ n + 2 * m - 2)
  rw [show n + 2 * m - 1 - 1 = n + 2 * m - 2 by omega] at hp3a
  rw [show n + 2 * m - 2 - 1 = n + 2 * m - 3 by omega] at hp3b
  have hc2 : ((n + 2 * m - 2 : ℕ) : ℝ) + 2 = ((n + 2 * m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 2 * m - 2 + 2 = n + 2 * m)
  have hc3 : ((n + 2 * m - 3 : ℕ) : ℝ) + 3 = ((n + 2 * m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 2 * m - 3 + 3 = n + 2 * m)
  have hr1 : α + ν + 1 + ((n + 2 * m - 3 : ℕ) : ℝ) = ((n + 2 * m : ℕ) : ℝ) + α + ν - 2 := by
    linarith
  have hr2 : α + ν + 1 + ((n + 2 * m - 2 : ℕ) : ℝ) = ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 := by
    linarith
  have hn2m_cast : (3 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast hn2m
  have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd1 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 2 ≠ 0 := by linarith
  have hd2 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 ≠ 0 := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hNa_ne : (N : ℝ) + α ≠ 0 := by linarith
  have hNav_ne : (N : ℝ) + α + ν ≠ 0 := by linarith
  have hNm1f : ((N - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - 1).factorial_ne_zero
  have hp1_ne := (ascPochhammer_eval_pos_of_pos (r := α + 1) (by linarith) (N - 1)).ne'
  have hp2_ne := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (N - 1)).ne'
  have hG_ne := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  rw [typeINormConst_def, typeINormConst_def, ← hN_def, hidx1, hidx2, hsign, hfac, hp1, hp2, hp3a,
    hp3b, hr1, hr2]
  field_simp [hd1, hd2, hN_ne, hNa_ne, hNav_ne, hNm1f, hp1_ne, hp2_ne, hG_ne]

private lemma typeINormConst_pred_left {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : 2 ≤ n + m) :
    typeINormConst α ν (n - 1) m =
      -(((n + m - 1 : ℕ) : ℝ) * (((n + m - 1 : ℕ) : ℝ) + α) *
          (((n + m - 1 : ℕ) : ℝ) + α + ν)) /
        (((n + 2 * m : ℕ) : ℝ) + α + ν - 1) *
        typeINormConst α ν n m := by
  set N : ℕ := n + m - 1 with hN_def
  have hN : 1 ≤ N := by omega
  have hn2m : 2 ≤ n + 2 * m := by omega
  have hidx1 : n - 1 + m - 1 = N - 1 := by omega
  have hidx2 : n - 1 + 2 * m - 1 = n + 2 * m - 2 := by omega
  have hsign := neg_one_pow_pred hN
  have hfac := factorial_pred_cast hN
  have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  have hp1 : (ascPochhammer ℝ N).eval (α + 1) =
      (ascPochhammer ℝ (N - 1)).eval (α + 1) * ((N : ℝ) + α) := by
    rw [ascPochhammer_pred_cast hN]; congr 1; linarith
  have hp2 : (ascPochhammer ℝ N).eval (α + ν + 1) =
      (ascPochhammer ℝ (N - 1)).eval (α + ν + 1) * ((N : ℝ) + α + ν) := by
    rw [ascPochhammer_pred_cast hN]; congr 1; linarith
  have hp3 := ascPochhammer_pred_cast (r := α + ν + 1) (by omega : 1 ≤ n + 2 * m - 1)
  rw [show n + 2 * m - 1 - 1 = n + 2 * m - 2 by omega] at hp3
  have hc2 : ((n + 2 * m - 2 : ℕ) : ℝ) + 2 = ((n + 2 * m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 2 * m - 2 + 2 = n + 2 * m)
  have hr : α + ν + 1 + ((n + 2 * m - 2 : ℕ) : ℝ) = ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 := by
    linarith
  have hn2m_cast : (2 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast hn2m
  have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 ≠ 0 := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hNa_ne : (N : ℝ) + α ≠ 0 := by linarith
  have hNav_ne : (N : ℝ) + α + ν ≠ 0 := by linarith
  have hNm1f : ((N - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - 1).factorial_ne_zero
  have hp1_ne := (ascPochhammer_eval_pos_of_pos (r := α + 1) (by linarith) (N - 1)).ne'
  have hp2_ne := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) (N - 1)).ne'
  have hG_ne := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  rw [typeINormConst_def, typeINormConst_def, ← hN_def, hidx1, hidx2, hsign, hfac, hp1, hp2, hp3,
    hr]
  field_simp [hd, hN_ne, hNa_ne, hNav_ne, hNm1f, hp1_ne, hp2_ne, hG_ne]

private lemma typeINormConst_succ_left {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hnm : 1 ≤ n + m) :
    typeINormConst α ν (n + 1) m =
      -((((n + 2 * m : ℕ) : ℝ) + α + ν) /
          (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α) * (((n + m : ℕ) : ℝ) + α + ν))) *
        typeINormConst α ν n m := by
  set N : ℕ := n + m - 1 with hN_def
  have hN1 : N + 1 = n + m := Nat.sub_add_cancel hnm
  have hN_cast : (N : ℝ) + 1 = ((n + m : ℕ) : ℝ) := by exact_mod_cast hN1
  have hidx1 : n + 1 + m - 1 = n + m := by omega
  have hidx2 : n + 1 + 2 * m - 1 = n + 2 * m := by omega
  have hsign : (-1 : ℝ) ^ (n + m) = -((-1 : ℝ) ^ N) := by rw [← hN1, pow_succ]; ring
  have hfac : ((n + m)! : ℝ) = ((n + m : ℕ) : ℝ) * (N ! : ℝ) := by
    conv_lhs => rw [← hN1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hN_cast]
  have hp1 : (ascPochhammer ℝ (n + m)).eval (α + 1) =
      (ascPochhammer ℝ N).eval (α + 1) * (((n + m : ℕ) : ℝ) + α) := by
    conv_lhs => rw [← hN1, ascPochhammer_succ_eval]
    rw [← hN_cast]; ring
  have hp2 : (ascPochhammer ℝ (n + m)).eval (α + ν + 1) =
      (ascPochhammer ℝ N).eval (α + ν + 1) * (((n + m : ℕ) : ℝ) + α + ν) := by
    conv_lhs => rw [← hN1, ascPochhammer_succ_eval]
    rw [← hN_cast]; ring
  have hp3 : (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) =
      (ascPochhammer ℝ (n + 2 * m - 1)).eval (α + ν + 1) * (((n + 2 * m : ℕ) : ℝ) + α + ν) := by
    have h := ascPochhammer_pred_cast (r := α + ν + 1) (by omega : 1 ≤ n + 2 * m)
    have hc : ((n + 2 * m - 1 : ℕ) : ℝ) + 1 = ((n + 2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 2 * m - 1 + 1 = n + 2 * m)
    rw [h]; congr 1; linarith
  have hnm_pos : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast hnm
  have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by linarith
  have hnma_ne : ((n + m : ℕ) : ℝ) + α ≠ 0 := by linarith
  have hnmav_ne : ((n + m : ℕ) : ℝ) + α + ν ≠ 0 := by linarith
  have hNf : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hp1_ne := (ascPochhammer_eval_pos_of_pos (r := α + 1) (by linarith) N).ne'
  have hp2_ne := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) N).ne'
  have hG_ne := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  rw [typeINormConst_def, typeINormConst_def, ← hN_def, hidx1, hidx2, hsign, hfac, hp1, hp2, hp3]
  field_simp [hnm_ne, hnma_ne, hnmav_ne, hNf, hp1_ne, hp2_ne, hG_ne]

private lemma typeINormConst_succ_right {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hnm : 1 ≤ n + m) :
    typeINormConst α ν n (m + 1) =
      -(((((n + 2 * m : ℕ) : ℝ) + α + ν) * (((n + 2 * m : ℕ) : ℝ) + α + ν + 1)) /
          (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + α) * (((n + m : ℕ) : ℝ) + α + ν))) *
        typeINormConst α ν n m := by
  set N : ℕ := n + m - 1 with hN_def
  have hN1 : N + 1 = n + m := Nat.sub_add_cancel hnm
  have hN_cast : (N : ℝ) + 1 = ((n + m : ℕ) : ℝ) := by exact_mod_cast hN1
  have hidx1 : n + (m + 1) - 1 = n + m := by omega
  have hidx2 : n + 2 * (m + 1) - 1 = n + 2 * m + 1 := by omega
  have hsign : (-1 : ℝ) ^ (n + m) = -((-1 : ℝ) ^ N) := by rw [← hN1, pow_succ]; ring
  have hfac : ((n + m)! : ℝ) = ((n + m : ℕ) : ℝ) * (N ! : ℝ) := by
    conv_lhs => rw [← hN1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hN_cast]
  have hp1 : (ascPochhammer ℝ (n + m)).eval (α + 1) =
      (ascPochhammer ℝ N).eval (α + 1) * (((n + m : ℕ) : ℝ) + α) := by
    conv_lhs => rw [← hN1, ascPochhammer_succ_eval]
    rw [← hN_cast]; ring
  have hp2 : (ascPochhammer ℝ (n + m)).eval (α + ν + 1) =
      (ascPochhammer ℝ N).eval (α + ν + 1) * (((n + m : ℕ) : ℝ) + α + ν) := by
    conv_lhs => rw [← hN1, ascPochhammer_succ_eval]
    rw [← hN_cast]; ring
  have hp3a : (ascPochhammer ℝ (n + 2 * m + 1)).eval (α + ν + 1) =
      (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) * (((n + 2 * m : ℕ) : ℝ) + α + ν + 1) := by
    rw [ascPochhammer_succ_eval]; ring
  have hp3b : (ascPochhammer ℝ (n + 2 * m)).eval (α + ν + 1) =
      (ascPochhammer ℝ (n + 2 * m - 1)).eval (α + ν + 1) * (((n + 2 * m : ℕ) : ℝ) + α + ν) := by
    have h := ascPochhammer_pred_cast (r := α + ν + 1) (by omega : 1 ≤ n + 2 * m)
    have hc : ((n + 2 * m - 1 : ℕ) : ℝ) + 1 = ((n + 2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 2 * m - 1 + 1 = n + 2 * m)
    rw [h]; congr 1; linarith
  have hnm_pos : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast hnm
  have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by linarith
  have hnma_ne : ((n + m : ℕ) : ℝ) + α ≠ 0 := by linarith
  have hnmav_ne : ((n + m : ℕ) : ℝ) + α + ν ≠ 0 := by linarith
  have hNf : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hp1_ne := (ascPochhammer_eval_pos_of_pos (r := α + 1) (by linarith) N).ne'
  have hp2_ne := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) N).ne'
  have hG_ne := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  rw [typeINormConst_def, typeINormConst_def, ← hN_def, hidx1, hidx2, hsign, hfac, hp1, hp2, hp3a,
    hp3b]
  field_simp [hnm_ne, hnma_ne, hnmav_ne, hNf, hp1_ne, hp2_ne, hG_ne]

end Helpers

/-! ### 1. Type I Connection Formula (Section 2.3) -/

section ConnectionFormula

/-- **Type I connection formula (`typeINormFun` form)**: for `-1 < α`, `-1 < α + ν`, `1 ≤ n`,
`1 ≤ m`, and `0 < x`,
$$F_{n,m-1}^{(I)}(x) - F_{n-1,m}^{(I)}(x) =
  \frac{(n+m-1)(n+m+\alpha-1)(n+m+\alpha+\nu-1)}
    {(n+2m+\alpha+\nu-2)(n+2m+\alpha+\nu-1)} F_{n,m}^{(I)}(x).$$ -/
theorem typeINormFun_connection {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    typeINormFun α ν n (m - 1) x - typeINormFun α ν (n - 1) m x =
      (((n + m - 1 : ℕ) : ℝ) * (((n + m - 1 : ℕ) : ℝ) + α) *
        (((n + m - 1 : ℕ) : ℝ) + α + ν)) /
        ((((n + 2 * m : ℕ) : ℝ) + α + ν - 2) * (((n + 2 * m : ℕ) : ℝ) + α + ν - 1)) *
        typeINormFun α ν n m x := by
  set c : ℝ :=
    (((n + m - 1 : ℕ) : ℝ) * (((n + m - 1 : ℕ) : ℝ) + α) *
        (((n + m - 1 : ℕ) : ℝ) + α + ν)) /
      ((((n + 2 * m : ℕ) : ℝ) + α + ν - 2) * (((n + 2 * m : ℕ) : ℝ) + α + ν - 1))
  let lhs : ℝ → ℝ := fun t ↦ typeINormFun α ν n (m - 1) t - typeINormFun α ν (n - 1) m t
  let rhs : ℝ → ℝ := fun t ↦ c * typeINormFun α ν n m t
  change lhs x = rhs x
  refine eqOn_Ioi_of_realMellin_eq (f := lhs) (g := rhs) (s₀ := max 0 (-ν))
    ((continuousOn_typeINormFun α ν n (m - 1)).sub (continuousOn_typeINormFun α ν (n - 1) m))
    (continuousOn_const.mul (continuousOn_typeINormFun α ν n m))
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) hx
  · exact IntegrableOn.congr_fun
      ((integrableOn_typeINormFun_mul_rpow α ν n (m - 1) hs).sub
        (integrableOn_typeINormFun_mul_rpow α ν (n - 1) m hs))
      (fun t _ ↦ by dsimp only [lhs, Pi.sub_apply]; ring) measurableSet_Ioi
  · exact IntegrableOn.congr_fun
      ((integrableOn_typeINormFun_mul_rpow α ν n m hs).const_mul c)
      (fun t _ ↦ by dsimp only [rhs]; ring) measurableSet_Ioi
  · have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
    have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
    have hL : realMellin lhs s =
        realMellin (typeINormFun α ν n (m - 1)) s -
          realMellin (typeINormFun α ν (n - 1) m) s := by
      have heq : lhs = fun t ↦ typeINormFun α ν n (m - 1) t + (-typeINormFun α ν (n - 1) m t) := by
        funext t; simp [lhs, sub_eq_add_neg]
      rw [heq, realMellin_add (integrableOn_typeINormFun_mul_rpow α ν n (m - 1) hs)
          ((integrableOn_typeINormFun_mul_rpow α ν (n - 1) m hs).neg.congr_fun
            (fun t _ ↦ by simp [Pi.neg_apply]) measurableSet_Ioi)]
      rw [show (fun t : ℝ ↦ -typeINormFun α ν (n - 1) m t) =
          fun t ↦ (-1 : ℝ) * typeINormFun α ν (n - 1) m t by funext t; ring,
        realMellin_const_mul]
      ring
    have hR : realMellin rhs s = c * realMellin (typeINormFun α ν n m) s :=
      realMellin_const_mul c (typeINormFun α ν n m) s
    rw [hL, hR, realMellin_typeINormFun α ν n (m - 1) hs,
      realMellin_typeINormFun α ν (n - 1) m hs, realMellin_typeINormFun α ν n m hs]
    set N : ℕ := n + m - 1
    have hN : 1 ≤ N := by omega
    have hidx1 : n + (m - 1) - 1 = N - 1 := by omega
    have hidx2 : n - 1 + m - 1 = N - 1 := by omega
    have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
    have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    have hPm : (ascPochhammer ℝ m).eval (s + ν) =
        (ascPochhammer ℝ (m - 1)).eval (s + ν) * (s + ν + ((m - 1 : ℕ) : ℝ)) :=
      ascPochhammer_pred_cast hm
    have hPN : (ascPochhammer ℝ N).eval (α + 1 - s) =
        (ascPochhammer ℝ (N - 1)).eval (α + 1 - s) * (α + 1 - s + ((N - 1 : ℕ) : ℝ)) :=
      ascPochhammer_pred_cast hN
    have hpm_ne := (ascPochhammer_eval_pos_of_pos hsν m).ne'
    have hpm1_ne := (ascPochhammer_eval_pos_of_pos hsν (m - 1)).ne'
    have hn2m_cast : (3 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 2 * m)
    have hd1 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 2 ≠ 0 := by linarith
    have hd2 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 ≠ 0 := by linarith
    rw [typeINormConst_pred_right hα hαν hn hm, typeINormConst_pred_left hα hαν hn (by omega),
      typeIMellin_def, typeIMellin_def, typeIMellin_def, hidx1, hidx2, hPm, hPN]
    have hN_eq : (N : ℝ) = (n : ℝ) + (m : ℝ) - 1 := by
      have h1 : N + 1 = n + m := Nat.sub_add_cancel (by omega : 1 ≤ n + m)
      have hc : (N : ℝ) + 1 = ((n + m : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add] at hc; linarith
    have hN_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by linarith
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by linarith
    have hc_n2m : ((n + 2 * m : ℕ) : ℝ) = (n : ℝ) + 2 * (m : ℝ) := by push_cast; ring
    dsimp only [c]
    field_simp [hpm1_ne, hd1, hd2]
    simp only [hN_sub, hm_sub, hN_eq, hc_n2m]
    ring

/-- Type I connection formula for `typeINormFun` written with `nnrrC α ν (n - 1) m -
nnrrD α ν n (m - 1)` on the right-hand side. -/
theorem typeINormFun_connection_eq_nnrr {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    typeINormFun α ν n (m - 1) x - typeINormFun α ν (n - 1) m x =
      (nnrrC α ν (n - 1) m - nnrrD α ν n (m - 1)) * typeINormFun α ν n m x := by
  have hn2m : (3 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 2 * m)
  have hd1 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 2 ≠ 0 := by linarith
  have hd2 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 ≠ 0 := by linarith
  rw [nnrrC_pred_sub_nnrrD_pred α ν hn hm hd1 hd2]
  exact typeINormFun_connection hα hαν hn hm hx

/-- **Type I connection formula (`IsNormalizedTypeIMOP` form)**: for normalized type I MOP triples
`(A₁, B₁)` at `(n, m - 1)`, `(A₂, B₂)` at `(n - 1, m)`, and `(A, B)` at `(n, m)` with `1 ≤ n`,
`1 ≤ m`, `m ≤ n`, and `0 < x`, relates `typeIFun ν A₁ B₁ x - typeIFun ν A₂ B₂ x` to
`typeIFun ν A B x`. -/
theorem typeIFun_connection {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {A B A₁ B₁ A₂ B₂ : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B)
    (hAB₁ : IsNormalizedTypeIMOP α ν n (m - 1) A₁ B₁)
    (hAB₂ : IsNormalizedTypeIMOP α ν (n - 1) m A₂ B₂)
    {x : ℝ} (hx : 0 < x) :
    typeIFun ν A₁ B₁ x - typeIFun ν A₂ B₂ x =
      (((n + m - 1 : ℕ) : ℝ) * (((n + m - 1 : ℕ) : ℝ) + α) *
        (((n + m - 1 : ℕ) : ℝ) + α + ν)) /
        ((((n + 2 * m : ℕ) : ℝ) + α + ν - 2) * (((n + 2 * m : ℕ) : ℝ) + α + ν - 1)) *
        typeIFun ν A B x := by
  rw [typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB₁ hx,
    typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB₂ hx,
    typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB hx]
  exact typeINormFun_connection hα hαν hn hm hx

/-- Type I connection formula for normalized `IsNormalizedTypeIMOP` triples with RHS coefficient
`nnrrC α ν (n - 1) m - nnrrD α ν n (m - 1)`. -/
theorem typeIFun_connection_eq_nnrr {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {A B A₁ B₁ A₂ B₂ : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B)
    (hAB₁ : IsNormalizedTypeIMOP α ν n (m - 1) A₁ B₁)
    (hAB₂ : IsNormalizedTypeIMOP α ν (n - 1) m A₂ B₂)
    {x : ℝ} (hx : 0 < x) :
    typeIFun ν A₁ B₁ x - typeIFun ν A₂ B₂ x =
      (nnrrC α ν (n - 1) m - nnrrD α ν n (m - 1)) * typeIFun ν A B x := by
  have hn2m : (3 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 2 * m)
  have hd1 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 2 ≠ 0 := by linarith
  have hd2 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 ≠ 0 := by linarith
  rw [nnrrC_pred_sub_nnrrD_pred α ν hn hm hd1 hd2]
  exact typeIFun_connection hα hαν hn hm hmn hAB hAB₁ hAB₂ hx

end ConnectionFormula

/-! ### 2. Nearest-Neighbor Recurrence Relations `\label{NNRR_coeff}` (Section 2.3) -/

section NearestNeighborRecurrence

/-- **First type I nearest-neighbor recurrence relation (`\eqref{NNRR_I_1}`, `typeINormFun` form)**:
for `-1 < α`, `-1 < α + ν`, `1 ≤ n`, `2 ≤ n + m`, and `0 < x`,
$$x F_{n,m}^{(I)}(x) = F_{n-1,m}^{(I)}(x) + c_{n-1,m} F_{n,m}^{(I)}(x) +
  a_{n,m} F_{n+1,m}^{(I)}(x) + b_{n,m} F_{n,m+1}^{(I)}(x).$$ -/
theorem typeINormFun_nnrr_first {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : 2 ≤ n + m) {x : ℝ} (hx : 0 < x) :
    x * typeINormFun α ν n m x =
      typeINormFun α ν (n - 1) m x + nnrrC α ν (n - 1) m * typeINormFun α ν n m x +
        nnrrA α ν n m * typeINormFun α ν (n + 1) m x +
        nnrrB α ν n m * typeINormFun α ν n (m + 1) x := by
  let lhs : ℝ → ℝ := fun t ↦ t * typeINormFun α ν n m t
  let rhs : ℝ → ℝ := fun t ↦
    typeINormFun α ν (n - 1) m t + nnrrC α ν (n - 1) m * typeINormFun α ν n m t +
      nnrrA α ν n m * typeINormFun α ν (n + 1) m t +
      nnrrB α ν n m * typeINormFun α ν n (m + 1) t
  change lhs x = rhs x
  refine eqOn_Ioi_of_realMellin_eq (f := lhs) (g := rhs) (s₀ := max 0 (-ν))
    (continuousOn_id.mul (continuousOn_typeINormFun α ν n m))
    ((((continuousOn_typeINormFun α ν (n - 1) m).add
        (continuousOn_const.mul (continuousOn_typeINormFun α ν n m))).add
      (continuousOn_const.mul (continuousOn_typeINormFun α ν (n + 1) m))).add
      (continuousOn_const.mul (continuousOn_typeINormFun α ν n (m + 1))))
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) hx
  · have hs1 : max 0 (-ν) < s + 1 := by
      linarith [le_max_left (0 : ℝ) (-ν), lt_of_le_of_lt (le_max_right 0 (-ν)) hs]
    refine IntegrableOn.congr_fun (integrableOn_typeINormFun_mul_rpow α ν n m hs1)
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only [lhs]
    have hpow : t * t ^ (s - 1) = t ^ (s + 1 - 1) := by
      rw [add_sub_cancel_right]
      conv_rhs => rw [show s = 1 + (s - 1) by ring, Real.rpow_add ht, Real.rpow_one]
    rw [← hpow]; ring
  · have h1 := integrableOn_typeINormFun_mul_rpow α ν (n - 1) m hs
    have h2 := (integrableOn_typeINormFun_mul_rpow α ν n m hs).const_mul (nnrrC α ν (n - 1) m)
    have h3 := (integrableOn_typeINormFun_mul_rpow α ν (n + 1) m hs).const_mul (nnrrA α ν n m)
    have h4 := (integrableOn_typeINormFun_mul_rpow α ν n (m + 1) hs).const_mul (nnrrB α ν n m)
    exact IntegrableOn.congr_fun (((h1.add h2).add h3).add h4)
      (fun t _ ↦ by dsimp only [rhs, Pi.add_apply]; ring) measurableSet_Ioi
  · have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
    have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
    have hs1 : max 0 (-ν) < s + 1 := by linarith
    have hL : realMellin lhs s = realMellin (typeINormFun α ν n m) (s + 1) := by
      rw [← realMellin_mul_pow 1 (typeINormFun α ν n m) s]
      exact realMellin_congr_Ioi (fun t (ht : 0 < t) ↦ by simp only [lhs, Real.rpow_one]) s
    have hR : realMellin rhs s =
        realMellin (typeINormFun α ν (n - 1) m) s +
          nnrrC α ν (n - 1) m * realMellin (typeINormFun α ν n m) s +
          nnrrA α ν n m * realMellin (typeINormFun α ν (n + 1) m) s +
          nnrrB α ν n m * realMellin (typeINormFun α ν n (m + 1)) s := by
      have h1 := integrableOn_typeINormFun_mul_rpow α ν (n - 1) m hs
      have h2 := (integrableOn_typeINormFun_mul_rpow α ν n m hs).const_mul (nnrrC α ν (n - 1) m)
      have h3 := (integrableOn_typeINormFun_mul_rpow α ν (n + 1) m hs).const_mul (nnrrA α ν n m)
      have h4 := (integrableOn_typeINormFun_mul_rpow α ν n (m + 1) hs).const_mul (nnrrB α ν n m)
      have h12' : IntegrableOn
          (fun t ↦ (typeINormFun α ν (n - 1) m t +
            nnrrC α ν (n - 1) m * typeINormFun α ν n m t) * t ^ (s - 1)) (Ioi 0) :=
        IntegrableOn.congr_fun (h1.add h2) (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring)
          measurableSet_Ioi
      have h3' : IntegrableOn
          (fun t ↦ (nnrrA α ν n m * typeINormFun α ν (n + 1) m t) * t ^ (s - 1)) (Ioi 0) :=
        IntegrableOn.congr_fun h3 (fun _ _ ↦ by ring) measurableSet_Ioi
      have h4' : IntegrableOn
          (fun t ↦ (nnrrB α ν n m * typeINormFun α ν n (m + 1) t) * t ^ (s - 1)) (Ioi 0) :=
        IntegrableOn.congr_fun h4 (fun _ _ ↦ by ring) measurableSet_Ioi
      have h123' : IntegrableOn
          (fun t ↦ (typeINormFun α ν (n - 1) m t +
            nnrrC α ν (n - 1) m * typeINormFun α ν n m t +
            nnrrA α ν n m * typeINormFun α ν (n + 1) m t) * t ^ (s - 1)) (Ioi 0) :=
        IntegrableOn.congr_fun (h12'.add h3') (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring)
          measurableSet_Ioi
      dsimp only [rhs]
      rw [realMellin_add h123' h4',
        realMellin_add h12' h3',
        realMellin_add h1 (IntegrableOn.congr_fun h2 (fun _ _ ↦ by ring) measurableSet_Ioi),
        realMellin_const_mul, realMellin_const_mul, realMellin_const_mul]
    rw [hL, hR, realMellin_typeINormFun α ν n m hs1,
      realMellin_typeINormFun α ν (n - 1) m hs,
      realMellin_typeINormFun α ν n m hs,
      realMellin_typeINormFun α ν (n + 1) m hs,
      realMellin_typeINormFun α ν n (m + 1) hs]
    set N : ℕ := n + m - 1
    have hN : 1 ≤ N := by omega
    have hN1 : N + 1 = n + m := Nat.sub_add_cancel (by omega : 1 ≤ n + m)
    have hN_cast : (N : ℝ) + 1 = ((n + m : ℕ) : ℝ) := by exact_mod_cast hN1
    have hidx_pred : n - 1 + m - 1 = N - 1 := by omega
    have hidx_succ1 : n + 1 + m - 1 = N + 1 := by omega
    have hidx_succ2 : n + (m + 1) - 1 = N + 1 := by omega
    have hGs : Real.Gamma (s + 1) = s * Real.Gamma s := Real.Gamma_add_one hs0.ne'
    have hQm1 : (ascPochhammer ℝ (m + 1)).eval (s + ν) =
        (ascPochhammer ℝ m).eval (s + ν) * (s + ν + (m : ℝ)) :=
      ascPochhammer_succ_eval m (s + ν)
    have hQm2 : (ascPochhammer ℝ (m + 1)).eval (s + ν) =
        (s + ν) * (ascPochhammer ℝ m).eval (s + 1 + ν) := by
      rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
        show s + ν + 1 = s + 1 + ν by ring]
    have hPN0 : (ascPochhammer ℝ N).eval (α + 1 - s) =
        (ascPochhammer ℝ (N - 1)).eval (α + 1 - s) * (α + 1 - s + ((N - 1 : ℕ) : ℝ)) :=
      ascPochhammer_pred_cast hN
    have hPN1 : (ascPochhammer ℝ (N + 1)).eval (α + 1 - s) =
        (ascPochhammer ℝ N).eval (α + 1 - s) * (α + 1 - s + (N : ℝ)) :=
      ascPochhammer_succ_eval N (α + 1 - s)
    have hPN_shift : (ascPochhammer ℝ N).eval (α + 1 - (s + 1)) =
        (α - s) * (ascPochhammer ℝ (N - 1)).eval (α + 1 - s) := by
      have h : N = (N - 1) + 1 := by omega
      conv_lhs => rw [h, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X,
        eval_one]
      rw [show α + 1 - (s + 1) = α - s by ring, show α - s + 1 = α + 1 - s by ring]
    have hn2m : (2 : ℝ) ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2 * m)
    have hd_m1 : ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 ≠ 0 := by linarith
    have hd_0 : ((n + 2 * m : ℕ) : ℝ) + α + ν ≠ 0 := by linarith
    have hd_p1 : ((n + 2 * m : ℕ) : ℝ) + α + ν + 1 ≠ 0 := by linarith
    have hnm_pos : (2 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast hnm
    have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by linarith
    have hnma_ne : ((n + m : ℕ) : ℝ) + α ≠ 0 := by linarith
    have hnmav_ne : ((n + m : ℕ) : ℝ) + α + ν ≠ 0 := by linarith
    have hden_pred : (((n - 1 + 2 * m : ℕ) : ℝ) + α + ν) ≠ 0 := by
      have hc : ((n - 1 + 2 * m : ℕ) : ℝ) + 1 = ((n + 2 * m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 + 2 * m + 1 = n + 2 * m)
      linarith
    have hpm_ne := (ascPochhammer_eval_pos_of_pos hsν m).ne'
    have hsν_ne : s + ν ≠ 0 := hsν.ne'
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsνm_ne : s + ν + (m : ℝ) ≠ 0 := by linarith
    have hQm_ratio1 : (ascPochhammer ℝ m).eval (s + 1 + ν) =
        (ascPochhammer ℝ m).eval (s + ν) * (s + ν + (m : ℝ)) / (s + ν) := by
      exact eq_div_of_mul_eq hsν_ne (by linear_combination hQm2.symm.trans hQm1)
    rw [typeINormConst_pred_left hα hαν hn hnm,
      typeINormConst_succ_left hα hαν (by omega),
      typeINormConst_succ_right hα hαν (by omega),
      nnrrC_sub_one α ν hn m,
      nnrrA_eq_partial_fraction α ν n m hd_0,
      nnrrA_eq_partial_fraction α ν (n - 1) m hden_pred,
      nnrrB_def,
      typeIMellin_def, typeIMellin_def, typeIMellin_def, typeIMellin_def, typeIMellin_def,
      hidx_pred, hidx_succ1, hidx_succ2, hGs, hQm1, hQm_ratio1, hPN1, hPN0, hPN_shift]
    have hc_nm : ((n + m : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by push_cast; ring
    have hc_n2m : ((n + 2 * m : ℕ) : ℝ) = (n : ℝ) + 2 * (m : ℝ) := by push_cast; ring
    have hc_pred0 : ((n - 1 + 2 * m : ℕ) : ℝ) + α + ν = ((n + 2 * m : ℕ) : ℝ) + α + ν - 1 := by
      have hc : ((n - 1 + 2 * m : ℕ) : ℝ) + 1 = ((n + 2 * m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 + 2 * m + 1 = n + 2 * m)
      linarith
    have hc_nm_pred : (((n - 1 + m : ℕ) : ℝ)) = (n : ℝ) + (m : ℝ) - 1 := by
      have hc : ((n - 1 + m : ℕ) : ℝ) + 1 = ((n + m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 + m + 1 = n + m)
      linarith
    have hc_n_pred : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have hc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      linarith
    have hc_Nm1 : ((N - 1 : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) - 2 := by
      have hc : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
      linarith
    have hc_N : (N : ℝ) = (n : ℝ) + (m : ℝ) - 1 := by linarith
    rw [hc_pred0]
    field_simp [hpm_ne, hsν_ne, hsνm_ne, hd_m1, hd_0, hd_p1, hnm_ne, hnma_ne, hnmav_ne]
    rw [hc_n2m, hc_nm, hc_nm_pred, hc_n_pred, hc_Nm1, hc_N]
    ring

/-- **Second type I nearest-neighbor recurrence relation (`\eqref{NNRR_I_2}`,
`typeINormFun` form)**: for `-1 < α`, `-1 < α + ν`, `1 ≤ n`, `1 ≤ m`, and `0 < x`,
$$x F_{n,m}^{(I)}(x) = F_{n,m-1}^{(I)}(x) + d_{n,m-1} F_{n,m}^{(I)}(x) +
  a_{n,m} F_{n+1,m}^{(I)}(x) + b_{n,m} F_{n,m+1}^{(I)}(x).$$ -/
theorem typeINormFun_nnrr_second {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    x * typeINormFun α ν n m x =
      typeINormFun α ν n (m - 1) x + nnrrD α ν n (m - 1) * typeINormFun α ν n m x +
        nnrrA α ν n m * typeINormFun α ν (n + 1) m x +
        nnrrB α ν n m * typeINormFun α ν n (m + 1) x := by
  have h1 := typeINormFun_nnrr_first hα hαν hn (by omega : 2 ≤ n + m) hx
  have hconn := typeINormFun_connection_eq_nnrr hα hαν hn hm hx
  linear_combination h1 - hconn

/-- **First type I nearest-neighbor recurrence relation (`\eqref{NNRR_I_1}`, `IsNormalizedTypeIMOP`
form)** on `(0, ∞)` for `1 ≤ n`, `2 ≤ n + m`, and `m ≤ n`. -/
theorem typeIFun_nnrr_first {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : 2 ≤ n + m) (hmn : m ≤ n)
    {A B A₁ B₁ A₃ B₃ A₄ B₄ : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B)
    (hAB₁ : IsNormalizedTypeIMOP α ν (n - 1) m A₁ B₁)
    (hAB₃ : IsNormalizedTypeIMOP α ν (n + 1) m A₃ B₃)
    (hAB₄ : IsNormalizedTypeIMOP α ν n (m + 1) A₄ B₄)
    {x : ℝ} (hx : 0 < x) :
    x * typeIFun ν A B x =
      typeIFun ν A₁ B₁ x + nnrrC α ν (n - 1) m * typeIFun ν A B x +
        nnrrA α ν n m * typeIFun ν A₃ B₃ x +
        nnrrB α ν n m * typeIFun ν A₄ B₄ x := by
  rw [typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB hx,
    typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB₁ hx,
    typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB₃ hx,
    typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB₄ hx]
  exact typeINormFun_nnrr_first hα hαν hn hnm hx

/-- **Second type I nearest-neighbor recurrence relation (`\eqref{NNRR_I_2}`, `IsNormalizedTypeIMOP`
form)** on `(0, ∞)` for `1 ≤ n`, `1 ≤ m`, and `m ≤ n`. -/
theorem typeIFun_nnrr_second {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {A B A₂ B₂ A₃ B₃ A₄ B₄ : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B)
    (hAB₂ : IsNormalizedTypeIMOP α ν n (m - 1) A₂ B₂)
    (hAB₃ : IsNormalizedTypeIMOP α ν (n + 1) m A₃ B₃)
    (hAB₄ : IsNormalizedTypeIMOP α ν n (m + 1) A₄ B₄)
    {x : ℝ} (hx : 0 < x) :
    x * typeIFun ν A B x =
      typeIFun ν A₂ B₂ x + nnrrD α ν n (m - 1) * typeIFun ν A B x +
        nnrrA α ν n m * typeIFun ν A₃ B₃ x +
        nnrrB α ν n m * typeIFun ν A₄ B₄ x := by
  rw [typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB hx,
    typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB₂ hx,
    typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB₃ hx,
    typeIFun_eq_typeINormFun hα hαν (by omega) (by omega) hAB₄ hx]
  exact typeINormFun_nnrr_second hα hαν hn hm hx

end NearestNeighborRecurrence

end Papers.arxiv_2211_04858

end
