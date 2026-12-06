/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Gradient
   Tracking: A Unified Approach to Smooth Distributed Optimization", arXiv:2202.09804v1,
   https://arxiv.org/abs/2202.09804v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09804.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectral Radius Criterion and Step-Size Bounds for $3 \times 3$ Comparison Matrices

This module proves the $3 \times 3$ irreducible nonnegative spectral-radius determinant criterion
$\rho(B) < \lambda^* \iff \det(\lambda^* I - B) > 0$ (Lemma 5 of Li and Su), establishes
nonnegativity and irreducibility of the CTA-UGT and ATC-UGT comparison matrices $G_1(\alpha, \beta)$
and $G_2(\alpha, \beta)$, computes $\det(I - G_1(\alpha, \beta))$ and
$\det(I - G_2(\alpha, \beta))$ explicitly, and proves that the step-size conditions in Theorems 1
and 2 guarantee $\rho(G_1(\alpha, \beta)) < 1$ and $\rho(G_2(\alpha, \beta)) < 1$ under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09804.perronRoot_lt_iff_det_scalar_sub_pos`:
  for a nonnegative irreducible $3 \times 3$ real matrix $B$ and $\lambda^* > 0$ with
  $B_{ii} < \lambda^*$ for all $i$, `B.perronRoot < lam ↔ 0 < (Matrix.scalar (Fin 3) lam - B).det`.
* `Papers.arxiv_2202_09804.matrixG1_nonneg`, `Papers.arxiv_2202_09804.matrixG2_nonneg`,
  `Papers.arxiv_2202_09804.matrixG1_isIrreducible`,
  `Papers.arxiv_2202_09804.matrixG2_isIrreducible`.
* `Papers.arxiv_2202_09804.det_one_sub_matrixG1`,
  `Papers.arxiv_2202_09804.det_one_sub_matrixG2`.
* `Papers.arxiv_2202_09804.betaUpperBound_pos`,
  `Papers.arxiv_2202_09804.ctaAlphaUpperBound_pos`,
  `Papers.arxiv_2202_09804.atcAlphaUpperBound_pos`,
  `Papers.arxiv_2202_09804.matrixG1_perronRoot_lt_one`,
  `Papers.arxiv_2202_09804.matrixG2_perronRoot_lt_one`.

## Source correspondence

* `work8.tex` (`arXiv:2202.09804`):
  - Appendix, Lemma 5: `perronRoot_lt_iff_det_scalar_sub_pos`.
  - Section III, Theorem 1 (spectral radius bound): `matrixG1_nonneg`,
    `matrixG1_isIrreducible`, `det_one_sub_matrixG1`, `matrixG1_perronRoot_lt_one`.
  - Section III, Theorem 2 (spectral radius bound): `matrixG2_nonneg`,
    `matrixG2_isIrreducible`, `det_one_sub_matrixG2`, `matrixG2_perronRoot_lt_one`.
-/

namespace Papers.arxiv_2202_09804

open scoped Matrix

public section

/-! ### 1. Determinant criterion for $3 \times 3$ nonnegative irreducible matrices -/

section PerronFinThree

private lemma det_scalar_sub_fin_three (B : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (Matrix.scalar (Fin 3) t - B).det =
      (t - B 0 0) * (t - B 1 1) * (t - B 2 2)
        - (t - B 0 0) * (B 1 2 * B 2 1)
        - (t - B 1 1) * (B 0 2 * B 2 0)
        - (t - B 2 2) * (B 0 1 * B 1 0)
        - (B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1)]
  ring

private lemma det_scalar_sub_div_eq (B : Matrix (Fin 3) (Fin 3) ℝ) {t : ℝ}
    (ht0 : t - B 0 0 ≠ 0) (ht1 : t - B 1 1 ≠ 0) (ht2 : t - B 2 2 ≠ 0) :
    (Matrix.scalar (Fin 3) t - B).det / ((t - B 0 0) * (t - B 1 1) * (t - B 2 2)) =
      1 - (B 1 2 * B 2 1 / ((t - B 1 1) * (t - B 2 2))
        + B 0 2 * B 2 0 / ((t - B 0 0) * (t - B 2 2))
        + B 0 1 * B 1 0 / ((t - B 0 0) * (t - B 1 1))
        + (B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0) /
          ((t - B 0 0) * (t - B 1 1) * (t - B 2 2))) := by
  rw [det_scalar_sub_fin_three]
  field_simp
  ring

private lemma exists_ne_pos_of_isIrreducible {n R : Type*} [Ring R] [LinearOrder R] [Nontrivial n]
    {B : Matrix n n R} (hB : B.IsIrreducible) (i : n) :
    ∃ j, j ≠ i ∧ 0 < B i j := by
  obtain ⟨k, hki⟩ := exists_ne i
  let : Quiver n := B.toQuiver
  obtain ⟨p, _⟩ := hB.connected i k
  suffices ∀ {m : n} (q : Quiver.Path i m), m ≠ i → ∃ j, j ≠ i ∧ 0 < B i j from this p hki
  intro m q hmi
  induction q with
  | nil => exact absurd rfl hmi
  | @cons b c q' e ih =>
    by_cases hbi : b = i
    · subst hbi
      exact ⟨c, hmi, e.down⟩
    · exact ih hbi

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

private lemma exists_cycle_pos_fin_three {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB_nonneg : ∀ i j, 0 ≤ B i j) (hB_irr : B.IsIrreducible) :
    0 < B 1 2 * B 2 1 ∨
      0 < B 0 2 * B 2 0 ∨
      0 < B 0 1 * B 1 0 ∨
      0 < B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0 := by
  obtain ⟨j₀, hj₀_ne, hj₀⟩ := exists_ne_pos_of_isIrreducible hB_irr 0
  obtain ⟨j₁, hj₁_ne, hj₁⟩ := exists_ne_pos_of_isIrreducible hB_irr 1
  obtain ⟨j₂, hj₂_ne, hj₂⟩ := exists_ne_pos_of_isIrreducible hB_irr 2
  have h1 : 0 ≤ B 0 1 * B 1 2 * B 2 0 :=
    mul_nonneg (mul_nonneg (hB_nonneg 0 1) (hB_nonneg 1 2)) (hB_nonneg 2 0)
  have h2 : 0 ≤ B 0 2 * B 2 1 * B 1 0 :=
    mul_nonneg (mul_nonneg (hB_nonneg 0 2) (hB_nonneg 2 1)) (hB_nonneg 1 0)
  rcases fin_three_cases j₀ with rfl | rfl | rfl <;>
    rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
    rcases fin_three_cases j₂ with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hj₀_ne
    | exact absurd rfl hj₁_ne
    | exact absurd rfl hj₂_ne
    | exact Or.inl (mul_pos hj₁ hj₂)
    | exact Or.inr (Or.inl (mul_pos hj₀ hj₂))
    | exact Or.inr (Or.inr (Or.inl (mul_pos hj₀ hj₁)))
    | exact Or.inr (Or.inr (Or.inr (add_pos_of_pos_of_nonneg (mul_pos (mul_pos hj₀ hj₁) hj₂) h2)))
    | exact Or.inr (Or.inr (Or.inr (add_pos_of_nonneg_of_pos h1
        (by have := mul_pos (mul_pos hj₀ hj₂) hj₁; linarith))))

private lemma diag_lt_perronRoot_fin_three {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB_nonneg : ∀ i j, 0 ≤ B i j) (hB_irr : B.IsIrreducible) (i : Fin 3) :
    B i i < B.perronRoot := by
  obtain ⟨r, _, hr_eq, v, _, hv, _, hBv, _, _⟩ :=
    hB_irr.exists_normalized_perron_eigenvectors
  rw [← hr_eq]
  obtain ⟨j₀, hj₀_ne, hj₀⟩ := exists_ne_pos_of_isIrreducible hB_irr i
  have hrow : r * v i = B i 0 * v 0 + B i 1 * v 1 + B i 2 * v 2 := by
    have h := congrFun hBv i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at h
    linarith
  have h0 : 0 ≤ B i 0 * v 0 := mul_nonneg (hB_nonneg i 0) (hv 0).le
  have h1 : 0 ≤ B i 1 * v 1 := mul_nonneg (hB_nonneg i 1) (hv 1).le
  have h2 : 0 ≤ B i 2 * v 2 := mul_nonneg (hB_nonneg i 2) (hv 2).le
  have hlt : B i i * v i < r * v i := by
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j₀ with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj₀_ne
      | (have : 0 < B 0 1 * v 1 := mul_pos hj₀ (hv 1); linarith)
      | (have : 0 < B 0 2 * v 2 := mul_pos hj₀ (hv 2); linarith)
      | (have : 0 < B 1 0 * v 0 := mul_pos hj₀ (hv 0); linarith)
      | (have : 0 < B 1 2 * v 2 := mul_pos hj₀ (hv 2); linarith)
      | (have : 0 < B 2 0 * v 0 := mul_pos hj₀ (hv 0); linarith)
      | (have : 0 < B 2 1 * v 1 := mul_pos hj₀ (hv 1); linarith)
  exact lt_of_mul_lt_mul_right hlt (hv i).le

private lemma det_scalar_sub_perronRoot_eq_zero {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB_irr : B.IsIrreducible) :
    (Matrix.scalar (Fin 3) B.perronRoot - B).det = 0 := by
  obtain ⟨r, _, hr_eq, v, _, hv, _, hBv, _, _⟩ :=
    hB_irr.exists_normalized_perron_eigenvectors
  rw [← hr_eq]
  have hMv : (Matrix.scalar (Fin 3) r - B) *ᵥ v = 0 := by
    ext i
    have hi := congrFun hBv i
    simp only [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    fin_cases i <;> simp at hi ⊢ <;> linarith
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hMv
    (mem_nonZeroDivisors_iff_ne_zero.mpr (hv 0).ne')

private lemma det_scalar_sub_div_strictMono {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB_nonneg : ∀ i j, 0 ≤ B i j) (hB_irr : B.IsIrreducible)
    {t₁ t₂ : ℝ} (ht₁ : ∀ i : Fin 3, B i i < t₁) (ht₁₂ : t₁ < t₂) :
    (Matrix.scalar (Fin 3) t₁ - B).det / ((t₁ - B 0 0) * (t₁ - B 1 1) * (t₁ - B 2 2)) <
      (Matrix.scalar (Fin 3) t₂ - B).det / ((t₂ - B 0 0) * (t₂ - B 1 1) * (t₂ - B 2 2)) := by
  have ha₀ : 0 < t₁ - B 0 0 := sub_pos.mpr (ht₁ 0)
  have ha₁ : 0 < t₁ - B 1 1 := sub_pos.mpr (ht₁ 1)
  have ha₂ : 0 < t₁ - B 2 2 := sub_pos.mpr (ht₁ 2)
  have hb₀ : 0 < t₂ - B 0 0 := by linarith
  have hb₁ : 0 < t₂ - B 1 1 := by linarith
  have hb₂ : 0 < t₂ - B 2 2 := by linarith
  rw [det_scalar_sub_div_eq B ha₀.ne' ha₁.ne' ha₂.ne',
    det_scalar_sub_div_eq B hb₀.ne' hb₁.ne' hb₂.ne']
  set c₁ := B 1 2 * B 2 1
  set c₂ := B 0 2 * B 2 0
  set c₃ := B 0 1 * B 1 0
  set c₄ := B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0
  have hc₁ : 0 ≤ c₁ := mul_nonneg (hB_nonneg 1 2) (hB_nonneg 2 1)
  have hc₂ : 0 ≤ c₂ := mul_nonneg (hB_nonneg 0 2) (hB_nonneg 2 0)
  have hc₃ : 0 ≤ c₃ := mul_nonneg (hB_nonneg 0 1) (hB_nonneg 1 0)
  have hc₄ : 0 ≤ c₄ := add_nonneg
    (mul_nonneg (mul_nonneg (hB_nonneg 0 1) (hB_nonneg 1 2)) (hB_nonneg 2 0))
    (mul_nonneg (mul_nonneg (hB_nonneg 0 2) (hB_nonneg 2 1)) (hB_nonneg 1 0))
  have hd₁ : (t₁ - B 1 1) * (t₁ - B 2 2) < (t₂ - B 1 1) * (t₂ - B 2 2) :=
    mul_lt_mul'' (by linarith) (by linarith) ha₁.le ha₂.le
  have hd₂ : (t₁ - B 0 0) * (t₁ - B 2 2) < (t₂ - B 0 0) * (t₂ - B 2 2) :=
    mul_lt_mul'' (by linarith) (by linarith) ha₀.le ha₂.le
  have hd₃ : (t₁ - B 0 0) * (t₁ - B 1 1) < (t₂ - B 0 0) * (t₂ - B 1 1) :=
    mul_lt_mul'' (by linarith) (by linarith) ha₀.le ha₁.le
  have hd₄ : (t₁ - B 0 0) * (t₁ - B 1 1) * (t₁ - B 2 2) <
      (t₂ - B 0 0) * (t₂ - B 1 1) * (t₂ - B 2 2) :=
    mul_lt_mul'' hd₃ (by linarith) (mul_pos ha₀ ha₁).le ha₂.le
  have hle₁ : c₁ / ((t₂ - B 1 1) * (t₂ - B 2 2)) ≤ c₁ / ((t₁ - B 1 1) * (t₁ - B 2 2)) :=
    div_le_div_of_nonneg_left hc₁ (mul_pos ha₁ ha₂) hd₁.le
  have hle₂ : c₂ / ((t₂ - B 0 0) * (t₂ - B 2 2)) ≤ c₂ / ((t₁ - B 0 0) * (t₁ - B 2 2)) :=
    div_le_div_of_nonneg_left hc₂ (mul_pos ha₀ ha₂) hd₂.le
  have hle₃ : c₃ / ((t₂ - B 0 0) * (t₂ - B 1 1)) ≤ c₃ / ((t₁ - B 0 0) * (t₁ - B 1 1)) :=
    div_le_div_of_nonneg_left hc₃ (mul_pos ha₀ ha₁) hd₃.le
  have hle₄ : c₄ / ((t₂ - B 0 0) * (t₂ - B 1 1) * (t₂ - B 2 2)) ≤
      c₄ / ((t₁ - B 0 0) * (t₁ - B 1 1) * (t₁ - B 2 2)) :=
    div_le_div_of_nonneg_left hc₄ (mul_pos (mul_pos ha₀ ha₁) ha₂) hd₄.le
  rcases exists_cycle_pos_fin_three hB_nonneg hB_irr with hpos | hpos | hpos | hpos
  · have hlt₁ : c₁ / ((t₂ - B 1 1) * (t₂ - B 2 2)) < c₁ / ((t₁ - B 1 1) * (t₁ - B 2 2)) :=
      div_lt_div_of_pos_left hpos (mul_pos ha₁ ha₂) hd₁
    linarith
  · have hlt₂ : c₂ / ((t₂ - B 0 0) * (t₂ - B 2 2)) < c₂ / ((t₁ - B 0 0) * (t₁ - B 2 2)) :=
      div_lt_div_of_pos_left hpos (mul_pos ha₀ ha₂) hd₂
    linarith
  · have hlt₃ : c₃ / ((t₂ - B 0 0) * (t₂ - B 1 1)) < c₃ / ((t₁ - B 0 0) * (t₁ - B 1 1)) :=
      div_lt_div_of_pos_left hpos (mul_pos ha₀ ha₁) hd₃
    linarith
  · have hlt₄ : c₄ / ((t₂ - B 0 0) * (t₂ - B 1 1) * (t₂ - B 2 2)) <
        c₄ / ((t₁ - B 0 0) * (t₁ - B 1 1) * (t₁ - B 2 2)) :=
      div_lt_div_of_pos_left hpos (mul_pos (mul_pos ha₀ ha₁) ha₂) hd₄
    linarith

/-- **Lemma 5 (Appendix)**: for a nonnegative irreducible $3 \times 3$ real matrix $B$ and
$\lambda^* > 0$ satisfying $B_{ii} < \lambda^*$ for all $i \in \{0, 1, 2\}$, we have
$\rho(B) < \lambda^*$ if and only if $\det(\lambda^* I - B) > 0$. -/
theorem perronRoot_lt_iff_det_scalar_sub_pos {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB_nonneg : ∀ i j, 0 ≤ B i j) (hB_irr : B.IsIrreducible)
    {lam : ℝ} (_hlam_pos : 0 < lam) (hdiag : ∀ i : Fin 3, B i i < lam) :
    B.perronRoot < lam ↔ 0 < (Matrix.scalar (Fin 3) lam - B).det := by
  have hdet_r : (Matrix.scalar (Fin 3) B.perronRoot - B).det = 0 :=
    det_scalar_sub_perronRoot_eq_zero hB_irr
  have hr_diag : ∀ i : Fin 3, B i i < B.perronRoot :=
    diag_lt_perronRoot_fin_three hB_nonneg hB_irr
  have hden_lam : 0 < (lam - B 0 0) * (lam - B 1 1) * (lam - B 2 2) :=
    mul_pos (mul_pos (sub_pos.mpr (hdiag 0)) (sub_pos.mpr (hdiag 1))) (sub_pos.mpr (hdiag 2))
  constructor
  · intro hlt
    have hmono := det_scalar_sub_div_strictMono hB_nonneg hB_irr hr_diag hlt
    rw [hdet_r, zero_div] at hmono
    exact (div_pos_iff_of_pos_right hden_lam).mp hmono
  · intro hdet_pos
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hmono := det_scalar_sub_div_strictMono hB_nonneg hB_irr hdiag hlt
      rw [hdet_r, zero_div] at hmono
      have hneg : (Matrix.scalar (Fin 3) lam - B).det < 0 :=
        ((div_neg_iff.mp hmono).resolve_left (fun h ↦ by linarith [h.2])).1
      linarith

end PerronFinThree

/-! ### 2. Nonnegativity and irreducibility of $G_1$ and $G_2$ -/

section ComparisonIrreducibility

private lemma isIrreducible_fin_three_of_cycle {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (h01 : 0 < B 0 1) (h12 : 0 < B 1 2) (h20 : 0 < B 2 0) :
    B.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos hB]
  have h02 : 0 < (B ^ 2) 0 2 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    have ha : 0 ≤ B 0 0 * B 0 2 := mul_nonneg (hB 0 0) (hB 0 2)
    have hb : 0 < B 0 1 * B 1 2 := mul_pos h01 h12
    have hc : 0 ≤ B 0 2 * B 2 2 := mul_nonneg (hB 0 2) (hB 2 2)
    linarith
  have h10 : 0 < (B ^ 2) 1 0 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    have ha : 0 ≤ B 1 0 * B 0 0 := mul_nonneg (hB 1 0) (hB 0 0)
    have hb : 0 ≤ B 1 1 * B 1 0 := mul_nonneg (hB 1 1) (hB 1 0)
    have hc : 0 < B 1 2 * B 2 0 := mul_pos h12 h20
    linarith
  have h21 : 0 < (B ^ 2) 2 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    have ha : 0 < B 2 0 * B 0 1 := mul_pos h20 h01
    have hb : 0 ≤ B 2 1 * B 1 1 := mul_nonneg (hB 2 1) (hB 1 1)
    have hc : 0 ≤ B 2 2 * B 2 1 := mul_nonneg (hB 2 2) (hB 2 1)
    linarith
  have hB2_nonneg : ∀ i j, 0 ≤ (B ^ 2) i j := Matrix.pow_apply_nonneg hB 2
  intro i j
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl
  · refine ⟨3, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    have ha : 0 ≤ (B ^ 2) 0 0 * B 0 0 := mul_nonneg (hB2_nonneg 0 0) (hB 0 0)
    have hb : 0 ≤ (B ^ 2) 0 1 * B 1 0 := mul_nonneg (hB2_nonneg 0 1) (hB 1 0)
    have hc : 0 < (B ^ 2) 0 2 * B 2 0 := mul_pos h02 h20
    linarith
  · exact ⟨1, by omega, by simpa using h01⟩
  · exact ⟨2, by omega, h02⟩
  · exact ⟨2, by omega, h10⟩
  · refine ⟨3, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    have ha : 0 < (B ^ 2) 1 0 * B 0 1 := mul_pos h10 h01
    have hb : 0 ≤ (B ^ 2) 1 1 * B 1 1 := mul_nonneg (hB2_nonneg 1 1) (hB 1 1)
    have hc : 0 ≤ (B ^ 2) 1 2 * B 2 1 := mul_nonneg (hB2_nonneg 1 2) (hB 2 1)
    linarith
  · exact ⟨1, by omega, by simpa using h12⟩
  · exact ⟨1, by omega, by simpa using h20⟩
  · exact ⟨2, by omega, h21⟩
  · refine ⟨3, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    have ha : 0 ≤ (B ^ 2) 2 0 * B 0 2 := mul_nonneg (hB2_nonneg 2 0) (hB 0 2)
    have hb : 0 < (B ^ 2) 2 1 * B 1 2 := mul_pos h21 h12
    have hc : 0 ≤ (B ^ 2) 2 2 * B 2 2 := mul_nonneg (hB2_nonneg 2 2) (hB 2 2)
    linarith

/-- Entrywise nonnegativity of the CTA-UGT comparison matrix $G_1(\alpha, \beta)$. -/
theorem matrixG1_nonneg {σ₁ σ₂ l lBar μ α β : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hl : 0 ≤ l) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (i j : Fin 3) :
    0 ≤ matrixG1 σ₁ σ₂ l lBar μ α β i j := by
  fin_cases i <;> fin_cases j <;> simp only [matrixG1_def, Matrix.of_apply, gdContractFactor_def]
  · exact hσ₁
  · exact zero_le_one
  · exact le_rfl
  · positivity
  · positivity
  · positivity
  · positivity
  · exact le_rfl
  · exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Entrywise nonnegativity of the ATC-UGT comparison matrix $G_2(\alpha, \beta)$. -/
theorem matrixG2_nonneg {σ₁ σ₂ l lBar μ α β : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hl : 0 ≤ l) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (i j : Fin 3) :
    0 ≤ matrixG2 σ₁ σ₂ l lBar μ α β i j := by
  fin_cases i <;> fin_cases j <;> simp only [matrixG2_def, Matrix.of_apply, gdContractFactor_def]
  · exact hσ₁
  · exact hσ₁
  · exact le_rfl
  · positivity
  · positivity
  · positivity
  · positivity
  · exact le_rfl
  · exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Irreducibility of the CTA-UGT comparison matrix $G_1(\alpha, \beta)$ when
$\sigma_1, l, \alpha > 0$ and $\sigma_2, \beta \ge 0$. -/
theorem matrixG1_isIrreducible {σ₁ σ₂ l lBar μ α β : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 ≤ σ₂) (hl : 0 < l) (hα : 0 < α) (hβ : 0 ≤ β) :
    (matrixG1 σ₁ σ₂ l lBar μ α β).IsIrreducible := by
  refine isIrreducible_fin_three_of_cycle
    (matrixG1_nonneg (lBar := lBar) (μ := μ) hσ₁.le hσ₂ hl.le hα.le hβ) ?_ ?_ ?_
  · simp [matrixG1_def]
  · simp only [matrixG1_def, Matrix.of_apply]; positivity
  · simp only [matrixG1_def, Matrix.of_apply]; positivity

/-- Irreducibility of the ATC-UGT comparison matrix $G_2(\alpha, \beta)$ when
$\sigma_1, l, \alpha > 0$ and $\sigma_2, \beta \ge 0$. -/
theorem matrixG2_isIrreducible {σ₁ σ₂ l lBar μ α β : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 ≤ σ₂) (hl : 0 < l) (hα : 0 < α) (hβ : 0 ≤ β) :
    (matrixG2 σ₁ σ₂ l lBar μ α β).IsIrreducible := by
  refine isIrreducible_fin_three_of_cycle
    (matrixG2_nonneg (lBar := lBar) (μ := μ) hσ₁.le hσ₂ hl.le hα.le hβ) ?_ ?_ ?_
  · simpa [matrixG2_def] using hσ₁
  · simp only [matrixG2_def, Matrix.of_apply]; positivity
  · simp only [matrixG2_def, Matrix.of_apply]; positivity

end ComparisonIrreducibility

/-! ### 3. Determinant formulas and step-size conditions for $\rho(G_1) < 1$ and $\rho(G_2) < 1$ -/

section StepSizeBounds

/-- **Equation (21)** of Li and Su: explicit expansion of $\det(I - G_1(\alpha, \beta))$. -/
theorem det_one_sub_matrixG1 (σ₁ σ₂ l lBar μ α β : ℝ) :
    (1 - matrixG1 σ₁ σ₂ l lBar μ α β).det =
      -(α * l) ^ 3 + (1 - gdContractFactor α μ lBar) *
        (-(α * l) ^ 2 - 2 * α * l + (1 - σ₁) * (1 - σ₂) - β * σ₁ * (1 + σ₂)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1),
    matrixG1_def, Matrix.of_apply]
  ring

/-- Explicit expansion of $\det(I - G_2(\alpha, \beta))$ for ATC-UGT. -/
theorem det_one_sub_matrixG2 (σ₁ σ₂ l lBar μ α β : ℝ) :
    (1 - matrixG2 σ₁ σ₂ l lBar μ α β).det =
      -σ₁ * (α * l) ^ 3 + (1 - gdContractFactor α μ lBar) *
        (-σ₁ * (α * l) ^ 2 - (1 + σ₁ ^ 2) * α * l +
          (1 - σ₁) * (1 - σ₂) - β * σ₁ * (1 + σ₂)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1),
    matrixG2_def, Matrix.of_apply]
  ring

/-- Positivity of the $\beta$ upper bound $\frac{(1-\sigma_1)(1-\sigma_2)}{\sigma_1(1+\sigma_2)}$
for $\sigma_1, \sigma_2 \in (0, 1)$. -/
theorem betaUpperBound_pos {σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < betaUpperBound σ₁ σ₂ := by
  rw [betaUpperBound_def]
  have h1 : 0 < 1 - σ₁ := sub_pos.mpr hσ₁.2
  have h2 : 0 < 1 - σ₂ := sub_pos.mpr hσ₂.2
  have h3 : 0 < σ₁ * (1 + σ₂) := mul_pos hσ₁.1 (by linarith [hσ₂.1])
  exact div_pos (mul_pos h1 h2) h3

private lemma quad_neg_of_lt_pos_root {a b c α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c < 0) (hα₀ : 0 < α)
    (hα : α < (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) :
    a * α ^ 2 + b * α + c < 0 := by
  have hdisc : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith
  have h1 : 2 * a * α < -b + Real.sqrt (b ^ 2 - 4 * a * c) := by
    have h := (lt_div_iff₀ (by linarith)).mp hα
    linarith
  have h2 : 0 < 2 * a * α + b := by nlinarith
  have h3 : 2 * a * α + b < Real.sqrt (b ^ 2 - 4 * a * c) := by linarith
  have hsq : (2 * a * α + b) ^ 2 < Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 :=
    sq_lt_sq' (by linarith) h3
  rw [Real.sq_sqrt hdisc] at hsq
  have h4 : 4 * a * (a * α ^ 2 + b * α + c) < 0 := by linarith [show
    (2 * a * α + b) ^ 2 - (b ^ 2 - 4 * a * c) = 4 * a * (a * α ^ 2 + b * α + c) by ring]
  exact ((mul_neg_iff.mp h4).resolve_right (fun h ↦ by linarith [h.1])).2

private lemma pos_root_pos {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    0 < (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hdisc : b ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
  have hsqrt : b < Real.sqrt (b ^ 2 - 4 * a * c) := Real.lt_sqrt_of_sq_lt hdisc
  exact div_pos (by linarith) (by linarith)

/-- Positivity of the CTA-UGT step-size upper bound when $\sigma_1, \sigma_2 \in (0, 1)$,
$\mu, l > 0$, and $\beta < \frac{(1-\sigma_1)(1-\sigma_2)}{\sigma_1(1+\sigma_2)}$. -/
theorem ctaAlphaUpperBound_pos {σ₁ σ₂ l μ β : ℝ}
    (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : 0 < μ) (hl : 0 < l) (hβ : β < betaUpperBound σ₁ σ₂) :
    0 < ctaAlphaUpperBound σ₁ σ₂ l μ β := by
  rw [ctaAlphaUpperBound_def]
  refine lt_min (div_pos (sub_pos.mpr hσ₂.2) hl) (pos_root_pos ?_ ?_)
  · positivity
  · rw [betaUpperBound_def] at hβ
    have hdenom : 0 < σ₁ * (1 + σ₂) := mul_pos hσ₁.1 (by linarith [hσ₂.1])
    have hnum : β * σ₁ * (1 + σ₂) < (1 - σ₁) * (1 - σ₂) := by
      have h := (lt_div_iff₀ hdenom).mp hβ
      linarith
    exact mul_neg_of_pos_of_neg hμ (by linarith)

/-- Positivity of the ATC-UGT step-size upper bound when $\sigma_1, \sigma_2 \in (0, 1)$,
$\mu, l > 0$, and $\beta < \frac{(1-\sigma_1)(1-\sigma_2)}{\sigma_1(1+\sigma_2)}$. -/
theorem atcAlphaUpperBound_pos {σ₁ σ₂ l μ β : ℝ}
    (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : 0 < μ) (hl : 0 < l) (hβ : β < betaUpperBound σ₁ σ₂) :
    0 < atcAlphaUpperBound σ₁ σ₂ l μ β := by
  rw [atcAlphaUpperBound_def]
  refine lt_min (div_pos (sub_pos.mpr hσ₂.2) hl) (pos_root_pos ?_ ?_)
  · have := hσ₁.1; positivity
  · rw [betaUpperBound_def] at hβ
    have hdenom : 0 < σ₁ * (1 + σ₂) := mul_pos hσ₁.1 (by linarith [hσ₂.1])
    have hnum : β * σ₁ * (1 + σ₂) < (1 - σ₁) * (1 - σ₂) := by
      have h := (lt_div_iff₀ hdenom).mp hβ
      linarith
    exact mul_neg_of_pos_of_neg hμ (by linarith)

private lemma gdContractFactor_eq_one_sub_mul {l μ α : ℝ}
    (hμl : μ ≤ l) (hα₀ : 0 < α) (hαl : α * l < 1) :
    gdContractFactor α μ l = 1 - α * μ := by
  rw [gdContractFactor_def]
  have h1 : 0 ≤ 1 - α * l := by linarith
  have h2 : α * μ ≤ α * l := mul_le_mul_of_nonneg_left hμl hα₀.le
  have h3 : 0 ≤ 1 - α * μ := by linarith
  rw [abs_of_nonneg h3, abs_of_nonneg h1]
  exact max_eq_left (by linarith)

/-- **Theorem 1 (Section III, spectral radius bound)**: under the step-size conditions
$0 \le \beta < \frac{(1-\sigma_1)(1-\sigma_2)}{\sigma_1(1+\sigma_2)}$ and
$0 < \alpha < \mathrm{ctaAlphaUpperBound}(\sigma_1, \sigma_2, l, \mu, \beta)$, the CTA-UGT
comparison matrix $G_1(\alpha, \beta)$ has Perron root $\rho(G_1(\alpha, \beta)) < 1$. -/
theorem matrixG1_perronRoot_lt_one {σ₁ σ₂ l lBar μ α β : ℝ}
    (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : 0 < μ) (hμlBar : μ ≤ lBar) (hlBarl : lBar ≤ l)
    (hβ₀ : 0 ≤ β) (hβ : β < betaUpperBound σ₁ σ₂)
    (hα₀ : 0 < α) (hα : α < ctaAlphaUpperBound σ₁ σ₂ l μ β) :
    (matrixG1 σ₁ σ₂ l lBar μ α β).perronRoot < 1 := by
  have hlBar : 0 < lBar := lt_of_lt_of_le hμ hμlBar
  have hl : 0 < l := lt_of_lt_of_le hlBar hlBarl
  have hnonneg := matrixG1_nonneg (lBar := lBar) (μ := μ) hσ₁.1.le hσ₂.1.le hl.le hα₀.le hβ₀
  have hirr := matrixG1_isIrreducible (lBar := lBar) (μ := μ) hσ₁.1 hσ₂.1.le hl hα₀ hβ₀
  rw [ctaAlphaUpperBound_def] at hα
  have hα_s2 : α < (1 - σ₂) / l := lt_of_lt_of_le hα (min_le_left _ _)
  have hαl_s2 : α * l < 1 - σ₂ := (lt_div_iff₀ hl).mp hα_s2
  have hαl_one : α * l < 1 := by linarith [hσ₂.1]
  have hαlBar_one : α * lBar < 1 :=
    (mul_le_mul_of_nonneg_left hlBarl hα₀.le).trans_lt hαl_one
  have heta : gdContractFactor α μ lBar = 1 - α * μ :=
    gdContractFactor_eq_one_sub_mul hμlBar hα₀ hαlBar_one
  have hdiag : ∀ i : Fin 3, matrixG1 σ₁ σ₂ l lBar μ α β i i < 1 := by
    intro i
    fin_cases i <;> simp only [matrixG1_def, Matrix.of_apply]
    · exact hσ₁.2
    · linarith
    · rw [heta]
      have : 0 < α * μ := mul_pos hα₀ hμ
      linarith
  have hscalar : Matrix.scalar (Fin 3) (1 : ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [perronRoot_lt_iff_det_scalar_sub_pos hnonneg hirr zero_lt_one hdiag, hscalar,
    det_one_sub_matrixG1, heta]
  rw [betaUpperBound_def] at hβ
  have hdenom : 0 < σ₁ * (1 + σ₂) := mul_pos hσ₁.1 (by linarith [hσ₂.1])
  have hc : μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂)) < 0 := by
    have h := (lt_div_iff₀ hdenom).mp hβ
    exact mul_neg_of_pos_of_neg hμ (by linarith)
  have hquad := quad_neg_of_lt_pos_root
    (a := l ^ 3 + μ * l ^ 2) (b := 2 * μ * l)
    (c := μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂)))
    (by positivity) (by positivity) hc hα₀ (lt_of_lt_of_le hα (min_le_right _ _))
  have hid :
      -(α * l) ^ 3 + (1 - (1 - α * μ)) *
        (-(α * l) ^ 2 - 2 * α * l + (1 - σ₁) * (1 - σ₂) - β * σ₁ * (1 + σ₂)) =
      -α * ((l ^ 3 + μ * l ^ 2) * α ^ 2 + 2 * μ * l * α +
        μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂))) := by ring
  rw [hid]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hα₀) hquad

/-- **Theorem 2 (Section III, spectral radius bound)**: under the step-size conditions
$0 \le \beta < \frac{(1-\sigma_1)(1-\sigma_2)}{\sigma_1(1+\sigma_2)}$ and
$0 < \alpha < \mathrm{atcAlphaUpperBound}(\sigma_1, \sigma_2, l, \mu, \beta)$, the ATC-UGT
comparison matrix $G_2(\alpha, \beta)$ has Perron root $\rho(G_2(\alpha, \beta)) < 1$. -/
theorem matrixG2_perronRoot_lt_one {σ₁ σ₂ l lBar μ α β : ℝ}
    (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : 0 < μ) (hμlBar : μ ≤ lBar) (hlBarl : lBar ≤ l)
    (hβ₀ : 0 ≤ β) (hβ : β < betaUpperBound σ₁ σ₂)
    (hα₀ : 0 < α) (hα : α < atcAlphaUpperBound σ₁ σ₂ l μ β) :
    (matrixG2 σ₁ σ₂ l lBar μ α β).perronRoot < 1 := by
  have hlBar : 0 < lBar := lt_of_lt_of_le hμ hμlBar
  have hl : 0 < l := lt_of_lt_of_le hlBar hlBarl
  have hnonneg := matrixG2_nonneg (lBar := lBar) (μ := μ) hσ₁.1.le hσ₂.1.le hl.le hα₀.le hβ₀
  have hirr := matrixG2_isIrreducible (lBar := lBar) (μ := μ) hσ₁.1 hσ₂.1.le hl hα₀ hβ₀
  rw [atcAlphaUpperBound_def] at hα
  have hα_s2 : α < (1 - σ₂) / l := lt_of_lt_of_le hα (min_le_left _ _)
  have hαl_s2 : α * l < 1 - σ₂ := (lt_div_iff₀ hl).mp hα_s2
  have hαl_one : α * l < 1 := by linarith [hσ₂.1]
  have hαlBar_one : α * lBar < 1 :=
    (mul_le_mul_of_nonneg_left hlBarl hα₀.le).trans_lt hαl_one
  have heta : gdContractFactor α μ lBar = 1 - α * μ :=
    gdContractFactor_eq_one_sub_mul hμlBar hα₀ hαlBar_one
  have hdiag : ∀ i : Fin 3, matrixG2 σ₁ σ₂ l lBar μ α β i i < 1 := by
    intro i
    fin_cases i <;> simp only [matrixG2_def, Matrix.of_apply]
    · exact hσ₁.2
    · linarith
    · rw [heta]
      have : 0 < α * μ := mul_pos hα₀ hμ
      linarith
  have hscalar : Matrix.scalar (Fin 3) (1 : ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [perronRoot_lt_iff_det_scalar_sub_pos hnonneg hirr zero_lt_one hdiag, hscalar,
    det_one_sub_matrixG2, heta]
  rw [betaUpperBound_def] at hβ
  have hdenom : 0 < σ₁ * (1 + σ₂) := mul_pos hσ₁.1 (by linarith [hσ₂.1])
  have hc : μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂)) < 0 := by
    have h := (lt_div_iff₀ hdenom).mp hβ
    exact mul_neg_of_pos_of_neg hμ (by linarith)
  have hquad := quad_neg_of_lt_pos_root
    (a := σ₁ * (l ^ 3 + μ * l ^ 2)) (b := (1 + σ₁ ^ 2) * μ * l)
    (c := μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂)))
    (by have := hσ₁.1; positivity) (by positivity) hc hα₀ (lt_of_lt_of_le hα (min_le_right _ _))
  have hid :
      -σ₁ * (α * l) ^ 3 + (1 - (1 - α * μ)) *
        (-σ₁ * (α * l) ^ 2 - (1 + σ₁ ^ 2) * α * l +
          (1 - σ₁) * (1 - σ₂) - β * σ₁ * (1 + σ₂)) =
      -α * (σ₁ * (l ^ 3 + μ * l ^ 2) * α ^ 2 + (1 + σ₁ ^ 2) * μ * l * α +
        μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂))) := by ring
  rw [hid]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hα₀) hquad

end StepSizeBounds

end

end Papers.arxiv_2202_09804
