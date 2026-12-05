module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.UnperturbedVariational
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FinCases

/-!
# Asymptotic Variational Bounds, Duhamel Operator, and Quadratic Remainder Estimates

Formalizes the uniform $(n, \theta_0, \xi)$-independent asymptotic bounds on the fundamental matrix
$X(\theta_0, \hat{\mathcal{T}})$ and its inverse $X^{-1}(\theta_0, \hat{\mathcal{T}})$ (Lemma 8),
weighted operator norm bounds, the variation-of-parameters (Duhamel) integral operator, and the
Lipschitz estimate for the nonlinear remainder $\bm{\mathcal{G}}_0$ (Lemma 9) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2203_02950.fundMatBlockScale`, `Papers.arxiv_2203_02950.abs_unpertFundMat_le`,
  `Papers.arxiv_2203_02950.abs_unpertFundMat_sub_harmonicFundMat_le`,
  `Papers.arxiv_2203_02950.abs_unpertFundMatInv_sub_harmonicFundMatInv_le`,
  `Papers.arxiv_2203_02950.abs_unpertFundMatInv_le`,
  `Papers.arxiv_2203_02950.abs_unpertFundMatInv_mulVec_le`,
  `Papers.arxiv_2203_02950.weightedStateNorm_unpertFundMat_mulVec_le`,
  `Papers.arxiv_2203_02950.weightedStateNorm_unpertFundMatInv_mulVec_le`,
  `Papers.arxiv_2203_02950.weightedStateNorm_unpertFundMatInv_mulVec_vel_le`.
- `Papers.arxiv_2203_02950.unpertDuhamel`, `Papers.arxiv_2203_02950.continuousOn_unpertDuhamel`,
  `Papers.arxiv_2203_02950.hasDerivWithinAt_unpertDuhamel`,
  `Papers.arxiv_2203_02950.eq_unpertDuhamel_of_hasDerivWithinAt`,
  `Papers.arxiv_2203_02950.weightedSupNorm_unpertDuhamel_le`.
- `Papers.arxiv_2203_02950.unpertG0`, `Papers.arxiv_2203_02950.abs_unpertG0_sub_le`,
  `Papers.arxiv_2203_02950.weightedStateNorm_unpertG0_sub_le`,
  `Papers.arxiv_2203_02950.weightedSupNorm_unpertG0_sub_le`,
  `Papers.arxiv_2203_02950.weightedSupNorm_unpertG0_sub_le_of_ball`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7 (`main.tex:1370–1499`): `\eqref{defG}`, `\eqref{defH}`,
  `\eqref{eq:u1sysV2linear}`, `unpertDuhamel`, `hasDerivWithinAt_unpertDuhamel`,
  `eq_unpertDuhamel_of_hasDerivWithinAt`, `weightedSupNorm_unpertDuhamel_le`.
- Appendix B Lemma 8 (, `main.tex:2009–2126`): `fundMatBlockScale`,
  `abs_unpertFundMat_sub_harmonicFundMat_le`, `abs_unpertFundMatInv_sub_harmonicFundMatInv_le`,
  `weightedStateNorm_unpertFundMat_mulVec_le`, `weightedStateNorm_unpertFundMatInv_mulVec_le`.
- Appendix B Lemma 9 (, `main.tex:2290–2387`): `unpertG0`,
  `abs_unpertG0_sub_le`, `weightedStateNorm_unpertG0_sub_le`, `weightedSupNorm_unpertG0_sub_le`,
  `weightedSupNorm_unpertG0_sub_le_of_ball`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open scoped Matrix

noncomputable section

/-! ### 4. Componentwise asymptotic bounds (Lemma 8) and weighted operator bounds -/

/-- Block scaling factor of the `4 × 4` variational matrix in Lemma 8: `1` on the top-left and
bottom-right `2 × 2` blocks, `1 / n` on the top-right `2 × 2` block, and `n` on the bottom-left
`2 × 2` block. -/
@[expose] def fundMatBlockScale (n : ℕ) (i j : Fin 4) : ℝ :=
  if i.val < 2 then (if j.val < 2 then 1 else 1 / (n : ℝ))
  else (if j.val < 2 then (n : ℝ) else 1)

theorem fundMatBlockScale_def (n : ℕ) (i j : Fin 4) : fundMatBlockScale n i j =
    if i.val < 2 then (if j.val < 2 then 1 else 1 / (n : ℝ))
    else (if j.val < 2 then (n : ℝ) else 1) := rfl

@[simp] theorem fundMatBlockScale_zero_zero (n : ℕ) : fundMatBlockScale n 0 0 = 1 := rfl
@[simp] theorem fundMatBlockScale_zero_one (n : ℕ) : fundMatBlockScale n 0 1 = 1 := rfl
@[simp] theorem fundMatBlockScale_zero_two (n : ℕ) : fundMatBlockScale n 0 2 = 1 / (n : ℝ) := rfl
@[simp] theorem fundMatBlockScale_zero_three (n : ℕ) : fundMatBlockScale n 0 3 = 1 / (n : ℝ) := rfl
@[simp] theorem fundMatBlockScale_one_zero (n : ℕ) : fundMatBlockScale n 1 0 = 1 := rfl
@[simp] theorem fundMatBlockScale_one_one (n : ℕ) : fundMatBlockScale n 1 1 = 1 := rfl
@[simp] theorem fundMatBlockScale_one_two (n : ℕ) : fundMatBlockScale n 1 2 = 1 / (n : ℝ) := rfl
@[simp] theorem fundMatBlockScale_one_three (n : ℕ) : fundMatBlockScale n 1 3 = 1 / (n : ℝ) := rfl
@[simp] theorem fundMatBlockScale_two_zero (n : ℕ) : fundMatBlockScale n 2 0 = (n : ℝ) := rfl
@[simp] theorem fundMatBlockScale_two_one (n : ℕ) : fundMatBlockScale n 2 1 = (n : ℝ) := rfl
@[simp] theorem fundMatBlockScale_two_two (n : ℕ) : fundMatBlockScale n 2 2 = 1 := rfl
@[simp] theorem fundMatBlockScale_two_three (n : ℕ) : fundMatBlockScale n 2 3 = 1 := rfl
@[simp] theorem fundMatBlockScale_three_zero (n : ℕ) : fundMatBlockScale n 3 0 = (n : ℝ) := rfl
@[simp] theorem fundMatBlockScale_three_one (n : ℕ) : fundMatBlockScale n 3 1 = (n : ℝ) := rfl
@[simp] theorem fundMatBlockScale_three_two (n : ℕ) : fundMatBlockScale n 3 2 = 1 := rfl
@[simp] theorem fundMatBlockScale_three_three (n : ℕ) : fundMatBlockScale n 3 3 = 1 := rfl

theorem fundMatBlockScale_nonneg (n : ℕ) (i j : Fin 4) : 0 ≤ fundMatBlockScale n i j := by
  fin_cases i <;> fin_cases j <;> simp

private lemma forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3]

private lemma forall_fin4_sq {P : Fin 4 → Fin 4 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) (h13 : P 1 3)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) (h23 : P 2 3)
    (h30 : P 3 0) (h31 : P 3 1) (h32 : P 3 2) (h33 : P 3 3) : ∀ i j, P i j :=
  forall_fin4
    (forall_fin4 h00 h01 h02 h03) (forall_fin4 h10 h11 h12 h13)
    (forall_fin4 h20 h21 h22 h23) (forall_fin4 h30 h31 h32 h33)

private lemma abs_harmonicFundMat_le (n : ℕ) (T : ℝ) (i j : Fin 4) :
    |harmonicFundMat n T i j| ≤ fundMatBlockScale n i j := by
  have hc := Real.abs_cos_le_one ((n : ℝ) * T); have hs := Real.abs_sin_le_one ((n : ℝ) * T)
  have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have hdiv : |Real.sin ((n : ℝ) * T) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [abs_div, hn_abs]; exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)
  have hmul : |-(n : ℝ) * Real.sin ((n : ℝ) * T)| ≤ (n : ℝ) := by
    rw [abs_mul, abs_neg, hn_abs]; exact mul_le_of_le_one_right (Nat.cast_nonneg n) hs
  rw [harmonicFundMat_def]; revert i j
  refine forall_fin4_sq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp [Fin.isValue, fundMatBlockScale, Matrix.of_apply, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val]
     try dsimp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <;>
    first | exact hc | exact hdiv | exact hmul | simp [Nat.cast_nonneg]

private lemma abs_harmonicFundMatInv_le (n : ℕ) (T : ℝ) (i j : Fin 4) :
    |harmonicFundMatInv n T i j| ≤ fundMatBlockScale n i j := by
  have hc := Real.abs_cos_le_one ((n : ℝ) * T); have hs := Real.abs_sin_le_one ((n : ℝ) * T)
  have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have hdiv : |-Real.sin ((n : ℝ) * T) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [abs_div, abs_neg, hn_abs]; exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)
  have hmul : |(n : ℝ) * Real.sin ((n : ℝ) * T)| ≤ (n : ℝ) := by
    rw [abs_mul, hn_abs]; exact mul_le_of_le_one_right (Nat.cast_nonneg n) hs
  rw [harmonicFundMatInv_def]; revert i j
  refine forall_fin4_sq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp [Fin.isValue, fundMatBlockScale, Matrix.of_apply, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val]
     try dsimp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <;>
    first | exact hc | exact hdiv | exact hmul | simp [Nat.cast_nonneg]

private lemma phaseRotMat_conj_harmonicFundMat (n : ℕ) (θ T : ℝ) :
    phaseRotMat θ * harmonicFundMat n T * phaseRotMat (-θ) = harmonicFundMat n T := by
  have hcomm : phaseRotMat θ * harmonicFundMat n T = harmonicFundMat n T * phaseRotMat θ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [harmonicFundMat_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [hcomm, Matrix.mul_assoc, phaseRotMat_mul_neg, Matrix.mul_one]

private lemma harmonicFundMatInv_eq_symplectic (n : ℕ) (T : ℝ) :
    harmonicFundMatInv n T = -symplecticJ4 * (harmonicFundMat n T)ᵀ * symplecticJ4 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [harmonicFundMatInv_def, harmonicFundMat_def, symplecticJ4_def, neg_div]

private lemma abs_phaseRotMat_mul_block {M : Matrix (Fin 4) (Fin 4) ℝ} {n : ℕ} {B : ℝ}
    (θ : ℝ) (hM : ∀ i j, |M i j| ≤ B * fundMatBlockScale n i j) (i j : Fin 4) :
    |(phaseRotMat θ * M) i j| ≤ 2 * B * fundMatBlockScale n i j := by
  have hc := Real.abs_cos_le_one θ; have hs := Real.abs_sin_le_one θ
  have hlin1 : ∀ a b S : ℝ, |a| ≤ S → |b| ≤ S → |Real.cos θ * a - Real.sin θ * b| ≤ 2 * S :=
    fun a b S ha hb ↦ (abs_sub _ _).trans <| by
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_of_le_one_left (abs_nonneg a) hc, mul_le_of_le_one_left (abs_nonneg b) hs]
  have hlin2 : ∀ a b S : ℝ, |a| ≤ S → |b| ≤ S → |Real.sin θ * a + Real.cos θ * b| ≤ 2 * S :=
    fun a b S ha hb ↦ (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_of_le_one_left (abs_nonneg a) hs, mul_le_of_le_one_left (abs_nonneg b) hc]
  have h01 : fundMatBlockScale n 0 j = fundMatBlockScale n 1 j := by fin_cases j <;> rfl
  have h23 : fundMatBlockScale n 2 j = fundMatBlockScale n 3 j := by fin_cases j <;> rfl
  fin_cases i
  · change |(phaseRotMat θ * M) 0 j| ≤ 2 * B * fundMatBlockScale n 0 j
    have heq : (phaseRotMat θ * M) 0 j = Real.cos θ * M 0 j - Real.sin θ * M 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [heq, mul_assoc]
    exact hlin1 (M 0 j) (M 1 j) (B * fundMatBlockScale n 0 j) (hM 0 j) (h01.symm ▸ hM 1 j)
  · change |(phaseRotMat θ * M) 1 j| ≤ 2 * B * fundMatBlockScale n 1 j
    have heq : (phaseRotMat θ * M) 1 j = Real.sin θ * M 0 j + Real.cos θ * M 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [heq, mul_assoc]
    exact hlin2 (M 0 j) (M 1 j) (B * fundMatBlockScale n 1 j) (h01 ▸ hM 0 j) (hM 1 j)
  · change |(phaseRotMat θ * M) 2 j| ≤ 2 * B * fundMatBlockScale n 2 j
    have heq : (phaseRotMat θ * M) 2 j = Real.cos θ * M 2 j - Real.sin θ * M 3 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [heq, mul_assoc]
    exact hlin1 (M 2 j) (M 3 j) (B * fundMatBlockScale n 2 j) (hM 2 j) (h23.symm ▸ hM 3 j)
  · change |(phaseRotMat θ * M) 3 j| ≤ 2 * B * fundMatBlockScale n 3 j
    have heq : (phaseRotMat θ * M) 3 j = Real.sin θ * M 2 j + Real.cos θ * M 3 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [heq, mul_assoc]
    exact hlin2 (M 2 j) (M 3 j) (B * fundMatBlockScale n 3 j) (h23 ▸ hM 2 j) (hM 3 j)

private lemma abs_mul_phaseRotMat_block {M : Matrix (Fin 4) (Fin 4) ℝ} {n : ℕ} {B : ℝ}
    (θ : ℝ) (hM : ∀ i j, |M i j| ≤ B * fundMatBlockScale n i j) (i j : Fin 4) :
    |(M * phaseRotMat θ) i j| ≤ 2 * B * fundMatBlockScale n i j := by
  have hc := Real.abs_cos_le_one θ; have hs := Real.abs_sin_le_one θ
  have hr1 : ∀ a b S : ℝ, |a| ≤ S → |b| ≤ S → |a * Real.cos θ + b * Real.sin θ| ≤ 2 * S :=
    fun a b S ha hb ↦ (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_of_le_one_right (abs_nonneg a) hc, mul_le_of_le_one_right (abs_nonneg b) hs]
  have hr2 : ∀ a b S : ℝ, |a| ≤ S → |b| ≤ S → |a * (-Real.sin θ) + b * Real.cos θ| ≤ 2 * S :=
    fun a b S ha hb ↦ (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, abs_neg]
      nlinarith [mul_le_of_le_one_right (abs_nonneg a) hs, mul_le_of_le_one_right (abs_nonneg b) hc]
  have h01 : fundMatBlockScale n i 0 = fundMatBlockScale n i 1 := by fin_cases i <;> rfl
  have h23 : fundMatBlockScale n i 2 = fundMatBlockScale n i 3 := by fin_cases i <;> rfl
  fin_cases j
  · change |(M * phaseRotMat θ) i 0| ≤ 2 * B * fundMatBlockScale n i 0
    have heq : (M * phaseRotMat θ) i 0 = M i 0 * Real.cos θ + M i 1 * Real.sin θ := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [heq, mul_assoc]
    exact hr1 (M i 0) (M i 1) (B * fundMatBlockScale n i 0) (hM i 0) (h01.symm ▸ hM i 1)
  · change |(M * phaseRotMat θ) i 1| ≤ 2 * B * fundMatBlockScale n i 1
    have heq : (M * phaseRotMat θ) i 1 = M i 0 * (-Real.sin θ) + M i 1 * Real.cos θ := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [heq, mul_assoc]
    exact hr2 (M i 0) (M i 1) (B * fundMatBlockScale n i 1) (h01 ▸ hM i 0) (hM i 1)
  · change |(M * phaseRotMat θ) i 2| ≤ 2 * B * fundMatBlockScale n i 2
    have heq : (M * phaseRotMat θ) i 2 = M i 2 * Real.cos θ + M i 3 * Real.sin θ := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [heq, mul_assoc]
    exact hr1 (M i 2) (M i 3) (B * fundMatBlockScale n i 2) (hM i 2) (h23.symm ▸ hM i 3)
  · change |(M * phaseRotMat θ) i 3| ≤ 2 * B * fundMatBlockScale n i 3
    have heq : (M * phaseRotMat θ) i 3 = M i 2 * (-Real.sin θ) + M i 3 * Real.cos θ := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [heq, mul_assoc]
    exact hr2 (M i 2) (M i 3) (B * fundMatBlockScale n i 3) (h23 ▸ hM i 2) (hM i 3)

private lemma abs_phaseRotMat_sub_one_mul_block {M : Matrix (Fin 4) (Fin 4) ℝ} {n : ℕ} {B : ℝ}
    (φ : ℝ) (hM : ∀ i j, |M i j| ≤ B * fundMatBlockScale n i j) (i j : Fin 4) :
    |((phaseRotMat φ - 1) * M) i j| ≤ 2 * |φ| * B * fundMatBlockScale n i j := by
  have hc : |Real.cos φ - 1| ≤ |φ| := by simpa using Real.abs_cos_sub_cos_le φ 0
  have hs : |Real.sin φ| ≤ |φ| := Real.abs_sin_le_abs
  have hl1 : ∀ a b S : ℝ, 0 ≤ S → |a| ≤ S → |b| ≤ S →
      |(Real.cos φ - 1) * a - Real.sin φ * b| ≤ 2 * |φ| * S :=
    fun a b S hS ha hb ↦ (abs_sub _ _).trans <| by
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul hc ha (abs_nonneg a) (abs_nonneg φ)
      have h2 := mul_le_mul hs hb (abs_nonneg b) (abs_nonneg φ)
      linarith
  have hl2 : ∀ a b S : ℝ, 0 ≤ S → |a| ≤ S → |b| ≤ S →
      |Real.sin φ * a + (Real.cos φ - 1) * b| ≤ 2 * |φ| * S :=
    fun a b S hS ha hb ↦ (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul hs ha (abs_nonneg a) (abs_nonneg φ)
      have h2 := mul_le_mul hc hb (abs_nonneg b) (abs_nonneg φ)
      linarith
  have hS : ∀ k, 0 ≤ B * fundMatBlockScale n k j := fun k ↦
    (abs_nonneg (M k j)).trans (hM k j)
  have h01 : fundMatBlockScale n 0 j = fundMatBlockScale n 1 j := by fin_cases j <;> rfl
  have h23 : fundMatBlockScale n 2 j = fundMatBlockScale n 3 j := by fin_cases j <;> rfl
  fin_cases i
  · change |((phaseRotMat φ - 1) * M) 0 j| ≤ 2 * |φ| * B * fundMatBlockScale n 0 j
    have heq : ((phaseRotMat φ - 1) * M) 0 j = (Real.cos φ - 1) * M 0 j - Real.sin φ * M 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [heq, mul_assoc]
    exact hl1 (M 0 j) (M 1 j) (B * fundMatBlockScale n 0 j) (hS 0) (hM 0 j) (h01.symm ▸ hM 1 j)
  · change |((phaseRotMat φ - 1) * M) 1 j| ≤ 2 * |φ| * B * fundMatBlockScale n 1 j
    have heq : ((phaseRotMat φ - 1) * M) 1 j = Real.sin φ * M 0 j + (Real.cos φ - 1) * M 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [heq, mul_assoc]
    exact hl2 (M 0 j) (M 1 j) (B * fundMatBlockScale n 1 j) (hS 1) (h01 ▸ hM 0 j) (hM 1 j)
  · change |((phaseRotMat φ - 1) * M) 2 j| ≤ 2 * |φ| * B * fundMatBlockScale n 2 j
    have heq : ((phaseRotMat φ - 1) * M) 2 j = (Real.cos φ - 1) * M 2 j - Real.sin φ * M 3 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [heq, mul_assoc]
    exact hl1 (M 2 j) (M 3 j) (B * fundMatBlockScale n 2 j) (hS 2) (hM 2 j) (h23.symm ▸ hM 3 j)
  · change |((phaseRotMat φ - 1) * M) 3 j| ≤ 2 * |φ| * B * fundMatBlockScale n 3 j
    have heq : ((phaseRotMat φ - 1) * M) 3 j = Real.sin φ * M 2 j + (Real.cos φ - 1) * M 3 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [heq, mul_assoc]
    exact hl2 (M 2 j) (M 3 j) (B * fundMatBlockScale n 3 j) (hS 3) (h23 ▸ hM 2 j) (hM 3 j)

private lemma abs_unpertAuxA0_sub_harmonicFundMat_le {n : ℕ} (hn : 1 ≤ n) {ξ T : ℝ}
    (hξ : |ξ| ≤ 1 / 5) (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (i j : Fin 4) :
    |(unpertAuxA0 n ξ T - harmonicFundMat n T) i j| ≤
      162 * |ξ| ^ 3 * fundMatBlockScale n i j := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
  have hinv_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
  have hT0 : 0 ≤ T := hT.1; have hT8 : T ≤ 8 := hT.2.trans (by linarith [Real.pi_le_four])
  have hTabs : |T| ≤ 8 := by rwa [abs_of_nonneg hT0]
  have hξ1 : |ξ| ≤ 1 := hξ.trans (by norm_num); have hξ3_nonneg : 0 ≤ |ξ| ^ 3 := by positivity
  have hξ6_le : |ξ| ^ 6 ≤ |ξ| ^ 3 := by
    calc |ξ| ^ 6 = |ξ| ^ 3 * |ξ| ^ 3 := by ring
      _ ≤ |ξ| ^ 3 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg ξ) hξ1) hξ3_nonneg
      _ = |ξ| ^ 3 := mul_one _
  have hξ9_le : |ξ| ^ 9 ≤ |ξ| ^ 3 := by
    calc |ξ| ^ 9 = |ξ| ^ 6 * |ξ| ^ 3 := by ring
      _ ≤ |ξ| ^ 3 * 1 := mul_le_mul hξ6_le (pow_le_one₀ (abs_nonneg ξ) hξ1) hξ3_nonneg hξ3_nonneg
      _ = |ξ| ^ 3 := mul_one _
  rw [Matrix.sub_apply, unpertAuxA0_def, harmonicFundMat_def]; dsimp only []
  set s := Real.sin ((n : ℝ) * T); set c := Real.cos ((n : ℝ) * T)
  have hs : |s| ≤ 1 := Real.abs_sin_le_one _; have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hs_pow : ∀ k : ℕ, |s| ^ k ≤ 1 := fun k ↦ pow_le_one₀ (abs_nonneg s) hs
  have hc_pow : ∀ k : ℕ, |c| ^ k ≤ 1 := fun k ↦ pow_le_one₀ (abs_nonneg c) hc
  have hs_inv : ∀ k : ℕ, |s| ^ k * (1 / (n : ℝ)) ≤ 1 := fun k ↦
    (mul_le_of_le_one_right (by positivity) hinv_le).trans (hs_pow k)
  have hcs_div : |c * s / (n : ℝ)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hn_pos]
    exact (div_le_one hn_pos).mpr
      (((mul_le_of_le_one_right (abs_nonneg c) hs).trans hc).trans hn1)
  have hs_div : |s / (n : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn_pos]; exact (div_le_one hn_pos).mpr (hs.trans hn1)
  have htc : |T * c - s / (n : ℝ)| ≤ 9 := (abs_sub _ _).trans <| by
    rw [abs_mul]; linarith [mul_le_of_le_one_right (abs_nonneg T) hc]
  have hτ : |T - c * s / (n : ℝ)| ≤ 9 := (abs_sub _ _).trans (by linarith)
  have hq : |T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)| ≤ 27 := (abs_sub _ _).trans <| by
    have h1 : |T * (1 + 2 * c ^ 2)| ≤ 24 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + 2 * c ^ 2)]
      have hc2 : c ^ 2 ≤ 1 := by simpa [sq_abs] using hc_pow 2
      exact (mul_le_mul hTabs (by linarith : 1 + 2 * c ^ 2 ≤ 3) (by positivity)
        (by norm_num)).trans_eq (by norm_num)
    have h2 : |3 * c * s / (n : ℝ)| ≤ 3 := by
      rw [show 3 * c * s / (n : ℝ) = 3 * (c * s / (n : ℝ)) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  revert i j
  refine forall_fin4_sq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp [Fin.isValue, fundMatBlockScale, Matrix.of_apply, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val]
     try dsimp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
  · simp only [sub_self, abs_zero]; positivity
  · simp only [sub_zero, mul_one, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |T * c - s / (n : ℝ)| * |ξ| ^ 3 ≤ 2 * 9 * |ξ| ^ 3 := by gcongr
      _ ≤ 162 * |ξ| ^ 3 := by linarith
  · simp only [sub_self, abs_zero]; positivity
  · simp only [sub_self, abs_zero]; positivity
  · simp only [sub_zero, mul_one]
    rw [show -2 * s ^ 3 / (n : ℝ) * ξ ^ 3 = -(2 * (s ^ 3 * (1 / (n : ℝ))) * ξ ^ 3) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_pow,
      abs_pow, abs_of_nonneg hinv_nonneg]
    calc 2 * (|s| ^ 3 * (1 / (n : ℝ))) * |ξ| ^ 3 ≤ 2 * 1 * |ξ| ^ 3 := by gcongr; exact hs_inv 3
      _ ≤ 162 * |ξ| ^ 3 := by linarith
  · simp only [add_sub_cancel_left, mul_one]
    rw [show 2 * s / (n : ℝ) * (T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)) * ξ ^ 6 =
      2 * (s / (n : ℝ)) * (T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)) * ξ ^ 6 by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    calc 2 * |s / (n : ℝ)| * |T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)| * |ξ| ^ 6
        ≤ 2 * 1 * 27 * |ξ| ^ 3 := by gcongr
      _ ≤ 162 * |ξ| ^ 3 := by linarith
  · simp only [sub_zero]
    rw [show -2 * s / (n : ℝ) * (T - c * s / (n : ℝ)) * ξ ^ 3 =
      -(2 * s * (T - c * s / (n : ℝ)) * ξ ^ 3 * (1 / (n : ℝ))) by ring,
      abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_pow, abs_of_nonneg hinv_nonneg]
    calc 2 * |s| * |T - c * s / (n : ℝ)| * |ξ| ^ 3 * (1 / (n : ℝ))
        ≤ 2 * 1 * 9 * |ξ| ^ 3 * (1 / (n : ℝ)) := by gcongr
      _ ≤ 162 * |ξ| ^ 3 * (1 / (n : ℝ)) := by gcongr; norm_num
  · simp only [sub_self, abs_zero]; positivity
  · rw [show -(n : ℝ) * s - 4 * s ^ 5 / (n : ℝ) * ξ ^ 6 - -(n : ℝ) * s =
      -(4 * (s ^ 5 * (1 / (n : ℝ))) * ξ ^ 6) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_pow,
      abs_pow, abs_of_nonneg hinv_nonneg]
    calc 4 * (|s| ^ 5 * (1 / (n : ℝ))) * |ξ| ^ 6
        ≤ 4 * 1 * |ξ| ^ 3 * 1 := by rw [mul_one]; gcongr; exact hs_inv 5
      _ ≤ 162 * |ξ| ^ 3 * (n : ℝ) := by gcongr; norm_num
  · simp only [sub_zero]; refine (abs_add_le _ _).trans ?_
    have hpart1 : |(-2 * (n : ℝ) * T * s + 2 * s ^ 2 * c) * ξ ^ 3| ≤ 18 * |ξ| ^ 3 * (n : ℝ) := by
      rw [abs_mul, abs_pow]
      have h2 : |-2 * (n : ℝ) * T * s + 2 * s ^ 2 * c| ≤ 18 * (n : ℝ) := by
        refine (abs_add_le _ _).trans ?_
        have ha : |-2 * (n : ℝ) * T * s| ≤ 16 * (n : ℝ) := by
          rw [show -2 * (n : ℝ) * T * s = -(2 * (n : ℝ) * T * s) by ring, abs_neg, abs_mul,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hn_pos]
          calc 2 * (n : ℝ) * |T| * |s| ≤ 2 * (n : ℝ) * 8 * 1 := by gcongr
            _ = 16 * (n : ℝ) := by ring
        have hb : |2 * s ^ 2 * c| ≤ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
          calc 2 * |s| ^ 2 * |c| ≤ 2 * 1 * 1 := by gcongr; exact hs_pow 2
            _ = 2 := by norm_num
        linarith
      exact (mul_le_mul_of_nonneg_right h2 hξ3_nonneg).trans_eq (by ring)
    have hpart2 : |4 * s ^ 3 / (n : ℝ) * (T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)) * ξ ^ 9| ≤
        108 * |ξ| ^ 3 * (n : ℝ) := by
      rw [show 4 * s ^ 3 / (n : ℝ) * (T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)) * ξ ^ 9 =
        4 * (s ^ 3 * (1 / (n : ℝ))) * (T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)) * ξ ^ 9 by ring,
        abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_pow,
        abs_pow, abs_of_nonneg hinv_nonneg]
      calc 4 * (|s| ^ 3 * (1 / (n : ℝ))) * |T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)| * |ξ| ^ 9
          ≤ 4 * 1 * 27 * |ξ| ^ 3 * 1 := by rw [mul_one]; gcongr; exact hs_inv 3
        _ ≤ 108 * |ξ| ^ 3 * (n : ℝ) := by
          rw [show 4 * 1 * 27 * |ξ| ^ 3 * 1 = 108 * |ξ| ^ 3 * 1 by ring]; gcongr
    have hnonneg : 0 ≤ |ξ| ^ 3 * (n : ℝ) := by positivity
    linarith
  · simp only [sub_sub_cancel_left, mul_one, abs_neg]
    rw [show 4 * s ^ 3 / (n : ℝ) * (T - c * s / (n : ℝ)) * ξ ^ 6 =
      4 * (s ^ 3 * (1 / (n : ℝ))) * (T - c * s / (n : ℝ)) * ξ ^ 6 by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_pow,
      abs_pow, abs_of_nonneg hinv_nonneg]
    calc 4 * (|s| ^ 3 * (1 / (n : ℝ))) * |T - c * s / (n : ℝ)| * |ξ| ^ 6
        ≤ 4 * 1 * 9 * |ξ| ^ 3 := by gcongr; exact hs_inv 3
      _ ≤ 162 * |ξ| ^ 3 := by linarith
  · simp only [sub_zero, mul_one]
    rw [show 2 * s ^ 3 / (n : ℝ) * ξ ^ 3 = 2 * (s ^ 3 * (1 / (n : ℝ))) * ξ ^ 3 by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_pow, abs_pow,
      abs_of_nonneg hinv_nonneg]
    calc 2 * (|s| ^ 3 * (1 / (n : ℝ))) * |ξ| ^ 3 ≤ 2 * 1 * |ξ| ^ 3 := by gcongr; exact hs_inv 3
      _ ≤ 162 * |ξ| ^ 3 := by linarith
  · simp only [sub_zero]
    rw [show -8 * s ^ 2 * c * ξ ^ 3 = -(8 * s ^ 2 * c * ξ ^ 3) by ring, abs_neg, abs_mul,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow, abs_pow]
    calc 8 * |s| ^ 2 * |c| * |ξ| ^ 3
        ≤ 8 * 1 * 1 * |ξ| ^ 3 * 1 := by rw [mul_one]; gcongr; exact hs_pow 2
      _ ≤ 162 * |ξ| ^ 3 * (n : ℝ) := by gcongr; norm_num
  · simp only [add_sub_cancel_left, abs_mul, abs_pow]
    have hinner : |-12 * s ^ 2 * (T * c - s / (n : ℝ)) +
        2 * c * (T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ))| ≤ 162 := by
      refine (abs_add_le _ _).trans ?_
      have ha : |-12 * s ^ 2 * (T * c - s / (n : ℝ))| ≤ 108 := by
        rw [show -12 * s ^ 2 * (T * c - s / (n : ℝ)) = -(12 * s ^ 2 * (T * c - s / (n : ℝ))) by
          ring, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow]
        calc 12 * |s| ^ 2 * |T * c - s / (n : ℝ)| ≤ 12 * 1 * 9 := by gcongr; exact hs_pow 2
          _ = 108 := by norm_num
      have hb : |2 * c * (T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ))| ≤ 54 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |c| * |T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)| ≤ 2 * 1 * 27 := by gcongr
          _ = 54 := by norm_num
      linarith
    calc |-12 * s ^ 2 * (T * c - s / (n : ℝ)) +
          2 * c * (T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ))| * |ξ| ^ 6
        ≤ 162 * |ξ| ^ 3 * 1 := by rw [mul_one]; gcongr
      _ ≤ 162 * |ξ| ^ 3 * (n : ℝ) := by gcongr
  · simp only [sub_zero, mul_one]
    rw [show -2 * (c * (T - c * s / (n : ℝ)) + 3 * s ^ 3 / (n : ℝ)) * ξ ^ 3 =
      -(2 * (c * (T - c * s / (n : ℝ)) + 3 * (s ^ 3 * (1 / (n : ℝ)))) * ξ ^ 3) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    have hinner : |c * (T - c * s / (n : ℝ)) + 3 * (s ^ 3 * (1 / (n : ℝ)))| ≤ 12 := by
      refine (abs_add_le _ _).trans ?_
      have ha : |c * (T - c * s / (n : ℝ))| ≤ 9 := by
        rw [abs_mul]; exact (mul_le_mul hc hτ (abs_nonneg _) zero_le_one).trans_eq (one_mul 9)
      have hb : |3 * (s ^ 3 * (1 / (n : ℝ)))| ≤ 3 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_pow,
          abs_of_nonneg hinv_nonneg]
        linarith [hs_inv 3]
      linarith
    calc 2 * |c * (T - c * s / (n : ℝ)) + 3 * (s ^ 3 * (1 / (n : ℝ)))| * |ξ| ^ 3
        ≤ 2 * 12 * |ξ| ^ 3 := by gcongr
      _ ≤ 162 * |ξ| ^ 3 := by linarith
  · simp only [sub_self, abs_zero]; positivity

private lemma abs_unpertFundMat_sub_harmonicFundMat_le_tight {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ}
    (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (i j : Fin 4) :
    |(unpertFundMat n ξ θ₀ T - harmonicFundMat n T) i j| ≤
      1400 * fundMatBlockScale n i j * |ξ| ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hφ_le : |ejectionRotHalf n ξ T| ≤ 9 * |ξ| ^ 3 := by
    rw [ejectionRotHalf_def, abs_mul, abs_pow]
    have hT0 : 0 ≤ T := hT.1
    have hT8 : T ≤ 8 := hT.2.trans (by linarith [Real.pi_le_four])
    have hcs : |Real.cos ((n : ℝ) * T) * Real.sin ((n : ℝ) * T) / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos hn_pos]
      exact (div_le_one hn_pos).mpr <|
        ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          (Real.abs_cos_le_one _)).trans (by exact_mod_cast hn)
    have hτ : |T - Real.cos ((n : ℝ) * T) * Real.sin ((n : ℝ) * T) / (n : ℝ)| ≤ 9 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hT0]; linarith)
    exact mul_le_mul_of_nonneg_right hτ (by positivity)
  have h0_bound : ∀ p q, |(unpertFundMat0 n ξ T - harmonicFundMat n T) p q| ≤
      342 * |ξ| ^ 3 * fundMatBlockScale n p q := fun p q ↦ by
    have hdecomp : unpertFundMat0 n ξ T - harmonicFundMat n T =
        phaseRotMat (-ejectionRotHalf n ξ T) * (unpertAuxA0 n ξ T - harmonicFundMat n T) +
          (phaseRotMat (-ejectionRotHalf n ξ T) - 1) * harmonicFundMat n T := by
      rw [unpertFundMat0_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hdecomp, Matrix.add_apply]
    refine (abs_add_le _ _).trans ?_
    have hpart1 := abs_phaseRotMat_mul_block (-ejectionRotHalf n ξ T)
      (abs_unpertAuxA0_sub_harmonicFundMat_le hn hξ hT) p q
    have hpart2 := abs_phaseRotMat_sub_one_mul_block (-ejectionRotHalf n ξ T)
      (B := 1) (fun r s ↦ by simpa using abs_harmonicFundMat_le n T r s) p q
    rw [abs_neg] at hpart2
    have hS := fundMatBlockScale_nonneg n p q
    nlinarith
  have hconj : unpertFundMat n ξ θ₀ T - harmonicFundMat n T =
      phaseRotMat θ₀ * (unpertFundMat0 n ξ T - harmonicFundMat n T) * phaseRotMat (-θ₀) := by
    rw [unpertFundMat_def, Matrix.mul_sub, Matrix.sub_mul, phaseRotMat_conj_harmonicFundMat]
  rw [hconj]
  have hL := abs_phaseRotMat_mul_block θ₀ h0_bound
  have hLR := abs_mul_phaseRotMat_block (-θ₀) hL i j
  have hS := fundMatBlockScale_nonneg n i j
  have hξ3 : 0 ≤ |ξ| ^ 3 := by positivity
  nlinarith

/-- Uniform `O(|ξ| ^ 3)` asymptotic approximation of `unpertFundMat` by `harmonicFundMat`
(Lemma 8 , first matrix). -/
theorem abs_unpertFundMat_sub_harmonicFundMat_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (i j : Fin 4) :
    |(unpertFundMat n ξ θ₀ T - harmonicFundMat n T) i j| ≤
      1600 * fundMatBlockScale n i j * |ξ| ^ 3 := by
  have htight := abs_unpertFundMat_sub_harmonicFundMat_le_tight hn hξ θ₀ hT i j
  have hnonneg : 0 ≤ fundMatBlockScale n i j * |ξ| ^ 3 :=
    mul_nonneg (fundMatBlockScale_nonneg n i j) (by positivity)
  nlinarith

/-- Uniform blockwise entry bound on `unpertFundMat` on `[0, 2π]` for `|ξ| ≤ 1 / 5`. -/
theorem abs_unpertFundMat_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ)
    {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (i j : Fin 4) :
    |unpertFundMat n ξ θ₀ T i j| ≤ 14 * fundMatBlockScale n i j := by
  have hdiff := abs_unpertFundMat_sub_harmonicFundMat_le_tight hn hξ θ₀ hT i j
  have hharm := abs_harmonicFundMat_le n T i j
  have hξ3 : |ξ| ^ 3 ≤ 1 / 125 := by
    calc |ξ| ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 3
      _ = 1 / 125 := by norm_num
  have hS := fundMatBlockScale_nonneg n i j
  have htri : |unpertFundMat n ξ θ₀ T i j| ≤
      |(unpertFundMat n ξ θ₀ T - harmonicFundMat n T) i j| + |harmonicFundMat n T i j| := by
    simpa [Matrix.sub_apply] using
      abs_add_le (unpertFundMat n ξ θ₀ T i j - harmonicFundMat n T i j) (harmonicFundMat n T i j)
  nlinarith

/-- Uniform `O(|ξ| ^ 3)` asymptotic approximation of `unpertFundMatInv` by `harmonicFundMatInv`
(Lemma 8 , second matrix). -/
theorem abs_unpertFundMatInv_sub_harmonicFundMatInv_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ}
    (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (i j : Fin 4) :
    |(unpertFundMatInv n ξ θ₀ T - harmonicFundMatInv n T) i j| ≤
      1600 * fundMatBlockScale n i j * |ξ| ^ 3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
  set z := unpertEjection n ξ θ₀ T
  set E4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, -8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3, 0, 0],
      ![8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0]]
  have hΩ : twistedSymplecticMat ξ z = symplecticJ4 + E4 := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [twistedSymplecticMat_def, symplecticJ4_def, E4]
  set Δ := unpertFundMat n ξ θ₀ T - harmonicFundMat n T
  set X := unpertFundMat n ξ θ₀ T
  have hdecomp : unpertFundMatInv n ξ θ₀ T - harmonicFundMatInv n T =
      (-symplecticJ4 * Δᵀ * symplecticJ4) + (-symplecticJ4 * Xᵀ * E4) := by
    rw [unpertFundMatInv_def, harmonicFundMatInv_eq_symplectic, hΩ, Matrix.mul_add]
    have hsub : -symplecticJ4 * Xᵀ * symplecticJ4 -
        -symplecticJ4 * (harmonicFundMat n T)ᵀ * symplecticJ4 =
        -symplecticJ4 * Δᵀ * symplecticJ4 := by
      simp only [Δ, X, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    rw [add_sub_right_comm, hsub]
  have hΔ : ∀ p q, |Δ p q| ≤ 1400 * fundMatBlockScale n p q * |ξ| ^ 3 :=
    fun p q ↦ abs_unpertFundMat_sub_harmonicFundMat_le_tight hn hξ θ₀ hT p q
  have hX : ∀ p q, |X p q| ≤ 14 * fundMatBlockScale n p q :=
    fun p q ↦ abs_unpertFundMat_le hn hξ θ₀ hT p q
  have hr2 : |8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3| ≤ 8 * |ξ| ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ z 0 ^ 2 + z 1 ^ 2)]
    have hz1 := unpertEjection_norm_sq_le_one n ξ θ₀ T
    nlinarith [pow_nonneg (abs_nonneg ξ) 3]
  have hr2_neg : |-8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3| ≤ 8 * |ξ| ^ 3 := by
    rw [show -8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3 = -(8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3) by ring, abs_neg]
    exact hr2
  have hterm1 : ∀ p q, |(-symplecticJ4 * Δᵀ * symplecticJ4) p q| ≤
      1400 * fundMatBlockScale n p q * |ξ| ^ 3 := by
    refine forall_fin4_sq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [symplecticJ4_def, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
         Fin.sum_univ_four]
       dsimp [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val]
       dsimp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       simp only [neg_zero, zero_mul, mul_zero, neg_neg, one_mul, mul_one, mul_neg, neg_one_mul,
         add_zero, zero_add, abs_neg]
       refine (hΔ _ _).trans_eq ?_; simp [fundMatBlockScale])
  have hterm2 : ∀ p q, |(-symplecticJ4 * Xᵀ * E4) p q| ≤
      112 * fundMatBlockScale n p q * |ξ| ^ 3 := by
    have hmul_b : ∀ a b S : ℝ, 0 ≤ S → |a| ≤ 14 * S → |b| ≤ 8 * |ξ| ^ 3 →
        |a * b| ≤ 112 * S * |ξ| ^ 3 := fun a b S _ ha hb ↦ by
      rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg b) (by positivity)).trans_eq (by ring)
    have hx12 : |X 1 2| ≤ 14 * 1 := (hX 1 2).trans (by rw [fundMatBlockScale_one_two]; linarith)
    have hx02 : |X 0 2| ≤ 14 * 1 := (hX 0 2).trans (by rw [fundMatBlockScale_zero_two]; linarith)
    have hx13 : |X 1 3| ≤ 14 * 1 := (hX 1 3).trans (by rw [fundMatBlockScale_one_three]; linarith)
    have hx03 : |X 0 3| ≤ 14 * 1 := (hX 0 3).trans (by rw [fundMatBlockScale_zero_three]; linarith)
    have hx10 : |X 1 0| ≤ 14 * (n : ℝ) := (hX 1 0).trans (by simp [hn])
    have hx00 : |X 0 0| ≤ 14 * (n : ℝ) := (hX 0 0).trans (by simp [hn])
    have hx11 : |X 1 1| ≤ 14 * (n : ℝ) := (hX 1 1).trans (by simp [hn])
    have hx01 : |X 0 1| ≤ 14 * (n : ℝ) := (hX 0 1).trans (by simp [hn])
    refine forall_fin4_sq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [symplecticJ4_def, E4, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
         Fin.sum_univ_four]
       dsimp [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val]
       dsimp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <;>
      try (simp only [mul_zero, add_zero, abs_zero]; positivity)
    · simpa [fundMatBlockScale] using hmul_b (X 1 2) _ 1 (by norm_num) hx12 hr2
    · simpa [fundMatBlockScale] using hmul_b (X 0 2) _ 1 (by norm_num) hx02 hr2_neg
    · simpa [fundMatBlockScale] using hmul_b (X 1 3) _ 1 (by norm_num) hx13 hr2
    · simpa [fundMatBlockScale] using hmul_b (X 0 3) _ 1 (by norm_num) hx03 hr2_neg
    · simpa [fundMatBlockScale] using
        hmul_b (-X 1 0) _ (n : ℝ) (Nat.cast_nonneg n) (by rwa [abs_neg]) hr2
    · simpa [fundMatBlockScale] using
        hmul_b (-X 0 0) _ (n : ℝ) (Nat.cast_nonneg n) (by rwa [abs_neg]) hr2_neg
    · simpa [fundMatBlockScale] using
        hmul_b (-X 1 1) _ (n : ℝ) (Nat.cast_nonneg n) (by rwa [abs_neg]) hr2
    · simpa [fundMatBlockScale] using
        hmul_b (-X 0 1) _ (n : ℝ) (Nat.cast_nonneg n) (by rwa [abs_neg]) hr2_neg
  rw [hdecomp, Matrix.add_apply]
  have hS0 : 0 ≤ fundMatBlockScale n i j * |ξ| ^ 3 :=
    mul_nonneg (fundMatBlockScale_nonneg n i j) (pow_nonneg (abs_nonneg ξ) 3)
  exact (abs_add_le _ _).trans (by linarith [hterm1 i j, hterm2 i j, hS0])

/-- Uniform blockwise entry bound on `unpertFundMatInv` on `[0, 2π]` for `|ξ| ≤ 1 / 5`. -/
theorem abs_unpertFundMatInv_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ)
    {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (i j : Fin 4) :
    |unpertFundMatInv n ξ θ₀ T i j| ≤ 14 * fundMatBlockScale n i j := by
  have hdiff := abs_unpertFundMatInv_sub_harmonicFundMatInv_le hn hξ θ₀ hT i j
  have hharm := abs_harmonicFundMatInv_le n T i j
  have hξ3 : |ξ| ^ 3 ≤ 1 / 125 := by
    calc |ξ| ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 3
      _ = 1 / 125 := by norm_num
  have hS := fundMatBlockScale_nonneg n i j
  have htri : |unpertFundMatInv n ξ θ₀ T i j| ≤
      |(unpertFundMatInv n ξ θ₀ T - harmonicFundMatInv n T) i j| +
        |harmonicFundMatInv n T i j| := by
    simpa [Matrix.sub_apply] using
      abs_add_le (unpertFundMatInv n ξ θ₀ T i j - harmonicFundMatInv n T i j)
        (harmonicFundMatInv n T i j)
  nlinarith

private lemma abs_mulVec_le_sum {M : Matrix (Fin 4) (Fin 4) ℝ} {n : ℕ}
    (hM : ∀ i j, |M i j| ≤ 14 * fundMatBlockScale n i j) (v : Fin 4 → ℝ) (i : Fin 4) :
    |(M *ᵥ v) i| ≤
      14 * fundMatBlockScale n i 0 * |v 0| + 14 * fundMatBlockScale n i 1 * |v 1| +
        14 * fundMatBlockScale n i 2 * |v 2| + 14 * fundMatBlockScale n i 3 * |v 3| := by
  have hterm : ∀ k : Fin 4, |M i k * v k| ≤ 14 * fundMatBlockScale n i k * |v k| := fun k ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM i k) (abs_nonneg _)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  exact (abs_add_le _ _).trans <| add_le_add
    ((abs_add_le _ _).trans <| add_le_add
      ((abs_add_le _ _).trans <| add_le_add (hterm 0) (hterm 1)) (hterm 2)) (hterm 3)

private lemma abs_mulVec_blockScale_bound {M : Matrix (Fin 4) (Fin 4) ℝ} {n : ℕ}
    (hM : ∀ i j, |M i j| ≤ 14 * fundMatBlockScale n i j)
    {v : Fin 4 → ℝ} {B_pos B_vel : ℝ} (hv0 : |v 0| ≤ B_pos) (hv1 : |v 1| ≤ B_pos)
    (hv2 : |v 2| ≤ B_vel) (hv3 : |v 3| ≤ B_vel) (i : Fin 4) :
    |(M *ᵥ v) i| ≤
      28 * (if i.val < 2 then B_pos + B_vel / (n : ℝ) else (n : ℝ) * B_pos + B_vel) := by
  have h2_div := div_le_div_of_nonneg_right hv2 (Nat.cast_nonneg n)
  have h3_div := div_le_div_of_nonneg_right hv3 (Nat.cast_nonneg n)
  have h0_mul := mul_le_mul_of_nonneg_left hv0 (Nat.cast_nonneg n)
  have h1_mul := mul_le_mul_of_nonneg_left hv1 (Nat.cast_nonneg n)
  fin_cases i
  · have hsum : |(M *ᵥ v) 0| ≤
        14 * |v 0| + 14 * |v 1| + 14 * (|v 2| / (n : ℝ)) + 14 * (|v 3| / (n : ℝ)) :=
      (abs_mulVec_le_sum hM v 0).trans_eq (by simp [div_eq_inv_mul]; ring)
    change |(M *ᵥ v) 0| ≤ 28 * (B_pos + B_vel / (n : ℝ)); linarith
  · have hsum : |(M *ᵥ v) 1| ≤
        14 * |v 0| + 14 * |v 1| + 14 * (|v 2| / (n : ℝ)) + 14 * (|v 3| / (n : ℝ)) :=
      (abs_mulVec_le_sum hM v 1).trans_eq (by simp [div_eq_inv_mul]; ring)
    change |(M *ᵥ v) 1| ≤ 28 * (B_pos + B_vel / (n : ℝ)); linarith
  · have hsum := abs_mulVec_le_sum hM v 2
    simp only [fundMatBlockScale_two_zero, fundMatBlockScale_two_one,
      fundMatBlockScale_two_two, fundMatBlockScale_two_three] at hsum
    change |(M *ᵥ v) 2| ≤ 28 * ((n : ℝ) * B_pos + B_vel); linarith
  · have hsum := abs_mulVec_le_sum hM v 3
    simp only [fundMatBlockScale_three_zero, fundMatBlockScale_three_one,
      fundMatBlockScale_three_two, fundMatBlockScale_three_three] at hsum
    change |(M *ᵥ v) 3| ≤ 28 * ((n : ℝ) * B_pos + B_vel); linarith

/-- Componentwise bound for `unpertFundMatInv *ᵥ v` given position/velocity component bounds. -/
theorem abs_unpertFundMatInv_mulVec_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ)
    {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) {v : Fin 4 → ℝ} {B_pos B_vel : ℝ}
    (hv0 : |v 0| ≤ B_pos) (hv1 : |v 1| ≤ B_pos) (hv2 : |v 2| ≤ B_vel) (hv3 : |v 3| ≤ B_vel)
    (i : Fin 4) :
    |(unpertFundMatInv n ξ θ₀ T *ᵥ v) i| ≤
      28 * (if i.val < 2 then B_pos + B_vel / (n : ℝ) else (n : ℝ) * B_pos + B_vel) :=
  abs_mulVec_blockScale_bound (abs_unpertFundMatInv_le hn hξ θ₀ hT) hv0 hv1 hv2 hv3 i

private lemma weightedStateNorm_mulVec_blockScale_le {M : Matrix (Fin 4) (Fin 4) ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hM : ∀ i j, |M i j| ≤ 14 * fundMatBlockScale n i j) (v : Fin 4 → ℝ) :
    weightedStateNorm n (M *ᵥ v) ≤ 56 * weightedStateNorm n v := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hs0 := mul_le_mul_of_nonneg_left (abs_mulVec_le_sum hM v 0) (Nat.cast_nonneg n)
  have hs1 := mul_le_mul_of_nonneg_left (abs_mulVec_le_sum hM v 1) (Nat.cast_nonneg n)
  have hs2 := abs_mulVec_le_sum hM v 2
  have hs3 := abs_mulVec_le_sum hM v 3
  simp only [fundMatBlockScale_zero_zero, fundMatBlockScale_zero_one, fundMatBlockScale_zero_two,
    fundMatBlockScale_zero_three] at hs0
  simp only [fundMatBlockScale_one_zero, fundMatBlockScale_one_one, fundMatBlockScale_one_two,
    fundMatBlockScale_one_three] at hs1
  simp only [fundMatBlockScale_two_zero, fundMatBlockScale_two_one, fundMatBlockScale_two_two,
    fundMatBlockScale_two_three] at hs2
  simp only [fundMatBlockScale_three_zero, fundMatBlockScale_three_one,
    fundMatBlockScale_three_two, fundMatBlockScale_three_three] at hs3
  have h0' : (n : ℝ) * |(M *ᵥ v) 0| ≤ 14 * weightedStateNorm n v :=
    hs0.trans_eq (by rw [weightedStateNorm_def]; field_simp [hn_ne])
  have h1' : (n : ℝ) * |(M *ᵥ v) 1| ≤ 14 * weightedStateNorm n v :=
    hs1.trans_eq (by rw [weightedStateNorm_def]; field_simp [hn_ne])
  have h2' : |(M *ᵥ v) 2| ≤ 14 * weightedStateNorm n v :=
    hs2.trans_eq (by rw [weightedStateNorm_def]; ring)
  have h3' : |(M *ᵥ v) 3| ≤ 14 * weightedStateNorm n v :=
    hs3.trans_eq (by rw [weightedStateNorm_def]; ring)
  rw [weightedStateNorm_def]
  linarith [h0', h1', h2', h3']

/-- Weighted state norm bound for `unpertFundMat *ᵥ w` uniformly on `[0, 2π]`. -/
theorem weightedStateNorm_unpertFundMat_mulVec_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (w : Fin 4 → ℝ) :
    weightedStateNorm n (unpertFundMat n ξ θ₀ T *ᵥ w) ≤ 56 * weightedStateNorm n w :=
  weightedStateNorm_mulVec_blockScale_le hn (abs_unpertFundMat_le hn hξ θ₀ hT) w

/-- Weighted state norm bound for `unpertFundMatInv *ᵥ v` uniformly on `[0, 2π]`. -/
theorem weightedStateNorm_unpertFundMatInv_mulVec_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (v : Fin 4 → ℝ) :
    weightedStateNorm n (unpertFundMatInv n ξ θ₀ T *ᵥ v) ≤ 56 * weightedStateNorm n v :=
  weightedStateNorm_mulVec_blockScale_le hn (abs_unpertFundMatInv_le hn hξ θ₀ hT) v

/-- Weighted state norm bound for `unpertFundMatInv *ᵥ v` when `v 0 = v 1 = 0`. -/
theorem weightedStateNorm_unpertFundMatInv_mulVec_vel_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ}
    (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) {v : Fin 4 → ℝ}
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) {B : ℝ} (hv2 : |v 2| ≤ B) (hv3 : |v 3| ≤ B) :
    weightedStateNorm n (unpertFundMatInv n ξ θ₀ T *ᵥ v) ≤ 112 * B := by
  have hle := weightedStateNorm_unpertFundMatInv_mulVec_le hn hξ θ₀ hT v
  have hwn : weightedStateNorm n v ≤ 2 * B := by
    simp [weightedStateNorm_def, hv0, hv1]; linarith
  linarith

/-! ### 5. Variation of parameters (Duhamel integral) -/

/-- Variation-of-parameters (Duhamel) integral operator `X(T) ∫_0^T X(s)⁻¹ g(s) ds`. -/
@[expose] def unpertDuhamel (n : ℕ) (ξ θ₀ : ℝ) (g : ℝ → (Fin 4 → ℝ)) (T : ℝ) : Fin 4 → ℝ :=
  unpertFundMat n ξ θ₀ T *ᵥ (fun j ↦ ∫ s in (0 : ℝ)..T, (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j)

theorem unpertDuhamel_def (n : ℕ) (ξ θ₀ : ℝ) (g : ℝ → (Fin 4 → ℝ)) (T : ℝ) :
    unpertDuhamel n ξ θ₀ g T =
      unpertFundMat n ξ θ₀ T *ᵥ
        (fun j ↦ ∫ s in (0 : ℝ)..T, (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j) := rfl

@[simp] theorem unpertDuhamel_zero (n : ℕ) (ξ θ₀ : ℝ) (g : ℝ → (Fin 4 → ℝ)) :
    unpertDuhamel n ξ θ₀ g 0 = 0 := by
  ext i; simp [unpertDuhamel]

theorem unpertDuhamel_congr_on (n : ℕ) (ξ θ₀ : ℝ) {T_max : ℝ} {g₁ g₂ : ℝ → (Fin 4 → ℝ)}
    (heq : Set.EqOn g₁ g₂ (Set.Icc 0 T_max)) {T : ℝ} (hT : T ∈ Set.Icc 0 T_max) :
    unpertDuhamel n ξ θ₀ g₁ T = unpertDuhamel n ξ θ₀ g₂ T := by
  have hsub : Set.uIcc 0 T ⊆ Set.Icc 0 T_max := by
    rw [Set.uIcc_of_le hT.1]; exact Set.Icc_subset_Icc le_rfl hT.2
  simp only [unpertDuhamel]
  congr 1; ext j
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [heq (hsub hs)]

private lemma continuousOn_unpertFundMatInv_mulVec (n : ℕ) (ξ θ₀ : ℝ) {T_max : ℝ}
    {g : ℝ → (Fin 4 → ℝ)} (hg : ContinuousOn g (Set.Icc 0 T_max)) (j : Fin 4) :
    ContinuousOn (fun s ↦ (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j) (Set.Icc 0 T_max) := by
  have ht : ∀ k : Fin 4, ContinuousOn (fun s ↦ unpertFundMatInv n ξ θ₀ s j k * g s k)
      (Set.Icc 0 T_max) := fun k ↦
    ((continuous_unpertFundMatInv n ξ θ₀ j k).continuousOn).mul ((continuousOn_pi.mp hg) k)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)

theorem continuousOn_unpertDuhamel (n : ℕ) (ξ θ₀ : ℝ) {T_max : ℝ} (hT_max : 0 ≤ T_max)
    {g : ℝ → (Fin 4 → ℝ)} (hg : ContinuousOn g (Set.Icc 0 T_max)) :
    ContinuousOn (unpertDuhamel n ξ θ₀ g) (Set.Icc 0 T_max) := by
  rw [continuousOn_pi]; intro i
  have ht : ∀ j : Fin 4, ContinuousOn
      (fun T ↦ unpertFundMat n ξ θ₀ T i j *
        ∫ s in (0 : ℝ)..T, (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j)
      (Set.Icc 0 T_max) := fun j ↦ by
    refine ((continuous_unpertFundMat n ξ θ₀ i j).continuousOn).mul ?_
    have hint : IntervalIntegrable (fun s ↦ (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j)
        MeasureTheory.volume 0 T_max :=
      (continuousOn_unpertFundMatInv_mulVec n ξ θ₀ hg j).intervalIntegrable_of_Icc hT_max
    rw [← Set.uIcc_of_le hT_max]
    exact intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  change ContinuousOn
    (fun T ↦ ∑ j : Fin 4, unpertFundMat n ξ θ₀ T i j *
      ∫ s in (0 : ℝ)..T, (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j)
    (Set.Icc 0 T_max)
  simp only [Fin.sum_univ_four]
  exact fun T hT ↦ (((ht 0 T hT).add (ht 1 T hT)).add (ht 2 T hT)).add (ht 3 T hT)

/-- `unpertDuhamel` solves the inhomogeneous linear variational ODE with zero initial condition
on `[0, T_max]`. -/
theorem hasDerivWithinAt_unpertDuhamel {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ : ℝ) {T_max : ℝ}
    (hT_max : 0 ≤ T_max) {g : ℝ → (Fin 4 → ℝ)} (hg : ContinuousOn g (Set.Icc 0 T_max))
    {T : ℝ} (hT : T ∈ Set.Icc 0 T_max) :
    HasDerivWithinAt (unpertDuhamel n ξ θ₀ g)
      (unpertDF0 n ξ (unpertEjection n ξ θ₀ T) (unpertDuhamel n ξ θ₀ g T) + g T)
      (Set.Icc 0 T_max) T := by
  rw [hasDerivWithinAt_pi]; intro i
  let c : ℝ → Fin 4 → ℝ := fun t j ↦ ∫ s in (0 : ℝ)..t, (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j
  have hc_deriv : ∀ j : Fin 4,
      HasDerivWithinAt (fun t ↦ c t j)
        ((unpertFundMatInv n ξ θ₀ T *ᵥ g T) j) (Set.Icc 0 T_max) T := fun j ↦ by
    have hcj := continuousOn_unpertFundMatInv_mulVec n ξ θ₀ hg j
    have hint_full : IntervalIntegrable (fun s ↦ (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j)
        MeasureTheory.volume 0 T_max := hcj.intervalIntegrable_of_Icc hT_max
    have hint_T : IntervalIntegrable (fun s ↦ (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j)
        MeasureTheory.volume 0 T :=
      hint_full.mono_set (by
        rw [Set.uIcc_of_le hT.1, Set.uIcc_of_le hT_max]
        exact Set.Icc_subset_Icc le_rfl hT.2)
    let _ : Fact (T ∈ Set.Icc 0 T_max) := ⟨hT⟩
    have hmeas : StronglyMeasurableAtFilter _ _ MeasureTheory.volume :=
      hcj.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc T
    exact intervalIntegral.integral_hasDerivWithinAt_right hint_T hmeas (hcj T hT)
  have hterm : ∀ j : Fin 4,
      HasDerivWithinAt (fun t ↦ unpertFundMat n ξ θ₀ t i j * c t j)
        ((unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T) * unpertFundMat n ξ θ₀ T) i j * c T j +
          unpertFundMat n ξ θ₀ T i j * (unpertFundMatInv n ξ θ₀ T *ᵥ g T) j)
        (Set.Icc 0 T_max) T := fun j ↦
    ((hasDerivAt_unpertFundMat hn ξ θ₀ T i j).hasDerivWithinAt).mul (hc_deriv j)
  have hsum := HasDerivWithinAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  convert hsum using 1
  · ext t; simp [unpertDuhamel, Matrix.mulVec, dotProduct, c]
  · simp only [Finset.sum_add_distrib, Pi.add_apply, unpertDF0_apply]
    have h1 : (∑ x : Fin 4,
        (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T) * unpertFundMat n ξ θ₀ T) i x * c T x) =
        (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T) *ᵥ unpertDuhamel n ξ θ₀ g T) i := by
      rw [unpertDuhamel_def, Matrix.mulVec_mulVec]; rfl
    have h2 : (∑ x : Fin 4, unpertFundMat n ξ θ₀ T i x * (unpertFundMatInv n ξ θ₀ T *ᵥ g T) x) =
        g T i := by
      have hmul : unpertFundMat n ξ θ₀ T *ᵥ (unpertFundMatInv n ξ θ₀ T *ᵥ g T) = g T := by
        rw [Matrix.mulVec_mulVec, unpertFundMat_mul_unpertFundMatInv hn, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using congr_fun hmul i
    rw [h1, h2]

/-- Uniqueness / converse of variation of parameters: any solution of `dU/dT = DF₀(U₀^e) U + g` on
`[0, T_max]` with `U 0 = 0` equals `unpertDuhamel n ξ θ₀ g`. -/
theorem eq_unpertDuhamel_of_hasDerivWithinAt {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ : ℝ) {T_max : ℝ}
    (_hT_max : 0 ≤ T_max) {U g : ℝ → (Fin 4 → ℝ)}
    (hg : ContinuousOn g (Set.Icc 0 T_max)) (hU0 : U 0 = 0)
    (hUd : ∀ T ∈ Set.Icc 0 T_max,
      HasDerivWithinAt U (unpertDF0 n ξ (unpertEjection n ξ θ₀ T) (U T) + g T)
        (Set.Icc 0 T_max) T)
    {T : ℝ} (hT : T ∈ Set.Icc 0 T_max) :
    U T = unpertDuhamel n ξ θ₀ g T := by
  let w : ℝ → Fin 4 → ℝ := fun s ↦ unpertFundMatInv n ξ θ₀ s *ᵥ U s
  have hw_deriv : ∀ s ∈ Set.Icc 0 T_max,
      HasDerivWithinAt w (unpertFundMatInv n ξ θ₀ s *ᵥ g s) (Set.Icc 0 T_max) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]; intro j
    have hUi : ∀ k : Fin 4,
        HasDerivWithinAt (fun t ↦ U t k)
          ((unpertDF0 n ξ (unpertEjection n ξ θ₀ s) (U s) + g s) k) (Set.Icc 0 T_max) s :=
      fun k ↦ (hasDerivWithinAt_pi.mp (hUd s hs)) k
    have hterm : ∀ k : Fin 4,
        HasDerivWithinAt (fun t ↦ unpertFundMatInv n ξ θ₀ t j k * U t k)
          (-(unpertFundMatInv n ξ θ₀ s * unpertDF0Mat n ξ (unpertEjection n ξ θ₀ s)) j k * U s k +
            unpertFundMatInv n ξ θ₀ s j k *
              (unpertDF0 n ξ (unpertEjection n ξ θ₀ s) (U s) + g s) k)
          (Set.Icc 0 T_max) s := fun k ↦
      ((hasDerivAt_unpertFundMatInv hn ξ θ₀ s j k).hasDerivWithinAt).mul (hUi k)
    have hsum := HasDerivWithinAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    convert hsum using 1
    · ext t; simp [w, Matrix.mulVec, dotProduct]
    · simp only [Finset.sum_add_distrib, Pi.add_apply, unpertDF0_apply, neg_mul,
        Finset.sum_neg_distrib]
      have ha : (∑ k : Fin 4,
          (unpertFundMatInv n ξ θ₀ s * unpertDF0Mat n ξ (unpertEjection n ξ θ₀ s)) j k * U s k) =
          (unpertFundMatInv n ξ θ₀ s *ᵥ
            (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ s) *ᵥ U s)) j := by
        rw [Matrix.mulVec_mulVec]; rfl
      have hb : (∑ k : Fin 4,
          unpertFundMatInv n ξ θ₀ s j k *
            ((unpertDF0Mat n ξ (unpertEjection n ξ θ₀ s) *ᵥ U s) k + g s k)) =
          (unpertFundMatInv n ξ θ₀ s *ᵥ
              (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ s) *ᵥ U s)) j +
            (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j := by
        simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      rw [ha, hb]; ring
  have hw_eq : ∀ j : Fin 4,
      (∫ s in (0 : ℝ)..T, (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j) = w T j := fun j ↦ by
    have hint : IntervalIntegrable (fun s ↦ (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j)
        MeasureTheory.volume 0 T :=
      ((continuousOn_unpertFundMatInv_mulVec n ξ θ₀ hg j).mono
        (Set.Icc_subset_Icc le_rfl hT.2)).intervalIntegrable_of_Icc hT.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.1
      (fun s hs ↦ ((hasDerivWithinAt_pi.mp (hw_deriv s ⟨hs.1, hs.2.trans hT.2⟩)) j
        |>.mono (Set.Icc_subset_Icc le_rfl hT.2)).continuousWithinAt)
      (fun s hs ↦ ((hasDerivWithinAt_pi.mp
        (hw_deriv s ⟨hs.1.le, hs.2.le.trans hT.2⟩)) j).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hT.2)))
      hint
    have hw0 : w 0 j = 0 := by simp [w, hU0]
    simpa [hw0] using hftc
  have hU_eq : U T = unpertFundMat n ξ θ₀ T *ᵥ w T := by
    rw [Matrix.mulVec_mulVec, unpertFundMat_mul_unpertFundMatInv hn, Matrix.one_mulVec]
  rw [hU_eq, unpertDuhamel_def]
  congr 1; ext j; exact (hw_eq j).symm

/-- Weighted supremum norm bound for `unpertDuhamel`: `‖unpertDuhamel g‖ ≤ 3136 * T_max * ‖g‖`. -/
theorem weightedSupNorm_unpertDuhamel_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5)
    (θ₀ : ℝ) {T_max : ℝ} (_hT_max₀ : 0 ≤ T_max) (hT_max₁ : T_max ≤ 2 * Real.pi)
    {g : ℝ → (Fin 4 → ℝ)} (hg : ContinuousOn g (Set.Icc 0 T_max)) :
    weightedSupNorm n T_max (unpertDuhamel n ξ θ₀ g) ≤
      3136 * T_max * weightedSupNorm n T_max g := by
  set F : ℝ → Fin 4 → ℝ := fun s ↦ unpertFundMatInv n ξ θ₀ s *ᵥ g s
  refine weightedSupNorm_le_of_forall n
    (by positivity [weightedSupNorm_nonneg n T_max g]) _ fun T hT ↦ ?_
  have hT_Icc : T ∈ Set.Icc 0 (2 * Real.pi) := ⟨hT.1, hT.2.trans hT_max₁⟩
  have hX := weightedStateNorm_unpertFundMat_mulVec_le hn hξ θ₀ hT_Icc
    (fun j ↦ ∫ s in (0 : ℝ)..T, F s j)
  have hint_comp : ∀ j : Fin 4, |(∫ s in (0 : ℝ)..T, F s j)| ≤ ∫ s in (0 : ℝ)..T, |F s j| :=
    fun j ↦ intervalIntegral.abs_integral_le_integral_abs hT.1
  have hnorm_int : weightedStateNorm n (fun j ↦ ∫ s in (0 : ℝ)..T, F s j) ≤
      56 * T_max * weightedSupNorm n T_max g := by
    have hcont_sub : ∀ j : Fin 4, ContinuousOn (fun s ↦ F s j) (Set.Icc 0 T) := fun j ↦
      (continuousOn_unpertFundMatInv_mulVec n ξ θ₀ hg j).mono (Set.Icc_subset_Icc le_rfl hT.2)
    have h_abs_int : ∀ j : Fin 4,
        IntervalIntegrable (fun s ↦ |F s j|) MeasureTheory.volume 0 T := fun j ↦
      (hcont_sub j).abs.intervalIntegrable_of_Icc hT.1
    have hle_pt : ∀ s ∈ Set.Icc 0 T,
        (n : ℝ) * |F s 0| + (n : ℝ) * |F s 1| + |F s 2| + |F s 3| ≤
          56 * weightedSupNorm n T_max g := by
      intro s hs
      have hs_max : s ∈ Set.Icc 0 T_max := ⟨hs.1, hs.2.trans hT.2⟩
      have hs_2pi : s ∈ Set.Icc 0 (2 * Real.pi) := ⟨hs.1, hs.2.trans (hT.2.trans hT_max₁)⟩
      have hinv := weightedStateNorm_unpertFundMatInv_mulVec_le hn hξ θ₀ hs_2pi (g s)
      have hg_le := weightedStateNorm_le_weightedSupNorm n hg hs_max
      rw [weightedStateNorm_def] at hinv; linarith
    have hcomb_int :
        (n : ℝ) * (∫ s in (0 : ℝ)..T, |F s 0|) + (n : ℝ) * (∫ s in (0 : ℝ)..T, |F s 1|) +
          (∫ s in (0 : ℝ)..T, |F s 2|) + (∫ s in (0 : ℝ)..T, |F s 3|) =
        ∫ s in (0 : ℝ)..T, ((n : ℝ) * |F s 0| + (n : ℝ) * |F s 1| + |F s 2| + |F s 3|) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((h_abs_int 0).const_mul _) ((h_abs_int 1).const_mul _),
        ← intervalIntegral.integral_add
          (((h_abs_int 0).const_mul _).add ((h_abs_int 1).const_mul _)) (h_abs_int 2),
        ← intervalIntegral.integral_add
          ((((h_abs_int 0).const_mul _).add ((h_abs_int 1).const_mul _)).add (h_abs_int 2))
          (h_abs_int 3)]
    have hsum_int : IntervalIntegrable
        (fun s ↦ (n : ℝ) * |F s 0| + (n : ℝ) * |F s 1| + |F s 2| + |F s 3|)
        MeasureTheory.volume 0 T :=
      ((((h_abs_int 0).const_mul _).add ((h_abs_int 1).const_mul _)).add (h_abs_int 2)).add
        (h_abs_int 3)
    have hmono := intervalIntegral.integral_mono_on hT.1 hsum_int intervalIntegrable_const hle_pt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    rw [weightedStateNorm_def]
    have h0 := mul_le_mul_of_nonneg_left (hint_comp 0) (Nat.cast_nonneg n)
    have h1 := mul_le_mul_of_nonneg_left (hint_comp 1) (Nat.cast_nonneg n)
    have h2 := hint_comp 2; have h3 := hint_comp 3
    have hbound : T * (56 * weightedSupNorm n T_max g) ≤
        T_max * (56 * weightedSupNorm n T_max g) :=
      mul_le_mul_of_nonneg_right hT.2 (by positivity [weightedSupNorm_nonneg n T_max g])
    linarith [hcomb_int, hmono, hbound]
  calc weightedStateNorm n (unpertDuhamel n ξ θ₀ g T)
      ≤ 56 * weightedStateNorm n (fun j ↦ ∫ s in (0 : ℝ)..T, F s j) := hX
    _ ≤ 56 * (56 * T_max * weightedSupNorm n T_max g) :=
        mul_le_mul_of_nonneg_left hnorm_int (by norm_num)
    _ = 3136 * T_max * weightedSupNorm n T_max g := by ring

/-! ### 6. Quadratic remainder Lipschitz bound (Lemma 9) -/

/-- Nonlinear quadratic/quintic remainder of `unpertF0` around `z₀`:
`unpertG0 n ξ z₀ u = unpertF0 n ξ (z₀ + u) - unpertF0 n ξ z₀ - unpertDF0 n ξ z₀ u`. -/
@[expose] def unpertG0 (n : ℕ) (ξ : ℝ) (z₀ u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  unpertF0 n ξ (z₀ + u) - unpertF0 n ξ z₀ - unpertDF0 n ξ z₀ u

theorem unpertG0_def (n : ℕ) (ξ : ℝ) (z₀ u : Fin 4 → ℝ) :
    unpertG0 n ξ z₀ u = unpertF0 n ξ (z₀ + u) - unpertF0 n ξ z₀ - unpertDF0 n ξ z₀ u := rfl

@[simp] theorem unpertG0_zero (n : ℕ) (ξ : ℝ) (z₀ : Fin 4 → ℝ) :
    unpertG0 n ξ z₀ 0 = 0 := by simp [unpertG0]

@[simp, grind =] theorem unpertG0_apply_zero (n : ℕ) (ξ : ℝ) (z₀ u : Fin 4 → ℝ) :
    unpertG0 n ξ z₀ u 0 = 0 := by simp [unpertG0]

@[simp, grind =] theorem unpertG0_apply_one (n : ℕ) (ξ : ℝ) (z₀ u : Fin 4 → ℝ) :
    unpertG0 n ξ z₀ u 1 = 0 := by simp [unpertG0]

private lemma sq_le_sq_of_abs_le {x C : ℝ} (hx : |x| ≤ C) : x ^ 2 ≤ C ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2

private lemma abs_r2_add_sub_le {a₀ b₀ wa wb B : ℝ} (ha₀ : |a₀| ≤ 1) (hb₀ : |b₀| ≤ 1)
    (hwa : |wa| ≤ B) (hwb : |wb| ≤ B) (hB1 : B ≤ 1) :
    |(a₀ + wa) ^ 2 + (b₀ + wb) ^ 2 - (a₀ ^ 2 + b₀ ^ 2)| ≤ 6 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg wa).trans hwa
  have hwa1 : |wa| ≤ 1 := hwa.trans hB1; have hwb1 : |wb| ≤ 1 := hwb.trans hB1
  have h1 : |2 * a₀ * wa| ≤ 2 * B := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |a₀| * |wa| ≤ 2 * 1 * B := by gcongr
      _ = 2 * B := by ring
  have h2 : |wa ^ 2| ≤ B := by
    rw [abs_pow, sq]; exact (mul_le_mul hwa hwa1 (abs_nonneg _) hB0).trans_eq (by ring)
  have h3 : |2 * b₀ * wb| ≤ 2 * B := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |b₀| * |wb| ≤ 2 * 1 * B := by gcongr
      _ = 2 * B := by ring
  have h4 : |wb ^ 2| ≤ B := by
    rw [abs_pow, sq]; exact (mul_le_mul hwb hwb1 (abs_nonneg _) hB0).trans_eq (by ring)
  rw [show (a₀ + wa) ^ 2 + (b₀ + wb) ^ 2 - (a₀ ^ 2 + b₀ ^ 2) =
    (2 * a₀ * wa + wa ^ 2) + (2 * b₀ * wb + wb ^ 2) by ring]
  have h12 := (abs_add_le _ _).trans (add_le_add h1 h2)
  have h34 := (abs_add_le _ _).trans (add_le_add h3 h4)
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_cross_add_sub_le {a₀ b₀ wa wb R : ℝ} (ha₀ : |a₀| ≤ 1) (hb₀ : |b₀| ≤ 1)
    (hwa : |wa| ≤ R) (hwb : |wb| ≤ R) (hR1 : R ≤ 1) :
    |((a₀ + wa) ^ 2 + (b₀ + wb) ^ 2) * (a₀ + wa) * (b₀ + wb) -
      (a₀ ^ 2 + b₀ ^ 2) * a₀ * b₀| ≤ 56 * R := by
  have hR0 : 0 ≤ R := (abs_nonneg wa).trans hwa
  have haw : |a₀ + wa| ≤ 2 := (abs_add_le _ _).trans (by linarith [hwa.trans hR1])
  have hbw : |b₀ + wb| ≤ 2 := (abs_add_le _ _).trans (by linarith [hwb.trans hR1])
  have hr20 : a₀ ^ 2 + b₀ ^ 2 ≤ 2 := by
    linarith [sq_le_sq_of_abs_le ha₀, sq_le_sq_of_abs_le hb₀]
  have hdr : |(a₀ + wa) ^ 2 + (b₀ + wb) ^ 2 - (a₀ ^ 2 + b₀ ^ 2)| ≤ 6 * R :=
    abs_r2_add_sub_le ha₀ hb₀ hwa hwb hR1
  set r2w := (a₀ + wa) ^ 2 + (b₀ + wb) ^ 2
  set r20 := a₀ ^ 2 + b₀ ^ 2
  have hp1 : |(r2w - r20) * (a₀ + wa) * (b₀ + wb)| ≤ 24 * R := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hdr haw (abs_nonneg _) (by positivity)) hbw
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hp2 : |r20 * (wa * (b₀ + wb) + a₀ * wb)| ≤ 6 * R := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r20)]
    have hsub1 : |wa * (b₀ + wb)| ≤ 2 * R := by
      rw [abs_mul]; exact (mul_le_mul hwa hbw (abs_nonneg _) hR0).trans_eq (by ring)
    have hsub2 : |a₀ * wb| ≤ R := by
      rw [abs_mul]; exact (mul_le_mul ha₀ hwb (abs_nonneg _) zero_le_one).trans_eq (by ring)
    have hsub12 : |wa * (b₀ + wb) + a₀ * wb| ≤ 3 * R := (abs_add_le _ _).trans (by linarith)
    exact (mul_le_mul hr20 hsub12 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [show r2w * (a₀ + wa) * (b₀ + wb) - r20 * a₀ * b₀ =
    (r2w - r20) * (a₀ + wa) * (b₀ + wb) + r20 * (wa * (b₀ + wb) + a₀ * wb) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_quartic_diag_sub_le {a₀ b₀ wa wb R : ℝ} (ha₀ : |a₀| ≤ 1) (hb₀ : |b₀| ≤ 1)
    (hwa : |wa| ≤ R) (hwb : |wb| ≤ R) (hR1 : R ≤ 1) :
    |12 * (((a₀ + wa) ^ 2 + (b₀ + wb) ^ 2) ^ 2 - (a₀ ^ 2 + b₀ ^ 2) ^ 2) +
      48 * (((a₀ + wa) ^ 2 + (b₀ + wb) ^ 2) * (a₀ + wa) ^ 2 -
        (a₀ ^ 2 + b₀ ^ 2) * a₀ ^ 2)| ≤ 2500 * R := by
  have hR0 : 0 ≤ R := (abs_nonneg wa).trans hwa
  have haw : |a₀ + wa| ≤ 2 := (abs_add_le _ _).trans (by linarith [hwa.trans hR1])
  have hbw : |b₀ + wb| ≤ 2 := (abs_add_le _ _).trans (by linarith [hwb.trans hR1])
  have hr20 : a₀ ^ 2 + b₀ ^ 2 ≤ 2 := by
    linarith [sq_le_sq_of_abs_le ha₀, sq_le_sq_of_abs_le hb₀]
  have hr2w : (a₀ + wa) ^ 2 + (b₀ + wb) ^ 2 ≤ 8 := by
    linarith [sq_le_sq_of_abs_le haw, sq_le_sq_of_abs_le hbw]
  have hdr : |(a₀ + wa) ^ 2 + (b₀ + wb) ^ 2 - (a₀ ^ 2 + b₀ ^ 2)| ≤ 6 * R :=
    abs_r2_add_sub_le ha₀ hb₀ hwa hwb hR1
  set r2w := (a₀ + wa) ^ 2 + (b₀ + wb) ^ 2
  set r20 := a₀ ^ 2 + b₀ ^ 2
  have htermA : |r2w ^ 2 - r20 ^ 2| ≤ 60 * R := by
    rw [show r2w ^ 2 - r20 ^ 2 = (r2w - r20) * (r2w + r20) by ring, abs_mul]
    have hsum : |r2w + r20| ≤ 10 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ r2w + r20)]; linarith
    exact (mul_le_mul hdr hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htermB : |r2w * (a₀ + wa) ^ 2 - r20 * a₀ ^ 2| ≤ 36 * R := by
    have hp1 : |(r2w - r20) * (a₀ + wa) ^ 2| ≤ 24 * R := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (a₀ + wa))]
      exact (mul_le_mul hdr (sq_le_sq_of_abs_le haw) (sq_nonneg _) (by positivity)).trans_eq
        (by ring)
    have hp2 : |r20 * (wa * (2 * a₀ + wa))| ≤ 6 * R := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r20)]
      have h2a : |2 * a₀ + wa| ≤ 3 := (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hwa.trans hR1]
      have hw2a : |wa| * |2 * a₀ + wa| ≤ 3 * R :=
        (mul_le_mul hwa h2a (abs_nonneg _) hR0).trans_eq (by ring)
      exact (mul_le_mul hr20 hw2a (by positivity) (by norm_num)).trans_eq (by ring)
    rw [show r2w * (a₀ + wa) ^ 2 - r20 * a₀ ^ 2 =
      (r2w - r20) * (a₀ + wa) ^ 2 + r20 * (wa * (2 * a₀ + wa)) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hc1 : |12 * (r2w ^ 2 - r20 ^ 2)| ≤ 720 * R := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]; linarith
  have hc2 : |48 * (r2w * (a₀ + wa) ^ 2 - r20 * a₀ ^ 2)| ≤ 1728 * R := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48)]; linarith
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_vel_bilinear_le {n : ℕ} (hn : 1 ≤ n) {a₀ v₀ wa wv R : ℝ}
    (ha₀ : |a₀| ≤ 1) (hv₀ : |v₀| ≤ 2 * (n : ℝ)) (hwa : |wa| ≤ R / (n : ℝ))
    (hwv : |wv| ≤ R) (hRn1 : R / (n : ℝ) ≤ 1) :
    |a₀ * wv + wa * v₀ + wa * wv| ≤ 4 * R := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hR0 : 0 ≤ R := (abs_nonneg wv).trans hwv
  have h1 : |a₀ * wv| ≤ R := by
    rw [abs_mul]; exact (mul_le_mul ha₀ hwv (abs_nonneg _) zero_le_one).trans_eq (by ring)
  have h2 : |wa * v₀| ≤ 2 * R := by
    rw [abs_mul]
    exact (mul_le_mul hwa hv₀ (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [hn_pos.ne'])
  have h3 : |wa * wv| ≤ R := by
    rw [abs_mul]
    exact (mul_le_mul (hwa.trans hRn1) hwv (abs_nonneg _) zero_le_one).trans_eq (by ring)
  have h12 := (abs_add_le _ _).trans (add_le_add h1 h2)
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_unpertG0_coord_via_ftc (n : ℕ) (ξ : ℝ) {z₀ u₁ u₂ : Fin 4 → ℝ} (i : Fin 4)
    {M : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |unpertDF0 n ξ (z₀ + (u₂ + s • (u₁ - u₂))) (u₁ - u₂) i -
          unpertDF0 n ξ z₀ (u₁ - u₂) i| ≤ M) :
    |(unpertG0 n ξ z₀ u₁ - unpertG0 n ξ z₀ u₂) i| ≤ M := by
  set d := u₁ - u₂
  set γ : ℝ → Fin 4 → ℝ := fun s ↦ z₀ + u₂ + s • d
  have hγ_cont : Continuous γ := by fun_prop
  have hcont : Continuous (fun s ↦ unpertDF0 n ξ (γ s) d i) :=
    (continuous_pi_iff.mp (continuous_unpertDF0_comp n ξ hγ_cont continuous_const)) i
  have hline : ∀ s : ℝ, HasDerivAt γ d s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const d).const_add (z₀ + u₂)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt (fun t ↦ unpertF0 n ξ (γ t) i)
      (unpertDF0 n ξ (γ s) d i) s := fun s ↦
    (hasDerivAt_pi.mp ((hasFDerivAt_unpertF0 n ξ (γ s)).comp_hasDerivAt s (hline s))) i
  have hftc : unpertF0 n ξ (z₀ + u₁) i - unpertF0 n ξ (z₀ + u₂) i =
      ∫ s in (0 : ℝ)..1, unpertDF0 n ξ (γ s) d i := by
    have h0 : γ 0 = z₀ + u₂ := by simp [γ]
    have h1 : γ 1 = z₀ + u₁ := by simp only [γ, one_smul, d]; abel
    simpa [h0, h1] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hγ_deriv s) (hcont.intervalIntegrable 0 1)).symm
  have hG_eq : unpertG0 n ξ z₀ u₁ - unpertG0 n ξ z₀ u₂ =
      unpertF0 n ξ (z₀ + u₁) - unpertF0 n ξ (z₀ + u₂) - unpertDF0 n ξ z₀ d := by
    simp only [unpertG0, d, map_sub]; abel
  have hdiff_int : (unpertG0 n ξ z₀ u₁ - unpertG0 n ξ z₀ u₂) i =
      ∫ s in (0 : ℝ)..1, (unpertDF0 n ξ (γ s) d i - unpertDF0 n ξ z₀ d i) := by
    rw [hG_eq]; simp only [Pi.sub_apply, hftc]
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const]
    simp
  rw [hdiff_int]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have hcont_abs : IntervalIntegrable
      (fun s ↦ |unpertDF0 n ξ (γ s) d i - unpertDF0 n ξ z₀ d i|) MeasureTheory.volume 0 1 :=
    ((hcont.sub continuous_const).abs).intervalIntegrable 0 1
  have h_int_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |unpertDF0 n ξ (γ s) d i - unpertDF0 n ξ z₀ d i| ≤ M := fun s hs ↦ by
    rw [show γ s = z₀ + (u₂ + s • d) by simp [γ, add_assoc]]
    exact hbound s hs
  have hmono := intervalIntegral.integral_mono_on zero_le_one hcont_abs
    intervalIntegrable_const h_int_bound
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hmono

private lemma abs_df0_coord_diff_le {n : ℕ} (hn : 1 ≤ n) {ξ R : ℝ} (hξ : |ξ| ≤ 1 / 5)
    (hR₀ : 0 ≤ R) (hR₁ : R ≤ 1) {a₀ b₀ v₀ wa wb wv da db dv W : ℝ}
    (ha₀ : |a₀| ≤ 1) (hb₀ : |b₀| ≤ 1) (hv₀ : |v₀| ≤ 2 * (n : ℝ))
    (hwa : |wa| ≤ R / (n : ℝ)) (hwb : |wb| ≤ R / (n : ℝ)) (hwv : |wv| ≤ R)
    (hW : 0 ≤ W) (hda : |da| ≤ W / (n : ℝ)) (hdb : |db| ≤ W / (n : ℝ)) (hdv : |dv| ≤ W) :
    |((-(n : ℝ) ^ 2 + 16 * (a₀ + wa) * (v₀ + wv) * ξ ^ 3 +
          (12 * ((a₀ + wa) ^ 2 + (b₀ + wb) ^ 2) ^ 2 +
            48 * ((a₀ + wa) ^ 2 + (b₀ + wb) ^ 2) * (a₀ + wa) ^ 2) * ξ ^ 6) * da +
        (16 * (b₀ + wb) * (v₀ + wv) * ξ ^ 3 +
          48 * ((a₀ + wa) ^ 2 + (b₀ + wb) ^ 2) * (a₀ + wa) * (b₀ + wb) * ξ ^ 6) * db +
        8 * ((a₀ + wa) ^ 2 + (b₀ + wb) ^ 2) * ξ ^ 3 * dv) -
      ((-(n : ℝ) ^ 2 + 16 * a₀ * v₀ * ξ ^ 3 +
          (12 * (a₀ ^ 2 + b₀ ^ 2) ^ 2 + 48 * (a₀ ^ 2 + b₀ ^ 2) * a₀ ^ 2) * ξ ^ 6) * da +
        (16 * b₀ * v₀ * ξ ^ 3 + 48 * (a₀ ^ 2 + b₀ ^ 2) * a₀ * b₀ * ξ ^ 6) * db +
        8 * (a₀ ^ 2 + b₀ ^ 2) * ξ ^ 3 * dv)| ≤
      2000 / (n : ℝ) * R * |ξ| ^ 3 * W := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξ_nonneg : 0 ≤ |ξ| ^ 3 := by positivity
  have hξ3_le : |ξ| ^ 3 ≤ 1 / 125 :=
    (pow_le_pow_left₀ (abs_nonneg ξ) hξ 3).trans_eq (by norm_num)
  have hξ6_le : |ξ| ^ 6 ≤ (1 / 125 : ℝ) * |ξ| ^ 3 := by
    calc |ξ| ^ 6 = |ξ| ^ 3 * |ξ| ^ 3 := by ring
      _ ≤ (1 / 125 : ℝ) * |ξ| ^ 3 := mul_le_mul_of_nonneg_right hξ3_le hξ_nonneg
  have hRn_le : R / (n : ℝ) ≤ R := div_le_self hR₀ hn1
  have hRn1 : R / (n : ℝ) ≤ 1 := hRn_le.trans hR₁
  set r2w := (a₀ + wa) ^ 2 + (b₀ + wb) ^ 2; set r20 := a₀ ^ 2 + b₀ ^ 2
  have hring :
      ((-(n : ℝ) ^ 2 + 16 * (a₀ + wa) * (v₀ + wv) * ξ ^ 3 +
          (12 * r2w ^ 2 + 48 * r2w * (a₀ + wa) ^ 2) * ξ ^ 6) * da +
        (16 * (b₀ + wb) * (v₀ + wv) * ξ ^ 3 + 48 * r2w * (a₀ + wa) * (b₀ + wb) * ξ ^ 6) * db +
        8 * r2w * ξ ^ 3 * dv) -
      ((-(n : ℝ) ^ 2 + 16 * a₀ * v₀ * ξ ^ 3 +
          (12 * r20 ^ 2 + 48 * r20 * a₀ ^ 2) * ξ ^ 6) * da +
        (16 * b₀ * v₀ * ξ ^ 3 + 48 * r20 * a₀ * b₀ * ξ ^ 6) * db + 8 * r20 * ξ ^ 3 * dv) =
      16 * (a₀ * wv + wa * v₀ + wa * wv) * ξ ^ 3 * da +
      16 * (b₀ * wv + wb * v₀ + wb * wv) * ξ ^ 3 * db +
      8 * (r2w - r20) * ξ ^ 3 * dv +
      (12 * (r2w ^ 2 - r20 ^ 2) + 48 * (r2w * (a₀ + wa) ^ 2 - r20 * a₀ ^ 2)) * ξ ^ 6 * da +
      48 * (r2w * (a₀ + wa) * (b₀ + wb) - r20 * a₀ * b₀) * ξ ^ 6 * db := by ring
  rw [hring]
  have hA : |16 * (a₀ * wv + wa * v₀ + wa * wv) * ξ ^ 3 * da| ≤
      64 / (n : ℝ) * R * |ξ| ^ 3 * W := by
    have hinner := abs_vel_bilinear_le hn ha₀ hv₀ hwa hwv hRn1
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinner (by norm_num)) hξ_nonneg)
      hda (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hB : |16 * (b₀ * wv + wb * v₀ + wb * wv) * ξ ^ 3 * db| ≤
      64 / (n : ℝ) * R * |ξ| ^ 3 * W := by
    have hinner := abs_vel_bilinear_le hn hb₀ hv₀ hwb hwv hRn1
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinner (by norm_num)) hξ_nonneg)
      hdb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hC : |8 * (r2w - r20) * ξ ^ 3 * dv| ≤ 48 / (n : ℝ) * R * |ξ| ^ 3 * W := by
    have hdr := abs_r2_add_sub_le ha₀ hb₀ hwa hwb hRn1
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdr (by norm_num)) hξ_nonneg)
      hdv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hD : |(12 * (r2w ^ 2 - r20 ^ 2) + 48 * (r2w * (a₀ + wa) ^ 2 - r20 * a₀ ^ 2)) * ξ ^ 6 * da| ≤
      20 / (n : ℝ) * R * |ξ| ^ 3 * W := by
    have hq := abs_quartic_diag_sub_le ha₀ hb₀ (hwa.trans hRn_le) (hwb.trans hRn_le) hR₁
    rw [abs_mul, abs_mul, abs_pow]
    have h1 : |12 * (r2w ^ 2 - r20 ^ 2) + 48 * (r2w * (a₀ + wa) ^ 2 - r20 * a₀ ^ 2)| *
        |ξ| ^ 6 * |da| ≤ (2500 * R) * ((1 / 125 : ℝ) * |ξ| ^ 3) * (W / (n : ℝ)) := by gcongr
    exact h1.trans_eq (by ring)
  have hE : |48 * (r2w * (a₀ + wa) * (b₀ + wb) - r20 * a₀ * b₀) * ξ ^ 6 * db| ≤
      30 / (n : ℝ) * R * |ξ| ^ 3 * W := by
    have hcr := abs_cross_add_sub_le ha₀ hb₀ (hwa.trans hRn_le) (hwb.trans hRn_le) hR₁
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48), abs_pow]
    have h1 : 48 * |r2w * (a₀ + wa) * (b₀ + wb) - r20 * a₀ * b₀| * |ξ| ^ 6 * |db| ≤
        48 * (56 * R) * ((1 / 125 : ℝ) * |ξ| ^ 3) * (W / (n : ℝ)) := by gcongr
    have hnonneg : 0 ≤ 1 / (n : ℝ) * R * |ξ| ^ 3 * W := by positivity
    refine h1.trans ?_
    linarith [show 48 * (56 * R) * ((1 / 125 : ℝ) * |ξ| ^ 3) * (W / (n : ℝ)) =
      (2688 / 125 : ℝ) * (1 / (n : ℝ) * R * |ξ| ^ 3 * W) by ring,
      show 30 / (n : ℝ) * R * |ξ| ^ 3 * W = 30 * (1 / (n : ℝ) * R * |ξ| ^ 3 * W) by ring]
  have hnonneg : 0 ≤ 1 / (n : ℝ) * R * |ξ| ^ 3 * W := by positivity
  have h12 := (abs_add_le _ _).trans (add_le_add hA hB)
  have h123 := (abs_add_le _ _).trans (add_le_add h12 hC)
  have h1234 := (abs_add_le _ _).trans (add_le_add h123 hD)
  have h12345 := (abs_add_le _ _).trans (add_le_add h1234 hE)
  refine h12345.trans ?_
  linarith [show 64 / (n : ℝ) * R * |ξ| ^ 3 * W + 64 / (n : ℝ) * R * |ξ| ^ 3 * W +
      48 / (n : ℝ) * R * |ξ| ^ 3 * W + 20 / (n : ℝ) * R * |ξ| ^ 3 * W +
      30 / (n : ℝ) * R * |ξ| ^ 3 * W = 226 * (1 / (n : ℝ) * R * |ξ| ^ 3 * W) by ring,
    show 2000 / (n : ℝ) * R * |ξ| ^ 3 * W = 2000 * (1 / (n : ℝ) * R * |ξ| ^ 3 * W) by ring]

/-- Componentwise Lipschitz bound for `unpertG0` along `unpertEjection n ξ θ₀ T` (Lemma 9
). -/
theorem abs_unpertG0_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ T : ℝ)
    {u₁ u₂ : Fin 4 → ℝ} {R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ 1)
    (hu₁ : weightedStateNorm n u₁ ≤ R) (hu₂ : weightedStateNorm n u₂ ≤ R) (i : Fin 4) :
    |(unpertG0 n ξ (unpertEjection n ξ θ₀ T) u₁ -
        unpertG0 n ξ (unpertEjection n ξ θ₀ T) u₂) i| ≤
      2000 / (n : ℝ) * R * |ξ| ^ 3 * weightedStateNorm n (u₁ - u₂) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hξ3 : |ξ| ^ 3 ≤ 1 / 125 :=
    (pow_le_pow_left₀ (abs_nonneg ξ) hξ 3).trans_eq (by norm_num)
  set z₀ := unpertEjection n ξ θ₀ T
  have hz₀_0 : |z₀ 0| ≤ 1 := abs_unpertEjection_zero_le_one n ξ θ₀ T
  have hz₀_1 : |z₀ 1| ≤ 1 := abs_unpertEjection_one_le_one n ξ θ₀ T
  have hz₀_2 : |z₀ 2| ≤ 2 * (n : ℝ) := by linarith [abs_unpertEjection_two_le n ξ θ₀ T]
  have hz₀_3 : |z₀ 3| ≤ 2 * (n : ℝ) := by linarith [abs_unpertEjection_three_le n ξ θ₀ T]
  set d := u₁ - u₂
  have hd0 : |d 0| ≤ weightedStateNorm n d / (n : ℝ) := abs_zero_le_weightedStateNorm hn d
  have hd1 : |d 1| ≤ weightedStateNorm n d / (n : ℝ) := abs_one_le_weightedStateNorm hn d
  have hd2 : |d 2| ≤ weightedStateNorm n d := abs_two_le_weightedStateNorm n d
  have hd3 : |d 3| ≤ weightedStateNorm n d := abs_three_le_weightedStateNorm n d
  have hw_nonneg : 0 ≤ weightedStateNorm n d := weightedStateNorm_nonneg n d
  have hconv_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, weightedStateNorm n (u₂ + s • d) ≤ R := by
    intro s hs
    have hconv : u₂ + s • d = (1 - s) • u₂ + s • u₁ := by simp only [d]; ext k; simp; ring
    rw [hconv]
    calc weightedStateNorm n ((1 - s) • u₂ + s • u₁)
        ≤ weightedStateNorm n ((1 - s) • u₂) + weightedStateNorm n (s • u₁) :=
          weightedStateNorm_add_le n _ _
      _ = |1 - s| * weightedStateNorm n u₂ + |s| * weightedStateNorm n u₁ := by
          rw [weightedStateNorm_smul, weightedStateNorm_smul]
      _ = (1 - s) * weightedStateNorm n u₂ + s * weightedStateNorm n u₁ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
      _ ≤ (1 - s) * R + s * R := by gcongr; exacts [sub_nonneg.mpr hs.2, hs.1]
      _ = R := by ring
  fin_cases i
  · simp only [Fin.zero_eta, Pi.sub_apply, unpertG0_apply_zero, sub_self, abs_zero]; positivity
  · simp only [Fin.mk_one, Pi.sub_apply, unpertG0_apply_one, sub_self, abs_zero]; positivity
  · refine abs_unpertG0_coord_via_ftc n ξ 2 fun s hs ↦ ?_
    set w := u₂ + s • d
    have hw_norm : weightedStateNorm n w ≤ R := hconv_bound s hs
    have hw0 : |w 0| ≤ R / (n : ℝ) :=
      (abs_zero_le_weightedStateNorm hn w).trans (div_le_div_of_nonneg_right hw_norm hn_pos.le)
    have hw1 : |w 1| ≤ R / (n : ℝ) :=
      (abs_one_le_weightedStateNorm hn w).trans (div_le_div_of_nonneg_right hw_norm hn_pos.le)
    have hw3 : |w 3| ≤ R := (abs_three_le_weightedStateNorm n w).trans hw_norm
    simp only [unpertDF0_apply_two, Pi.add_apply]
    exact abs_df0_coord_diff_le hn hξ hR₀ hR₁ hz₀_0 hz₀_1 hz₀_3 hw0 hw1 hw3 hw_nonneg hd0 hd1 hd3
  · refine abs_unpertG0_coord_via_ftc n ξ 3 fun s hs ↦ ?_
    set w := u₂ + s • d
    have hw_norm : weightedStateNorm n w ≤ R := hconv_bound s hs
    have hw0 : |w 0| ≤ R / (n : ℝ) :=
      (abs_zero_le_weightedStateNorm hn w).trans (div_le_div_of_nonneg_right hw_norm hn_pos.le)
    have hw1 : |w 1| ≤ R / (n : ℝ) :=
      (abs_one_le_weightedStateNorm hn w).trans (div_le_div_of_nonneg_right hw_norm hn_pos.le)
    have hw2 : |w 2| ≤ R := (abs_two_le_weightedStateNorm n w).trans hw_norm
    simp only [unpertDF0_apply_three, Pi.add_apply]
    have hbound := abs_df0_coord_diff_le hn hξ hR₀ hR₁ hz₀_1 hz₀_0
      (v₀ := -z₀ 2) (by rwa [abs_neg]) hw1 hw0 (wv := -w 2) (by rwa [abs_neg])
      hw_nonneg hd1 hd0 (dv := -d 2) (by rwa [abs_neg])
    convert hbound using 2; ring

/-- Weighted state-norm Lipschitz bound for `unpertG0` along `unpertEjection n ξ θ₀ T` (Lemma 9
). -/
theorem weightedStateNorm_unpertG0_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5)
    (θ₀ T : ℝ) {u₁ u₂ : Fin 4 → ℝ} {R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ 1)
    (hu₁ : weightedStateNorm n u₁ ≤ R) (hu₂ : weightedStateNorm n u₂ ≤ R) :
    weightedStateNorm n (unpertG0 n ξ (unpertEjection n ξ θ₀ T) u₁ -
        unpertG0 n ξ (unpertEjection n ξ θ₀ T) u₂) ≤
      4000 / (n : ℝ) * R * |ξ| ^ 3 * weightedStateNorm n (u₁ - u₂) := by
  have h2 := abs_unpertG0_sub_le hn hξ θ₀ T hR₀ hR₁ hu₁ hu₂ 2
  have h3 := abs_unpertG0_sub_le hn hξ θ₀ T hR₀ hR₁ hu₁ hu₂ 3
  rw [weightedStateNorm_def]
  have h0 : (unpertG0 n ξ (unpertEjection n ξ θ₀ T) u₁ -
      unpertG0 n ξ (unpertEjection n ξ θ₀ T) u₂) 0 = 0 := by simp
  have h1 : (unpertG0 n ξ (unpertEjection n ξ θ₀ T) u₁ -
      unpertG0 n ξ (unpertEjection n ξ θ₀ T) u₂) 1 = 0 := by simp
  rw [h0, h1]; simp only [abs_zero, mul_zero, zero_add]
  exact (add_le_add h2 h3).trans_eq (by ring)

/-- Weighted supremum-norm Lipschitz bound for `unpertG0` on the `weightedSupNorm` ball of
radius `R ≤ 1` (Lemma 9 ). -/
theorem weightedSupNorm_unpertG0_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5)
    (θ₀ : ℝ) {T_max R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ 1) {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (hU₁_cont : ContinuousOn U₁ (Set.Icc 0 T_max)) (hU₂_cont : ContinuousOn U₂ (Set.Icc 0 T_max))
    (hU₁ : weightedSupNorm n T_max U₁ ≤ R) (hU₂ : weightedSupNorm n T_max U₂ ≤ R) :
    weightedSupNorm n T_max
        (fun T ↦ unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₁ T) -
          unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₂ T)) ≤
      4000 / (n : ℝ) * R * |ξ| ^ 3 * weightedSupNorm n T_max (U₁ - U₂) := by
  refine weightedSupNorm_le_of_forall n
    (by positivity [weightedSupNorm_nonneg n T_max (U₁ - U₂)]) _ fun T hT ↦ ?_
  have hu₁ : weightedStateNorm n (U₁ T) ≤ R :=
    (weightedStateNorm_le_weightedSupNorm n hU₁_cont hT).trans hU₁
  have hu₂ : weightedStateNorm n (U₂ T) ≤ R :=
    (weightedStateNorm_le_weightedSupNorm n hU₂_cont hT).trans hU₂
  have hdiff : weightedStateNorm n (U₁ T - U₂ T) ≤ weightedSupNorm n T_max (U₁ - U₂) :=
    weightedStateNorm_le_weightedSupNorm n (hU₁_cont.sub hU₂_cont) hT
  have hpt := weightedStateNorm_unpertG0_sub_le hn hξ θ₀ T hR₀ hR₁ hu₁ hu₂
  calc weightedStateNorm n (unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₁ T) -
          unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₂ T))
      ≤ 4000 / (n : ℝ) * R * |ξ| ^ 3 * weightedStateNorm n (U₁ T - U₂ T) := hpt
    _ ≤ 4000 / (n : ℝ) * R * |ξ| ^ 3 * weightedSupNorm n T_max (U₁ - U₂) := by gcongr

/-- Specialization of `weightedSupNorm_unpertG0_sub_le` to radius `R = 2 * M₁ * μ * ξ ^ 6`
matching Lemma 9  (`(8000 * M₁ * μ / n) * |ξ| ^ 9 * ‖U₁ - U₂‖`). -/
theorem weightedSupNorm_unpertG0_sub_le_of_ball {n : ℕ} (hn : 1 ≤ n) {μ ξ M₁ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) (hξ : |ξ| ≤ 1 / 5) (hM₁ : 0 ≤ M₁)
    (hR₁ : 2 * M₁ * μ * ξ ^ 6 ≤ 1) (θ₀ : ℝ) {T_max : ℝ} {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (hU₁_cont : ContinuousOn U₁ (Set.Icc 0 T_max)) (hU₂_cont : ContinuousOn U₂ (Set.Icc 0 T_max))
    (hU₁ : weightedSupNorm n T_max U₁ ≤ 2 * M₁ * μ * ξ ^ 6)
    (hU₂ : weightedSupNorm n T_max U₂ ≤ 2 * M₁ * μ * ξ ^ 6) :
    weightedSupNorm n T_max
        (fun T ↦ unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₁ T) -
          unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₂ T)) ≤
      8000 * M₁ * μ / (n : ℝ) * |ξ| ^ 9 * weightedSupNorm n T_max (U₁ - U₂) := by
  have hR₀ : 0 ≤ 2 * M₁ * μ * ξ ^ 6 := by positivity [hμ.1.le]
  have hle := weightedSupNorm_unpertG0_sub_le hn hξ θ₀ hR₀ hR₁ hU₁_cont hU₂_cont hU₁ hU₂
  refine hle.trans_eq ?_
  have hξ6 : ξ ^ 6 = |ξ| ^ 6 := by
    rw [show ξ ^ 6 = (ξ ^ 2) ^ 3 by ring, show |ξ| ^ 6 = (|ξ| ^ 2) ^ 3 by ring, sq_abs]
  rw [hξ6]; ring

end

end Papers.arxiv_2203_02950
