module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guanghua Shi, "Norm Inequalities Related to
Heinz and Logarithmic Means", arXiv:2206.05632 (v1), https://arxiv.org/abs/2206.05632. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.Matrix.Rpow
public import Papers.arxiv_2206_05632.SpectralIntegral

import PaperLib.Analysis.Matrix.UnitarilyInvariantSchur
import Papers.arxiv_2206_05632.MeanDomination

/-!
# Positive-Definite Unitarily Invariant Matrix Norm Inequalities

This module formalizes the Section 2 positive-definite unitarily invariant matrix norm inequalities
from Guanghua Shi, *"Norm Inequalities Related to Heinz and Logarithmic Means"*
(`arXiv:2206.05632v1`), over arbitrary `[RCLike 𝕜]` and rectangular matrices `X : Matrix m n 𝕜`
intertwining positive-definite matrices `A : Matrix m m 𝕜` and `B : Matrix n n 𝕜`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2206_05632`:

* `schur_multiplier_hadamard_le`: Horn--Johnson Schur multiplier bound in arbitrary unitarily
  invariant seminorms (Display (2.4)).
* `posDef_heinz_le_genLogMean_integral_of_le`, `posDef_heinz_le_genLogMean_integral`:
  Heinz-mean norm upper bound by the generalized logarithmic-mean integral (Theorem 2.3,
  Display (2.3)).
* `posDef_genLogMean_integral_le_heinz`: generalized logarithmic-mean integral norm upper bound by
  the endpoint Heinz mean (Theorem 2.4, Display (2.6)).
* `posDef_heinz_sub_le_of_le`, `posDef_heinz_sub_le`: Heinz-difference norm comparison when
  `1 - 2 * t` and `1 - 2 * s` have the same sign (Theorem 2.5, Display (2.8)).
* `posDef_heinz_sub_le_sylvester`: Bhatia--Davis Heinz-difference Sylvester commutator inequality
  for `0 ≤ t ≤ 1` (Corollary 2.6, Display (2.10)).
* `posDef_heinz_le_heinz`: monotonicity of the Heinz-sum norm with respect to `|1 - 2 * t|`
  (norm consequence of Theorem 2.2(ii)).

## Source correspondence

* `main.tex` (`arXiv:2206.05632v1`): Section 2, Display (2.4),
  Theorem 2.2(ii), Theorem 2.3 (Display (2.3)), Theorem 2.4 (Display (2.6)), Theorem 2.5
  (Display (2.8)), and Corollary 2.6 (Display (2.10)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05632

open Filter MeasureTheory Set Matrix
open scoped ComplexOrder Interval Matrix MatrixOrder Matrix.Norms.Elementwise Topology

section

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Schur multiplier bound in unitarily invariant seminorms** (Display (2.4); Horn--Johnson,
Theorems 5.5.18--5.5.19): for any positive-semidefinite matrix `P : Matrix n n 𝕜`, any matrix
`B : Matrix n n 𝕜`, and every unitarily invariant seminorm `N`,
`N (P ⊙ B).toEuclideanLin ≤`
`sSup ((fun i : n ↦ RCLike.re (P i i)) '' Set.univ) * N B.toEuclideanLin`. -/
theorem schur_multiplier_hadamard_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) (B : Matrix n n 𝕜) :
    N (P ⊙ B).toEuclideanLin ≤
      sSup ((fun i : n ↦ RCLike.re (P i i)) '' Set.univ) * N B.toEuclideanLin :=
  hP.unitarilyInvariantSeminorm_hadamard_le_sSup_re_diag_mul N B

/-- **Theorem 2.3** (Display (2.3), closed parameter range): for positive-definite matrices
`A` and `B`, any rectangular matrix `X`, `0 ≤ s < 1 / 2`, and `|1 - 2 * t| ≤ (1 - 2 * s) / 2`,
every unitarily invariant seminorm `N` satisfies
`N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`(2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin`. -/
theorem posDef_heinz_le_genLogMean_integral_of_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (X : Matrix m n 𝕜)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) (ht : |1 - 2 * t| ≤ (1 - 2 * s) / 2) :
    N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      (2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin := by
  have hs_ne : s ≠ 1 / 2 := hs1.ne
  have hβ_pos : 0 < 1 - 2 * s := by linarith
  let w : m ⊕ n → ℝ := Sum.elim hA.isHermitian.eigenvalues hB.isHermitian.eigenvalues
  have hw : ∀ k : m ⊕ n, 0 < w k := fun k ↦ by
    cases k with
    | inl i => exact hA.eigenvalues_pos i
    | inr j => exact hB.eigenvalues_pos j
  let P : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
    Matrix.of fun p q ↦
      (((2 * heinzMean t (w p) (w q)) /
        ((1 - 2 * s) * genLogMean s (w p) (w q)) : ℝ) : 𝕜)
  have hP : P.PosSemidef := posSemidef_heinzMean_div_genLogMean ⟨hs0, hs1⟩ ht hw
  have hdiag : ∀ k : m ⊕ n, RCLike.re (P k k) ≤ 2 / (1 - 2 * s) := fun k ↦ by
    simp only [P, of_apply, RCLike.ofReal_re, heinzMean_self t (hw k).le,
      genLogMean_self s (hw k), mul_div_mul_right _ _ (hw k).ne', le_rfl]
  set Y : Matrix m n 𝕜 :=
    (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * X *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let Zint : Matrix m n 𝕜 :=
    (Matrix.of fun i j ↦
      (((1 - 2 * s) * genLogMean s (hA.isHermitian.eigenvalues i)
        (hB.isHermitian.eigenvalues j) : ℝ) : 𝕜)) ⊙ Y
  let Zheinz : Matrix m n 𝕜 :=
    (Matrix.of fun i j ↦
      ((2 * heinzMean t (hA.isHermitian.eigenvalues i)
        (hB.isHermitian.eigenvalues j) : ℝ) : 𝕜)) ⊙ Y
  have hhad : P.submatrix Sum.inl Sum.inr ⊙ Zint = Zheinz := by
    ext i j
    simp only [P, Zint, Zheinz, submatrix_apply, of_apply, hadamard_apply, w, Sum.elim_inl,
      Sum.elim_inr]
    have hden_ne :
        (1 - 2 * s) * genLogMean s (hA.isHermitian.eigenvalues i)
          (hB.isHermitian.eigenvalues j) ≠ 0 :=
      mul_ne_zero hβ_pos.ne'
        (genLogMean_pos s (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)).ne'
    rw [← mul_assoc, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hden_ne]
  rw [spectral_heinz_add_eq hA.posSemidef hB.posSemidef X t,
    spectral_genLogMean_integral_eq hA.posSemidef hB.posSemidef X hs_ne,
    N.map_toEuclideanLin_unitary_mul_mul_conjTranspose Zheinz
      hA.isHermitian.eigenvectorUnitary.2 hB.isHermitian.eigenvectorUnitary.2,
    N.map_toEuclideanLin_unitary_mul_mul_conjTranspose Zint
      hA.isHermitian.eigenvectorUnitary.2 hB.isHermitian.eigenvectorUnitary.2,
    ← hhad]
  exact hP.unitarilyInvariantSeminorm_submatrix_hadamard_le_of_re_diag_le N Sum.inl Sum.inr
    (div_nonneg zero_le_two hβ_pos.le) hdiag Zint

/-- **Theorem 2.3** (Display (2.3), strict parameter range): for positive-definite matrices
`A` and `B`, any rectangular matrix `X`, `0 ≤ s < 1 / 2`, and `|1 - 2 * t| < (1 - 2 * s) / 2`,
every unitarily invariant seminorm `N` satisfies
`N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`(2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin`. -/
theorem posDef_heinz_le_genLogMean_integral
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (X : Matrix m n 𝕜)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) (ht : |1 - 2 * t| < (1 - 2 * s) / 2) :
    N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      (2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin :=
  posDef_heinz_le_genLogMean_integral_of_le N hA hB X hs0 hs1 ht.le

/-- **Theorem 2.4** (Display (2.6)): for positive-definite matrices `A` and `B`, any rectangular
matrix `X`, and `0 ≤ s < 1 / 2`, every unitarily invariant seminorm `N` satisfies
`N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin ≤`
`((1 - 2 * s) / 2) * N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin`. -/
theorem posDef_genLogMean_integral_le_heinz
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (X : Matrix m n 𝕜)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) :
    N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin ≤
      ((1 - 2 * s) / 2) * N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin := by
  have hs_ne : s ≠ 1 / 2 := hs1.ne
  let w : m ⊕ n → ℝ := Sum.elim hA.isHermitian.eigenvalues hB.isHermitian.eigenvalues
  have hw : ∀ k : m ⊕ n, 0 < w k := fun k ↦ by
    cases k with
    | inl i => exact hA.eigenvalues_pos i
    | inr j => exact hB.eigenvalues_pos j
  let P : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
    Matrix.of fun p q ↦
      ((((1 - 2 * s) * genLogMean s (w p) (w q)) /
        (2 * heinzMean s (w p) (w q)) : ℝ) : 𝕜)
  have hP : P.PosSemidef := posSemidef_genLogMean_div_heinzMean ⟨hs0, hs1⟩ hw
  have hdiag : ∀ k : m ⊕ n, RCLike.re (P k k) ≤ (1 - 2 * s) / 2 := fun k ↦ by
    simp only [P, of_apply, RCLike.ofReal_re, heinzMean_self s (hw k).le,
      genLogMean_self s (hw k), mul_div_mul_right _ _ (hw k).ne', le_rfl]
  set Y : Matrix m n 𝕜 :=
    (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * X *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let Zint : Matrix m n 𝕜 :=
    (Matrix.of fun i j ↦
      (((1 - 2 * s) * genLogMean s (hA.isHermitian.eigenvalues i)
        (hB.isHermitian.eigenvalues j) : ℝ) : 𝕜)) ⊙ Y
  let Zheinz : Matrix m n 𝕜 :=
    (Matrix.of fun i j ↦
      ((2 * heinzMean s (hA.isHermitian.eigenvalues i)
        (hB.isHermitian.eigenvalues j) : ℝ) : 𝕜)) ⊙ Y
  have hhad : P.submatrix Sum.inl Sum.inr ⊙ Zheinz = Zint := by
    ext i j
    simp only [P, Zint, Zheinz, submatrix_apply, of_apply, hadamard_apply, w, Sum.elim_inl,
      Sum.elim_inr]
    have hden_ne :
        2 * heinzMean s (hA.isHermitian.eigenvalues i) (hB.isHermitian.eigenvalues j) ≠ 0 :=
      mul_ne_zero two_ne_zero
        (heinzMean_pos s (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)).ne'
    rw [← mul_assoc, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hden_ne]
  rw [spectral_genLogMean_integral_eq hA.posSemidef hB.posSemidef X hs_ne,
    spectral_heinz_add_eq hA.posSemidef hB.posSemidef X s,
    N.map_toEuclideanLin_unitary_mul_mul_conjTranspose Zint
      hA.isHermitian.eigenvectorUnitary.2 hB.isHermitian.eigenvectorUnitary.2,
    N.map_toEuclideanLin_unitary_mul_mul_conjTranspose Zheinz
      hA.isHermitian.eigenvectorUnitary.2 hB.isHermitian.eigenvectorUnitary.2,
    ← hhad]
  exact hP.unitarilyInvariantSeminorm_submatrix_hadamard_le_of_re_diag_le N Sum.inl Sum.inr
    (by linarith) hdiag Zheinz

/-- **Theorem 2.5** (Display (2.8), non-strict comparison): for positive-definite matrices `A`
and `B`, any rectangular matrix `X`, and parameters `s, t` satisfying `|1 - 2 * t| ≤ |1 - 2 * s|`
and `0 < (1 - 2 * t) * (1 - 2 * s)`, every unitarily invariant seminorm `N` satisfies
`N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`|(1 - 2 * t) / (1 - 2 * s)| *`
`N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin`. -/
theorem posDef_heinz_sub_le_of_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (X : Matrix m n 𝕜)
    {s t : ℝ} (ht : |1 - 2 * t| ≤ |1 - 2 * s|) (hsign : 0 < (1 - 2 * t) * (1 - 2 * s)) :
    N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      |(1 - 2 * t) / (1 - 2 * s)| *
        N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin := by
  have hs_sub_ne : 1 - 2 * s ≠ 0 := right_ne_zero_of_mul hsign.ne'
  have hs_ne : s ≠ 1 / 2 := fun h ↦ hs_sub_ne (by linarith)
  let w : m ⊕ n → ℝ := Sum.elim hA.isHermitian.eigenvalues hB.isHermitian.eigenvalues
  let P : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
    Matrix.of fun p q ↦
      (sinhRatio (1 - 2 * t) (1 - 2 * s) ((Real.log (w p) - Real.log (w q)) / 2) : 𝕜)
  have hP : P.PosSemidef := posSemidef_sinhRatio_log ht hsign w
  have hdiag : ∀ k : m ⊕ n, RCLike.re (P k k) ≤ |(1 - 2 * t) / (1 - 2 * s)| := fun k ↦ by
    simp only [P, of_apply, RCLike.ofReal_re, sub_self, zero_div, sinhRatio_zero]
    exact le_abs_self _
  set Y : Matrix m n 𝕜 :=
    (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * X *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let Zt : Matrix m n 𝕜 :=
    (Matrix.of fun i j ↦
      ((hA.isHermitian.eigenvalues i ^ (1 - t) * hB.isHermitian.eigenvalues j ^ t -
        hA.isHermitian.eigenvalues i ^ t *
          hB.isHermitian.eigenvalues j ^ (1 - t) : ℝ) : 𝕜)) ⊙ Y
  let Zs : Matrix m n 𝕜 :=
    (Matrix.of fun i j ↦
      ((hA.isHermitian.eigenvalues i ^ (1 - s) * hB.isHermitian.eigenvalues j ^ s -
        hA.isHermitian.eigenvalues i ^ s *
          hB.isHermitian.eigenvalues j ^ (1 - s) : ℝ) : 𝕜)) ⊙ Y
  have hhad : P.submatrix Sum.inl Sum.inr ⊙ Zs = Zt := by
    ext i j
    simp only [P, Zt, Zs, submatrix_apply, of_apply, hadamard_apply, w, Sum.elim_inl,
      Sum.elim_inr]
    rw [← mul_assoc, ← RCLike.ofReal_mul,
      ← sub_rpow_eq_sinhRatio_mul hs_ne (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)]
  rw [spectral_heinz_sub_eq hA.posSemidef hB.posSemidef X t,
    spectral_heinz_sub_eq hA.posSemidef hB.posSemidef X s,
    N.map_toEuclideanLin_unitary_mul_mul_conjTranspose Zt
      hA.isHermitian.eigenvectorUnitary.2 hB.isHermitian.eigenvectorUnitary.2,
    N.map_toEuclideanLin_unitary_mul_mul_conjTranspose Zs
      hA.isHermitian.eigenvectorUnitary.2 hB.isHermitian.eigenvectorUnitary.2,
    ← hhad]
  exact hP.unitarilyInvariantSeminorm_submatrix_hadamard_le_of_re_diag_le N Sum.inl Sum.inr
    (abs_nonneg _) hdiag Zs

/-- **Theorem 2.5** (Display (2.8), strict comparison): for positive-definite matrices `A` and
`B`, any rectangular matrix `X`, and parameters `s, t` satisfying `|1 - 2 * t| < |1 - 2 * s|` and
`0 < (1 - 2 * t) * (1 - 2 * s)`, every unitarily invariant seminorm `N` satisfies
`N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`|(1 - 2 * t) / (1 - 2 * s)| *`
`N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin`. -/
theorem posDef_heinz_sub_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (X : Matrix m n 𝕜)
    {s t : ℝ} (ht : |1 - 2 * t| < |1 - 2 * s|) (hsign : 0 < (1 - 2 * t) * (1 - 2 * s)) :
    N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      |(1 - 2 * t) / (1 - 2 * s)| *
        N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin :=
  posDef_heinz_sub_le_of_le N hA hB X ht.le hsign

/-- **Corollary 2.6** (Display (2.10); Bhatia--Davis Heinz-difference Sylvester inequality): for
positive-definite matrices `A` and `B`, any rectangular matrix `X`, and `0 ≤ t ≤ 1`, every
unitarily invariant seminorm `N` satisfies
`N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`|1 - 2 * t| * N (A * X - X * B).toEuclideanLin`. -/
theorem posDef_heinz_sub_le_sylvester
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (X : Matrix m n 𝕜)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      |1 - 2 * t| * N (A * X - X * B).toEuclideanLin := by
  rcases lt_trichotomy t (1 / 2) with ht_lt | rfl | ht_gt
  · have hstep := posDef_heinz_sub_le_of_le N hA hB X (s := 0) (t := t)
      (by rw [abs_of_pos (by linarith), abs_of_pos (by norm_num)]; linarith)
      (by nlinarith)
    simpa only [sub_zero, mul_zero, div_one, CFC.rpow_one A hA.posSemidef.nonneg,
      CFC.rpow_zero B hB.posSemidef.nonneg, CFC.rpow_zero A hA.posSemidef.nonneg,
      CFC.rpow_one B hB.posSemidef.nonneg, Matrix.mul_one, Matrix.one_mul] using hstep
  · have hzero : A ^ (1 - (1 / 2 : ℝ)) * X * B ^ (1 / 2 : ℝ) -
        A ^ (1 / 2 : ℝ) * X * B ^ (1 - (1 / 2 : ℝ)) = 0 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
    rw [hzero, map_zero, map_zero]
    exact mul_nonneg (abs_nonneg _) (apply_nonneg N _)
  · have hstep := posDef_heinz_sub_le_of_le N hA hB X (s := 1) (t := t)
      (by rw [abs_of_neg (by linarith), abs_of_neg (by norm_num)]; linarith)
      (by nlinarith)
    have hrhs :
        A ^ (1 - (1 : ℝ)) * X * B ^ (1 : ℝ) - A ^ (1 : ℝ) * X * B ^ (1 - (1 : ℝ)) =
          -(A * X - X * B) := by
      rw [sub_self, CFC.rpow_zero A hA.posSemidef.nonneg, CFC.rpow_one B hB.posSemidef.nonneg,
        CFC.rpow_one A hA.posSemidef.nonneg, CFC.rpow_zero B hB.posSemidef.nonneg,
        Matrix.one_mul, Matrix.mul_one, neg_sub]
    have hdiv : |(1 - 2 * t) / (1 - 2 * (1 : ℝ))| = |1 - 2 * t| := by
      rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num, div_neg, div_one, abs_neg]
    rwa [hrhs, map_neg, map_neg_eq_map, hdiv] at hstep

/-- **Theorem 2.2(ii) Heinz-sum norm monotonicity**: for positive-definite matrices `A` and `B`,
any rectangular matrix `X`, and real parameters `s, t` satisfying `|1 - 2 * t| ≤ |1 - 2 * s|`,
every unitarily invariant seminorm `N` satisfies
`N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin`. -/
theorem posDef_heinz_le_heinz
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (X : Matrix m n 𝕜)
    {s t : ℝ} (ht : |1 - 2 * t| ≤ |1 - 2 * s|) :
    N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin := by
  let w : m ⊕ n → ℝ := Sum.elim hA.isHermitian.eigenvalues hB.isHermitian.eigenvalues
  have hw : ∀ k : m ⊕ n, 0 < w k := fun k ↦ by
    cases k with
    | inl i => exact hA.eigenvalues_pos i
    | inr j => exact hB.eigenvalues_pos j
  let P : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
    Matrix.of fun p q ↦ ((heinzMean t (w p) (w q) / heinzMean s (w p) (w q) : ℝ) : 𝕜)
  have hP : P.PosSemidef := posSemidef_heinzMean_div_heinzMean ht hw
  have hdiag : ∀ k : m ⊕ n, RCLike.re (P k k) ≤ 1 := fun k ↦ by
    simp only [P, of_apply, RCLike.ofReal_re, heinzMean_self _ (hw k).le,
      div_self (hw k).ne', le_rfl]
  set Y : Matrix m n 𝕜 :=
    (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * X *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let Zt : Matrix m n 𝕜 :=
    (Matrix.of fun i j ↦
      ((2 * heinzMean t (hA.isHermitian.eigenvalues i)
        (hB.isHermitian.eigenvalues j) : ℝ) : 𝕜)) ⊙ Y
  let Zs : Matrix m n 𝕜 :=
    (Matrix.of fun i j ↦
      ((2 * heinzMean s (hA.isHermitian.eigenvalues i)
        (hB.isHermitian.eigenvalues j) : ℝ) : 𝕜)) ⊙ Y
  have hhad : P.submatrix Sum.inl Sum.inr ⊙ Zs = Zt := by
    ext i j
    simp only [P, Zt, Zs, submatrix_apply, of_apply, hadamard_apply, w, Sum.elim_inl,
      Sum.elim_inr]
    have hden_ne :
        heinzMean s (hA.isHermitian.eigenvalues i) (hB.isHermitian.eigenvalues j) ≠ 0 :=
      (heinzMean_pos s (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)).ne'
    rw [← mul_assoc, ← RCLike.ofReal_mul]
    congr 2
    field_simp
  rw [spectral_heinz_add_eq hA.posSemidef hB.posSemidef X t,
    spectral_heinz_add_eq hA.posSemidef hB.posSemidef X s,
    N.map_toEuclideanLin_unitary_mul_mul_conjTranspose Zt
      hA.isHermitian.eigenvectorUnitary.2 hB.isHermitian.eigenvectorUnitary.2,
    N.map_toEuclideanLin_unitary_mul_mul_conjTranspose Zs
      hA.isHermitian.eigenvectorUnitary.2 hB.isHermitian.eigenvectorUnitary.2,
    ← hhad]
  simpa only [one_mul] using
    hP.unitarilyInvariantSeminorm_submatrix_hadamard_le_of_re_diag_le N Sum.inl Sum.inr
      zero_le_one hdiag Zs

end

end Papers.arxiv_2206_05632
