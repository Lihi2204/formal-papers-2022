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
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
public import TauCeti.Analysis.Matrix.Rpow
public import Papers.arxiv_2206_05632.PosDefNormInequalities

/-!
# Positive-Semidefinite Norm Inequalities and Concrete Matrix Witnesses

This module extends the positive-definite unitarily invariant matrix norm inequalities of
`Papers.arxiv_2206_05632.PosDefNormInequalities` to positive-semidefinite matrices via
fixed-eigenbasis perturbation `A + ((k : ℝ) + 1)⁻¹ • 1` (reusing `SpectralIntegral`), derives the
classical Section 1 inequalities of Bhatia--Davis, Hiai--Kosaki, and Drissi, and provides concrete
`2 × 2` complex positive-definite and singular positive-semidefinite joint witnesses. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2206_05632`:

* `posSemidef_heinz_le_genLogMean_integral_of_le`, `posSemidef_heinz_le_genLogMean_integral`,
  `posSemidef_genLogMean_integral_le_heinz`: positive-semidefinite Theorems 2.3 and 2.4.
* `posSemidef_heinz_sub_le_of_le`, `posSemidef_heinz_sub_le`,
  `posSemidef_heinz_sub_le_sylvester`, `posSemidef_heinz_le_heinz`: positive-semidefinite
  Heinz-difference comparison (Theorem 2.5, `0 ≤ s ≤ 1`), Corollary 2.6, and Theorem 2.2(ii).
* `posSemidef_rpow_half_le_half_heinz`, `posSemidef_heinz_add_le_sylvester`,
  `posSemidef_heinz_le_sylvester_add`, `posSemidef_rpow_half_le_logMean_integral`,
  `posSemidef_logMean_integral_le_half_sylvester_add`,
  `posSemidef_heinz_le_two_mul_logMean_integral`:
  Section 1 inequalities of Bhatia--Davis (1.1), Hiai--Kosaki (1.2), and Drissi (1.3).
* `heinz_genLogMean_norm_witness_fin_two`, `heinz_genLogMean_posSemidef_witness_fin_two`: concrete
  `2 × 2` complex positive-definite and singular positive-semidefinite witnesses across `opNorm`,
  `frobenius`, and `nuclear`.

## Source correspondence (`main.tex`, `arXiv:2206.05632v1`)

* Display (1.1), Bhatia--Davis: `posSemidef_rpow_half_le_half_heinz`,
  `posSemidef_heinz_add_le_sylvester`, `posSemidef_heinz_le_sylvester_add`.
* Display (1.2), Hiai--Kosaki: `posSemidef_rpow_half_le_logMean_integral`,
  `posSemidef_logMean_integral_le_half_sylvester_add`.
* Display (1.3), Drissi: `posSemidef_heinz_le_two_mul_logMean_integral`.
* Theorem 2.2(ii): `posSemidef_heinz_le_heinz`; Theorem 2.3:
  `posSemidef_heinz_le_genLogMean_integral_of_le`, `posSemidef_heinz_le_genLogMean_integral`;
  Theorem 2.4: `posSemidef_genLogMean_integral_le_heinz`; Theorem 2.5:
  `posSemidef_heinz_sub_le_of_le`, `posSemidef_heinz_sub_le`; Corollary 2.6:
  `posSemidef_heinz_sub_le_sylvester`.
-/

public section

namespace Papers.arxiv_2206_05632

open Filter MeasureTheory Set Matrix
open scoped ComplexOrder Interval Matrix MatrixOrder Matrix.Norms.Elementwise Topology

/-! ### 1. Positive-Semidefinite Extensions of Section 2 Inequalities -/

section PosSemidefInequalities

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Positive-semidefinite extension of the Heinz-to-generalized-logarithmic-mean norm inequality
(closed parameter range): for `hA : A.PosSemidef`, `hB : B.PosSemidef`, any `X : Matrix m n 𝕜`,
`0 ≤ s < 1 / 2`, and `|1 - 2 * t| ≤ (1 - 2 * s) / 2`, every unitarily invariant seminorm `N`
satisfies
`N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`(2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin`. -/
theorem posSemidef_heinz_le_genLogMean_integral_of_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2)
    (ht : |1 - 2 * t| ≤ (1 - 2 * s) / 2) :
    N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      (2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin := by
  have ht0 : 0 ≤ t := by
    have hle := (abs_le.mp ht).2
    linarith
  have ht1 : 0 ≤ 1 - t := by
    have hge := (abs_le.mp ht).1
    linarith
  let Ak : ℕ → Matrix m m 𝕜 := fun k ↦ A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)
  let Bk : ℕ → Matrix n n 𝕜 := fun k ↦ B + ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n 𝕜)
  have hLHS : Tendsto (fun k : ℕ ↦
      N ((Ak k) ^ (1 - t) * X * (Bk k) ^ t + (Ak k) ^ t * X * (Bk k) ^ (1 - t)).toEuclideanLin)
      atTop (𝓝 (N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin)) :=
    tendsto_unitarilyInvariantSeminorm_of_tendsto_entry N fun i j ↦
      (tendsto_perturb_sandwich_entry hA hB X ht1 ht0 i j).add
        (tendsto_perturb_sandwich_entry hA hB X ht0 ht1 i j)
  have hRHS : Tendsto (fun k : ℕ ↦
      (2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), (Ak k) ^ v * X * (Bk k) ^ (1 - v)).toEuclideanLin)
      atTop
      (𝓝 ((2 / (1 - 2 * s)) *
        N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin)) :=
    (tendsto_unitarilyInvariantSeminorm_of_tendsto_entry N fun i j ↦
      tendsto_perturb_integral_entry hA hB X hs0 hs1 i j).const_mul _
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun k ↦ by
    have hAk := posDef_add_smul_one hA ((k : ℝ) + 1)⁻¹ (by positivity)
    have hBk := posDef_add_smul_one hB ((k : ℝ) + 1)⁻¹ (by positivity)
    exact posDef_heinz_le_genLogMean_integral_of_le N hAk hBk X hs0 hs1 ht)

/-- Positive-semidefinite extension of the Heinz-to-generalized-logarithmic-mean norm inequality
(strict parameter range): for `hA : A.PosSemidef`, `hB : B.PosSemidef`, any `X : Matrix m n 𝕜`,
`0 ≤ s < 1 / 2`, and `|1 - 2 * t| < (1 - 2 * s) / 2`, every unitarily invariant seminorm `N`
satisfies
`N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`(2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin`. -/
theorem posSemidef_heinz_le_genLogMean_integral
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2)
    (ht : |1 - 2 * t| < (1 - 2 * s) / 2) :
    N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      (2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin :=
  posSemidef_heinz_le_genLogMean_integral_of_le N hA hB X hs0 hs1 ht.le

/-- Positive-semidefinite extension of the generalized-logarithmic-mean-to-Heinz norm inequality:
for `hA : A.PosSemidef`, `hB : B.PosSemidef`, any `X : Matrix m n 𝕜`, and `0 ≤ s < 1 / 2`, every
unitarily invariant seminorm `N` satisfies
`N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin ≤`
`((1 - 2 * s) / 2) * N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin`. -/
theorem posSemidef_genLogMean_integral_le_heinz
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) :
    N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin ≤
      ((1 - 2 * s) / 2) * N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin := by
  have hs1' : 0 ≤ 1 - s := by linarith
  let Ak : ℕ → Matrix m m 𝕜 := fun k ↦ A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)
  let Bk : ℕ → Matrix n n 𝕜 := fun k ↦ B + ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n 𝕜)
  have hLHS : Tendsto (fun k : ℕ ↦
      N (∫ v in s..(1 - s), (Ak k) ^ v * X * (Bk k) ^ (1 - v)).toEuclideanLin)
      atTop (𝓝 (N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin)) :=
    tendsto_unitarilyInvariantSeminorm_of_tendsto_entry N fun i j ↦
      tendsto_perturb_integral_entry hA hB X hs0 hs1 i j
  have hRHS : Tendsto (fun k : ℕ ↦
      ((1 - 2 * s) / 2) *
        N ((Ak k) ^ (1 - s) * X * (Bk k) ^ s + (Ak k) ^ s * X * (Bk k) ^ (1 - s)).toEuclideanLin)
      atTop
      (𝓝 (((1 - 2 * s) / 2) *
        N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin)) :=
    (tendsto_unitarilyInvariantSeminorm_of_tendsto_entry N fun i j ↦
      (tendsto_perturb_sandwich_entry hA hB X hs1' hs0 i j).add
        (tendsto_perturb_sandwich_entry hA hB X hs0 hs1' i j)).const_mul _
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun k ↦ by
    have hAk := posDef_add_smul_one hA ((k : ℝ) + 1)⁻¹ (by positivity)
    have hBk := posDef_add_smul_one hB ((k : ℝ) + 1)⁻¹ (by positivity)
    exact posDef_genLogMean_integral_le_heinz N hAk hBk X hs0 hs1)

/-- Positive-semidefinite extension of the Heinz-difference norm comparison (non-strict): for
`hA : A.PosSemidef`, `hB : B.PosSemidef`, any `X : Matrix m n 𝕜`, `0 ≤ s ≤ 1`,
`|1 - 2 * t| ≤ |1 - 2 * s|`, and `0 < (1 - 2 * t) * (1 - 2 * s)`, every unitarily invariant
seminorm `N` satisfies
`N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`|(1 - 2 * t) / (1 - 2 * s)| *`
`N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin`. -/
theorem posSemidef_heinz_sub_le_of_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : |1 - 2 * t| ≤ |1 - 2 * s|) (hsign : 0 < (1 - 2 * t) * (1 - 2 * s)) :
    N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      |(1 - 2 * t) / (1 - 2 * s)| *
        N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin := by
  have hs_abs : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ht_abs : |1 - 2 * t| ≤ 1 := ht.trans hs_abs
  have ht0 : 0 ≤ t := by linarith [(abs_le.mp ht_abs).2]
  have ht1 : 0 ≤ 1 - t := by linarith [(abs_le.mp ht_abs).1]
  have hs1' : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  let Ak : ℕ → Matrix m m 𝕜 := fun k ↦ A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)
  let Bk : ℕ → Matrix n n 𝕜 := fun k ↦ B + ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n 𝕜)
  have hLHS : Tendsto (fun k : ℕ ↦
      N ((Ak k) ^ (1 - t) * X * (Bk k) ^ t - (Ak k) ^ t * X * (Bk k) ^ (1 - t)).toEuclideanLin)
      atTop (𝓝 (N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin)) :=
    tendsto_unitarilyInvariantSeminorm_of_tendsto_entry N fun i j ↦
      (tendsto_perturb_sandwich_entry hA hB X ht1 ht0 i j).sub
        (tendsto_perturb_sandwich_entry hA hB X ht0 ht1 i j)
  have hRHS : Tendsto (fun k : ℕ ↦
      |(1 - 2 * t) / (1 - 2 * s)| *
        N ((Ak k) ^ (1 - s) * X * (Bk k) ^ s - (Ak k) ^ s * X * (Bk k) ^ (1 - s)).toEuclideanLin)
      atTop
      (𝓝 (|(1 - 2 * t) / (1 - 2 * s)| *
        N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin)) :=
    (tendsto_unitarilyInvariantSeminorm_of_tendsto_entry N fun i j ↦
      (tendsto_perturb_sandwich_entry hA hB X hs1' hs0 i j).sub
        (tendsto_perturb_sandwich_entry hA hB X hs0 hs1' i j)).const_mul _
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun k ↦ by
    have hAk := posDef_add_smul_one hA ((k : ℝ) + 1)⁻¹ (by positivity)
    have hBk := posDef_add_smul_one hB ((k : ℝ) + 1)⁻¹ (by positivity)
    exact posDef_heinz_sub_le_of_le N hAk hBk X ht hsign)

/-- Positive-semidefinite extension of the Heinz-difference norm comparison (strict): for
`hA : A.PosSemidef`, `hB : B.PosSemidef`, any `X : Matrix m n 𝕜`, `0 ≤ s ≤ 1`,
`|1 - 2 * t| < |1 - 2 * s|`, and `0 < (1 - 2 * t) * (1 - 2 * s)`, every unitarily invariant
seminorm `N` satisfies
`N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`|(1 - 2 * t) / (1 - 2 * s)| *`
`N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin`. -/
theorem posSemidef_heinz_sub_le
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : |1 - 2 * t| < |1 - 2 * s|) (hsign : 0 < (1 - 2 * t) * (1 - 2 * s)) :
    N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      |(1 - 2 * t) / (1 - 2 * s)| *
        N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin :=
  posSemidef_heinz_sub_le_of_le N hA hB X hs0 hs1 ht.le hsign

/-- Positive-semidefinite Bhatia--Davis Heinz-difference Sylvester norm inequality: for
`hA : A.PosSemidef`, `hB : B.PosSemidef`, any `X : Matrix m n 𝕜`, and `0 ≤ t ≤ 1`,
`N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`|1 - 2 * t| * N (A * X - X * B).toEuclideanLin`. -/
theorem posSemidef_heinz_sub_le_sylvester
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      |1 - 2 * t| * N (A * X - X * B).toEuclideanLin := by
  rcases lt_trichotomy t (1 / 2) with ht_lt | rfl | ht_gt
  · have hstep := posSemidef_heinz_sub_le_of_le N hA hB X (s := 0) (t := t) le_rfl zero_le_one
      (by rw [abs_of_pos (by linarith), abs_of_pos (by norm_num)]; linarith) (by nlinarith)
    simpa only [sub_zero, mul_zero, div_one, CFC.rpow_one A hA.nonneg,
      CFC.rpow_zero B hB.nonneg, CFC.rpow_zero A hA.nonneg, CFC.rpow_one B hB.nonneg,
      Matrix.mul_one, Matrix.one_mul] using hstep
  · have hzero : A ^ (1 - (1 / 2 : ℝ)) * X * B ^ (1 / 2 : ℝ) -
        A ^ (1 / 2 : ℝ) * X * B ^ (1 - (1 / 2 : ℝ)) = 0 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
    rw [hzero, map_zero, map_zero]
    exact mul_nonneg (abs_nonneg _) (apply_nonneg N _)
  · have hstep := posSemidef_heinz_sub_le_of_le N hA hB X (s := 1) (t := t) zero_le_one le_rfl
      (by rw [abs_of_neg (by linarith), abs_of_neg (by norm_num)]; linarith) (by nlinarith)
    have hrhs :
        A ^ (1 - (1 : ℝ)) * X * B ^ (1 : ℝ) - A ^ (1 : ℝ) * X * B ^ (1 - (1 : ℝ)) =
          -(A * X - X * B) := by
      rw [sub_self, CFC.rpow_zero A hA.nonneg, CFC.rpow_one B hB.nonneg,
        CFC.rpow_one A hA.nonneg, CFC.rpow_zero B hB.nonneg,
        Matrix.one_mul, Matrix.mul_one, neg_sub]
    have hdiv : |(1 - 2 * t) / (1 - 2 * (1 : ℝ))| = |1 - 2 * t| := by
      rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num, div_neg, div_one, abs_neg]
    rwa [hrhs, map_neg, map_neg_eq_map, hdiv] at hstep

/-- Positive-semidefinite Heinz-sum monotonicity: for `hA : A.PosSemidef`, `hB : B.PosSemidef`, any
`X : Matrix m n 𝕜`, `0 ≤ s ≤ 1`, and `|1 - 2 * t| ≤ |1 - 2 * s|`,
`N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin`. -/
theorem posSemidef_heinz_le_heinz
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : |1 - 2 * t| ≤ |1 - 2 * s|) :
    N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin := by
  have hs_abs : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ht_abs : |1 - 2 * t| ≤ 1 := ht.trans hs_abs
  have ht0 : 0 ≤ t := by linarith [(abs_le.mp ht_abs).2]
  have ht1 : 0 ≤ 1 - t := by linarith [(abs_le.mp ht_abs).1]
  have hs1' : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  let Ak : ℕ → Matrix m m 𝕜 := fun k ↦ A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)
  let Bk : ℕ → Matrix n n 𝕜 := fun k ↦ B + ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n 𝕜)
  have hLHS : Tendsto (fun k : ℕ ↦
      N ((Ak k) ^ (1 - t) * X * (Bk k) ^ t + (Ak k) ^ t * X * (Bk k) ^ (1 - t)).toEuclideanLin)
      atTop (𝓝 (N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin)) :=
    tendsto_unitarilyInvariantSeminorm_of_tendsto_entry N fun i j ↦
      (tendsto_perturb_sandwich_entry hA hB X ht1 ht0 i j).add
        (tendsto_perturb_sandwich_entry hA hB X ht0 ht1 i j)
  have hRHS : Tendsto (fun k : ℕ ↦
      N ((Ak k) ^ (1 - s) * X * (Bk k) ^ s + (Ak k) ^ s * X * (Bk k) ^ (1 - s)).toEuclideanLin)
      atTop (𝓝 (N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin)) :=
    tendsto_unitarilyInvariantSeminorm_of_tendsto_entry N fun i j ↦
      (tendsto_perturb_sandwich_entry hA hB X hs1' hs0 i j).add
        (tendsto_perturb_sandwich_entry hA hB X hs0 hs1' i j)
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun k ↦ by
    have hAk := posDef_add_smul_one hA ((k : ℝ) + 1)⁻¹ (by positivity)
    have hBk := posDef_add_smul_one hB ((k : ℝ) + 1)⁻¹ (by positivity)
    exact posDef_heinz_le_heinz N hAk hBk X ht)

end PosSemidefInequalities

/-! ### 2. Classical Section 1 Inequalities (Bhatia--Davis, Hiai--Kosaki, Drissi) -/

section ClassicalInequalities

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Bhatia--Davis (1993) geometric-Heinz norm inequality**: for `hA : A.PosSemidef`,
`hB : B.PosSemidef`, any `X : Matrix m n 𝕜`, and `0 ≤ t ≤ 1`,
`N (A ^ (1 / 2) * X * B ^ (1 / 2)).toEuclideanLin ≤`
`(1 / 2) * N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin`. -/
theorem posSemidef_rpow_half_le_half_heinz
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    N (A ^ (1 / 2 : ℝ) * X * B ^ (1 / 2 : ℝ)).toEuclideanLin ≤
      (1 / 2) * N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin := by
  have hstep := posSemidef_heinz_le_heinz N hA hB X ht0 ht1 (t := 1 / 2)
    (by rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, abs_zero]; exact abs_nonneg _)
  have htwo : A ^ (1 - (1 / 2 : ℝ)) * X * B ^ (1 / 2 : ℝ) +
      A ^ (1 / 2 : ℝ) * X * B ^ (1 - (1 / 2 : ℝ)) =
      ((2 : ℝ) : 𝕜) • (A ^ (1 / 2 : ℝ) * X * B ^ (1 / 2 : ℝ)) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, RCLike.ofReal_ofNat, ← two_smul 𝕜]
  rw [htwo, map_smul, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos two_pos] at hstep
  linarith

/-- **Bhatia--Davis (1993) Heinz-arithmetic norm inequality** (unscaled): for `hA : A.PosSemidef`,
`hB : B.PosSemidef`, any `X : Matrix m n 𝕜`, and `0 ≤ t ≤ 1`,
`N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`N (A * X + X * B).toEuclideanLin`. -/
theorem posSemidef_heinz_add_le_sylvester
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      N (A * X + X * B).toEuclideanLin := by
  have hstep := posSemidef_heinz_le_heinz N hA hB X (s := 0) le_rfl zero_le_one
    (t := t) (by rw [mul_zero, sub_zero, abs_one, abs_le]; constructor <;> linarith)
  simpa only [sub_zero, CFC.rpow_one A hA.nonneg, CFC.rpow_zero B hB.nonneg,
    CFC.rpow_zero A hA.nonneg, CFC.rpow_one B hB.nonneg, Matrix.mul_one, Matrix.one_mul] using hstep

/-- **Bhatia--Davis (1993) Heinz-arithmetic norm inequality** (half-scaled form): for
`hA : A.PosSemidef`, `hB : B.PosSemidef`, any `X : Matrix m n 𝕜`, and `0 ≤ t ≤ 1`,
`(1 / 2) * N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`(1 / 2) * N (A * X + X * B).toEuclideanLin`. -/
theorem posSemidef_heinz_le_sylvester_add
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 2) * N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      (1 / 2) * N (A * X + X * B).toEuclideanLin :=
  mul_le_mul_of_nonneg_left (posSemidef_heinz_add_le_sylvester N hA hB X ht0 ht1) (by norm_num)

/-- **Drissi (2006) Heinz-logarithmic norm inequality**: for `hA : A.PosSemidef`,
`hB : B.PosSemidef`, any `X : Matrix m n 𝕜`, and `1 / 4 ≤ t ≤ 3 / 4`,
`N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤`
`2 * N (∫ v in (0 : ℝ)..1, A ^ v * X * B ^ (1 - v)).toEuclideanLin`. -/
theorem posSemidef_heinz_le_two_mul_logMean_integral
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) {t : ℝ} (ht0 : 1 / 4 ≤ t) (ht1 : t ≤ 3 / 4) :
    N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
      2 * N (∫ v in (0 : ℝ)..1, A ^ v * X * B ^ (1 - v)).toEuclideanLin := by
  have hstep := posSemidef_heinz_le_genLogMean_integral_of_le N hA hB X
    (s := 0) (t := t) le_rfl (by norm_num)
    (by rw [mul_zero, sub_zero, abs_le]; constructor <;> linarith)
  simpa only [mul_zero, sub_zero, div_one] using hstep

/-- **Hiai--Kosaki (1999) geometric-logarithmic norm inequality**: for `hA : A.PosSemidef`,
`hB : B.PosSemidef`, and any `X : Matrix m n 𝕜`,
`N (A ^ (1 / 2) * X * B ^ (1 / 2)).toEuclideanLin ≤`
`N (∫ v in (0 : ℝ)..1, A ^ v * X * B ^ (1 - v)).toEuclideanLin`. -/
theorem posSemidef_rpow_half_le_logMean_integral
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) :
    N (A ^ (1 / 2 : ℝ) * X * B ^ (1 / 2 : ℝ)).toEuclideanLin ≤
      N (∫ v in (0 : ℝ)..1, A ^ v * X * B ^ (1 - v)).toEuclideanLin := by
  have hstep := posSemidef_heinz_le_two_mul_logMean_integral N hA hB X
    (t := 1 / 2) (by norm_num) (by norm_num)
  have htwo : A ^ (1 - (1 / 2 : ℝ)) * X * B ^ (1 / 2 : ℝ) +
      A ^ (1 / 2 : ℝ) * X * B ^ (1 - (1 / 2 : ℝ)) =
      ((2 : ℝ) : 𝕜) • (A ^ (1 / 2 : ℝ) * X * B ^ (1 / 2 : ℝ)) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, RCLike.ofReal_ofNat, ← two_smul 𝕜]
  rw [htwo, map_smul, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos two_pos] at hstep
  linarith

/-- **Hiai--Kosaki (1999) logarithmic-arithmetic norm inequality**: for `hA : A.PosSemidef`,
`hB : B.PosSemidef`, and any `X : Matrix m n 𝕜`,
`N (∫ v in (0 : ℝ)..1, A ^ v * X * B ^ (1 - v)).toEuclideanLin ≤`
`(1 / 2) * N (A * X + X * B).toEuclideanLin`. -/
theorem posSemidef_logMean_integral_le_half_sylvester_add
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m n 𝕜) :
    N (∫ v in (0 : ℝ)..1, A ^ v * X * B ^ (1 - v)).toEuclideanLin ≤
      (1 / 2) * N (A * X + X * B).toEuclideanLin := by
  have hstep := posSemidef_genLogMean_integral_le_heinz N hA hB X (s := 0) le_rfl (by norm_num)
  simpa only [mul_zero, sub_zero, CFC.rpow_one A hA.nonneg, CFC.rpow_zero B hB.nonneg,
    CFC.rpow_zero A hA.nonneg, CFC.rpow_one B hB.nonneg, Matrix.mul_one, Matrix.one_mul] using hstep

end ClassicalInequalities

/-! ### 3. Concrete Non-Commuting `2 × 2` Complex Joint Witnesses -/

section Witness

private lemma unitarilyInvariantSeminorm_pos_of_apply_zero_zero_ne
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM00 : M 0 0 ≠ 0)
    {N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))}
    (hN : N = TauCeti.UnitarilyInvariantSeminorm.opNorm ℂ _ _ ∨
      N = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ _ _ ∨
      N = TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ _ _) :
    0 < N M.toEuclideanLin := by
  let E := EuclideanSpace ℂ (Fin 2)
  have hM_ne : M ≠ 0 := fun h ↦ hM00 (congrArg (fun K ↦ K 0 0) h)
  have hT_ne : M.toEuclideanLin ≠ 0 := fun h ↦
    hM_ne (Matrix.toEuclideanLin.injective (by simpa using h))
  have hop_pos : 0 < TauCeti.UnitarilyInvariantSeminorm.opNorm ℂ E E M.toEuclideanLin := by
    rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply, norm_pos_iff]
    exact fun h ↦ hT_ne (LinearMap.toContinuousLinearMap.injective h)
  have hfrob_pos :
      0 < TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ E E M.toEuclideanLin := by
    rw [TauCeti.UnitarilyInvariantSeminorm.frobenius_apply (EuclideanSpace.basisFun (Fin 2) ℂ)]
    refine Real.sqrt_pos.mpr ?_
    rw [Fin.sum_univ_two]
    have h0 : 0 < ‖M.toEuclideanLin (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.mpr fun hzero ↦ ?_)
      have hcoord := congrArg (fun v : E ↦ v.ofLp 0) hzero
      simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
        EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, WithLp.ofLp_zero,
        Pi.zero_apply] at hcoord
      exact hM00 hcoord
    linarith [sq_nonneg ‖M.toEuclideanLin (EuclideanSpace.basisFun (Fin 2) ℂ 1)‖]
  have hnuc_pos :
      0 < TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ E E M.toEuclideanLin := by
    by_contra! hle
    have hnuc0 : TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ E E M.toEuclideanLin = 0 :=
      le_antisymm hle (apply_nonneg _ _)
    rw [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, Finsupp.sum,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ M.toEuclideanLin.singularValues_nonneg i] at hnuc0
    have hfrob0 :
        TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ E E M.toEuclideanLin = 0 := by
      rw [TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues,
        Finsupp.sum, Finset.sum_eq_zero fun i hi ↦ by rw [hnuc0 i hi, sq, mul_zero],
        Real.sqrt_zero]
    linarith
  rcases hN with rfl | rfl | rfl
  exacts [hop_pos, hfrob_pos, hnuc_pos]

/-- Concrete non-degenerate intended-domain joint witness on `Matrix (Fin 2) (Fin 2) ℂ`:
non-commuting positive-definite matrices `A = diag(2, 5)` and `B = [[3, 1], [1, 3]]`
(`A * B ≠ B * A`), non-Hermitian `X = [[1, i], [0, 0]]` (`Xᴴ ≠ X`, `A * X - X * B ≠ 0`), and
parameters `s = 1 / 6`, `t = 3 / 8` jointly satisfy all domain hypotheses and instantiate the main
positive-definite inequalities simultaneously across `opNorm`, `frobenius`, and `nuclear`. -/
theorem heinz_genLogMean_norm_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 5) else 0
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 3 else 1
    let X : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then Complex.I else if i = 0 ∧ j = 0 then 1 else 0
    let s : ℝ := 1 / 6
    let t : ℝ := 3 / 8
    let E := EuclideanSpace ℂ (Fin 2)
    A.PosDef ∧ B.PosDef ∧ A * B ≠ B * A ∧ Xᴴ ≠ X ∧ A * X - X * B ≠ 0 ∧
      0 ≤ s ∧ s < 1 / 2 ∧ |1 - 2 * t| < (1 - 2 * s) / 2 ∧
      |1 - 2 * t| < |1 - 2 * s| ∧ 0 < (1 - 2 * t) * (1 - 2 * s) ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (∀ N ∈ ({TauCeti.UnitarilyInvariantSeminorm.opNorm ℂ E E,
          TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ E E,
          TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ E E} :
          Set (TauCeti.UnitarilyInvariantSeminorm ℂ E E)),
        0 < N (A * X - X * B).toEuclideanLin ∧
        N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
          (2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin ∧
        N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin ≤
          ((1 - 2 * s) / 2) *
            N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin ∧
        N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
          |(1 - 2 * t) / (1 - 2 * s)| *
            N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin ∧
        N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
          |1 - 2 * t| * N (A * X - X * B).toEuclideanLin) := by
  intro A B X s t E
  have hA_eq : A = diagonal ![(2 : ℂ), 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A.PosDef := by
    rw [hA_eq]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hB : B.PosDef := by
    let C : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    have hBC : B = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Cᴴ * C := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply] <;> norm_num
    rw [hBC]
    exact (PosDef.one.smul two_pos).add_posSemidef (posSemidef_conjTranspose_mul_self C)
  have hAB_ne : A * B ≠ B * A := by
    intro h
    have h01 := congrArg (fun M ↦ M 0 1) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, A, B, of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte] at h01
    norm_num at h01
  have hX_ne : Xᴴ ≠ X := by
    intro h
    have h10 := congrArg (fun M ↦ (M 1 0).im) h
    simp [X] at h10
  have hcomm_00 : (A * X - X * B) 0 0 = -1 - Complex.I := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, A, B, X, of_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and]
    ring
  have hcomm_00_ne : (A * X - X * B) 0 0 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [hcomm_00] at hre
    simp at hre
  have hcomm_ne : A * X - X * B ≠ 0 := fun h ↦
    hcomm_00_ne (congrArg (fun M ↦ M 0 0) h)
  have hs0 : 0 ≤ s := by norm_num [s]
  have hs1 : s < 1 / 2 := by norm_num [s]
  have ht_gen : |1 - 2 * t| < (1 - 2 * s) / 2 := by norm_num [s, t]
  have ht_sub : |1 - 2 * t| < |1 - 2 * s| := by norm_num [s, t]
  have hsign : 0 < (1 - 2 * t) * (1 - 2 * s) := by norm_num [s, t]
  have ht0 : 0 ≤ t := by norm_num [t]
  have ht1 : t ≤ 1 := by norm_num [t]
  refine ⟨hA, hB, hAB_ne, hX_ne, hcomm_ne, hs0, hs1, ht_gen, ht_sub, hsign, ht0, ht1, ?_⟩
  intro N hN
  have hN' : N = TauCeti.UnitarilyInvariantSeminorm.opNorm ℂ E E ∨
      N = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ E E ∨
      N = TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ E E := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hN
  exact ⟨unitarilyInvariantSeminorm_pos_of_apply_zero_zero_ne hcomm_00_ne hN',
    posDef_heinz_le_genLogMean_integral N hA hB X hs0 hs1 ht_gen,
    posDef_genLogMean_integral_le_heinz N hA hB X hs0 hs1,
    posDef_heinz_sub_le N hA hB X ht_sub hsign,
    posDef_heinz_sub_le_sylvester N hA hB X ht0 ht1⟩

/-- Concrete singular positive-semidefinite witness on `Matrix (Fin 2) (Fin 2) ℂ`:
non-commuting rank-1 positive-semidefinite matrices `A = diag(2, 0)` and `B = [[1, 1], [1, 1]]`
(`¬ A.PosDef`, `¬ B.PosDef`, `A * B ≠ B * A`), non-Hermitian `X = [[1, i], [0, 0]]` (`Xᴴ ≠ X`,
`A * X - X * B ≠ 0`), and parameters `s = 1 / 6`, `t = 3 / 8` jointly satisfy all domain
hypotheses and instantiate the positive-semidefinite Section 1 and Section 2 inequalities across
`opNorm`, `frobenius`, and `nuclear`. -/
theorem heinz_genLogMean_posSemidef_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, 1]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), Complex.I; 0, 0]
    let s : ℝ := 1 / 6
    let t : ℝ := 3 / 8
    let E := EuclideanSpace ℂ (Fin 2)
    A.PosSemidef ∧ B.PosSemidef ∧ ¬ A.PosDef ∧ ¬ B.PosDef ∧
      A * B ≠ B * A ∧ Xᴴ ≠ X ∧ A * X - X * B ≠ 0 ∧
      0 ≤ s ∧ s < 1 / 2 ∧ s ≤ 1 ∧ |1 - 2 * t| < (1 - 2 * s) / 2 ∧
      |1 - 2 * t| < |1 - 2 * s| ∧ 0 < (1 - 2 * t) * (1 - 2 * s) ∧
      0 ≤ t ∧ t ≤ 1 ∧ 1 / 4 ≤ t ∧ t ≤ 3 / 4 ∧
      (∀ N ∈ ({TauCeti.UnitarilyInvariantSeminorm.opNorm ℂ E E,
          TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ E E,
          TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ E E} :
          Set (TauCeti.UnitarilyInvariantSeminorm ℂ E E)),
        0 < N (A * X - X * B).toEuclideanLin ∧
        N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
          (2 / (1 - 2 * s)) * N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin ∧
        N (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)).toEuclideanLin ≤
          ((1 - 2 * s) / 2) *
            N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin ∧
        N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
          |(1 - 2 * t) / (1 - 2 * s)| *
            N (A ^ (1 - s) * X * B ^ s - A ^ s * X * B ^ (1 - s)).toEuclideanLin ∧
        N (A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
          |1 - 2 * t| * N (A * X - X * B).toEuclideanLin ∧
        N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
          N (A ^ (1 - s) * X * B ^ s + A ^ s * X * B ^ (1 - s)).toEuclideanLin ∧
        N (A ^ (1 / 2 : ℝ) * X * B ^ (1 / 2 : ℝ)).toEuclideanLin ≤
          (1 / 2) * N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ∧
        (1 / 2) * N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
          (1 / 2) * N (A * X + X * B).toEuclideanLin ∧
        N (A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)).toEuclideanLin ≤
          2 * N (∫ v in (0 : ℝ)..1, A ^ v * X * B ^ (1 - v)).toEuclideanLin ∧
        N (A ^ (1 / 2 : ℝ) * X * B ^ (1 / 2 : ℝ)).toEuclideanLin ≤
          N (∫ v in (0 : ℝ)..1, A ^ v * X * B ^ (1 - v)).toEuclideanLin ∧
        N (∫ v in (0 : ℝ)..1, A ^ v * X * B ^ (1 - v)).toEuclideanLin ≤
          (1 / 2) * N (A * X + X * B).toEuclideanLin) := by
  intro A B X s t E
  have hA : A.PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hB : B.PosSemidef := by
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    have hBC : B = Cᴴ * C := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply]
    rw [hBC]
    exact posSemidef_conjTranspose_mul_self C
  have hA_not_pd : ¬ A.PosDef := fun hpd ↦ by
    have hv : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have hpos := hpd.re_dotProduct_pos hv
    simp [A, dotProduct, mulVec, Fin.sum_univ_two] at hpos
  have hB_not_pd : ¬ B.PosDef := fun hpd ↦ by
    have hv : (![(1 : ℂ), -1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hpos := hpd.re_dotProduct_pos hv
    simp [B, dotProduct, mulVec, Fin.sum_univ_two] at hpos
  have hAB_ne : A * B ≠ B * A := by
    intro h
    have h01 := congrArg (fun M ↦ M 0 1) h
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hX_ne : Xᴴ ≠ X := by
    intro h
    have h10 := congrArg (fun M ↦ (M 1 0).im) h
    simp [X] at h10
  have hcomm_00 : (A * X - X * B) 0 0 = 1 - Complex.I := by
    simp [A, B, X, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hcomm_00_ne : (A * X - X * B) 0 0 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [hcomm_00] at hre
    simp at hre
  have hcomm_ne : A * X - X * B ≠ 0 := fun h ↦
    hcomm_00_ne (congrArg (fun M ↦ M 0 0) h)
  have hs0 : 0 ≤ s := by norm_num [s]
  have hs1 : s < 1 / 2 := by norm_num [s]
  have hs1_le : s ≤ 1 := by norm_num [s]
  have ht_gen : |1 - 2 * t| < (1 - 2 * s) / 2 := by norm_num [s, t]
  have ht_sub : |1 - 2 * t| < |1 - 2 * s| := by norm_num [s, t]
  have hsign : 0 < (1 - 2 * t) * (1 - 2 * s) := by norm_num [s, t]
  have ht0 : 0 ≤ t := by norm_num [t]
  have ht1 : t ≤ 1 := by norm_num [t]
  have ht_dr0 : 1 / 4 ≤ t := by norm_num [t]
  have ht_dr1 : t ≤ 3 / 4 := by norm_num [t]
  refine ⟨hA, hB, hA_not_pd, hB_not_pd, hAB_ne, hX_ne, hcomm_ne,
    hs0, hs1, hs1_le, ht_gen, ht_sub, hsign, ht0, ht1, ht_dr0, ht_dr1, ?_⟩
  intro N hN
  have hN' : N = TauCeti.UnitarilyInvariantSeminorm.opNorm ℂ E E ∨
      N = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ E E ∨
      N = TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ E E := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hN
  exact ⟨unitarilyInvariantSeminorm_pos_of_apply_zero_zero_ne hcomm_00_ne hN',
    posSemidef_heinz_le_genLogMean_integral N hA hB X hs0 hs1 ht_gen,
    posSemidef_genLogMean_integral_le_heinz N hA hB X hs0 hs1,
    posSemidef_heinz_sub_le N hA hB X hs0 hs1_le ht_sub hsign,
    posSemidef_heinz_sub_le_sylvester N hA hB X ht0 ht1,
    posSemidef_heinz_le_heinz N hA hB X hs0 hs1_le ht_sub.le,
    posSemidef_rpow_half_le_half_heinz N hA hB X ht0 ht1,
    posSemidef_heinz_le_sylvester_add N hA hB X ht0 ht1,
    posSemidef_heinz_le_two_mul_logMean_integral N hA hB X ht_dr0 ht_dr1,
    posSemidef_rpow_half_le_logMean_integral N hA hB X,
    posSemidef_logMean_integral_le_half_sylvester_add N hA hB X⟩

end Witness

end Papers.arxiv_2206_05632
