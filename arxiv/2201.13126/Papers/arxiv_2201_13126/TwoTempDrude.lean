module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2201_13126.TwoTempTBA

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two-Temperature GGE Drude Weights, Second Cumulants, and Tail Sums

Formalizes the Drude weights, second cumulants, finite partial sum `A_l`, tail sum (`sum9`),
and non-i.i.d. discrepancy $D^{(1)}(a, z) \ne p(1 - p)$ in the two-temperature GGE from Appendix C
(`sec:2TGGE`) of `arXiv:2201.13126`.

## Main declarations

- `BoxBallSystem.drudeWeightTerm2T`, `BoxBallSystem.drudePolyG`, `BoxBallSystem.drudePolyH`,
  `BoxBallSystem.drudePolyA2`, `BoxBallSystem.sum_drudeWeightTerm2T`: species Drude term $W_i$,
  finite Drude sum numerator $A_l(a, z)$ (`A2`), boundary identities $A_0 = A_1 = 0$, $a = z$
  reduction, and closed-form partial sum $\sum_{i < l} W_i(a, z)$.
- `BoxBallSystem.drudeWeight1_2T`, `BoxBallSystem.hasSum_drudeWeight1_2T`,
  `BoxBallSystem.drudeWeight2T`, `BoxBallSystem.hasSum_drudeWeight2T`: closed-form and infinite-sum
  Drude weights $D^{(1)}(a, z)$ (`eq:D1_2TGGE`) and $D^{(l)}(a, z)$.
- `BoxBallSystem.cumulant2_2T`, `BoxBallSystem.hasSum_cumulant2_2T`,
  `BoxBallSystem.hasDerivAt_ballCurrent2T_betaInf`: second cumulant $c^{(l)}_2(a, z)$ (`eq:c2l`)
  and temperature derivative $-\partial_{\beta_\infty} j^{(l)}_\infty$.
- `BoxBallSystem.hasSum_tail_rho_sigma_2T`, `BoxBallSystem.ballDensity2T`,
  `BoxBallSystem.drudeWeight1_2T_ne_mul_one_sub`: tail sum (`sum9`), ball density
  $p = a / (1 + a)$, and $D^{(1)}(a, z) \ne p(1 - p)$ for $a \ne z$.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Appendix C (, lines 1610--1660): , ,
  , , ball density $p = a/(1+a)$, and non-i.i.d. discrepancy.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126
namespace BoxBallSystem

open Filter Finset
open scoped Topology

private lemma one_sub_mul_pow_pos {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) (n : ℕ) : 0 < 1 - a * z ^ n := by
  linarith [mul_le_of_le_one_right ha0 (pow_le_one₀ hz0 hz1.le : z ^ n ≤ 1)]

private lemma one_add_mul_pow_pos {a z : ℝ} (ha0 : 0 ≤ a) (hz0 : 0 ≤ z) (n : ℕ) :
    0 < 1 + a * z ^ n := by linarith [mul_nonneg ha0 (pow_nonneg hz0 n)]

private lemma one_sub_pow_succ_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    0 < 1 - z ^ (n + 1) := sub_pos.2 (pow_lt_one₀ hz0 hz1 (Nat.succ_ne_zero n))

/-! ### 4. Finite Drude Sum `A2`, Drude Weights, Second Cumulant, and Tail Sum -/

private lemma add_div_eq_div {x y w d1 d2 d3 e1 e2 e3 : ℝ}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (he3 : e3 ≠ 0)
    (h1 : d1 * e1 = d3 * e3) (h2 : d2 * e2 = d3 * e3) (hnum : x * e1 + y * e2 = w * e3) :
    x / d1 + y / d2 = w / d3 := by
  apply mul_right_cancel₀ (mul_ne_zero hd3 he3)
  have t1 : x / d1 * (d3 * e3) = x * e1 := by rw [← h1, ← mul_assoc, div_mul_cancel₀ _ hd1]
  have t2 : y / d2 * (d3 * e3) = y * e2 := by rw [← h2, ← mul_assoc, div_mul_cancel₀ _ hd2]
  have t3 : w / d3 * (d3 * e3) = w * e3 := by rw [← mul_assoc, div_mul_cancel₀ _ hd3]
  rw [add_mul, t1, t2, t3, hnum]

private lemma mul_div_eq_div {x1 x2 w d1 d2 d3 e12 e3 : ℝ}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (he3 : e3 ≠ 0)
    (hd : d1 * d2 * e12 = d3 * e3) (hnum : x1 * x2 * e12 = w * e3) :
    x1 / d1 * (x2 / d2) = w / d3 := by
  apply mul_right_cancel₀ (mul_ne_zero hd3 he3)
  have t1 : x1 / d1 * (x2 / d2) * (d3 * e3) = x1 * x2 * e12 := by
    rw [div_mul_div_comm, ← hd, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hd1 hd2)]
  have t2 : w / d3 * (d3 * e3) = w * e3 := by rw [← mul_assoc, div_mul_cancel₀ _ hd3]
  rw [t1, t2, hnum]

/-- Single-species Drude weight summand $W_i(a, z) = \rho_i \sigma_i (\rho_i + \sigma_i) v_i^2$. -/
noncomputable def drudeWeightTerm2T (a z : ℝ) (i : ℕ) : ℝ :=
  rho2T a z i * sigma2T a z i * (rho2T a z i + sigma2T a z i) * velInf2T a z i ^ 2
/-- Definitional equality for `BoxBallSystem.drudeWeightTerm2T`. -/
lemma drudeWeightTerm2T_def (a z : ℝ) (i : ℕ) :
    drudeWeightTerm2T a z i =
      rho2T a z i * sigma2T a z i * (rho2T a z i + sigma2T a z i) * velInf2T a z i ^ 2 := by rfl
@[simp, grind =] lemma drudeWeightTerm2T_zero (a z : ℝ) : drudeWeightTerm2T a z 0 = 0 := by
  simp [drudeWeightTerm2T_def]
/-- Nonnegativity $W_i(a, z) \ge 0$ for $a, z \in [0, 1)$. -/
theorem drudeWeightTerm2T_nonneg {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i : ℕ) : 0 ≤ drudeWeightTerm2T a z i := by
  rw [drudeWeightTerm2T_def]; have := rho2T_nonneg ha0 ha1 hz0 hz1 i
  have := (sigma2T_pos ha0 ha1 hz0 hz1 i).le; positivity

private noncomputable def velInf2TNum (k : ℕ) (a z : ℝ) : ℝ :=
  (1 + a) * (1 - z) * (1 + a * z ^ k) * (k : ℝ) - 2 * a * (1 + z) * (1 - z ^ k)
private lemma velInf2T_eq_div {a z : ℝ} (ha1 : a < 1) (hz1 : z < 1) {k : ℕ}
    (hak : 0 < 1 + a * z ^ k) :
    velInf2T a z k = velInf2TNum k a z / ((1 - a) * (1 - z) * (1 + a * z ^ k)) := by
  rw [velInf2T_def, velInf2TNum]; have := (sub_pos.2 ha1).ne'; have := (sub_pos.2 hz1).ne'
  have := hak.ne'; field_simp

private lemma rho2T_mul_sigma2T_mul_add_succ {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) (m : ℕ) :
    rho2T a z (m + 1) * sigma2T a z (m + 1) * (rho2T a z (m + 1) + sigma2T a z (m + 1)) =
      a * z ^ m * (1 - a) ^ 3 * (1 - z) ^ 2 * (1 + a * z ^ (m + 1)) ^ 3 /
        ((1 + a) ^ 3 * (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) *
          (1 - a * z ^ (m + 2)) ^ 2) := by
  have := add_pos_of_pos_of_nonneg one_pos ha0
  have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 m
  have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (m + 1)
  have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (m + 2)
  have hsum : rho2T a z (m + 1) + sigma2T a z (m + 1) =
      (1 - a) * (1 + a * z ^ (m + 1)) * (1 - a * z ^ (m + 1)) /
        ((1 + a) * (1 - a * z ^ m) * (1 - a * z ^ (m + 2))) := by
    rw [rho2T_succ_def, sigma2T_def]
    refine add_div_eq_div (by positivity) (by positivity) (by positivity)
      (e1 := 1) (e2 := (1 - a * z ^ m) * (1 - a * z ^ (m + 2))) (e3 := 1 - a * z ^ (m + 1))
      (by positivity) (by ring) (by ring) ?_
    rw [pow_succ z (m + 1), pow_succ z m]; ring
  rw [hsum, rho2T_succ_def, sigma2T_def, div_mul_div_comm]
  exact mul_div_eq_div (by positivity) (by positivity) (by positivity)
    (e12 := 1) (e3 := 1 - a * z ^ (m + 1)) (by positivity) (by ring) (by ring)

private lemma drudeWeightTerm2T_succ_eq {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) (m : ℕ) :
    drudeWeightTerm2T a z (m + 1) =
      a * z ^ m * (1 - a) * (1 + a * z ^ (m + 1)) * velInf2TNum (m + 1) a z ^ 2 /
        ((1 + a) ^ 3 * (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) *
          (1 - a * z ^ (m + 2)) ^ 2) := by
  have := add_pos_of_pos_of_nonneg one_pos ha0; have := sub_pos.2 ha1; have := sub_pos.2 hz1
  have := one_add_mul_pow_pos ha0 hz0 (m + 1); have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 m
  have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (m + 1)
  have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (m + 2)
  rw [drudeWeightTerm2T_def, rho2T_mul_sigma2T_mul_add_succ ha0 ha1 hz0 hz1 m,
    velInf2T_eq_div ha1 hz1 (by assumption), div_pow]
  exact mul_div_eq_div (by positivity) (by positivity) (by positivity)
    (e12 := 1) (e3 := ((1 - a) * (1 - z) * (1 + a * z ^ (m + 1))) ^ 2)
    (by positivity) (by ring) (by ring)

private lemma drudeWeightTerm2T_mul_velInf2T_succ_eq {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) (m : ℕ) :
    drudeWeightTerm2T a z (m + 1) * velInf2T a z (m + 1) =
      a * z ^ m * velInf2TNum (m + 1) a z ^ 3 /
        ((1 + a) ^ 3 * (1 - z) * (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) *
          (1 - a * z ^ (m + 2)) ^ 2) := by
  have := add_pos_of_pos_of_nonneg one_pos ha0; have := sub_pos.2 ha1; have := sub_pos.2 hz1
  have := one_add_mul_pow_pos ha0 hz0 (m + 1); have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 m
  have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (m + 1)
  have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (m + 2)
  rw [drudeWeightTerm2T_succ_eq ha0 ha1 hz0 hz1 m, velInf2T_eq_div ha1 hz1 (by assumption)]
  exact mul_div_eq_div (by positivity) (by positivity) (by positivity)
    (e12 := 1) (e3 := (1 - a) * (1 + a * z ^ (m + 1))) (by positivity) (by ring) (by ring)

/-- Auxiliary rational function $g_l(z) = \frac{z + (1 - l(1 - z))^2}{1 + z}$ in (`A2`). -/
noncomputable def drudePolyG (l : ℕ) (z : ℝ) : ℝ := (z + (1 - (l : ℝ) * (1 - z)) ^ 2) / (1 + z)
/-- Definitional equality for `BoxBallSystem.drudePolyG`. -/
lemma drudePolyG_def (l : ℕ) (z : ℝ) :
    drudePolyG l z = (z + (1 - (l : ℝ) * (1 - z)) ^ 2) / (1 + z) := by rfl

/-- Auxiliary rational function
$h_l(z) = (1 + l)^2 + l^2 z + \frac{(1 - 2 l + z)(3 + z + 2 l z)}{1 + z}$ in (`A2`). -/
noncomputable def drudePolyH (l : ℕ) (z : ℝ) : ℝ :=
  (1 + (l : ℝ)) ^ 2 + (l : ℝ) ^ 2 * z +
    (1 - 2 * (l : ℝ) + z) * (3 + z + 2 * (l : ℝ) * z) / (1 + z)
/-- Definitional equality for `BoxBallSystem.drudePolyH`. -/
lemma drudePolyH_def (l : ℕ) (z : ℝ) :
    drudePolyH l z = (1 + (l : ℝ)) ^ 2 + (l : ℝ) ^ 2 * z +
      (1 - 2 * (l : ℝ) + z) * (3 + z + 2 * (l : ℝ) * z) / (1 + z) := by rfl

/-- Numerator $A_l(a, z)$ of the finite partial sum $\sum_{i < l} W_i(a, z)$ (`A2`), using integer
powers `z ^ (n : ℤ)` so that $l = 0$ evaluates cleanly. -/
noncomputable def drudePolyA2 (l : ℕ) (a z : ℝ) : ℝ :=
  1 + 2 * a * (1 + a ^ 2) * z ^ (2 * (l : ℤ) - 1) + a ^ 4 * z ^ (4 * (l : ℤ) - 2) +
    a ^ 2 * z ^ (2 * (l : ℤ) - 2) * (1 + 8 * z + z ^ 2) -
    a * z ^ ((l : ℤ) - 1) * (2 + a ^ 3 * z ^ (2 * (l : ℤ) - 1)) * drudePolyG l z -
    z ^ (l : ℤ) * (1 + 2 * a ^ 3 * z ^ (2 * (l : ℤ) - 1)) * drudePolyG l z⁻¹ -
    a ^ 2 * z ^ ((l : ℤ) - 1) * drudePolyH l z -
    a ^ 2 * z ^ (3 * (l : ℤ) - 1) * drudePolyH l z⁻¹
/-- Definitional equality for `BoxBallSystem.drudePolyA2`. -/
lemma drudePolyA2_def (l : ℕ) (a z : ℝ) :
    drudePolyA2 l a z =
      1 + 2 * a * (1 + a ^ 2) * z ^ (2 * (l : ℤ) - 1) + a ^ 4 * z ^ (4 * (l : ℤ) - 2) +
        a ^ 2 * z ^ (2 * (l : ℤ) - 2) * (1 + 8 * z + z ^ 2) -
        a * z ^ ((l : ℤ) - 1) * (2 + a ^ 3 * z ^ (2 * (l : ℤ) - 1)) * drudePolyG l z -
        z ^ (l : ℤ) * (1 + 2 * a ^ 3 * z ^ (2 * (l : ℤ) - 1)) * drudePolyG l z⁻¹ -
        a ^ 2 * z ^ ((l : ℤ) - 1) * drudePolyH l z -
        a ^ 2 * z ^ (3 * (l : ℤ) - 1) * drudePolyH l z⁻¹ := by rfl

private lemma drudePolyG_inv (l : ℕ) {z : ℝ} (hz0 : z ≠ 0) (hz1 : 1 + z ≠ 0) :
    drudePolyG l z⁻¹ = (z + (z - (l : ℝ) * (z - 1)) ^ 2) / (z * (1 + z)) := by
  have h1 : 1 + z⁻¹ = (1 + z) / z :=
    (eq_div_iff hz0).2 (by rw [add_mul, one_mul, inv_mul_cancel₀ hz0, add_comm])
  rw [drudePolyG_def, h1, inv_eq_one_div]; field_simp

private lemma drudePolyH_inv (l : ℕ) {z : ℝ} (hz0 : z ≠ 0) (hz1 : 1 + z ≠ 0) :
    drudePolyH l z⁻¹ =
      (z * (1 + z) * (1 + (l : ℝ)) ^ 2 + (1 + z) * (l : ℝ) ^ 2 +
        ((1 - 2 * (l : ℝ)) * z + 1) * (3 * z + 1 + 2 * (l : ℝ))) / (z * (1 + z)) := by
  have h1 : 1 + z⁻¹ = (1 + z) / z :=
    (eq_div_iff hz0).2 (by rw [add_mul, one_mul, inv_mul_cancel₀ hz0, add_comm])
  rw [drudePolyH_def, h1, inv_eq_one_div]; field_simp

/-- Boundary identity $A_0(a, z) = 0$ for $z \ne 0, -1$ (line 1626). -/
theorem drudePolyA2_zero {a z : ℝ} (hz0 : z ≠ 0) (hz1 : 1 + z ≠ 0) : drudePolyA2 0 a z = 0 := by
  have hzn2 : z ^ (-2 : ℤ) = (z ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  rw [drudePolyA2_def, drudePolyG_inv 0 hz0 hz1, drudePolyH_inv 0 hz0 hz1, drudePolyG_def,
    drudePolyH_def, show ((0 : ℕ) : ℤ) = 0 from rfl, Nat.cast_zero,
    show (2 : ℤ) * 0 - 1 = -1 from rfl, show (4 : ℤ) * 0 - 2 = -2 from rfl,
    show (2 : ℤ) * 0 - 2 = -2 from rfl, show (0 : ℤ) - 1 = -1 from rfl,
    show (3 : ℤ) * 0 - 1 = -1 from rfl, zpow_zero, zpow_neg_one, hzn2]
  field_simp; ring

/-- Boundary identity $A_1(a, z) = 0$ for $z \ne 0, -1$ (line 1626). -/
theorem drudePolyA2_one {a z : ℝ} (hz0 : z ≠ 0) (hz1 : 1 + z ≠ 0) : drudePolyA2 1 a z = 0 := by
  rw [drudePolyA2_def, drudePolyG_inv 1 hz0 hz1, drudePolyH_inv 1 hz0 hz1, drudePolyG_def,
    drudePolyH_def, show ((1 : ℕ) : ℤ) = 1 from rfl, Nat.cast_one,
    show (2 : ℤ) * 1 - 1 = 1 from rfl, show (4 : ℤ) * 1 - 2 = ((2 : ℕ) : ℤ) from rfl,
    show (2 : ℤ) * 1 - 2 = 0 from rfl, show (1 : ℤ) - 1 = 0 from rfl,
    show (3 : ℤ) * 1 - 1 = ((2 : ℕ) : ℤ) from rfl, zpow_zero, zpow_one, zpow_natCast]
  field_simp; ring

private noncomputable def drudePolyA2Num (m : ℕ) (a z : ℝ) : ℝ :=
  (1 + z) * (1 + 2 * a * (1 + a ^ 2) * (z ^ m) ^ 2 * z + a ^ 4 * (z ^ m) ^ 4 * z ^ 2 +
      a ^ 2 * (z ^ m) ^ 2 * (1 + 8 * z + z ^ 2)) -
    a * z ^ m * (2 + a ^ 3 * (z ^ m) ^ 2 * z) * (z + (1 - ((m : ℝ) + 1) * (1 - z)) ^ 2) -
    z ^ m * (1 + 2 * a ^ 3 * (z ^ m) ^ 2 * z) * (z + (z - ((m : ℝ) + 1) * (z - 1)) ^ 2) -
    a ^ 2 * z ^ m * ((1 + z) * ((1 + ((m : ℝ) + 1)) ^ 2 + ((m : ℝ) + 1) ^ 2 * z) +
      (1 - 2 * ((m : ℝ) + 1) + z) * (3 + z + 2 * ((m : ℝ) + 1) * z)) -
    a ^ 2 * (z ^ m) ^ 3 * z * (z * (1 + z) * (1 + ((m : ℝ) + 1)) ^ 2 +
      (1 + z) * ((m : ℝ) + 1) ^ 2 +
      ((1 - 2 * ((m : ℝ) + 1)) * z + 1) * (3 * z + 1 + 2 * ((m : ℝ) + 1)))

private lemma drudePolyA2_succ_eq_poly (m : ℕ) {a z : ℝ} (hz0 : z ≠ 0) (hz1 : 1 + z ≠ 0) :
    drudePolyA2 (m + 1) a z = drudePolyA2Num m a z / (1 + z) := by
  rw [drudePolyA2_def, drudePolyA2Num, drudePolyG_inv (m + 1) hz0 hz1,
    drudePolyH_inv (m + 1) hz0 hz1, drudePolyG_def, drudePolyH_def]
  have h1 : z ^ (((m + 1 : ℕ) : ℤ) - 1) = z ^ m := by
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast]
  have h2 : z ^ ((m + 1 : ℕ) : ℤ) = z ^ m * z := by rw [zpow_natCast, pow_succ]
  have h3 : z ^ (2 * ((m + 1 : ℕ) : ℤ) - 1) = (z ^ m) ^ 2 * z := by
    rw [show 2 * ((m + 1 : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) by omega, zpow_natCast,
      pow_succ, pow_mul']
  have h4 : z ^ (2 * ((m + 1 : ℕ) : ℤ) - 2) = (z ^ m) ^ 2 := by
    rw [show 2 * ((m + 1 : ℕ) : ℤ) - 2 = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast, pow_mul']
  have h5 : z ^ (3 * ((m + 1 : ℕ) : ℤ) - 1) = (z ^ m) ^ 3 * z ^ 2 := by
    rw [show 3 * ((m + 1 : ℕ) : ℤ) - 1 = ((3 * m + 2 : ℕ) : ℤ) by omega, zpow_natCast,
      pow_add, pow_mul']
  have h6 : z ^ (4 * ((m + 1 : ℕ) : ℤ) - 2) = (z ^ m) ^ 4 * z ^ 2 := by
    rw [show 4 * ((m + 1 : ℕ) : ℤ) - 2 = ((4 * m + 2 : ℕ) : ℤ) by omega, zpow_natCast,
      pow_add, pow_mul']
  rw [h1, h2, h3, h4, h5, h6, Nat.cast_add, Nat.cast_one]; field_simp

/-- Single-temperature reduction of $A_l(a, z)$ at $a = z$ to the single-temperature polynomial
(`Asum`) for all $l \ge 1$ and $z \ne 0, -1$. -/
theorem drudePolyA2_self {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz0 : z ≠ 0) (hz1 : 1 + z ≠ 0) :
    drudePolyA2 l z z =
      1 + 3 * z ^ (2 * l) + 8 * z ^ (2 * l + 1) + 3 * z ^ (2 * l + 2) + z ^ (4 * l + 2) -
        ((l : ℝ) + 1) ^ 2 * (z ^ (l + 2) + z ^ (3 * l)) +
        ((l : ℝ) ^ 2 - 4) * (z ^ (l + 1) + z ^ (3 * l + 1)) +
        ((l : ℝ) - 1) * ((l : ℝ) + 3) * (z ^ l + z ^ (3 * l + 2)) -
        (l : ℝ) ^ 2 * (z ^ (l - 1) + z ^ (3 * l + 3)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [show m.succ = m + 1 from rfl, drudePolyA2_succ_eq_poly m hz0 hz1, drudePolyA2Num,
    Nat.add_sub_cancel]
  have hp : ∀ c d : ℕ, z ^ (c * (m + 1) + d) = (z ^ m) ^ c * z ^ (c + d) := fun c d ↦ by
    rw [show c * (m + 1) + d = c * m + (c + d) by ring, pow_add, pow_mul']
  have hp0 : ∀ c : ℕ, z ^ (c * (m + 1)) = (z ^ m) ^ c * z ^ c := fun c ↦ by simpa using hp c 0
  rw [hp0 2, hp 2 1, hp 2 2, hp 4 2, hp0 3, hp 3 1, hp 3 2, hp 3 3,
    show z ^ (m + 1 + 2) = z ^ m * z ^ 3 by rw [show m + 1 + 2 = m + 3 by omega, pow_add],
    show z ^ (m + 1 + 1) = z ^ m * z ^ 2 by rw [show m + 1 + 1 = m + 2 by omega, pow_add],
    pow_succ z m, Nat.cast_add, Nat.cast_one]
  exact (div_eq_iff hz1).2 (by ring)

/-- Closed-form partial Drude sum
$\sum_{i < l} W_i(a, z) = \frac{a(1 - a)(1 + z) A_l(a, z)}{(1 + a)^3 (1 - z)
(1 - a z^{l - 1})^2 (1 - a z^l)^2}$ for all $l \ge 1$ and $a, z \in (0, 1)$ (`A2`). -/
theorem sum_drudeWeightTerm2T {l : ℕ} (hl : 1 ≤ l) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) :
    ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i =
      a * (1 - a) * (1 + z) * drudePolyA2 l a z /
        ((1 + a) ^ 3 * (1 - z) * (1 - a * z ^ (l - 1)) ^ 2 * (1 - a * z ^ l) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [show m.succ = m + 1 from rfl]
  induction m with
  | zero => simp [drudePolyA2_one hz.1.ne' (by linarith [hz.1])]
  | succ m ih =>
    have := add_pos one_pos ha.1; have := sub_pos.2 hz.2
    have h1z : 1 + z ≠ 0 := (add_pos one_pos hz.1).ne'
    have := one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 m
    have := one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 (m + 1)
    have := one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 (m + 2)
    have hmul : ∀ k, a * (1 - a) * (1 + z) * (drudePolyA2Num k a z / (1 + z)) =
        a * (1 - a) * drudePolyA2Num k a z := fun k ↦ by
      rw [mul_assoc (a * (1 - a)), mul_div_cancel₀ _ h1z]
    rw [Finset.sum_range_succ, ih (Nat.succ_pos m), Nat.add_sub_cancel, Nat.add_sub_cancel,
      drudePolyA2_succ_eq_poly m hz.1.ne' h1z, drudePolyA2_succ_eq_poly (m + 1) hz.1.ne' h1z,
      hmul m, hmul (m + 1), drudeWeightTerm2T_succ_eq ha.1.le ha.2 hz.1.le hz.2 m]
    refine add_div_eq_div (by positivity) (by positivity) (by positivity)
      (e1 := (1 - a * z ^ (m + 2)) ^ 2) (e2 := (1 - z) * (1 - a * z ^ (m + 1)))
      (e3 := (1 - a * z ^ m) ^ 2) (by positivity) (by ring) (by ring) ?_
    dsimp only [drudePolyA2Num, velInf2TNum]; push_cast; rw [pow_succ z (m + 1), pow_succ z m]; ring

/-- Positive-index partial Drude sum $\sum_{i=1}^{l-1} W_i(a, z)$ (`A2`). -/
theorem sum_Ico_drudeWeightTerm2T {l : ℕ} (hl : 1 ≤ l) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) :
    ∑ i ∈ Finset.Ico 1 l, drudeWeightTerm2T a z i =
      a * (1 - a) * (1 + z) * drudePolyA2 l a z /
        ((1 + a) ^ 3 * (1 - z) * (1 - a * z ^ (l - 1)) ^ 2 * (1 - a * z ^ l) ^ 2) := by
  rw [← sum_drudeWeightTerm2T hl ha hz, show Finset.range l = insert 0 (Finset.Ico 1 l) from by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), drudeWeightTerm2T_zero, zero_add]

/-- Capacity-$1$ 2TGGE Drude weight $D^{(1)}(a, z) = \frac{a(1 - a)(1 + z)}{(1 + a)^3(1 - z)}$
(`eq:D1_2TGGE`). -/
noncomputable def drudeWeight1_2T (a z : ℝ) : ℝ :=
  a * (1 - a) * (1 + z) / ((1 + a) ^ 3 * (1 - z))
/-- Definitional equality for `BoxBallSystem.drudeWeight1_2T`. -/
lemma drudeWeight1_2T_def (a z : ℝ) :
    drudeWeight1_2T a z = a * (1 - a) * (1 + z) / ((1 + a) ^ 3 * (1 - z)) := by rfl
/-- Single-temperature reduction $D^{(1)}(z, z) = z / (1 + z)^2$ for $z \in (0, 1)$. -/
theorem drudeWeight1_2T_self {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    drudeWeight1_2T z z = z / (1 + z) ^ 2 := by
  rw [drudeWeight1_2T_def]; have := (add_pos one_pos hz.1).ne'
  have := (sub_pos.2 hz.2).ne'; field_simp

private lemma tendsto_drudePolyA2_poly {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (c0 c1 c2 : ℝ) :
    Tendsto (fun m : ℕ ↦ z ^ m * (c0 + c1 * (m : ℝ) + c2 * (m : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hp0 := tendsto_pow_atTop_nhds_zero_of_lt_one hz.1.le hz.2
  have hp1 := tendsto_self_mul_const_pow_of_lt_one hz.1.le hz.2
  have hsz1 : Real.sqrt z < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hz.2)
  have hp2 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * z ^ m) atTop (𝓝 0) := by
    have hsq := (tendsto_self_mul_const_pow_of_lt_one (Real.sqrt_nonneg z) hsz1).pow 2
    rw [zero_pow two_ne_zero] at hsq
    exact hsq.congr fun m ↦ by
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hz.1.le]
  have hs := ((hp0.const_mul c0).add (hp1.const_mul c1)).add (hp2.const_mul c2)
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hs
  exact hs.congr fun m ↦ by ring

/-- Asymptotic limit $\lim_{l \to \infty} A_l(a, z) = 1$ for $a \in \mathbb{R}$ and
$z \in (0, 1)$. -/
theorem tendsto_drudePolyA2_atTop (a : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    Tendsto (fun l ↦ drudePolyA2 (l + 1) a z) atTop (𝓝 1) := by
  have h1z : 1 + z ≠ 0 := (add_pos one_pos hz.1).ne'
  have hp0 := tendsto_pow_atTop_nhds_zero_of_lt_one hz.1.le hz.2
  have hZ2 : Tendsto (fun m : ℕ ↦ (z ^ m) ^ 2) atTop (𝓝 0) := by simpa using hp0.pow 2
  have hZ4 : Tendsto (fun m : ℕ ↦ (z ^ m) ^ 4) atTop (𝓝 0) := by simpa using hp0.pow 4
  have ht1 : Tendsto (fun m : ℕ ↦ (1 + z) * (1 + 2 * a * (1 + a ^ 2) * (z ^ m) ^ 2 * z +
      a ^ 4 * (z ^ m) ^ 4 * z ^ 2 + a ^ 2 * (z ^ m) ^ 2 * (1 + 8 * z + z ^ 2)))
      atTop (𝓝 (1 + z)) := by
    simpa using (tendsto_const_nhds (x := 1 + z)).mul ((((tendsto_const_nhds (x := (1 : ℝ))).add
      ((hZ2.const_mul (2 * a * (1 + a ^ 2))).mul_const z)).add
      ((hZ4.const_mul (a ^ 4)).mul_const (z ^ 2))).add
      ((hZ2.const_mul (a ^ 2)).mul_const (1 + 8 * z + z ^ 2)))
  have ht2 : Tendsto (fun m : ℕ ↦ a * z ^ m * (2 + a ^ 3 * (z ^ m) ^ 2 * z) *
      (z + (1 - ((m : ℝ) + 1) * (1 - z)) ^ 2)) atTop (𝓝 0) := by
    have hf : Tendsto (fun m : ℕ ↦ a * (2 + a ^ 3 * (z ^ m) ^ 2 * z)) atTop (𝓝 (a * 2)) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_const_nhds.add ((hZ2.const_mul (a ^ 3)).mul_const z))
    simpa using (hf.mul (tendsto_drudePolyA2_poly hz (z + z ^ 2) (-2 * z * (1 - z))
      ((1 - z) ^ 2))).congr fun m ↦ by ring
  have ht3 : Tendsto (fun m : ℕ ↦ z ^ m * (1 + 2 * a ^ 3 * (z ^ m) ^ 2 * z) *
      (z + (z - ((m : ℝ) + 1) * (z - 1)) ^ 2)) atTop (𝓝 0) := by
    have hf : Tendsto (fun m : ℕ ↦ 1 + 2 * a ^ 3 * (z ^ m) ^ 2 * z) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((hZ2.const_mul (2 * a ^ 3)).mul_const z)
    simpa using (hf.mul (tendsto_drudePolyA2_poly hz (z + 1) (-2 * (z - 1))
      ((z - 1) ^ 2))).congr fun m ↦ by ring
  have ht4 : Tendsto (fun m : ℕ ↦ a ^ 2 * z ^ m *
      ((1 + z) * ((1 + ((m : ℝ) + 1)) ^ 2 + ((m : ℝ) + 1) ^ 2 * z) +
        (1 - 2 * ((m : ℝ) + 1) + z) * (3 + z + 2 * ((m : ℝ) + 1) * z))) atTop (𝓝 0) := by
    simpa using ((tendsto_drudePolyA2_poly hz (4 * (1 + z) + z * (1 + z) + (z - 1) * (3 + 3 * z))
      (4 * (1 + z) + 2 * z * (1 + z) - 2 * (3 + 3 * z) + 2 * z * (z - 1))
      ((1 + z) + z * (1 + z) - 4 * z)).const_mul (a ^ 2)).congr fun m ↦ by ring
  have ht5 : Tendsto (fun m : ℕ ↦ a ^ 2 * (z ^ m) ^ 3 * z *
      (z * (1 + z) * (1 + ((m : ℝ) + 1)) ^ 2 + (1 + z) * ((m : ℝ) + 1) ^ 2 +
        ((1 - 2 * ((m : ℝ) + 1)) * z + 1) * (3 * z + 1 + 2 * ((m : ℝ) + 1)))) atTop (𝓝 0) := by
    have hf : Tendsto (fun m : ℕ ↦ a ^ 2 * (z ^ m) ^ 2 * z) atTop (𝓝 0) := by
      simpa using (hZ2.const_mul (a ^ 2)).mul_const z
    simpa using (hf.mul (tendsto_drudePolyA2_poly hz
      (4 * z * (1 + z) + (1 + z) + (1 - z) * (3 * z + 3))
      (4 * z * (1 + z) + 2 * (1 + z) - 2 * z * (3 * z + 3) + 2 * (1 - z))
      (z * (1 + z) + (1 + z) - 4 * z))).congr fun m ↦ by ring
  have hdiv : Tendsto (fun m : ℕ ↦ drudePolyA2Num m a z / (1 + z)) atTop (𝓝 1) := by
    have h := ((((ht1.sub ht2).sub ht3).sub ht4).sub ht5).div_const (1 + z)
    rwa [sub_zero, sub_zero, sub_zero, sub_zero, div_self h1z] at h
  exact hdiv.congr fun m ↦ (drudePolyA2_succ_eq_poly m hz.1.ne' h1z).symm

/-- Infinite-sum evaluation $D^{(1)}(a, z) = \sum_{i \ge 1} W_i(a, z)$ (`eq:D1_2TGGE`). -/
theorem hasSum_drudeWeight1_2T {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    HasSum (fun i ↦ drudeWeightTerm2T a z (i + 1)) (drudeWeight1_2T a z) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i ↦ drudeWeightTerm2T_nonneg ha.1.le ha.2 hz.1.le hz.2 _]
  have hp0 : Tendsto (fun m : ℕ ↦ a * z ^ m) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds (x := a)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hz.1.le hz.2)
  have hnum := (tendsto_const_nhds (x := a * (1 - a) * (1 + z))).mul
    (tendsto_drudePolyA2_atTop a hz)
  have hden := ((tendsto_const_nhds (x := (1 + a) ^ 3 * (1 - z))).mul
    ((tendsto_const_nhds (x := (1 : ℝ)).sub hp0).pow 2)).mul
    ((tendsto_const_nhds (x := (1 : ℝ)).sub (hp0.comp (tendsto_add_atTop_nat 1))).pow 2)
  have hne : (1 + a) ^ 3 * (1 - z) * (1 - (0 : ℝ)) ^ 2 * (1 - 0) ^ 2 ≠ 0 := by
    simp [(add_pos one_pos ha.1).ne', (sub_pos.2 hz.2).ne']
  have hlim : Tendsto (fun m : ℕ ↦ a * (1 - a) * (1 + z) * drudePolyA2 (m + 1) a z /
        ((1 + a) ^ 3 * (1 - z) * (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) ^ 2))
      atTop (𝓝 (drudeWeight1_2T a z)) := by
    simpa [Pi.div_def, drudeWeight1_2T_def] using hnum.div hden hne
  refine hlim.congr fun m ↦ ?_
  have hsum := sum_drudeWeightTerm2T (by omega : 1 ≤ m + 1) ha hz
  rw [Nat.add_sub_cancel] at hsum
  rw [← hsum, Finset.sum_range_succ', drudeWeightTerm2T_zero, add_zero]

private lemma hasSum_drudeWeightTerm2T_mul (l : ℕ) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) {g : ℕ → ℝ} (hg0 : g 0 = 0) (hgl : ∀ k, l ≤ k → g k = g l) :
    HasSum (fun i ↦ drudeWeightTerm2T a z (i + 1) * g (i + 1))
      ((∑ i ∈ Finset.range l, drudeWeightTerm2T a z i * g i) +
        g l * (drudeWeight1_2T a z - ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i)) := by
  have htail : HasSum (fun i ↦ drudeWeightTerm2T a z (i + l + 1))
      (drudeWeight1_2T a z - ∑ i ∈ Finset.range l, drudeWeightTerm2T a z (i + 1)) :=
    ((hasSum_nat_add_iff' l).2 (hasSum_drudeWeight1_2T ha hz)).congr_fun fun _ ↦ rfl
  have htail_g : HasSum (fun i ↦ drudeWeightTerm2T a z (i + l + 1) * g (i + l + 1))
      (g l * (drudeWeight1_2T a z - ∑ i ∈ Finset.range l, drudeWeightTerm2T a z (i + 1))) :=
    (htail.mul_left (g l)).congr_fun fun i ↦ by rw [hgl _ (by omega), mul_comm]
  have hfull := (hasSum_nat_add_iff l
    (f := fun i ↦ drudeWeightTerm2T a z (i + 1) * g (i + 1))).1 htail_g
  have hsh : ∀ f : ℕ → ℝ, f 0 = 0 →
      ∑ i ∈ Finset.range l, f (i + 1) = (∑ i ∈ Finset.range l, f i) + f l := fun f hf0 ↦ by
    rw [← add_zero (∑ i ∈ Finset.range l, f (i + 1)), ← hf0, ← Finset.sum_range_succ',
      Finset.sum_range_succ]
  have heq : g l * (drudeWeight1_2T a z - ∑ i ∈ Finset.range l, drudeWeightTerm2T a z (i + 1)) +
        ∑ i ∈ Finset.range l, drudeWeightTerm2T a z (i + 1) * g (i + 1) =
      (∑ i ∈ Finset.range l, drudeWeightTerm2T a z i * g i) +
        g l * (drudeWeight1_2T a z - ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i) := by
    rw [hsh (drudeWeightTerm2T a z) (drudeWeightTerm2T_zero a z),
      hsh (fun i ↦ drudeWeightTerm2T a z i * g i) (by simp [hg0])]; ring
  exact heq ▸ hfull

/-- General capacity-$l$ 2TGGE Drude weight $D^{(l)}(a, z)$ expressed as a finite sum
(`eq:Dl` analog in `sec:2TGGE`). -/
noncomputable def drudeWeight2T (l : ℕ) (a z : ℝ) : ℝ :=
  (∑ i ∈ Finset.range l, drudeWeightTerm2T a z i * vel2T l a z i ^ 2) +
    vel2T l a z l ^ 2 * (drudeWeight1_2T a z - ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i)
/-- Definitional equality for `BoxBallSystem.drudeWeight2T`. -/
lemma drudeWeight2T_def (l : ℕ) (a z : ℝ) :
    drudeWeight2T l a z = (∑ i ∈ Finset.range l, drudeWeightTerm2T a z i * vel2T l a z i ^ 2) +
      vel2T l a z l ^ 2 *
        (drudeWeight1_2T a z - ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i) := by rfl
/-- Capacity-$1$ specialization $D^{(1)}(a, z)$ equals `drudeWeight1_2T a z`. -/
theorem drudeWeight2T_one {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    drudeWeight2T 1 a z = drudeWeight1_2T a z := by
  simp only [drudeWeight2T_def, Finset.sum_range_one, drudeWeightTerm2T_zero, zero_mul, sub_zero,
    zero_add, vel2T_one ha.1.le ha.2 hz.1.le hz.2 le_rfl]; ring
/-- Single-temperature reduction of $D^{(l)}(a, z)$ at $a = z \in (0, 1)$ (`eq:Dl`). -/
theorem drudeWeight2T_self (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    drudeWeight2T l z z =
      (∑ i ∈ Finset.range l, rho1T z i * sigma1T z i * (rho1T z i + sigma1T z i) *
          velInf1T z i ^ 2 * vel1T l z i ^ 2) +
        vel1T l z l ^ 2 * (z / (1 + z) ^ 2 -
          ∑ i ∈ Finset.range l,
            rho1T z i * sigma1T z i * (rho1T z i + sigma1T z i) * velInf1T z i ^ 2) := by
  simp only [drudeWeight2T_def, drudeWeightTerm2T_def, rho2T_self, sigma2T_self,
    velInf2T_self, vel2T_self, drudeWeight1_2T_self hz]
/-- Equivalent factored form of $D^{(l)}(a, z)$ (`eq:Dl` variant). -/
theorem drudeWeight2T_eq_factor (l : ℕ) (a z : ℝ) :
    drudeWeight2T l a z =
      ((1 + a * z ^ l) / (1 - a * z ^ l)) ^ 2 *
        ((∑ i ∈ Finset.range l, drudeWeightTerm2T a z i *
            (velInf2T a z i ^ 2 - velInf2T a z l ^ 2)) +
          velInf2T a z l ^ 2 * drudeWeight1_2T a z) := by
  rw [drudeWeight2T_def, vel2T_def, min_self]
  have hsum : ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i * vel2T l a z i ^ 2 =
      ((1 + a * z ^ l) / (1 - a * z ^ l)) ^ 2 *
        ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i * velInf2T a z i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [vel2T_def, min_eq_left (Finset.mem_range.1 hi).le]; ring
  rw [hsum, show ∑ i ∈ Finset.range l,
      drudeWeightTerm2T a z i * (velInf2T a z i ^ 2 - velInf2T a z l ^ 2) =
      (∑ i ∈ Finset.range l, drudeWeightTerm2T a z i * velInf2T a z i ^ 2) -
        velInf2T a z l ^ 2 * ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i from by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring]; ring

/-- Infinite-sum TBA evaluation
$D^{(l)}(a, z) = \sum_{i \ge 1} \rho_i \sigma_i (\rho_i + \sigma_i) (v_i v^{(l)}_i)^2$
(`dsum` in the 2TGGE). -/
theorem hasSum_drudeWeight2T (l : ℕ) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    HasSum (fun i ↦ drudeWeightTerm2T a z (i + 1) * vel2T l a z (i + 1) ^ 2)
      (drudeWeight2T l a z) :=
  hasSum_drudeWeightTerm2T_mul l ha hz (g := fun k ↦ vel2T l a z k ^ 2) (by simp)
    fun k hk ↦ by rw [vel2T_eq_of_le hk]

/-- Two-temperature GGE second cumulant $c^{(l)}_2(a, z)$ (`eq:c2l`). -/
noncomputable def cumulant2_2T (l : ℕ) (a z : ℝ) : ℝ :=
  a * (1 - a) * (1 + z) ^ 2 * (1 - z ^ l) * (1 + a ^ 2 * z ^ l) /
      ((1 + a) ^ 3 * (1 - z) ^ 2 * (1 - a * z ^ l) ^ 2) +
    2 * a * z * (1 - z ^ l) / ((1 + a) * (1 - z) ^ 2 * (1 - a * z ^ l)) -
    a * (l : ℝ) * z ^ l / (1 - a * z ^ l) ^ 2 *
      ((l : ℝ) + 2 * (1 - a) * (1 + z) / ((1 + a) * (1 - z)))
/-- Definitional equality for `BoxBallSystem.cumulant2_2T`. -/
lemma cumulant2_2T_def (l : ℕ) (a z : ℝ) :
    cumulant2_2T l a z =
      a * (1 - a) * (1 + z) ^ 2 * (1 - z ^ l) * (1 + a ^ 2 * z ^ l) /
          ((1 + a) ^ 3 * (1 - z) ^ 2 * (1 - a * z ^ l) ^ 2) +
        2 * a * z * (1 - z ^ l) / ((1 + a) * (1 - z) ^ 2 * (1 - a * z ^ l)) -
        a * (l : ℝ) * z ^ l / (1 - a * z ^ l) ^ 2 *
          ((l : ℝ) + 2 * (1 - a) * (1 + z) / ((1 + a) * (1 - z))) := by rfl
@[simp, grind =] lemma cumulant2_2T_zero (a z : ℝ) : cumulant2_2T 0 a z = 0 := by
  simp [cumulant2_2T_def]
/-- Single-temperature reduction $c^{(l)}_2(z, z) = \frac{z}{(1 - z)^2} -
(l + 1)^2 \frac{z^{l + 1}}{(1 - z^{l + 1})^2}$ (`eq:c2b`). -/
theorem cumulant2_2T_self (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    cumulant2_2T l z z =
      z / (1 - z) ^ 2 - ((l : ℝ) + 1) ^ 2 * z ^ (l + 1) / (1 - z ^ (l + 1)) ^ 2 := by
  rw [cumulant2_2T_def, ← pow_succ' z l]; have := (sub_pos.2 hz.2).ne'
  have := (add_pos one_pos hz.1).ne'; have := (one_sub_pow_succ_pos hz.1.le hz.2 l).ne'
  field_simp; ring

private noncomputable def cumulant2Num (l : ℕ) (a z : ℝ) : ℝ :=
  a * (1 - a) * (1 + z) ^ 2 * (1 - z ^ l) * (1 + a ^ 2 * z ^ l) +
    2 * a * z * (1 - z ^ l) * (1 + a) ^ 2 * (1 - a * z ^ l) -
    a * (l : ℝ) * z ^ l * (1 + a) ^ 2 * (1 - z) *
      ((l : ℝ) * (1 + a) * (1 - z) + 2 * (1 - a) * (1 + z))

private lemma cumulant2_2T_eq_div (l : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) : cumulant2_2T l a z =
      cumulant2Num l a z / ((1 + a) ^ 3 * (1 - z) ^ 2 * (1 - a * z ^ l) ^ 2) := by
  rw [cumulant2_2T_def, cumulant2Num]; have := (add_pos_of_pos_of_nonneg one_pos ha0).ne'
  have := (sub_pos.2 hz1).ne'; have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 l).ne'; field_simp

private noncomputable def rhsMulVelNum (m : ℕ) (a z : ℝ) : ℝ :=
  cumulant2Num (m + 1) a z * (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) -
    a * velInf2TNum (m + 1) a z *
      ((1 + z) * (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) ^ 2 - drudePolyA2Num m a z)

private lemma rhs_mul_velInf2T_eq_div (m : ℕ) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) :
    (1 - a * z ^ (m + 1)) / (1 + a * z ^ (m + 1)) * cumulant2_2T (m + 1) a z -
        velInf2T a z (m + 1) *
          (drudeWeight1_2T a z - ∑ i ∈ Finset.range (m + 1), drudeWeightTerm2T a z i) =
      rhsMulVelNum m a z /
        ((1 + a) ^ 3 * (1 - z) ^ 2 * (1 + a * z ^ (m + 1)) * (1 - a * z ^ m) ^ 2 *
          (1 - a * z ^ (m + 1)) ^ 2) := by
  have := add_pos one_pos ha.1; have := sub_pos.2 ha.2; have := sub_pos.2 hz.2
  have h1z : 1 + z ≠ 0 := (add_pos one_pos hz.1).ne'
  have := one_add_mul_pow_pos ha.1.le hz.1.le (m + 1)
  have := one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 m
  have := one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 (m + 1)
  have ht1 : (1 - a * z ^ (m + 1)) / (1 + a * z ^ (m + 1)) * cumulant2_2T (m + 1) a z =
      cumulant2Num (m + 1) a z /
        ((1 + a) ^ 3 * (1 - z) ^ 2 * (1 + a * z ^ (m + 1)) * (1 - a * z ^ (m + 1))) := by
    rw [cumulant2_2T_eq_div (m + 1) ha.1.le ha.2 hz.1.le hz.2]
    exact mul_div_eq_div (by positivity) (by positivity) (by positivity)
      (e12 := 1) (e3 := 1 - a * z ^ (m + 1)) (by positivity) (by ring) (by ring)
  have hsubD : drudeWeight1_2T a z - ∑ i ∈ Finset.range (m + 1), drudeWeightTerm2T a z i =
      a * (1 - a) *
        ((1 + z) * (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) ^ 2 - drudePolyA2Num m a z) /
        ((1 + a) ^ 3 * (1 - z) * (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) ^ 2) := by
    rw [drudeWeight1_2T_def, sum_drudeWeightTerm2T (by omega : 1 ≤ m + 1) ha hz, Nat.add_sub_cancel,
      drudePolyA2_succ_eq_poly m hz.1.ne' h1z,
      show a * (1 - a) * (1 + z) * (drudePolyA2Num m a z / (1 + z)) =
        a * (1 - a) * drudePolyA2Num m a z from by
          rw [mul_assoc (a * (1 - a)), mul_div_cancel₀ _ h1z],
      sub_eq_add_neg, ← neg_div]
    exact add_div_eq_div (by positivity) (by positivity) (by positivity)
      (e1 := (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) ^ 2) (e2 := 1) (e3 := 1)
      (by positivity) (by ring) (by ring) (by ring)
  have ht2 : velInf2T a z (m + 1) *
        (drudeWeight1_2T a z - ∑ i ∈ Finset.range (m + 1), drudeWeightTerm2T a z i) =
      a * velInf2TNum (m + 1) a z *
        ((1 + z) * (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1)) ^ 2 - drudePolyA2Num m a z) /
        ((1 + a) ^ 3 * (1 - z) ^ 2 * (1 + a * z ^ (m + 1)) * (1 - a * z ^ m) ^ 2 *
          (1 - a * z ^ (m + 1)) ^ 2) := by
    rw [velInf2T_eq_div ha.2 hz.2 (by assumption), hsubD]
    exact mul_div_eq_div (by positivity) (by positivity) (by positivity)
      (e12 := 1) (e3 := 1 - a) (by positivity) (by ring) (by ring)
  rw [ht1, ht2, rhsMulVelNum, sub_eq_add_neg, ← neg_div]
  exact add_div_eq_div (by positivity) (by positivity) (by positivity)
    (e1 := (1 - a * z ^ m) ^ 2 * (1 - a * z ^ (m + 1))) (e2 := 1) (e3 := 1)
    (by positivity) (by ring) (by ring) (by ring)

private lemma sum_drudeWeightTerm2T_mul_velInf2T {l : ℕ} (hl : 1 ≤ l) {a z : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i * velInf2T a z i =
      (1 - a * z ^ l) / (1 + a * z ^ l) * cumulant2_2T l a z -
        velInf2T a z l * (drudeWeight1_2T a z - ∑ i ∈ Finset.range l, drudeWeightTerm2T a z i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [show m.succ = m + 1 from rfl]
  induction m with
  | zero =>
    rw [zero_add, Finset.sum_range_one, drudeWeightTerm2T_zero, zero_mul,
      rhs_mul_velInf2T_eq_div 0 ha hz, eq_comm, div_eq_zero_iff]
    left; dsimp only [rhsMulVelNum, cumulant2Num, velInf2TNum, drudePolyA2Num]
    push_cast; rw [pow_zero, pow_one]; ring
  | succ m ih =>
    have := add_pos one_pos ha.1; have := sub_pos.2 hz.2
    have := one_add_mul_pow_pos ha.1.le hz.1.le (m + 1)
    have := one_add_mul_pow_pos ha.1.le hz.1.le (m + 2)
    have := one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 m
    have := one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 (m + 1)
    have := one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 (m + 2)
    rw [Finset.sum_range_succ, ih (Nat.succ_pos m), rhs_mul_velInf2T_eq_div m ha hz,
      rhs_mul_velInf2T_eq_div (m + 1) ha hz,
      drudeWeightTerm2T_mul_velInf2T_succ_eq ha.1.le ha.2 hz.1.le hz.2 m]
    refine add_div_eq_div (by positivity) (by positivity) (by positivity)
      (e1 := (1 + a * z ^ (m + 2)) * (1 - a * z ^ (m + 2)) ^ 2)
      (e2 := (1 - z) * (1 + a * z ^ (m + 1)) * (1 + a * z ^ (m + 2)) * (1 - a * z ^ (m + 1)))
      (e3 := (1 + a * z ^ (m + 1)) * (1 - a * z ^ m) ^ 2)
      (by positivity) (by ring) (by ring) ?_
    dsimp only [rhsMulVelNum, cumulant2Num, velInf2TNum, drudePolyA2Num]
    push_cast; rw [pow_succ z (m + 1), pow_succ z m]; ring

/-- Infinite-sum TBA evaluation
$c^{(l)}_2(a, z) = \sum_{i \ge 1} \rho_i \sigma_i (\rho_i + \sigma_i) v_i^2 v^{(l)}_i$
(`eq:c2tba_2` in the 2TGGE, `eq:c2l`). -/
theorem hasSum_cumulant2_2T (l : ℕ) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    HasSum (fun i ↦ drudeWeightTerm2T a z (i + 1) * vel2T l a z (i + 1)) (cumulant2_2T l a z) := by
  cases l with
  | zero => simp [hasSum_zero]
  | succ m =>
    have hfull := hasSum_drudeWeightTerm2T_mul (m + 1) ha hz (g := vel2T (m + 1) a z) (by simp)
      fun k hk ↦ vel2T_eq_of_le hk a z
    have hfac : ∑ i ∈ Finset.range (m + 1), drudeWeightTerm2T a z i * vel2T (m + 1) a z i =
        (1 + a * z ^ (m + 1)) / (1 - a * z ^ (m + 1)) *
          ∑ i ∈ Finset.range (m + 1), drudeWeightTerm2T a z i * velInf2T a z i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [vel2T_def, min_eq_left (Finset.mem_range.1 hi).le]; ring
    have heq : (∑ i ∈ Finset.range (m + 1), drudeWeightTerm2T a z i * vel2T (m + 1) a z i) +
          vel2T (m + 1) a z (m + 1) *
            (drudeWeight1_2T a z - ∑ i ∈ Finset.range (m + 1), drudeWeightTerm2T a z i) =
        cumulant2_2T (m + 1) a z := by
      rw [hfac, sum_drudeWeightTerm2T_mul_velInf2T (Nat.succ_pos m) ha hz, vel2T_def, min_self]
      have := (one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 (m + 1)).ne'
      have := (one_add_mul_pow_pos ha.1.le hz.1.le (m + 1)).ne'; field_simp; ring
    exact heq ▸ hfull

/-- Derivative identity $c^{(l)}_2(a, z) = -\partial_{\beta_\infty} j^{(l)}_\infty$ along any
constant-$\beta_1$ curve $(a(\beta_\infty), e^{-\beta_\infty})$ (`eq:c2l`, line 1645). -/
theorem hasDerivAt_ballCurrent2T_along_betaInf (l : ℕ) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) {aPath : ℝ → ℝ} {a' : ℝ} (ha0 : aPath (betaInfOfAZ a z) = a)
    (hda : HasDerivAt aPath a' (betaInfOfAZ a z))
    (hbeta1 : ∀ᶠ t in 𝓝 (betaInfOfAZ a z), beta1OfAZ (aPath t) (Real.exp (-t)) = beta1OfAZ a z) :
    HasDerivAt (fun t ↦ ballCurrent2T l (aPath t) (Real.exp (-t)))
      (-cumulant2_2T l a z) (betaInfOfAZ a z) := by
  cases l with
  | zero => simpa [ballCurrent2T_zero, cumulant2_2T_zero] using hasDerivAt_const _ (0 : ℝ)
  | succ m =>
    have ha' := hasDerivAt_a_along_betaInf ha hz ha0 hda hbeta1
    have hz_eq : Real.exp (-betaInfOfAZ a z) = z := exp_neg_betaInfOfAZ hz.1
    have hdz : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-z) (betaInfOfAZ a z) := by
      simpa [hz_eq] using (hasDerivAt_id (betaInfOfAZ a z)).fun_neg.exp
    have h1pa : 1 + a ≠ 0 := (add_pos one_pos ha.1).ne'
    have h1mz : 1 - z ≠ 0 := (sub_pos.2 hz.2).ne'
    have h1azl : 1 - a * z ^ (m + 1) ≠ 0 :=
      (one_sub_mul_pow_pos ha.1.le ha.2 hz.1.le hz.2 (m + 1)).ne'
    have hdzl : HasDerivAt (fun t ↦ (Real.exp (-t)) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * z ^ m * (-z)) (betaInfOfAZ a z) := by
      simpa [hz_eq] using hdz.fun_pow (m + 1)
    have c1 := hasDerivAt_const (betaInfOfAZ a z) (1 : ℝ)
    have hnum1 := (hda.mul (c1.add hdz)).mul (c1.sub hdzl)
    have hden1 := ((c1.add hda).mul (c1.sub hdz)).mul (c1.sub (hda.mul hdzl))
    have hden1_ne : (1 + aPath (betaInfOfAZ a z)) * (1 - Real.exp (-betaInfOfAZ a z)) *
        (1 - aPath (betaInfOfAZ a z) * (Real.exp (-betaInfOfAZ a z)) ^ (m + 1)) ≠ 0 := by
      rw [ha0, hz_eq]; exact mul_ne_zero (mul_ne_zero h1pa h1mz) h1azl
    have hnum2 := (hda.const_mul ((m + 1 : ℕ) : ℝ)).mul hdzl
    have hden2 := c1.sub (hda.mul hdzl)
    have hden2_ne : 1 - aPath (betaInfOfAZ a z) * (Real.exp (-betaInfOfAZ a z)) ^ (m + 1) ≠ 0 := by
      rw [ha0, hz_eq]; exact h1azl
    have hsub := (hnum1.div hden1 hden1_ne).sub (hnum2.div hden2 hden2_ne)
    rw [show (fun t ↦ ballCurrent2T (m + 1) (aPath t) (Real.exp (-t))) = _ from
      funext fun t ↦ ballCurrent2T_def (m + 1) _ _]
    refine hsub.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [ha0, hz_eq, ha', cumulant2_2T_def]
    have hpow : z ^ (m + 1) = z ^ m * z := pow_succ z m
    rw [hpow] at h1azl ⊢; push_cast; set Z : ℝ := z ^ m; set M : ℝ := (m : ℝ); field_simp; ring

/-- Unconditional derivative identity
$c^{(l)}_2(a, z) = -\frac{\partial}{\partial \beta_\infty}
j^{(l)}_\infty(a(\beta_1, \beta_\infty), e^{-\beta_\infty})$ (`eq:c2l`, line 1645). -/
theorem hasDerivAt_ballCurrent2T_betaInf (l : ℕ) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) :
    HasDerivAt (fun bInf ↦ ballCurrent2T l (aOfBeta (beta1OfAZ a z) bInf) (Real.exp (-bInf)))
      (-cumulant2_2T l a z) (betaInfOfAZ a z) :=
  hasDerivAt_ballCurrent2T_along_betaInf l ha hz (aOfBeta_betaOfAZ ha hz)
    (hasDerivAt_aOfBeta_right ha hz)
    (Filter.eventually_of_mem (Ioi_mem_nhds
      (by rw [betaInfOfAZ_def]; exact neg_pos.2 (Real.log_neg hz.1 hz.2)))
      fun _ ht ↦ beta1OfAZ_aOfBeta _ ht)

/-- Tail sum formula
$\sum_{i \ge r} \rho_i \sigma_i (\rho_i + \sigma_i) =
\frac{a (1 - a)^3 (1 - z) z^{r - 1} (1 + a^2 z^{2 r - 1})}{(1 + a)^3 (1 - a z^{r - 1})^2
(1 - a z^r)^2}$ for $r \ge 1$ and $a, z \in [0, 1)$ (`sum9`). -/
theorem hasSum_tail_rho_sigma_2T {r : ℕ} (hr : 1 ≤ r) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k ↦ rho2T a z (r + k) * sigma2T a z (r + k) *
        (rho2T a z (r + k) + sigma2T a z (r + k)))
      (a * (1 - a) ^ 3 * (1 - z) * z ^ (r - 1) * (1 + a ^ 2 * z ^ (2 * r - 1)) /
        ((1 + a) ^ 3 * (1 - a * z ^ (r - 1)) ^ 2 * (1 - a * z ^ r) ^ 2)) := by
  let T : ℕ → ℝ := fun n ↦
    a * (1 - a) ^ 3 * (1 - z) * z ^ (n - 1) * (1 + a ^ 2 * z ^ (2 * n - 1)) /
      ((1 + a) ^ 3 * (1 - a * z ^ (n - 1)) ^ 2 * (1 - a * z ^ n) ^ 2)
  have hstep : ∀ n : ℕ, 1 ≤ n →
      rho2T a z n * sigma2T a z n * (rho2T a z n + sigma2T a z n) = T n - T (n + 1) := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [show m.succ = m + 1 from rfl, eq_sub_iff_add_eq',
      rho2T_mul_sigma2T_mul_add_succ ha0 ha1 hz0 hz1 m]; dsimp only [T]
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 2) - 1 = 2 * m + 3 by omega]
    have := add_pos_of_pos_of_nonneg one_pos ha0
    have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 m
    have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (m + 1)
    have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (m + 2)
    refine add_div_eq_div (by positivity) (by positivity) (by positivity)
      (e1 := (1 - a * z ^ m) ^ 2) (e2 := 1 - a * z ^ (m + 1)) (e3 := (1 - a * z ^ (m + 2)) ^ 2)
      (by positivity) (by ring) (by ring) ?_
    rw [show z ^ (2 * m + 1) = (z ^ m) ^ 2 * z by rw [pow_succ, pow_mul'],
      show z ^ (2 * m + 3) = (z ^ m) ^ 2 * z ^ 3 by rw [pow_add, pow_mul'],
      pow_succ z (m + 1), pow_succ z m]; ring
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, rho2T a z (r + k) * sigma2T a z (r + k) *
        (rho2T a z (r + k) + sigma2T a z (r + k)) = T r - T (r + N) := by
    intro N; induction N with | zero => simp | succ N ih =>
      rw [Finset.sum_range_succ, ih, hstep (r + N) (by omega),
        show r + (N + 1) = r + N + 1 by omega]; ring
  have hTlim : Tendsto (fun N : ℕ ↦ T (r + N)) atTop (𝓝 0) := by
    have hp_sub : Tendsto (fun N : ℕ ↦ z ^ (r + N - 1)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp
        (tendsto_add_atTop_nat (r - 1))).congr fun N ↦ by
        change z ^ (N + (r - 1)) = z ^ (r + N - 1); congr 1; omega
    have hp_2 : Tendsto (fun N : ℕ ↦ a ^ 2 * z ^ (2 * (r + N) - 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp
        (tendsto_atTop_mono (fun N : ℕ ↦ show N ≤ 2 * (r + N) - 1 by omega) tendsto_id)).const_mul
        (a ^ 2)
    have hp_r : Tendsto (fun N : ℕ ↦ a * z ^ (r + N)) atTop (𝓝 0) := by
      have hp := ((tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp
        (tendsto_add_atTop_nat r)).const_mul a
      rw [mul_zero] at hp
      exact hp.congr fun N ↦ by change a * z ^ (N + r) = a * z ^ (r + N); rw [add_comm]
    have hnum := (hp_sub.const_mul (a * (1 - a) ^ 3 * (1 - z))).mul
      (tendsto_const_nhds (x := (1 : ℝ)).add hp_2)
    have hden := ((tendsto_const_nhds (x := (1 + a) ^ 3)).mul
      ((tendsto_const_nhds (x := (1 : ℝ)).sub (by simpa using hp_sub.const_mul a)).pow 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ)).sub hp_r).pow 2)
    have hne : (1 + a) ^ 3 * (1 - (0 : ℝ)) ^ 2 * (1 - 0) ^ 2 ≠ 0 := by
      simp [(add_pos_of_pos_of_nonneg one_pos ha0).ne']
    simpa [T, Pi.div_def] using hnum.div hden hne
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
    have := rho2T_nonneg ha0 ha1 hz0 hz1 (r + k)
    have := (sigma2T_pos ha0 ha1 hz0 hz1 (r + k)).le; positivity]
  simpa [hpart] using (tendsto_const_nhds (x := T r)).sub hTlim

/-! ### 5. Ball Density $p = a / (1 + a)$ and Non-i.i.d. Discrepancy -/

/-- Ball density $p = \eta^{(1)}_\infty(a, z) = a / (1 + a)$ in the 2TGGE (line 1657). -/
noncomputable def ballDensity2T (a : ℝ) : ℝ := fugacityDensity a
/-- Definitional equality for `BoxBallSystem.ballDensity2T`. -/
lemma ballDensity2T_def (a : ℝ) : ballDensity2T a = fugacityDensity a := by rfl
/-- Explicit formula $p = a / (1 + a)$ for the 2TGGE ball density. -/
theorem ballDensity2T_eq (a : ℝ) : ballDensity2T a = a / (1 + a) := fugacityDensity_def a
/-- Limit $\lim_{j \to \infty} \eta^{(1)}_j(a, z) = p = a / (1 + a)$ for $a, z \in [0, 1)$. -/
theorem tendsto_eta2T_one_atTop {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun j ↦ eta2T 1 j a z) atTop (𝓝 (ballDensity2T a)) :=
  ballDensity2T_eq a ▸ ballCurrent2T_one ha0 ha1 hz1 ▸ tendsto_eta2T_atTop 1 ha0 ha1 hz0 hz1

/-- Exact discrepancy $D^{(1)}(a, z) - p(1 - p) = \frac{2 a (z - a)}{(1 + a)^3 (1 - z)}$ between
the 2TGGE capacity-$1$ Drude weight and the i.i.d. variance $p(1 - p)$. -/
theorem drudeWeight1_2T_sub_mul_one_sub {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    drudeWeight1_2T a z - ballDensity2T a * (1 - ballDensity2T a) =
      2 * a * (z - a) / ((1 + a) ^ 3 * (1 - z)) := by
  rw [drudeWeight1_2T_def, ballDensity2T_eq]
  have := (add_pos one_pos ha.1).ne'; have := (sub_pos.2 hz.2).ne'; field_simp; ring

/-- Non-i.i.d. signature (line 1659): for $a, z \in (0, 1)$, $D^{(1)}(a, z) = p(1 - p)$ holds if
and only if $a = z$; in particular $D^{(1)}(a, z) \ne p(1 - p)$ whenever $a \ne z$. -/
theorem drudeWeight1_2T_eq_mul_one_sub_iff {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) :
    drudeWeight1_2T a z = ballDensity2T a * (1 - ballDensity2T a) ↔ a = z := by
  rw [← sub_eq_zero, drudeWeight1_2T_sub_mul_one_sub ha hz, div_eq_zero_iff]
  have hden : (1 + a) ^ 3 * (1 - z) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (by linarith [ha.1])) (sub_pos.2 hz.2).ne'
  rw [or_iff_left hden, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero ha.1.ne'), sub_eq_zero,
    eq_comm]

/-- Non-i.i.d. discrepancy $D^{(1)}(a, z) \ne p(1 - p)$ whenever $a \ne z$ in $(0, 1)$. -/
theorem drudeWeight1_2T_ne_mul_one_sub {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hne : a ≠ z) :
    drudeWeight1_2T a z ≠ ballDensity2T a * (1 - ballDensity2T a) :=
  mt (drudeWeight1_2T_eq_mul_one_sub_iff ha hz).1 hne

end BoxBallSystem
end Papers.arxiv_2201_13126
