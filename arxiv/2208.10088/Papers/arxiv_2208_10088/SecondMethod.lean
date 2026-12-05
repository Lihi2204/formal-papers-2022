module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Diophantine
   Equation $n(x^4+y^4)=z^4+w^4$", arXiv:2208.10088 (v1), https://arxiv.org/abs/2208.10088.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10088.SecondMethodCurve

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# Section 3: Unconditional Theorem 2, Infinite-Order Proof, and Examples

This module completes Section 3 of Tomita and Couto (`arXiv:2208.10088v1`, lines 142–203): it
defines the rational point $P$ on `secondMethodCurve m`, records the $|m| = 1$ singularity and
$2$-torsion counterexample to the proof's claim at line 174–175, proves that $P$ has infinite
order via $3P$ and the Nagell–Lutz theorem for every odd integer $m$ with $|m| \neq 1$, proves
Theorem 2 (`theorem2_second_method`) unconditionally for all odd integers $m \in \mathbb{Z}$
(using $(k, 1, k, 1)$ when $|m| = 1$, where $(m^4 + 1)/2 = 1$), and verifies the even-$m$ scaling
remark and explicit degree-$4$ and degree-$12$ polynomial solution families.

## Main declarations

- `Papers.arxiv_2208_10088.secondMethodPoint`,
  `Papers.arxiv_2208_10088.secondMethod_errata_abs_m_eq_one`,
  `Papers.arxiv_2208_10088.secondMethodPoint_not_isOfFinAddOrder`:
  the rational point $P$ on `secondMethodCurve m`, singularity and $2$-torsion counterexamples at
  $|m| = 1$, and Nagell–Lutz infinite-order proof via $3P$ for odd $m$ with $|m| \neq 1$.
- `Papers.arxiv_2208_10088.theorem2_second_method`:
  unconditional proof of Theorem 2 for all odd integers $m \in \mathbb{Z}$.
- `Papers.arxiv_2208_10088.secondMethod_even_scaling`,
  `Papers.arxiv_2208_10088.secondMethodExampleDeg4`,
  `Papers.arxiv_2208_10088.secondMethodExampleDeg4_spec`,
  `Papers.arxiv_2208_10088.secondMethodExampleDeg12`,
  `Papers.arxiv_2208_10088.secondMethodExampleDeg12_spec`:
  even-$m$ scaling remark and degree-$4$ and degree-$12$ polynomial solution families
  (lines 180–202).

## Source correspondence

* Section 3 (`main.tex`, lines 145–178):
  Theorem 2 (`theorem2_second_method`) and elliptic-curve / Nagell–Lutz proof for odd $|m| \neq 1$.
* Section 3 (`main.tex`, line 180):
  Even-$m$ scaling remark (`secondMethod_even_scaling`).
* Section 3 (`main.tex`, lines 188–202):
  Polynomial examples (`secondMethodExampleDeg4_spec`, `secondMethodExampleDeg12_spec`).

## Formalization Notes

* Lines 162–175 assert that $E$ is an elliptic curve and $P = (2(m^4 + 2)/m^2,
  -16(-1 + m^8)/m^3)$ has infinite order for every odd integer $m$, whereas at $m = \pm 1$ one has
  $\Delta(E) = 0$, $P = (6, 0)$ is singular, and $(-10, \mp 32)$ is $2$-torsion
  (`secondMethod_errata_abs_m_eq_one`). Theorem 2 itself holds unconditionally for all odd $m$
  (`theorem2_second_method`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

/-! ### Distinguished point $P$, $|m| = 1$ counterexample, and Nagell–Lutz order -/

private lemma secondMethod_point_equation {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m : K} (hm : m ≠ 0) :
    (secondMethodCurve m).toAffine.Equation
      (2 * (m ^ 4 + 2) / m ^ 2) (-16 * (-1 + m ^ 8) / m ^ 3) := by
  have h4 : (4 : K) ≠ 0 := by
    have h := pow_ne_zero 2 h2; norm_num at h; exact h
  rw [Affine.equation_iff]
  simp only [secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₂,
    quarticWeierstrass_a₃, quarticWeierstrass_a₄, quarticWeierstrass_a₆]
  field_simp
  ring1

private lemma secondMethod_point_nonsingular {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m : K} (hm : m ≠ 0) (hm1 : m ^ 4 ≠ 1) (hm2 : m ^ 4 + 1 ≠ 0) :
    (secondMethodCurve m).toAffine.Nonsingular
      (2 * (m ^ 4 + 2) / m ^ 2) (-16 * (-1 + m ^ 8) / m ^ 3) := by
  have h4 : (4 : K) ≠ 0 := by
    have h := pow_ne_zero 2 h2; norm_num at h; exact h
  rw [Affine.nonsingular_iff, and_iff_right (secondMethod_point_equation h2 hm)]
  right
  simp only [secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₃]
  intro h0
  field_simp at h0
  have hfac : -16 * (m ^ 4 - 1) * (m ^ 4 + 1) = 0 := by
    linear_combination h0
  have hneg16 : (-16 : K) ≠ 0 := by
    have h16 : (16 : K) ≠ 0 := by
      have h := pow_ne_zero 4 h2; norm_num at h; exact h
    exact neg_ne_zero.mpr h16
  exact mul_ne_zero (mul_ne_zero hneg16 (sub_ne_zero.mpr hm1)) hm2 hfac

/-- The distinguished rational point $P = \bigl(\frac{2(m^4 + 2)}{m^2},
\frac{-16(-1 + m^8)}{m^3}\bigr)$ on `secondMethodCurve m` for $m \neq 0$,
$m^4 \neq 1$, $m^4 + 1 \neq 0$ in characteristic $\neq 2$. -/
def secondMethodPoint {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m : K} (hm : m ≠ 0) (hm1 : m ^ 4 ≠ 1) (hm2 : m ^ 4 + 1 ≠ 0) :
    (secondMethodCurve m).toAffine.Point :=
  Affine.Point.some _ _ (secondMethod_point_nonsingular h2 hm hm1 hm2)

/-- Counterexample at $|m| = 1$: for $m = 1$ and $m = -1$, $m$ is odd, yet
`secondMethodCurve m` has discriminant $\Delta = 0$ (not elliptic), the formula
$(2(m^4 + 2)/m^2, -16(-1 + m^8)/m^3) = (6, 0)$ is a singular point on the curve, and the
nonsingular point $P = (-10, \mp 32)$ satisfies $2P = \mathcal{O}$ (`IsOfFinAddOrder P`). -/
theorem secondMethod_errata_abs_m_eq_one :
    ∀ m ∈ ({(1 : ℤ), (-1 : ℤ)} : Set ℤ),
      Odd m ∧ (secondMethodCurve (m : ℚ)).Δ = 0 ∧ ¬ (secondMethodCurve (m : ℚ)).IsElliptic ∧
        ¬ (secondMethodCurve (m : ℚ)).toAffine.Nonsingular 6 0 ∧
        ∃ (x y : ℚ) (hns : (secondMethodCurve (m : ℚ)).toAffine.Nonsingular x y),
          (2 : ℕ) • Affine.Point.some x y hns = 0 ∧
            IsOfFinAddOrder (Affine.Point.some x y hns) := by
  intro m hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl
  · refine ⟨⟨0, by ring1⟩, ?_, ?_, ?_, ?_⟩
    · rw [secondMethod_Δ two_ne_zero (by norm_num)]; norm_num
    · rw [WeierstrassCurve.isElliptic_iff, secondMethod_Δ two_ne_zero (by norm_num)]
      norm_num
    · simp only [Affine.nonsingular_iff, Affine.equation_iff, secondMethodCurve_def,
        quarticWeierstrass_a₁, quarticWeierstrass_a₂, quarticWeierstrass_a₃,
        quarticWeierstrass_a₄, quarticWeierstrass_a₆]
      norm_num
    · have hns : (secondMethodCurve (1 : ℚ)).toAffine.Nonsingular (-10) (-32) := by
        simp only [Affine.nonsingular_iff, Affine.equation_iff, secondMethodCurve_def,
          quarticWeierstrass_a₁, quarticWeierstrass_a₂, quarticWeierstrass_a₃,
          quarticWeierstrass_a₄, quarticWeierstrass_a₆]
        norm_num
      refine ⟨-10, -32, hns, ?_, ?_⟩
      · rw [two_nsmul]
        refine Affine.Point.add_self_of_Y_eq ?_
        simp only [Affine.negY, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₃]
        norm_num
      · rw [isOfFinAddOrder_iff_nsmul_eq_zero]
        refine ⟨2, by norm_num, ?_⟩
        rw [two_nsmul]
        refine Affine.Point.add_self_of_Y_eq ?_
        simp only [Affine.negY, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₃]
        norm_num
  · refine ⟨⟨-1, by ring1⟩, ?_, ?_, ?_, ?_⟩
    · rw [secondMethod_Δ two_ne_zero (by norm_num)]; norm_num
    · rw [WeierstrassCurve.isElliptic_iff, secondMethod_Δ two_ne_zero (by norm_num)]
      norm_num
    · simp only [Affine.nonsingular_iff, Affine.equation_iff, secondMethodCurve_def,
        quarticWeierstrass_a₁, quarticWeierstrass_a₂, quarticWeierstrass_a₃,
        quarticWeierstrass_a₄, quarticWeierstrass_a₆]
      norm_num
    · have hns : (secondMethodCurve ((-1 : ℤ) : ℚ)).toAffine.Nonsingular (-10) 32 := by
        simp only [Affine.nonsingular_iff, Affine.equation_iff, secondMethodCurve_def,
          quarticWeierstrass_a₁, quarticWeierstrass_a₂, quarticWeierstrass_a₃,
          quarticWeierstrass_a₄, quarticWeierstrass_a₆]
        norm_num
      refine ⟨-10, 32, hns, ?_, ?_⟩
      · rw [two_nsmul]
        refine Affine.Point.add_self_of_Y_eq ?_
        simp only [Affine.negY, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₃]
        norm_num
      · rw [isOfFinAddOrder_iff_nsmul_eq_zero]
        refine ⟨2, by norm_num, ?_⟩
        rw [two_nsmul]
        refine Affine.Point.add_self_of_Y_eq ?_
        simp only [Affine.negY, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₃]
        norm_num

private def secondMethodIntCurve (m : ℤ) : WeierstrassCurve ℤ where
  a₁ := -4
  a₂ := -2 * (m ^ 4 + 2)
  a₃ := 8 * m ^ 4 + 16 * m ^ 8
  a₄ := -20 * m ^ 8 - 16 * m ^ 12
  a₆ := 104 * m ^ 12 + 32 * m ^ 16 + 80 * m ^ 8

private lemma secondMethodIntCurve_scale {m : ℤ} (hm0 : m ≠ 0) :
    VariableChange.mk (Units.mk0 (m : ℚ) (Int.cast_ne_zero.mpr hm0)) 0 0 0 •
      ((secondMethodIntCurve m).baseChange ℚ) = secondMethodCurve (m : ℚ) := by
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  ext <;> simp [HSMul.hSMul, SMul.smul, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    secondMethodIntCurve, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₂,
    quarticWeierstrass_a₃, quarticWeierstrass_a₄, quarticWeierstrass_a₆]
  · field_simp
  · field_simp; ring1
  · field_simp; ring1
  · field_simp; ring1
  · field_simp; ring1

private lemma odd_m4_ne_one {m : ℤ} (hm1 : m.natAbs ≠ 1) : (m : ℚ) ^ 4 ≠ 1 := by
  intro h0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination h0 : ((m : ℚ) ^ 2) ^ 2 = 1 ^ 2) with
    h2 | h2
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination h2 : (m : ℚ) ^ 2 = 1 ^ 2) with
      h1 | h1
    · exact hm1 (by
        have : m = 1 := by exact_mod_cast h1
        simp [this])
    · exact hm1 (by
        have : m = -1 := by exact_mod_cast h1
        simp [this])
  · have hnonneg : 0 ≤ (m : ℚ) ^ 2 := sq_nonneg _
    linarith

private lemma rat_m4_add_one_ne_zero (m : ℤ) : (m : ℚ) ^ 4 + 1 ≠ 0 := by
  have hnonneg : 0 ≤ (m : ℚ) ^ 4 := by positivity
  linarith

private lemma rat_m4_add_three_ne_zero (m : ℤ) : (m : ℚ) ^ 4 + 3 ≠ 0 := by
  have hnonneg : 0 ≤ (m : ℚ) ^ 4 := by positivity
  linarith

private lemma secondMethodPoint_three_nsmul {m : ℤ} (hm0 : m ≠ 0) (hm1 : m.natAbs ≠ 1) :
    let mq : ℚ := (m : ℚ)
    let x₃ : ℚ := 2 * (2 + 37 * mq ^ 4 + 24 * mq ^ 8 - 15 * mq ^ 12) /
      (mq ^ 2 * (mq ^ 4 + 3) ^ 2)
    let y₃ : ℚ := 32 * (1 + 7 * mq ^ 4 - 10 * mq ^ 8 - 6 * mq ^ 12 +
      9 * mq ^ 16 - mq ^ 20) / (mq ^ 3 * (mq ^ 4 + 3) ^ 3)
    ∃ hns₃ : (secondMethodCurve mq).toAffine.Nonsingular x₃ y₃,
      (3 : ℕ) • secondMethodPoint two_ne_zero (Int.cast_ne_zero.mpr hm0)
          (odd_m4_ne_one hm1) (rat_m4_add_one_ne_zero m) =
        Affine.Point.some x₃ y₃ hns₃ := by
  dsimp only
  set mq : ℚ := (m : ℚ)
  have hmq : mq ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hm4_1 : mq ^ 4 ≠ 1 := odd_m4_ne_one hm1
  have hm4_1_sub : mq ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr hm4_1
  have hm4_1_add : mq ^ 4 + 1 ≠ 0 := rat_m4_add_one_ne_zero m
  have hm4_3 : mq ^ 4 + 3 ≠ 0 := rat_m4_add_three_ne_zero m
  have hell : (secondMethodCurve mq).IsElliptic := secondMethod_isElliptic hm0 hm1
  have hΔ : (secondMethodCurve mq).Δ ≠ 0 :=
    ((WeierstrassCurve.isElliptic_iff _).mp hell).ne_zero
  set x₁ : ℚ := 2 * (mq ^ 4 + 2) / mq ^ 2
  set y₁ : ℚ := -16 * (-1 + mq ^ 8) / mq ^ 3
  set x₂ : ℚ := (mq ^ 8 + 4 * mq ^ 4 + 1) / mq ^ 2
  set y₂ : ℚ := -(mq ^ 4 - 1) * (mq ^ 8 + 4 * mq ^ 4 + 3) / mq ^ 3
  set x₃ : ℚ := 2 * (2 + 37 * mq ^ 4 + 24 * mq ^ 8 - 15 * mq ^ 12) /
    (mq ^ 2 * (mq ^ 4 + 3) ^ 2)
  set y₃ : ℚ := 32 * (1 + 7 * mq ^ 4 - 10 * mq ^ 8 - 6 * mq ^ 12 +
    9 * mq ^ 16 - mq ^ 20) / (mq ^ 3 * (mq ^ 4 + 3) ^ 3)
  have hy₁_ne : y₁ ≠ (secondMethodCurve mq).toAffine.negY x₁ y₁ := by
    simp only [Affine.negY, x₁, y₁, secondMethodCurve_def, quarticWeierstrass_a₁,
      quarticWeierstrass_a₃]
    intro h0
    field_simp at h0
    have hfac : (mq ^ 4 - 1) * (mq ^ 4 + 1) = 0 := by linear_combination -h0 / 16
    exact mul_ne_zero hm4_1_sub hm4_1_add hfac
  have hsl1 : (secondMethodCurve mq).toAffine.slope x₁ x₁ y₁ y₁ = (mq ^ 4 + 5) / mq := by
    rw [Affine.slope_of_Y_ne rfl hy₁_ne]
    simp only [Affine.negY, x₁, y₁, secondMethodCurve_def, quarticWeierstrass_a₁,
      quarticWeierstrass_a₂, quarticWeierstrass_a₃, quarticWeierstrass_a₄]
    have hden1 : -16 * (-1 + mq ^ 8) / mq ^ 3 -
        (-(-16 * (-1 + mq ^ 8) / mq ^ 3) - 4 / -mq * (2 * (mq ^ 4 + 2) / mq ^ 2) -
          2 * -mq * (-8 * mq ^ 4 - 4)) =
        -16 * (mq ^ 4 - 1) * (mq ^ 4 + 1) / mq ^ 3 := by
      field_simp
      ring1
    rw [hden1]
    field_simp
    ring1
  have hns₂ : (secondMethodCurve mq).toAffine.Nonsingular x₂ y₂ := by
    rw [← (secondMethodCurve mq).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
      Affine.equation_iff]
    simp only [x₂, y₂, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₂,
      quarticWeierstrass_a₃, quarticWeierstrass_a₄, quarticWeierstrass_a₆]
    field_simp
    ring1
  have h2P : (2 : ℕ) • secondMethodPoint two_ne_zero hmq hm4_1 hm4_1_add =
      Affine.Point.some x₂ y₂ hns₂ := by
    rw [secondMethodPoint, two_nsmul, Affine.Point.add_self_of_Y_ne hy₁_ne,
      Affine.Point.some.injEq]
    refine ⟨?_, ?_⟩
    · simp only [Affine.addX]
      rw [hsl1]
      simp only [x₁, x₂, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₂]
      field_simp
      ring1
    · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]
      rw [hsl1]
      simp only [x₁, y₁, y₂, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₂,
        quarticWeierstrass_a₃]
      field_simp
      ring1
  have hx₂_ne : x₂ ≠ x₁ := by
    simp only [x₁, x₂]
    intro h0
    field_simp at h0
    have hfac : (mq ^ 4 - 1) * (mq ^ 4 + 3) = 0 := by linear_combination h0
    exact mul_ne_zero hm4_1_sub hm4_3 hfac
  have hsl2 : (secondMethodCurve mq).toAffine.slope x₂ x₁ y₂ y₁ =
      (-mq ^ 8 + 12 * mq ^ 4 + 13) / (mq * (mq ^ 4 + 3)) := by
    rw [Affine.slope_of_X_ne hx₂_ne]
    simp only [x₁, y₁, x₂, y₂]
    have hden2 : (mq ^ 8 + 4 * mq ^ 4 + 1) / mq ^ 2 - 2 * (mq ^ 4 + 2) / mq ^ 2 =
        (mq ^ 4 - 1) * (mq ^ 4 + 3) / mq ^ 2 := by
      field_simp
      ring1
    rw [hden2]
    field_simp
    ring1
  have hns₃ : (secondMethodCurve mq).toAffine.Nonsingular x₃ y₃ := by
    rw [← (secondMethodCurve mq).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
      Affine.equation_iff]
    simp only [x₃, y₃, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₂,
      quarticWeierstrass_a₃, quarticWeierstrass_a₄, quarticWeierstrass_a₆]
    field_simp
    ring1
  refine ⟨hns₃, ?_⟩
  have h3_eq : (3 : ℕ) • secondMethodPoint two_ne_zero hmq hm4_1 hm4_1_add =
      (2 : ℕ) • secondMethodPoint two_ne_zero hmq hm4_1 hm4_1_add +
        secondMethodPoint two_ne_zero hmq hm4_1 hm4_1_add := by
    rw [succ_nsmul]
  rw [h3_eq, h2P, secondMethodPoint, Affine.Point.add_of_X_ne hx₂_ne, Affine.Point.some.injEq]
  refine ⟨?_, ?_⟩
  · simp only [Affine.addX]
    rw [hsl2]
    simp only [x₁, x₂, x₃, secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₂]
    field_simp
    ring1
  · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]
    rw [hsl2]
    simp only [x₁, x₂, y₂, y₃, secondMethodCurve_def, quarticWeierstrass_a₁,
      quarticWeierstrass_a₂, quarticWeierstrass_a₃]
    field_simp
    ring1

private lemma secondMethod_three_nsmul_not_isInteger {m : ℤ} (hm_odd : Odd m)
    (hm1 : m.natAbs ≠ 1) :
    let mq : ℚ := (m : ℚ)
    let x₃ : ℚ := 2 * (2 + 37 * mq ^ 4 + 24 * mq ^ 8 - 15 * mq ^ 12) /
      (mq ^ 2 * (mq ^ 4 + 3) ^ 2)
    ¬ IsLocalization.IsInteger ℤ (4 * (mq ^ 2 * x₃)) := by
  dsimp only
  rintro ⟨z, hz⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_odd
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hm4_3_q : ((m : ℚ) ^ 4 + 3) ≠ 0 := by
    have : 0 ≤ (m : ℚ) ^ 4 := by positivity
    linarith
  have hz_rat : (z : ℚ) * ((m : ℚ) ^ 4 + 3) ^ 2 =
      8 * (2 + 37 * (m : ℚ) ^ 4 + 24 * (m : ℚ) ^ 8 - 15 * (m : ℚ) ^ 12) := by
    have hz' : (z : ℚ) = 4 * ((m : ℚ) ^ 2 *
        (2 * (2 + 37 * (m : ℚ) ^ 4 + 24 * (m : ℚ) ^ 8 - 15 * (m : ℚ) ^ 12) /
          ((m : ℚ) ^ 2 * ((m : ℚ) ^ 4 + 3) ^ 2))) := by
      simpa using hz
    rw [hz']
    field_simp
    ring1
  have hz_int : z * (m ^ 4 + 3) ^ 2 = 8 * (2 + 37 * m ^ 4 + 24 * m ^ 8 - 15 * m ^ 12) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact hz_rat
  obtain ⟨k, rfl⟩ := hm_odd
  set q : ℤ := 4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k + 1
  have hm4_eq : (2 * k + 1) ^ 4 + 3 = 4 * q := by
    dsimp only [q]
    ring1
  have hid : 8 * (2 + 37 * (2 * k + 1) ^ 4 + 24 * (2 * k + 1) ^ 8 - 15 * (2 * k + 1) ^ 12) =
      8 * (-15 * (2 * k + 1) ^ 8 + 69 * (2 * k + 1) ^ 4 - 170) * ((2 * k + 1) ^ 4 + 3) + 4096 := by
    ring1
  have hq_dvd : q ∣ 4096 := by
    refine ⟨4 * (z * ((2 * k + 1) ^ 4 + 3) -
      8 * (-15 * (2 * k + 1) ^ 8 + 69 * (2 * k + 1) ^ 4 - 170)), ?_⟩
    linear_combination -hz_int - hid +
      (z * ((2 * k + 1) ^ 4 + 3) -
        8 * (-15 * (2 * k + 1) ^ 8 + 69 * (2 * k + 1) ^ 4 - 170)) * hm4_eq
  have hq_dvd_nat : q.natAbs ∣ 2 ^ 12 := by
    have h := Int.natAbs_dvd_natAbs.mpr hq_dvd
    simpa using h
  have hq_odd : Odd q := ⟨2 * k ^ 4 + 4 * k ^ 3 + 3 * k ^ 2 + k, by dsimp only [q]; ring1⟩
  have hq_odd_nat : Odd q.natAbs := by
    obtain ⟨c, hc⟩ := hq_odd
    rcases Int.natAbs_eq q with hq_pos | hq_neg
    · exact ⟨c.toNat, by omega⟩
    · exact ⟨(-c - 1).toNat, by omega⟩
  have hcop : Nat.Coprime q.natAbs (2 ^ 12) := hq_odd_nat.coprime_two_right.pow_right 12
  have hq_one : q.natAbs = 1 := hcop.eq_one_of_dvd hq_dvd_nat
  have hq_cases : q = 1 ∨ q = -1 := Int.natAbs_eq_iff.mp hq_one
  rcases hq_cases with hq1 | hqm1
  · have hm4_le : (2 * k + 1) ^ 4 = 1 := by linear_combination hm4_eq + 4 * hq1
    have hk_cases : 2 * k + 1 = 1 ∨ 2 * k + 1 = -1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by linear_combination hm4_le : ((2 * k + 1) ^ 2) ^ 2 = 1 ^ 2) with h2 | h2
      · exact sq_eq_sq_iff_eq_or_eq_neg.mp
          (by linear_combination h2 : (2 * k + 1) ^ 2 = 1 ^ 2)
      · nlinarith [sq_nonneg (2 * k + 1)]
    rcases hk_cases with h | h <;> simp [h] at hm1
  · have hm4_neg : (2 * k + 1) ^ 4 = -7 := by linear_combination hm4_eq + 4 * hqm1
    nlinarith [sq_nonneg ((2 * k + 1) ^ 2)]

/-- For every odd integer $m$ with $|m| \neq 1$, the distinguished point $P$ on
`secondMethodCurve m` has infinite order and `(secondMethodCurve m).toAffine.Point` is infinite. -/
theorem secondMethodPoint_not_isOfFinAddOrder {m : ℤ} (hm_odd : Odd m) (hm1 : m.natAbs ≠ 1) :
    ∀ (hm0 : (m : ℚ) ≠ 0) (hm4 : (m : ℚ) ^ 4 ≠ 1) (hm2 : (m : ℚ) ^ 4 + 1 ≠ 0),
      ¬ IsOfFinAddOrder (secondMethodPoint two_ne_zero hm0 hm4 hm2) ∧
        Infinite (secondMethodCurve (m : ℚ)).toAffine.Point := by
  intro hm0 hm4 hm2
  have hm0_int : m ≠ 0 := by rintro rfl; simp at hm_odd
  obtain ⟨hns₃, h3P⟩ := secondMethodPoint_three_nsmul hm0_int hm1
  exact infinite_point_of_scaled_nsmul_x_not_isInteger
    (secondMethodCurve (m : ℚ)) (secondMethodIntCurve m)
    (Units.mk0 (m : ℚ) hm0) (secondMethodIntCurve_scale hm0_int)
    (secondMethodPoint two_ne_zero hm0 hm4 hm2) 3 hns₃ h3P
    (secondMethod_three_nsmul_not_isInteger hm_odd hm1)

private theorem theorem2_second_method_nondegen {m : ℤ} (hm_odd : Odd m) (hm1 : m.natAbs ≠ 1) :
    HasInfinitelyManySolutions ((m ^ 4 + 1) / 2) := by
  have hm0_int : m ≠ 0 := by rintro rfl; simp at hm_odd
  have hm0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0_int
  have hIsEll : (secondMethodCurve (m : ℚ)).IsElliptic := secondMethod_isElliptic hm0_int hm1
  have hinf_E : Infinite (secondMethodCurve (m : ℚ)).toAffine.Point :=
    (secondMethodPoint_not_isOfFinAddOrder hm_odd hm1 hm0 (odd_m4_ne_one hm1)
      (rat_m4_add_one_ne_zero m)).2
  have hinf_Q : {p : ℚ × ℚ | secondMethodQuartic (m : ℚ) p.1 p.2}.Infinite := by
    have h0 := (@infinite_quarticEquation_iff_infinite_point ℚ _
      (4 * (m : ℚ) ^ 6 + 5 * (m : ℚ) ^ 2) (-8 * (m : ℚ) ^ 4 - 4) (-2 * (m : ℚ) ^ 2) 4
      (-(m : ℚ)) hIsEll two_ne_zero (neg_ne_zero.mpr hm0)).mpr hinf_E
    have hset : {p : ℚ × ℚ | QuarticEquation (4 * (m : ℚ) ^ 6 + 5 * (m : ℚ) ^ 2)
        (-8 * (m : ℚ) ^ 4 - 4) (-2 * (m : ℚ) ^ 2) 4 ((-(m : ℚ)) ^ 2) p.1 p.2} =
        {p : ℚ × ℚ | secondMethodQuartic (m : ℚ) p.1 p.2} := by
      ext ⟨u, v⟩
      simp only [Set.mem_ofPred_eq, secondMethodQuartic_iff, quarticEquation_iff,
        even_two.neg_pow]
      constructor <;> intro h <;> linear_combination h
    rwa [← hset]
  have hinf_Q_good :
      {p : ℚ × ℚ | secondMethodQuartic (m : ℚ) p.1 p.2 ∧
        1 + 2 * p.1 - (2 * (m : ℚ) ^ 2 + 1) * p.1 ^ 2 ≠ 0}.Infinite := by
    have hbad_fin :
        {p : ℚ × ℚ | secondMethodQuartic (m : ℚ) p.1 p.2 ∧
          1 + 2 * p.1 - (2 * (m : ℚ) ^ 2 + 1) * p.1 ^ 2 = 0}.Finite := by
      let Py : Polynomial ℚ :=
        Polynomial.C (-(2 * (m : ℚ) ^ 2 + 1)) * Polynomial.X ^ 2 +
          Polynomial.C 2 * Polynomial.X + Polynomial.C 1
      have hPy_ne : Py ≠ 0 := by
        intro hPy0
        have hc0 : Py.coeff 0 = 0 := by rw [hPy0]; simp
        simp only [Py, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte] at hc0
        norm_num at hc0
      have hPy_roots : {u : ℚ | Py.IsRoot u}.Finite := by
        refine Py.roots.toFinset.finite_toSet.subset fun u hu ↦ ?_
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPy_ne]
        exact hu
      refine Set.Finite.of_finite_fibers Prod.fst (hPy_roots.subset ?_) ?_
      · rintro u ⟨⟨u', v'⟩, ⟨-, hy0⟩, rfl⟩
        change Py.IsRoot u'
        rw [Polynomial.IsRoot.def]
        simp only [Py, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination hy0
      · rintro u ⟨⟨u₀, v₀⟩, ⟨hq₀, -⟩, rfl⟩
        refine (({(u₀, v₀), (u₀, -v₀)} : Set (ℚ × ℚ)).toFinite).subset ?_
        rintro ⟨u', v'⟩ ⟨⟨hq', -⟩, hfst⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfst
        subst hfst
        rw [secondMethodQuartic_iff] at hq₀ hq'
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hq'.trans hq₀.symm) with rfl | rfl <;> simp
    refine (Set.infinite_union.mp (hinf_Q.mono fun ⟨u, v⟩ hq ↦ ?_)).resolve_right
      hbad_fin.not_infinite
    by_cases hy : 1 + 2 * u - (2 * (m : ℚ) ^ 2 + 1) * u ^ 2 = 0
    · exact Or.inr ⟨hq, hy⟩
    · exact Or.inl ⟨hq, hy⟩
  let φ : ℚ × ℚ → ℚ × ℚ × ℚ × ℚ := fun p ↦
    (1 - 2 * p.1 + (2 * (m : ℚ) ^ 2 - 1) * p.1 ^ 2,
     1 + 2 * p.1 - (2 * (m : ℚ) ^ 2 + 1) * p.1 ^ 2,
     1 - 2 * (m : ℚ) ^ 2 * p.1 + p.1 ^ 2,
     p.2)
  have hφ_fibers : ∀ q : ℚ × ℚ × ℚ × ℚ, {p : ℚ × ℚ | φ p = q}.Finite := by
    intro q
    let Q : Polynomial ℚ :=
      Polynomial.C (2 * (m : ℚ) ^ 2 - 1) * Polynomial.X ^ 2 -
        Polynomial.C 2 * Polynomial.X + Polynomial.C (1 - q.1)
    have hm2_ne : 2 * (m : ℚ) ^ 2 - 1 ≠ 0 := by
      have hm_ge : (1 : ℤ) ≤ m ^ 2 := by
        have hpos : 0 < m ^ 2 := sq_pos_of_ne_zero hm0_int
        omega
      have hm_ge_q : (1 : ℚ) ≤ (m : ℚ) ^ 2 := by exact_mod_cast hm_ge
      linarith
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hc2 : Q.coeff 2 = 0 := by rw [hQ0]; simp
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte] at hc2
      norm_num at hc2
      exact hm2_ne hc2
    have hQ_fin : {u : ℚ | Q.IsRoot u}.Finite := by
      refine Q.roots.toFinset.finite_toSet.subset fun u hu ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
      exact hu
    refine (hQ_fin.prod (Set.finite_singleton q.2.2.2)).subset ?_
    rintro ⟨u, v⟩ hφu
    have hx : 1 - 2 * u + (2 * (m : ℚ) ^ 2 - 1) * u ^ 2 = q.1 := congrArg Prod.fst hφu
    have hv : v = q.2.2.2 := congrArg (fun p ↦ p.2.2.2) hφu
    refine ⟨?_, hv⟩
    change Q.IsRoot u
    rw [Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hx
  let G : Set (ℚ × ℚ) :=
    {p : ℚ × ℚ | secondMethodQuartic (m : ℚ) p.1 p.2 ∧
      1 + 2 * p.1 - (2 * (m : ℚ) ^ 2 + 1) * p.1 ^ 2 ≠ 0}
  have hS_inf : (φ '' G).Infinite := by
    intro hfin
    exact hinf_Q_good
      (Set.Finite.of_finite_fibers φ hfin fun q _ ↦ (hφ_fibers q).subset fun _ h ↦ h.2)
  have hn_cast : (((m ^ 4 + 1) / 2 : ℤ) : ℚ) = ((m : ℚ) ^ 4 + 1) / 2 := by
    obtain ⟨k, rfl⟩ := hm_odd
    have hdiv : ((2 * k + 1) ^ 4 + 1) / 2 =
        8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1 :=
      Int.ediv_eq_of_eq_mul_left (by norm_num) (by ring1)
    rw [hdiv]
    push_cast
    ring1
  refine hasInfinitelyManySolutions_of_infinite_rat_x_div_y (S := φ '' G) hS_inf ?_ ?_
  · rintro _ ⟨⟨u, v⟩, ⟨hq, hy_ne⟩, rfl⟩
    refine ⟨?_, hy_ne⟩
    rw [hn_cast]
    exact secondMethod_ratQuad_of_quartic hq
  · intro r
    let P : Polynomial ℚ :=
      Polynomial.C ((2 * (m : ℚ) ^ 2 - 1) + r * (2 * (m : ℚ) ^ 2 + 1)) * Polynomial.X ^ 2 +
        Polynomial.C (-2 - 2 * r) * Polynomial.X + Polynomial.C (1 - r)
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hc0 : P.coeff 0 = 0 := by rw [hP0]; simp
      have hc1 : P.coeff 1 = 0 := by rw [hP0]; simp
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte] at hc0 hc1
      norm_num at hc0 hc1
      linarith
    have hroots_fin : {u : ℚ | P.IsRoot u}.Finite := by
      refine P.roots.toFinset.finite_toSet.subset fun u hu ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact hu
    have hUV_fin : {p : ℚ × ℚ | secondMethodQuartic (m : ℚ) p.1 p.2 ∧ P.IsRoot p.1}.Finite := by
      refine Set.Finite.of_finite_fibers Prod.fst (hroots_fin.subset ?_) ?_
      · rintro u ⟨⟨u', v'⟩, ⟨-, hroot⟩, rfl⟩
        exact hroot
      · rintro u ⟨⟨u₀, v₀⟩, ⟨hq₀, -⟩, rfl⟩
        refine (({(u₀, v₀), (u₀, -v₀)} : Set (ℚ × ℚ)).toFinite).subset ?_
        rintro ⟨u', v'⟩ ⟨⟨hq', -⟩, hfst⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfst
        subst hfst
        rw [secondMethodQuartic_iff] at hq₀ hq'
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hq'.trans hq₀.symm) with rfl | rfl <;> simp
    refine (hUV_fin.image φ).subset ?_
    rintro q ⟨⟨⟨u, v⟩, ⟨hq, hy_ne⟩, rfl⟩, hr⟩
    refine ⟨⟨u, v⟩, ⟨hq, ?_⟩, rfl⟩
    simp only [φ] at hr
    rw [div_eq_iff hy_ne] at hr
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hr

/-- For every odd integer $m$, the equation $\frac{m^4 + 1}{2}(x^4 + y^4) = z^4 + w^4$ has
infinitely many primitive nonzero integer solutions. -/
theorem theorem2_second_method {m : ℤ} (hm_odd : Odd m) :
    HasInfinitelyManySolutions ((m ^ 4 + 1) / 2) := by
  by_cases hm1 : m.natAbs = 1
  · have hm_cases : m = 1 ∨ m = -1 := Int.natAbs_eq_iff.mp hm1
    have hN : (m ^ 4 + 1) / 2 = 1 := by
      rcases hm_cases with rfl | rfl <;> norm_num
    rw [hN, hasInfinitelyManySolutions_def]
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℤ ↦ (k, (1 : ℤ), k, (1 : ℤ))) (fun k₁ k₂ h ↦ congrArg Prod.fst h) fun k ↦ ?_
    change IsPrimitiveFourthPowerSol 1 k 1 k 1
    rw [isPrimitiveFourthPowerSol_iff, isFourthPowerSumEq_iff]
    refine ⟨by ring1, Or.inr (Or.inl one_ne_zero), ?_⟩
    simp only [Int.natAbs_one, Nat.gcd_one_right]
  · exact theorem2_second_method_nondegen hm_odd hm1

/-- Even-$m$ scaling equivalence: for any integer $m$ and integers $x, y, z, w$,
$\frac{m^4 + 1}{2}(x^4 + y^4) = z^4 + w^4$ holds over $\mathbb{Q}$ if and only if
$(m^4 + 1)(x^4 + y^4) = 2(z^4 + w^4)$ holds over $\mathbb{Z}$. -/
theorem secondMethod_even_scaling (m x y z w : ℤ) :
    IsRationalFourthPowerSumEq (((m : ℚ) ^ 4 + 1) / 2) (x : ℚ) (y : ℚ) (z : ℚ) (w : ℚ) ↔
      (m ^ 4 + 1) * (x ^ 4 + y ^ 4) = 2 * (z ^ 4 + w ^ 4) := by
  rw [isRationalFourthPowerSumEq_iff]
  constructor
  · intro h
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 2 * h
  · intro h
    have hq : ((m : ℚ) ^ 4 + 1) * ((x : ℚ) ^ 4 + (y : ℚ) ^ 4) =
        2 * ((z : ℚ) ^ 4 + (w : ℚ) ^ 4) := by
      exact_mod_cast h
    linear_combination hq / 2

/-! ### Explicit polynomial families -/

/-- Degree-$4$ polynomial solution family
$(x, y, z, w) = (m^4 + 4m^2 - 1,\; m^4 - 4m^2 - 1,\; 3m^4 + 1,\; (m^4 + 3)m)$. -/
@[expose] def secondMethodExampleDeg4 (m : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (m ^ 4 + 4 * m ^ 2 - 1, m ^ 4 - 4 * m ^ 2 - 1, 3 * m ^ 4 + 1, (m ^ 4 + 3) * m)

/-- Unfolding definition of `secondMethodExampleDeg4`. -/
theorem secondMethodExampleDeg4_def (m : ℤ) :
    secondMethodExampleDeg4 m =
      (m ^ 4 + 4 * m ^ 2 - 1, m ^ 4 - 4 * m ^ 2 - 1, 3 * m ^ 4 + 1, (m ^ 4 + 3) * m) :=
  rfl

/-- For every odd integer $m$, `secondMethodExampleDeg4 m` satisfies
$\frac{m^4 + 1}{2}(x^4 + y^4) = z^4 + w^4$. -/
theorem secondMethodExampleDeg4_spec {m : ℤ} (hm : Odd m) :
    let q := secondMethodExampleDeg4 m
    IsFourthPowerSumEq ((m ^ 4 + 1) / 2) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  dsimp only [secondMethodExampleDeg4]
  rw [isFourthPowerSumEq_iff]
  obtain ⟨k, rfl⟩ := hm
  set n : ℤ := 8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1
  have hdiv : ((2 * k + 1) ^ 4 + 1) / 2 = n := by
    have hmul : (2 * k + 1) ^ 4 + 1 = 2 * n := by dsimp only [n]; ring1
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv]
  dsimp only [n]
  ring1

/-- Degree-$12$ polynomial solution family for $\frac{m^4 + 1}{2}(x^4 + y^4) = z^4 + w^4$. -/
@[expose] def secondMethodExampleDeg12 (m : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (m ^ 12 + 12 * m ^ 10 - 19 * m ^ 8 + 40 * m ^ 6 + 19 * m ^ 4 + 12 * m ^ 2 - 1,
   m ^ 12 - 12 * m ^ 10 - 19 * m ^ 8 - 40 * m ^ 6 + 19 * m ^ 4 - 12 * m ^ 2 - 1,
   5 * m ^ 12 - 27 * m ^ 8 - 41 * m ^ 4 - 1,
   m * (m ^ 12 + 41 * m ^ 8 + 27 * m ^ 4 - 5))

/-- Unfolding definition of `secondMethodExampleDeg12`. -/
theorem secondMethodExampleDeg12_def (m : ℤ) :
    secondMethodExampleDeg12 m =
      (m ^ 12 + 12 * m ^ 10 - 19 * m ^ 8 + 40 * m ^ 6 + 19 * m ^ 4 + 12 * m ^ 2 - 1,
       m ^ 12 - 12 * m ^ 10 - 19 * m ^ 8 - 40 * m ^ 6 + 19 * m ^ 4 - 12 * m ^ 2 - 1,
       5 * m ^ 12 - 27 * m ^ 8 - 41 * m ^ 4 - 1,
       m * (m ^ 12 + 41 * m ^ 8 + 27 * m ^ 4 - 5)) :=
  rfl

/-- For every odd integer $m$, `secondMethodExampleDeg12 m` satisfies
$\frac{m^4 + 1}{2}(x^4 + y^4) = z^4 + w^4$. -/
theorem secondMethodExampleDeg12_spec {m : ℤ} (hm : Odd m) :
    let q := secondMethodExampleDeg12 m
    IsFourthPowerSumEq ((m ^ 4 + 1) / 2) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  dsimp only [secondMethodExampleDeg12]
  rw [isFourthPowerSumEq_iff]
  obtain ⟨k, rfl⟩ := hm
  set n : ℤ := 8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1
  have hdiv : ((2 * k + 1) ^ 4 + 1) / 2 = n := by
    have hmul : (2 * k + 1) ^ 4 + 1 = 2 * n := by dsimp only [n]; ring1
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv]
  dsimp only [n]
  ring1

end Papers.arxiv_2208_10088
