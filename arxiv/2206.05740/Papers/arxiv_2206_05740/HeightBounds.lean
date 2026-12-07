module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Khazali, H. Daghigh, A. Alidadi,
   "Generators for the elliptic curve $E_{(p,q)} : y^2 = x^3 - p^2x + q^2$", arXiv:2206.05740v2,
   https://arxiv.org/abs/2206.05740. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Height.NumberField
public import Papers.arxiv_2206_05740.Curve
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.Height.Rat

/-!
# Canonical height upper and lower bounds for $E_{(p,q)}$

This file establishes upper and lower bounds for Silverman's normalized canonical height
$\hat{h}(P) = \frac{1}{2} P.\mathrm{canonicalHeight}$ on the family of elliptic curves
$$E_{(p,q)} : y^2 = x^3 - p^2 x + q^2$$
for primes $p, q > 5$ satisfying $p > 2 \sqrt[4]{2}\, q$ (equivalently $32 q^4 < p^4$), proving
Theorem 2.2, the sharper one-doubling upper bounds `oneDoublingUB1` and
`oneDoublingUB2`, and the repaired Theorem 2.3 under `Squarefree (deltaPrime p q)`
and $P \neq 0$, directly from `Point.tendsto_naiveHeight_two_pow_nsmul_div_four_pow` using
elementary Archimedean polynomial estimates and duplication gcd bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_05740.theorem22_ub1`, `theorem22_ub2`, `theorem23_lb`: the paper's height
  bound constants.
* `Papers.arxiv_2206_05740.oneDoublingUB1`, `oneDoublingUB2`: sharper one-doubling upper bounds
  satisfying `oneDoublingUB1 p ≤ theorem22_ub1 p` and `oneDoublingUB2 p ≤ theorem22_ub2 p` for
  $p \ge 17$.
* `Papers.arxiv_2206_05740.duplF`, `duplM`, `duplG`, `zFactor`: integral duplication polynomials
  and the Archimedean scaling ratio.
* `Papers.arxiv_2206_05740.silvCanonicalHeight_le_of_x_two_nsmul_gt`: general canonical height
  upper bound whenever $x(2P) > p - 1$ (without requiring `Squarefree (deltaPrime p q)`).
* `Papers.arxiv_2206_05740.silvCanonicalHeight_zero_q_le_oneDoubling`, `theorem2_2_zero_q`,
  `silvCanonicalHeight_neg_p_q_le_oneDoubling`, `theorem2_2_neg_p_q`: Theorem 2.2.
* `Papers.arxiv_2206_05740.theorem2_3_lb`: Theorem 2.3, repaired with
  `Squarefree (deltaPrime p q)` and $P \neq 0$.

## Source correspondence

* Section 2 (`main.tex:171-208`): Theorem 2.2 and Theorem 2.3.

## Formalization Notes

* `main.tex:196-201` states Theorem 2.3 for all $P \in E_{(p,q)}(\mathbb{Q})$ without requiring
  $P \neq \mathcal{O}$ or squarefreeness of $\Delta' = 4 p^6 - 27 q^4$. Here `theorem2_3_lb`
  requires both `Squarefree (deltaPrime p q)` and `P ≠ 0`.
-/

public section

namespace Papers.arxiv_2206_05740

open WeierstrassCurve Affine Filter
open scoped Topology

/-! ### Height bound constants -/

/-- The paper's upper bound `UB1` for `ĥ(P₁)` in Theorem 2.2. -/
@[nolint defsWithUnderscore]
noncomputable def theorem22_ub1 (p : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log p + (1 / 24 : ℝ) * Real.log ((2 : ℝ) ^ 11 * (p : ℝ) ^ 4)

theorem theorem22_ub1_def (p : ℕ) :
    theorem22_ub1 p =
      (1 / 2 : ℝ) * Real.log p + (1 / 24 : ℝ) * Real.log ((2 : ℝ) ^ 11 * (p : ℝ) ^ 4) := by
  rfl

/-- The paper's upper bound `UB2` for `ĥ(P₂)` in Theorem 2.2. -/
@[nolint defsWithUnderscore]
noncomputable def theorem22_ub2 (p : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log p + (1 / 6 : ℝ) * Real.log ((2 : ℝ) ^ 11 * (p : ℝ) ^ 4)

theorem theorem22_ub2_def (p : ℕ) :
    theorem22_ub2 p =
      (1 / 2 : ℝ) * Real.log p + (1 / 6 : ℝ) * Real.log ((2 : ℝ) ^ 11 * (p : ℝ) ^ 4) := by
  rfl

/-- The paper's lower bound `LB` in Theorem 2.3. -/
@[nolint defsWithUnderscore]
noncomputable def theorem23_lb (p : ℕ) : ℝ :=
  (1 / 8 : ℝ) * Real.log ((p : ℝ) ^ 4 / 2) - (1 / 3 : ℝ) * Real.log 2

theorem theorem23_lb_def (p : ℕ) :
    theorem23_lb p = (1 / 8 : ℝ) * Real.log ((p : ℝ) ^ 4 / 2) - (1 / 3 : ℝ) * Real.log 2 := by
  rfl

/-- Sharper one-doubling upper bound for `ĥ(P₁)`. -/
@[nolint defsWithUnderscore]
noncomputable def oneDoublingUB1 (p : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log p + (1 / 24 : ℝ) * Real.log 5

theorem oneDoublingUB1_def (p : ℕ) :
    oneDoublingUB1 p = (1 / 2 : ℝ) * Real.log p + (1 / 24 : ℝ) * Real.log 5 := by
  rfl

/-- Sharper one-doubling upper bound for `ĥ(P₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def oneDoublingUB2 (p : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log p + (1 / 8 : ℝ) * Real.log 2 + (1 / 24 : ℝ) * Real.log 5

theorem oneDoublingUB2_def (p : ℕ) :
    oneDoublingUB2 p =
      (1 / 2 : ℝ) * Real.log p + (1 / 8 : ℝ) * Real.log 2 + (1 / 24 : ℝ) * Real.log 5 := by
  rfl

/-- For `17 ≤ p`, the one-doubling bound `oneDoublingUB1 p` is at most `theorem22_ub1 p`. -/
theorem oneDoublingUB1_le_theorem22_ub1 {p : ℕ} (hp : 17 ≤ p) :
    oneDoublingUB1 p ≤ theorem22_ub1 p := by
  rw [oneDoublingUB1_def, theorem22_ub1_def]
  have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hle : (5 : ℝ) ≤ (2 : ℝ) ^ 11 * (p : ℝ) ^ 4 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  gcongr

/-- For `17 ≤ p`, the one-doubling bound `oneDoublingUB2 p` is at most `theorem22_ub2 p`. -/
theorem oneDoublingUB2_le_theorem22_ub2 {p : ℕ} (hp : 17 ≤ p) :
    oneDoublingUB2 p ≤ theorem22_ub2 p := by
  have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  rw [oneDoublingUB2_def, theorem22_ub2_def,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num
  have h5_le : Real.log 5 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h52 : Real.log 5 ≤ 3 * Real.log 2 := h5_le.trans_eq h8
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  linarith

/-! ### Duplication polynomials and Archimedean estimates -/

/-- Numerator polynomial `(a² + p² d²)² - 8 q² a d³` of the `x`-coordinate of `2 • Q`. -/
@[nolint defsWithUnderscore]
def duplF (p q : ℕ) (a d : ℤ) : ℤ :=
  (a ^ 2 + (p : ℤ) ^ 2 * d ^ 2) ^ 2 - 8 * (q : ℤ) ^ 2 * a * d ^ 3

theorem duplF_def (p q : ℕ) (a d : ℤ) :
    duplF p q a d = (a ^ 2 + (p : ℤ) ^ 2 * d ^ 2) ^ 2 - 8 * (q : ℤ) ^ 2 * a * d ^ 3 := by
  rfl

/-- Homogenized Weierstrass RHS `a³ - p² a d² + q² d³` for `x = a / d`. -/
@[nolint defsWithUnderscore]
def duplM (p q : ℕ) (a d : ℤ) : ℤ :=
  a ^ 3 - (p : ℤ) ^ 2 * a * d ^ 2 + (q : ℤ) ^ 2 * d ^ 3

theorem duplM_def (p q : ℕ) (a d : ℤ) :
    duplM p q a d = a ^ 3 - (p : ℤ) ^ 2 * a * d ^ 2 + (q : ℤ) ^ 2 * d ^ 3 := by
  rfl

/-- Denominator `4 d (a³ - p² a d² + q² d³)` of the `x`-coordinate of `2 • Q`. -/
@[nolint defsWithUnderscore]
def duplG (p q : ℕ) (a d : ℤ) : ℤ :=
  4 * d * duplM p q a d

theorem duplG_def (p q : ℕ) (a d : ℤ) :
    duplG p q a d = 4 * d * duplM p q a d := by
  rfl

/-- Archimedean scaling factor `((x² + p²)² - 8 q² x) / x⁴`. -/
@[nolint defsWithUnderscore]
noncomputable def zFactor (p q : ℕ) (x : ℝ) : ℝ :=
  ((x ^ 2 + (p : ℝ) ^ 2) ^ 2 - 8 * (q : ℝ) ^ 2 * x) / x ^ 4

theorem zFactor_def (p q : ℕ) (x : ℝ) :
    zFactor p q x = ((x ^ 2 + (p : ℝ) ^ 2) ^ 2 - 8 * (q : ℝ) ^ 2 * x) / x ^ 4 := by
  rfl

/-- For every `x : ℝ`, `(x² + p²)² - 8 q² x > p⁴ / 2` whenever `32 q⁴ < p⁴`. -/
theorem duplPoly_gt_half_pow_four {p q : ℕ} (hpq : 32 * q ^ 4 < p ^ 4) (x : ℝ) :
    (p : ℝ) ^ 4 / 2 < (x ^ 2 + (p : ℝ) ^ 2) ^ 2 - 8 * (q : ℝ) ^ 2 * x := by
  have hp4_pos : 0 < p ^ 4 := lt_of_le_of_lt (Nat.zero_le _) hpq
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp4_pos
  have hp1 : 1 ≤ p := hp_pos
  have h16 : 16 * q ^ 4 < p ^ 6 := by
    have hpow : p ^ 4 ≤ p ^ 6 := Nat.pow_le_pow_right hp1 (by norm_num)
    omega
  have h16R : 16 * (q : ℝ) ^ 4 < (p : ℝ) ^ 6 := by exact_mod_cast h16
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hid : 2 * (p : ℝ) ^ 2 * ((x ^ 2 + (p : ℝ) ^ 2) ^ 2 - 8 * (q : ℝ) ^ 2 * x) -
      (p : ℝ) ^ 6 =
      2 * (p : ℝ) ^ 2 * x ^ 4 + (2 * (p : ℝ) ^ 2 * x - 4 * (q : ℝ) ^ 2) ^ 2 +
        ((p : ℝ) ^ 6 - 16 * (q : ℝ) ^ 4) := by
    ring
  have hrhs : 0 < 2 * (p : ℝ) ^ 2 * x ^ 4 +
      (2 * (p : ℝ) ^ 2 * x - 4 * (q : ℝ) ^ 2) ^ 2 + ((p : ℝ) ^ 6 - 16 * (q : ℝ) ^ 4) := by
    have h1 : 0 ≤ 2 * (p : ℝ) ^ 2 * x ^ 4 := by positivity
    have h2 : 0 ≤ (2 * (p : ℝ) ^ 2 * x - 4 * (q : ℝ) ^ 2) ^ 2 := sq_nonneg _
    linarith
  have hmul : (p : ℝ) ^ 6 <
      2 * (p : ℝ) ^ 2 * ((x ^ 2 + (p : ℝ) ^ 2) ^ 2 - 8 * (q : ℝ) ^ 2 * x) := by
    linarith
  nlinarith [sq_pos_of_pos hpR]

/-- Integer homogenized lower bound `p⁴ d⁴ < 2 * duplF p q a d` for `d ≠ 0`. -/
theorem two_mul_duplF_gt {p q : ℕ} (hpq : 32 * q ^ 4 < p ^ 4) (a : ℤ) {d : ℤ}
    (hd : d ≠ 0) : (p : ℤ) ^ 4 * d ^ 4 < 2 * duplF p q a d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ 4 := by
    have hd2 : 0 < (d : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hd)
    have : (d : ℝ) ^ 4 = ((d : ℝ) ^ 2) ^ 2 := by ring
    rw [this]
    exact sq_pos_of_pos hd2
  have hx := duplPoly_gt_half_pow_four hpq ((a : ℝ) / (d : ℝ))
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hmul : (p : ℝ) ^ 4 / 2 * (d : ℝ) ^ 4 <
      (((a : ℝ) / (d : ℝ)) ^ 2 + (p : ℝ) ^ 2) ^ 2 * (d : ℝ) ^ 4 -
        8 * (q : ℝ) ^ 2 * ((a : ℝ) / (d : ℝ)) * (d : ℝ) ^ 4 := by
    nlinarith [mul_lt_mul_of_pos_right hx hd_pos]
  have hR : (p : ℝ) ^ 4 * (d : ℝ) ^ 4 < 2 * (duplF p q a d : ℝ) := by
    rw [duplF_def]
    push_cast
    have hclean : (((a : ℝ) / (d : ℝ)) ^ 2 + (p : ℝ) ^ 2) ^ 2 * (d : ℝ) ^ 4 -
        8 * (q : ℝ) ^ 2 * ((a : ℝ) / (d : ℝ)) * (d : ℝ) ^ 4 =
        ((a : ℝ) ^ 2 + (p : ℝ) ^ 2 * (d : ℝ) ^ 2) ^ 2 -
          8 * (q : ℝ) ^ 2 * (a : ℝ) * (d : ℝ) ^ 3 := by
      field_simp [hdR]
    linarith
  exact_mod_cast hR

/-- `duplF p q a d` is positive for `d ≠ 0` when `32 * q⁴ < p⁴`. -/
theorem duplF_pos {p q : ℕ} (hpq : 32 * q ^ 4 < p ^ 4) (a : ℤ) {d : ℤ} (hd : d ≠ 0) :
    0 < duplF p q a d := by
  have h := two_mul_duplF_gt hpq a hd
  have hnonneg : 0 ≤ (p : ℤ) ^ 4 * d ^ 4 := by positivity
  omega

/-- Every point `(0, q)` with `0 < q` is nonsingular on `curvePQRat p q`. -/
theorem nonsingular_zero_q {p q : ℕ} (hq : 0 < q) :
    (curvePQRat p q).toAffine.Nonsingular (0 : ℚ) (q : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', curvePQRat_equation_iff]
  refine ⟨by ring, Or.inr ?_⟩
  simp only [curvePQRat_a₁, curvePQRat_a₃, zero_mul, add_zero]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hq.ne')

/-- Every point `(-p, q)` with `0 < q` is nonsingular on `curvePQRat p q`. -/
theorem nonsingular_neg_p_q {p q : ℕ} (hq : 0 < q) :
    (curvePQRat p q).toAffine.Nonsingular (-(p : ℚ)) (q : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', curvePQRat_equation_iff]
  refine ⟨by ring, Or.inr ?_⟩
  simp only [curvePQRat_a₁, curvePQRat_a₃, zero_mul, add_zero]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hq.ne')

private theorem two_nsmul_ne_zero_of_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) {Q : (curvePQRat p q).toAffine.Point} (hQ : Q ≠ 0) :
    2 • Q ≠ 0 := by
  have : (curvePQRat p q).IsElliptic :=
    isElliptic_curvePQRat_of_deltaPrime_ne_zero (deltaPrime_ne_zero hp hp5 q)
  intro h2
  have htor : Q ∈ AddCommGroup.torsion (curvePQRat p q).toAffine.Point :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by positivity, h2⟩
  rw [torsion_curvePQRat_eq_bot hp hq hp5 hq5, AddSubgroup.mem_bot] at htor
  exact hQ htor

private theorem y_ne_zero_of_some {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) {x y : ℚ}
    (hns : (curvePQRat p q).toAffine.Nonsingular x y) : y ≠ 0 := by
  intro hy
  apply two_nsmul_ne_zero_of_ne_zero hp hq hp5 hq5 (Point.some_ne_zero hns)
  rw [two_nsmul]
  exact Point.add_self_of_Y_eq (by rw [curvePQRat_negY, hy, neg_zero])

private theorem x_two_nsmul_eq {p q : ℕ} {x y : ℚ}
    (hns : (curvePQRat p q).toAffine.Nonsingular x y) (hy : y ≠ 0)
    {x₂ y₂ : ℚ} (hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂)
    (h2 : 2 • Point.some x y hns = Point.some x₂ y₂ hns₂) :
    x₂ = ((x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x) / (4 * y ^ 2) := by
  have hy_neg : y ≠ (curvePQRat p q).toAffine.negY x y := by
    rw [curvePQRat_negY]
    intro h
    apply hy
    linarith
  have hrep := Point.xRep_add_self_of_Y_ne hns hy_neg
  rw [← two_nsmul, h2, Point.xRep_some] at hrep
  have h0 := congrFun hrep 0
  simp only [Matrix.cons_val_zero, curvePQRat_b₂, curvePQRat_b₄, curvePQRat_b₆,
    curvePQRat_b₈] at h0
  have heqn : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 :=
    (curvePQRat_equation_iff p q x y).mp hns.1
  rw [h0]
  congr 1
  · ring
  · linarith

private theorem arch_dupl_diff_pos_nonpos {p q : ℕ} (hp : 17 ≤ p) (hpq : 4 * q ^ 2 < p ^ 2)
    {x y : ℚ} (hx : x ≤ 0) (hy : y ≠ 0)
    (heqn : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2) :
    0 < (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 +
      4 * (x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2) -
      4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) := by
  have hpQ : (17 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hqQ : 4 * (q : ℚ) ^ 2 < (p : ℚ) ^ 2 := by exact_mod_cast hpq
  have hM : 0 < x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 := heqn ▸ sq_pos_of_ne_zero hy
  by_cases h1 : x ≤ -(p : ℚ) / 2
  · have hq0 : 0 ≤ (q : ℚ) ^ 2 := sq_nonneg _
    have h2x : 2 * x + (p : ℚ) ≤ 0 := by linarith
    have hterm : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h2x
    have hsq0 : 0 ≤ (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 := sq_nonneg _
    linarith
  push Not at h1
  by_cases h2 : x ≤ -(p : ℚ) / 4
  · have h2x_pos : 0 < 2 * x + (p : ℚ) := by linarith
    have h2x_le : 2 * x + (p : ℚ) ≤ (p : ℚ) / 2 := by linarith
    have hq_ub : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 3 / 2 := by
      have h1' : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) :=
        mul_lt_mul_of_pos_right hqQ h2x_pos
      have h2' : (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) ≤ (p : ℚ) ^ 2 * ((p : ℚ) / 2) :=
        mul_le_mul_of_nonneg_left h2x_le (sq_nonneg _)
      linarith
    have hnx : (p : ℚ) / 4 ≤ -x := by linarith
    have hx2 : x ^ 2 < (p : ℚ) ^ 2 / 4 := by nlinarith
    have hpoly : (3 / 4 : ℚ) * (p : ℚ) ^ 3 < 4 * (x ^ 3 - (p : ℚ) ^ 2 * x) := by
      have hfac : x ^ 3 - (p : ℚ) ^ 2 * x = (-x) * ((p : ℚ) ^ 2 - x ^ 2) := by ring
      rw [hfac]
      have h34 : (3 / 4 : ℚ) * (p : ℚ) ^ 2 < (p : ℚ) ^ 2 - x ^ 2 := by linarith
      have hmul : (p : ℚ) / 4 * ((3 / 4 : ℚ) * (p : ℚ) ^ 2) <
          (-x) * ((p : ℚ) ^ 2 - x ^ 2) := by nlinarith
      linarith
    have hq0 : 0 ≤ 4 * (q : ℚ) ^ 2 := by positivity
    have hsq0 : 0 ≤ (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 := sq_nonneg _
    have hp3_pos : 0 < (p : ℚ) ^ 3 := pow_pos hp_pos 3
    linarith
  push Not at h2
  have h2x_pos : 0 < 2 * x + (p : ℚ) := by linarith
  have h2x_le : 2 * x + (p : ℚ) ≤ (p : ℚ) := by linarith
  have hq_ub : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 3 := by
    have h1' : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) :=
      mul_lt_mul_of_pos_right hqQ h2x_pos
    have h2' : (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) ≤ (p : ℚ) ^ 2 * (p : ℚ) :=
      mul_le_mul_of_nonneg_left h2x_le (sq_nonneg _)
    linarith
  have hx2 : x ^ 2 < (p : ℚ) ^ 2 / 16 := by nlinarith
  have hlin : -(2 * (p : ℚ) * x) < (p : ℚ) ^ 2 / 2 := by nlinarith
  have hneg : (7 / 16 : ℚ) * (p : ℚ) ^ 2 < -(x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) := by
    linarith
  have hsq : (49 / 256 : ℚ) * (p : ℚ) ^ 4 < (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 := by
    have : ((7 / 16 : ℚ) * (p : ℚ) ^ 2) ^ 2 <
        (-(x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2)) ^ 2 := by nlinarith [sq_pos_of_pos hp_pos]
    linarith
  have hp4_gt : (p : ℚ) ^ 3 < (49 / 256 : ℚ) * (p : ℚ) ^ 4 := by
    have : (p : ℚ) ^ 3 * 1 < (p : ℚ) ^ 3 * ((49 / 256 : ℚ) * (p : ℚ)) := by
      nlinarith [pow_pos hp_pos 3]
    linarith
  linarith

private theorem arch_dupl_diff_pos_pos {p q : ℕ} (hp : 17 ≤ p) (hpq : 4 * q ^ 2 < p ^ 2)
    {x y : ℚ} (hx : 0 < x) (hy : y ≠ 0)
    (heqn : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2) :
    0 < (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 +
      4 * (x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2) -
      4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) := by
  have hpQ : (17 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hqQ : 4 * (q : ℚ) ^ 2 < (p : ℚ) ^ 2 := by exact_mod_cast hpq
  have hM : 0 < x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 := heqn ▸ sq_pos_of_ne_zero hy
  by_cases h4 : x < 1
  · have h2x_pos : 0 < 2 * x + (p : ℚ) := by linarith
    have h2x_lt : 2 * x + (p : ℚ) < 2 + (p : ℚ) := by linarith
    have hq_ub : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 2 * (2 + (p : ℚ)) := by
      have h1' : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) :=
        mul_lt_mul_of_pos_right hqQ h2x_pos
      have h2' : (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 2 * (2 + (p : ℚ)) :=
        mul_lt_mul_of_pos_left h2x_lt (sq_pos_of_pos hp_pos)
      linarith
    have hx_sub : x * (x - 2 * (p : ℚ)) < 0 := by nlinarith
    have hneg : (p : ℚ) ^ 2 < -(x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) := by linarith
    have hsq : (p : ℚ) ^ 4 < (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 := by
      have : ((p : ℚ) ^ 2) ^ 2 < (-(x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2)) ^ 2 := by
        nlinarith [sq_pos_of_pos hp_pos]
      linarith
    have hp4_gt : (p : ℚ) ^ 2 * (2 + (p : ℚ)) < (p : ℚ) ^ 4 := by
      have h2p : 2 + (p : ℚ) < (p : ℚ) ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_left h2p (sq_pos_of_pos hp_pos) |>.trans_eq (by ring)
    linarith
  push Not at h4
  by_cases h5 : x ≤ (p : ℚ) - 1
  · exfalso
    have hxp : (p : ℚ) - 1 ≤ x * ((p : ℚ) - x) := by
      have hnonneg : 0 ≤ (x - 1) * ((p : ℚ) - 1 - x) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hpx : (p : ℚ) + 1 ≤ (p : ℚ) + x := by linarith
    have hprod : ((p : ℚ) - 1) * ((p : ℚ) + 1) ≤ x * ((p : ℚ) - x) * ((p : ℚ) + x) :=
      mul_le_mul hxp hpx (by linarith) (by linarith)
    have hq_lt : (q : ℚ) ^ 2 < (p : ℚ) ^ 2 - 1 := by nlinarith
    have heq : x * ((p : ℚ) - x) * ((p : ℚ) + x) = (p : ℚ) ^ 2 * x - x ^ 3 := by ring
    linarith
  push Not at h5
  by_cases h6 : x ≤ 2 * (p : ℚ)
  · have h2x_pos : 0 < 2 * x + (p : ℚ) := by linarith
    have h2x_le : 2 * x + (p : ℚ) ≤ 5 * (p : ℚ) := by linarith
    have hq_ub : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < 5 * (p : ℚ) ^ 3 := by
      have h1' : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) :=
        mul_lt_mul_of_pos_right hqQ h2x_pos
      have h2' : (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) ≤ (p : ℚ) ^ 2 * (5 * (p : ℚ)) :=
        mul_le_mul_of_nonneg_left h2x_le (sq_nonneg _)
      linarith
    have hxp_sq : (x - (p : ℚ)) ^ 2 ≤ (p : ℚ) ^ 2 := by nlinarith
    have hneg : (p : ℚ) ^ 2 ≤ -(x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) := by
      have : x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2 = (x - (p : ℚ)) ^ 2 - 2 * (p : ℚ) ^ 2 := by
        ring
      linarith
    have hsq : (p : ℚ) ^ 4 ≤ (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 := by
      have : ((p : ℚ) ^ 2) ^ 2 ≤ (-(x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2)) ^ 2 := by
        nlinarith [sq_pos_of_pos hp_pos]
      linarith
    have hp4_gt : 5 * (p : ℚ) ^ 3 < (p : ℚ) ^ 4 := by nlinarith [pow_pos hp_pos 3]
    linarith
  push Not at h6
  have h2x_pos : 0 < 2 * x + (p : ℚ) := by linarith
  have h2x_lt : 2 * x + (p : ℚ) < (5 / 2 : ℚ) * x := by linarith
  have hq_ub : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (5 / 2 : ℚ) * (p : ℚ) ^ 2 * x := by
    have h1' : 4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) :=
      mul_lt_mul_of_pos_right hqQ h2x_pos
    have h2' : (p : ℚ) ^ 2 * (2 * x + (p : ℚ)) < (p : ℚ) ^ 2 * ((5 / 2 : ℚ) * x) :=
      mul_lt_mul_of_pos_left h2x_lt (sq_pos_of_pos hp_pos)
    linarith
  have hx2_gt : 4 * (p : ℚ) ^ 2 < x ^ 2 := by nlinarith
  have hpoly : 12 * (p : ℚ) ^ 2 * x < 4 * (x ^ 3 - (p : ℚ) ^ 2 * x) := by
    have h3 : 3 * (p : ℚ) ^ 2 < x ^ 2 - (p : ℚ) ^ 2 := by linarith
    have hmul : 3 * (p : ℚ) ^ 2 * x < (x ^ 2 - (p : ℚ) ^ 2) * x :=
      mul_lt_mul_of_pos_right h3 (by linarith)
    linarith
  have h12 : (5 / 2 : ℚ) * (p : ℚ) ^ 2 * x < 12 * (p : ℚ) ^ 2 * x := by
    have : 0 < (p : ℚ) ^ 2 * x := mul_pos (sq_pos_of_pos hp_pos) (by linarith)
    linarith
  have hq0 : 0 ≤ 4 * (q : ℚ) ^ 2 := by positivity
  have hsq0 : 0 ≤ (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 := sq_nonneg _
  linarith

/-- Seven-interval Archimedean inequality showing `x(2Q) > p - 1`. -/
private theorem arch_dupl_diff_pos {p q : ℕ} (hp : 17 ≤ p) (hpq : 4 * q ^ 2 < p ^ 2)
    {x y : ℚ} (hy : y ≠ 0) (heqn : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2) :
    4 * ((p : ℚ) - 1) * y ^ 2 < (x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x := by
  have hid : ((x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x) -
      4 * ((p : ℚ) - 1) * y ^ 2 =
      (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 +
        4 * (x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2) -
        4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) := by
    rw [heqn]
    ring
  rw [← sub_pos, hid]
  rcases le_or_gt x 0 with hx | hx
  · exact arch_dupl_diff_pos_nonpos hp hpq hx hy heqn
  · exact arch_dupl_diff_pos_pos hp hpq hx hy heqn

private theorem four_sq_lt_sq_of_mul_pow_four_lt {p q : ℕ} (h : 32 * q ^ 4 < p ^ 4) :
    4 * q ^ 2 < p ^ 2 := by
  have hsq : (4 * q ^ 2) ^ 2 < (p ^ 2) ^ 2 := by
    have : (4 * q ^ 2) ^ 2 = 16 * q ^ 4 := by ring
    have : (p ^ 2) ^ 2 = p ^ 4 := by ring
    omega
  nlinarith

/-- For any nonzero rational point `Q` on `E_{(p,q)}`, `2 • Q` has `x`-coordinate `> p - 1`. -/
theorem x_two_nsmul_gt_of_some {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) {x y : ℚ}
    {hns : (curvePQRat p q).toAffine.Nonsingular x y}
    {x₂ y₂ : ℚ} {hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂}
    (h2 : 2 • Point.some x y hns = Point.some x₂ y₂ hns₂) :
    (p : ℚ) - 1 < x₂ := by
  have hy : y ≠ 0 := y_ne_zero_of_some hp hq hp5 hq5 hns
  have hx2 := x_two_nsmul_eq hns hy hns₂ h2
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq
  have h4q : 4 * q ^ 2 < p ^ 2 := four_sq_lt_sq_of_mul_pow_four_lt hpq
  have heqn : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 :=
    (curvePQRat_equation_iff p q x y).mp hns.1
  have hdiff := arch_dupl_diff_pos hp17 h4q hy heqn
  have hden : (0 : ℚ) < 4 * y ^ 2 := by positivity
  rw [hx2, lt_div_iff₀ hden]
  linarith

/-- Existence form of `x(2Q) > p - 1` for any `Q ≠ 0`. -/
theorem exists_two_nsmul_some_and_x_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) {Q : (curvePQRat p q).toAffine.Point}
    (hQ : Q ≠ 0) :
    ∃ x₂ y₂, ∃ hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂,
      2 • Q = Point.some x₂ y₂ hns₂ ∧ (p : ℚ) - 1 < x₂ := by
  rcases Q with _ | ⟨x, y, hns⟩
  · exact absurd rfl hQ
  have h2ne : 2 • Point.some x y hns ≠ 0 :=
    two_nsmul_ne_zero_of_ne_zero hp hq hp5 hq5 (Point.some_ne_zero hns)
  rcases h2eq : 2 • Point.some x y hns with _ | ⟨x₂, y₂, hns₂⟩
  · exact absurd h2eq h2ne
  exact ⟨x₂, y₂, hns₂, rfl, x_two_nsmul_gt_of_some hp hq hp5 hq5 hpq h2eq⟩

/-- For all `x ≠ 0`, `1 < zFactor p q x` whenever `32 q⁴ < p⁴`. -/
theorem one_lt_zFactor_of_ne_zero {p q : ℕ} (hpq : 32 * q ^ 4 < p ^ 4) {x : ℝ}
    (hx : x ≠ 0) : 1 < zFactor p q x := by
  have hp4_pos : 0 < p ^ 4 := lt_of_le_of_lt (Nat.zero_le _) hpq
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp4_pos
  have hp1 : 1 ≤ p := hp_pos
  have h16 : 16 * q ^ 4 < 2 * p ^ 6 := by
    have hpow : p ^ 4 ≤ p ^ 6 := Nat.pow_le_pow_right hp1 (by norm_num)
    omega
  have h16R : 16 * (q : ℝ) ^ 4 < 2 * (p : ℝ) ^ 6 := by exact_mod_cast h16
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hid : 2 * (p : ℝ) ^ 2 * (2 * (p : ℝ) ^ 2 * x ^ 2 - 8 * (q : ℝ) ^ 2 * x + (p : ℝ) ^ 4) =
      (2 * (p : ℝ) ^ 2 * x - 4 * (q : ℝ) ^ 2) ^ 2 + (2 * (p : ℝ) ^ 6 - 16 * (q : ℝ) ^ 4) := by
    ring
  have hpos : 0 < 2 * (p : ℝ) ^ 2 * x ^ 2 - 8 * (q : ℝ) ^ 2 * x + (p : ℝ) ^ 4 := by
    have hrhs : 0 < (2 * (p : ℝ) ^ 2 * x - 4 * (q : ℝ) ^ 2) ^ 2 +
        (2 * (p : ℝ) ^ 6 - 16 * (q : ℝ) ^ 4) := by
      have hsq : 0 ≤ (2 * (p : ℝ) ^ 2 * x - 4 * (q : ℝ) ^ 2) ^ 2 := sq_nonneg _
      linarith
    nlinarith [sq_pos_of_pos hpR]
  have hx4 : 0 < x ^ 4 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 hx)
  rw [zFactor_def, one_lt_div hx4]
  linarith

/-- For `17 ≤ p`, `32 q⁴ < p⁴`, and `x > p - 1`, `1 < zFactor p q x < 5`. -/
theorem one_lt_zFactor_and_lt_five {p q : ℕ} (hp : 17 ≤ p) (hpq : 32 * q ^ 4 < p ^ 4)
    {x : ℝ} (hx : (p : ℝ) - 1 < x) :
    1 < zFactor p q x ∧ zFactor p q x < 5 := by
  have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hx_pos : 0 < x := by linarith
  have hx4 : 0 < x ^ 4 := pow_pos hx_pos 4
  refine ⟨one_lt_zFactor_of_ne_zero hpq hx_pos.ne', ?_⟩
  rw [zFactor_def, div_lt_iff₀ hx4]
  have hp_lt : (p : ℝ) < (17 / 16 : ℝ) * x := by linarith
  have hsum : x ^ 2 + (p : ℝ) ^ 2 < (545 / 256 : ℝ) * x ^ 2 := by
    have hp2 : (p : ℝ) ^ 2 < ((17 / 16 : ℝ) * x) ^ 2 := by nlinarith
    linarith
  have hsq : (x ^ 2 + (p : ℝ) ^ 2) ^ 2 < ((545 / 256 : ℝ) * x ^ 2) ^ 2 := by
    have hnonneg : 0 ≤ x ^ 2 + (p : ℝ) ^ 2 := by positivity
    nlinarith
  have h5 : ((545 / 256 : ℝ) * x ^ 2) ^ 2 < 5 * x ^ 4 := by
    have : ((545 / 256 : ℝ) * x ^ 2) ^ 2 = (297025 / 65536 : ℝ) * x ^ 4 := by ring
    linarith
  have hq : 0 ≤ 8 * (q : ℝ) ^ 2 * x := by positivity
  linarith

/-! ### Arithmetic duplication and gcd bound under `Squarefree (deltaPrime p q)` -/

/-- Under `y ≠ 0`, `2 • some x y hns = some x₂ y₂ hns₂` has `x₂ = duplF / duplG` with
`0 < duplM` and `0 < duplG`. -/
theorem duplF_div_duplG_eq {p q : ℕ} {x y : ℚ}
    (hns : (curvePQRat p q).toAffine.Nonsingular x y) (hy : y ≠ 0)
    {x₂ y₂ : ℚ} (hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂)
    (h2 : 2 • Point.some x y hns = Point.some x₂ y₂ hns₂) :
    0 < duplM p q x.num (x.den : ℤ) ∧
      0 < duplG p q x.num (x.den : ℤ) ∧
      x₂ = (duplF p q x.num (x.den : ℤ) : ℚ) / (duplG p q x.num (x.den : ℤ) : ℚ) := by
  set a : ℤ := x.num
  set d : ℤ := (x.den : ℤ)
  set c : ℤ := y.num
  set e : ℤ := (y.den : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr x.den_pos
  have he_pos : 0 < e := Int.natCast_pos.mpr y.den_pos
  have hxd : x = (a : ℚ) / (d : ℚ) := (Rat.num_div_den x).symm
  have hyd : y = (c : ℚ) / (e : ℚ) := (Rat.num_div_den y).symm
  have heqn : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 :=
    (curvePQRat_equation_iff p q x y).mp hns.1
  have hmQ : ((c ^ 2 * d ^ 3 : ℤ) : ℚ) = ((e ^ 2 * duplM p q a d : ℤ) : ℚ) := by
    rw [duplM_def]
    push_cast
    have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
    have he0 : (e : ℚ) ≠ 0 := Int.cast_ne_zero.mpr he_pos.ne'
    rw [hxd, hyd] at heqn
    field_simp [hd0, he0] at heqn
    linear_combination heqn
  have hm : c ^ 2 * d ^ 3 = e ^ 2 * duplM p q a d := Int.cast_injective hmQ
  have hc0 : c ≠ 0 := Rat.num_ne_zero.mpr hy
  have hlhs : 0 < c ^ 2 * d ^ 3 := mul_pos (sq_pos_of_ne_zero hc0) (pow_pos hd_pos 3)
  have hM_pos : 0 < duplM p q a d := by
    have : 0 < e ^ 2 * duplM p q a d := hm ▸ hlhs
    exact pos_of_mul_pos_right this (sq_nonneg e)
  have hG_pos : 0 < duplG p q a d := by
    rw [duplG_def]
    exact mul_pos (mul_pos (by norm_num) hd_pos) hM_pos
  have hx2 := x_two_nsmul_eq hns hy hns₂ h2
  refine ⟨hM_pos, hG_pos, ?_⟩
  rw [hx2, heqn, hxd, duplF_def, duplG_def, duplM_def]
  push_cast
  have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
  have hM0 : ((a : ℚ) ^ 3 - (p : ℚ) ^ 2 * (a : ℚ) * (d : ℚ) ^ 2 +
      (q : ℚ) ^ 2 * (d : ℚ) ^ 3) ≠ 0 := by
    have : ((duplM p q a d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_pos.ne'
    rw [duplM_def] at this
    push_cast at this
    exact this
  field_simp [hd0, hM0]

private theorem sq_eq_eight_mul_add_one {n : ℤ} (hn : ¬ (2 : ℤ) ∣ n) :
    ∃ t : ℤ, n ^ 2 = 8 * t + 1 := by
  have hm : n % 2 = 1 := by omega
  set k : ℤ := n / 2
  have hnk : n = 2 * k + 1 := by omega
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · set m : ℤ := k / 2
    have hkm : k = 2 * m := by omega
    refine ⟨2 * m ^ 2 + m, ?_⟩
    rw [hnk, hkm]
    ring
  · set m : ℤ := k / 2
    have hkm : k = 2 * m + 1 := by omega
    refine ⟨2 * m ^ 2 + 3 * m + 1, ?_⟩
    rw [hnk, hkm]
    ring

private theorem not_eight_dvd_duplF {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    {a d : ℤ} (had : IsCoprime a d) : ¬ (8 : ℤ) ∣ duplF p q a d := by
  have hodd_p : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    intro h
    have hd : 2 ∣ p := Int.natCast_dvd_natCast.mp h
    have := ((Nat.dvd_prime hp).mp hd).resolve_left (by omega)
    omega
  intro ⟨m, hm⟩
  rw [duplF_def] at hm
  by_cases hd2 : (2 : ℤ) ∣ d
  · obtain ⟨d0, rfl⟩ := hd2
    have ha2 : ¬ (2 : ℤ) ∣ a := by
      rintro ⟨a0, rfl⟩
      rcases had with ⟨u, v, huv⟩
      have hdiv : (2 : ℤ) ∣ u * (2 * a0) + v * (2 * d0) := ⟨u * a0 + v * d0, by ring⟩
      rw [huv] at hdiv
      omega
    obtain ⟨ta, hta⟩ := sq_eq_eight_mul_add_one ha2
    have hid : (a ^ 2 + (p : ℤ) ^ 2 * (2 * d0) ^ 2) ^ 2 -
        8 * (q : ℤ) ^ 2 * a * (2 * d0) ^ 3 =
        8 * (8 * ta ^ 2 + 2 * ta + (p : ℤ) ^ 2 * d0 ^ 2 * (8 * ta + 1) +
          2 * (p : ℤ) ^ 4 * d0 ^ 4 - 8 * (q : ℤ) ^ 2 * a * d0 ^ 3) + 1 := by
      rw [hta]
      ring
    rw [hid] at hm
    omega
  · by_cases ha2 : (2 : ℤ) ∣ a
    · obtain ⟨a0, rfl⟩ := ha2
      have hpd_odd : ¬ (2 : ℤ) ∣ ((p : ℤ) * d) := by
        have hp2_prime : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
        intro h2
        rcases hp2_prime.dvd_or_dvd h2 with h2p | h2d
        · exact hodd_p h2p
        · exact hd2 h2d
      obtain ⟨t, ht⟩ := sq_eq_eight_mul_add_one hpd_odd
      have hid : ((2 * a0) ^ 2 + (p : ℤ) ^ 2 * d ^ 2) ^ 2 -
          8 * (q : ℤ) ^ 2 * (2 * a0) * d ^ 3 =
          8 * (2 * a0 ^ 4 + a0 ^ 2 * (8 * t + 1) + 8 * t ^ 2 + 2 * t -
            2 * (q : ℤ) ^ 2 * a0 * d ^ 3) + 1 := by
        have hpd_sq : (p : ℤ) ^ 2 * d ^ 2 = 8 * t + 1 := by
          have : (p : ℤ) ^ 2 * d ^ 2 = ((p : ℤ) * d) ^ 2 := by ring
          rw [this, ht]
        rw [hpd_sq]
        ring
      rw [hid] at hm
      omega
    · obtain ⟨ta, hta⟩ := sq_eq_eight_mul_add_one ha2
      obtain ⟨td, htd⟩ := sq_eq_eight_mul_add_one hd2
      obtain ⟨tp, htp⟩ := sq_eq_eight_mul_add_one hodd_p
      have hid : (a ^ 2 + (p : ℤ) ^ 2 * d ^ 2) ^ 2 - 8 * (q : ℤ) ^ 2 * a * d ^ 3 =
          8 * (8 * (ta + tp + td + 8 * tp * td) ^ 2 +
            4 * (ta + tp + td + 8 * tp * td) - (q : ℤ) ^ 2 * a * d ^ 3) + 4 := by
        have hsum : a ^ 2 + (p : ℤ) ^ 2 * d ^ 2 =
            8 * (ta + tp + td + 8 * tp * td) + 2 := by
          rw [hta, htp, htd]
          ring
        rw [hsum]
        ring
      rw [hid] at hm
      omega

private theorem sq_dvd_of_sq_dvd_mul_left {r k x : ℤ} (hr : Prime r) (hn : ¬ r ∣ k)
    (h : r ^ 2 ∣ k * x) : r ^ 2 ∣ x := by
  have h1 : r ∣ k * x := dvd_trans (dvd_pow_self r (by norm_num)) h
  have hx1 : r ∣ x := (hr.dvd_or_dvd h1).resolve_left hn
  rcases hx1 with ⟨y, rfl⟩
  rcases h with ⟨z, hz⟩
  have h2 : r * (k * y) = r * (r * z) := by
    calc r * (k * y) = k * (r * y) := by ring
      _ = r ^ 2 * z := hz
      _ = r * (r * z) := by ring
  have hky : k * y = r * z := mul_left_cancel₀ hr.ne_zero h2
  have hy : r ∣ y := (hr.dvd_or_dvd ⟨z, hky⟩).resolve_left hn
  rcases hy with ⟨w, rfl⟩
  exact ⟨w, by ring⟩

private theorem not_odd_prime_dvd_gcd {p q : ℕ} (hsq : Squarefree (deltaPrime p q))
    {a d c e : ℤ} (had : IsCoprime a d) (hce : IsCoprime c e)
    (hm : c ^ 2 * d ^ 3 = e ^ 2 * duplM p q a d)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hrF : (r : ℤ) ∣ duplF p q a d) (hrG : (r : ℤ) ∣ duplG p q a d) : False := by
  have hrZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hnd : ¬ (r : ℤ) ∣ d := by
    intro hd
    have ha4 : (r : ℤ) ∣ a ^ 4 := by
      have hid : a ^ 4 = duplF p q a d - d * (2 * a ^ 2 * (p : ℤ) ^ 2 * d +
          (p : ℤ) ^ 4 * d ^ 3 - 8 * (q : ℤ) ^ 2 * a * d ^ 2) := by
        rw [duplF_def]
        ring
      rw [hid]
      exact dvd_sub hrF (dvd_mul_of_dvd_left hd _)
    have ha : (r : ℤ) ∣ a := hrZ.dvd_of_dvd_pow ha4
    rcases had with ⟨u, v, huv⟩
    have h1 : (r : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hd v)
    exact hrZ.not_dvd_one h1
  have hn4 : ¬ (r : ℤ) ∣ (4 : ℤ) := by
    intro h4
    have h4N : r ∣ 4 := Int.natCast_dvd_natCast.mp h4
    have h2N : r ∣ 2 ^ 2 := by simpa using h4N
    have hr_eq : r = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow h2N)).resolve_left
      hr.ne_one
    exact hr2 hr_eq
  have hrM : (r : ℤ) ∣ duplM p q a d := by
    rw [duplG_def] at hrG
    rcases hrZ.dvd_or_dvd hrG with h4d | hM
    · rcases hrZ.dvd_or_dvd h4d with h4 | hd
      · exact absurd h4 hn4
      · exact absurd hd hnd
    · exact hM
  have hnd3 : ¬ (r : ℤ) ∣ d ^ 3 := fun hd3 ↦ hnd (hrZ.dvd_of_dvd_pow hd3)
  have hrc : (r : ℤ) ∣ c := by
    have hcd : (r : ℤ) ∣ c ^ 2 * d ^ 3 := by
      rw [hm]
      exact dvd_mul_of_dvd_right hrM _
    exact hrZ.dvd_of_dvd_pow ((hrZ.dvd_or_dvd hcd).resolve_right hnd3)
  have hne : ¬ (r : ℤ) ∣ e := by
    intro he
    rcases hce with ⟨u, v, huv⟩
    have h1 : (r : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hrc u) (dvd_mul_of_dvd_right he v)
    exact hrZ.not_dvd_one h1
  have hne2 : ¬ (r : ℤ) ∣ e ^ 2 := fun he2 ↦ hne (hrZ.dvd_of_dvd_pow he2)
  have hr2M : (r : ℤ) ^ 2 ∣ duplM p q a d := by
    have hr2cd : (r : ℤ) ^ 2 ∣ e ^ 2 * duplM p q a d := by
      rw [← hm]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hrc 2) _
    exact sq_dvd_of_sq_dvd_mul_left hrZ hne2 hr2cd
  set U : ℤ := 3 * a ^ 2 - (p : ℤ) ^ 2 * d ^ 2
  set M : ℤ := duplM p q a d
  have hU2_eq : U ^ 2 = duplF p q a d + 8 * a * M := by
    rw [duplF_def]
    dsimp [U, M]
    rw [duplM_def]
    ring
  have hrU : (r : ℤ) ∣ U := by
    have hrU2 : (r : ℤ) ∣ U ^ 2 := by
      rw [hU2_eq]
      exact dvd_add hrF (dvd_mul_of_dvd_right hrM _)
    exact hrZ.dvd_of_dvd_pow hrU2
  have hr2U2 : (r : ℤ) ^ 2 ∣ U ^ 2 := pow_dvd_pow_of_dvd hrU 2
  have hidDelta : d ^ 6 * deltaPrime p q =
      (9 * a ^ 2 - 4 * U) * U ^ 2 - (108 * a ^ 3 - 54 * a * U + 27 * M) * M := by
    rw [deltaPrime_def]
    dsimp [U, M]
    rw [duplM_def]
    ring
  have hr2dDelta : (r : ℤ) ^ 2 ∣ d ^ 6 * deltaPrime p q := by
    rw [hidDelta]
    exact dvd_sub (dvd_mul_of_dvd_right hr2U2 _) (dvd_mul_of_dvd_right hr2M _)
  have hnd6 : ¬ (r : ℤ) ∣ d ^ 6 := fun hd6 ↦ hnd (hrZ.dvd_of_dvd_pow hd6)
  have hr2Delta : (r : ℤ) ^ 2 ∣ deltaPrime p q :=
    sq_dvd_of_sq_dvd_mul_left hrZ hnd6 hr2dDelta
  have hunit : IsUnit (r : ℤ) := hsq (r : ℤ) (by simpa [sq] using hr2Delta)
  exact hrZ.not_isUnit hunit

/-- Under `Squarefree (deltaPrime p q)`, `gcd (duplF p q a d) (duplG p q a d) ∣ 4`. -/
theorem gcd_duplF_duplG_dvd_four {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hsq : Squarefree (deltaPrime p q)) {a d c e : ℤ} (had : IsCoprime a d)
    (hce : IsCoprime c e) (hc : c ≠ 0) (hd : 0 < d)
    (hm : c ^ 2 * d ^ 3 = e ^ 2 * duplM p q a d) :
    Int.gcd (duplF p q a d) (duplG p q a d) ∣ 4 := by
  set g : ℕ := Int.gcd (duplF p q a d) (duplG p q a d)
  have hM_pos : 0 < duplM p q a d := by
    have hlhs : 0 < c ^ 2 * d ^ 3 := mul_pos (sq_pos_of_ne_zero hc) (pow_pos hd 3)
    exact pos_of_mul_pos_right (hm ▸ hlhs) (sq_nonneg e)
  have hG_ne : duplG p q a d ≠ 0 := by
    rw [duplG_def]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hd.ne') hM_pos.ne'
  have hg_ne : g ≠ 0 := fun hg0 ↦ hG_ne (Int.gcd_eq_zero_iff.mp hg0).2
  have hn8 : ¬ 8 ∣ g := by
    intro h8
    apply not_eight_dvd_duplF hp hp5 had
    exact dvd_trans (Int.natCast_dvd_natCast.mpr h8) (Int.gcd_dvd_left _ _)
  have hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ g := by
    intro r hr hr2 hrg
    exact not_odd_prime_dvd_gcd hsq had hce hm hr hr2
      (dvd_trans (Int.natCast_dvd_natCast.mpr hrg) (Int.gcd_dvd_left _ _))
      (dvd_trans (Int.natCast_dvd_natCast.mpr hrg) (Int.gcd_dvd_right _ _))
  by_cases h2 : 2 ∣ g
  · obtain ⟨g1, hg1⟩ := h2
    have hg1_ne : g1 ≠ 0 := fun h0 ↦ hg_ne (by omega)
    by_cases h21 : 2 ∣ g1
    · obtain ⟨g2, hg2⟩ := h21
      have hg2_ne : g2 ≠ 0 := fun h0 ↦ hg1_ne (by omega)
      have hn22 : ¬ 2 ∣ g2 := fun h22 ↦ hn8 ⟨g2 / 2, by omega⟩
      have hg2_eq : g2 = 1 := by
        by_contra hne
        have hm_prime : g2.minFac.Prime := Nat.minFac_prime hne
        have hm_dvd : g2.minFac ∣ g2 := Nat.minFac_dvd g2
        have hm_ne2 : g2.minFac ≠ 2 := fun h ↦ hn22 (h ▸ hm_dvd)
        exact hodd g2.minFac hm_prime hm_ne2 (dvd_trans hm_dvd ⟨4, by omega⟩)
      rw [hg1, hg2, hg2_eq]
    · have hg1_eq : g1 = 1 := by
        by_contra hne
        have hm_prime : g1.minFac.Prime := Nat.minFac_prime hne
        have hm_dvd : g1.minFac ∣ g1 := Nat.minFac_dvd g1
        have hm_ne2 : g1.minFac ≠ 2 := fun h ↦ h21 (h ▸ hm_dvd)
        exact hodd g1.minFac hm_prime hm_ne2 (dvd_trans hm_dvd ⟨2, by omega⟩)
      rw [hg1, hg1_eq]
      norm_num
  · have hg_eq : g = 1 := by
      by_contra hne
      have hm_prime : g.minFac.Prime := Nat.minFac_prime hne
      have hm_dvd : g.minFac ∣ g := Nat.minFac_dvd g
      have hm_ne2 : g.minFac ≠ 2 := fun h ↦ h2 (h ▸ hm_dvd)
      exact hodd g.minFac hm_prime hm_ne2 hm_dvd
    rw [hg_eq]
    norm_num

private theorem naiveHeight_some_eq_log_mulHeight₁ {p q : ℕ} {x y : ℚ}
    (hns : (curvePQRat p q).toAffine.Nonsingular x y) :
    (Point.some x y hns).naiveHeight = Real.log (Height.mulHeight₁ x) := by
  rw [Point.naiveHeight_eq_logHeight₁, Height.logHeight₁_eq_log_mulHeight₁, Point.xRep_some]
  rfl

private theorem mulHeight₁_of_gt_one {x : ℚ} (hx : 1 < x) :
    0 < x.num ∧ (x.den : ℤ) < x.num ∧ Height.mulHeight₁ x = (x.num : ℝ) := by
  have hd_pos : 0 < (x.den : ℤ) := Int.natCast_pos.mpr x.den_pos
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hdQ : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.den_pos
  have hlt : (x.den : ℚ) < (x.num : ℚ) := by
    rw [hx_eq, one_lt_div hdQ] at hx
    exact hx
  have hda : (x.den : ℤ) < x.num := by exact_mod_cast hlt
  have ha_pos : 0 < x.num := lt_trans hd_pos hda
  refine ⟨ha_pos, hda, ?_⟩
  have hxdZ : x = (x.num : ℚ) / ((x.den : ℤ) : ℚ) := by
    push_cast
    exact (Rat.num_div_den x).symm
  conv_lhs => rw [hxdZ]
  rw [Rat.mulHeight₁_intCast_div_of_isCoprime x.isCoprime_num_den]
  have haR : (0 : ℝ) < (x.num : ℝ) := Int.cast_pos.mpr ha_pos
  have hdR : (0 : ℝ) < ((x.den : ℤ) : ℝ) := Int.cast_pos.mpr hd_pos
  have hdaR : ((x.den : ℤ) : ℝ) < (x.num : ℝ) := by exact_mod_cast hda
  rw [abs_of_pos haR, abs_of_pos hdR, max_eq_left hdaR.le]

private theorem duplF_eq_num_pow_mul_zFactor {p q : ℕ} {x : ℚ} (hx : x ≠ 0) :
    (duplF p q x.num (x.den : ℤ) : ℝ) = (x.num : ℝ) ^ 4 * zFactor p q (x : ℝ) := by
  have hdR : ((x.den : ℤ) : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxR : (x : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hx
  have hx_eq : (x : ℝ) = (x.num : ℝ) / ((x.den : ℤ) : ℝ) := by
    have : x = (x.num : ℚ) / ((x.den : ℤ) : ℚ) := by
      simpa using (Rat.num_div_den x).symm
    exact_mod_cast this
  rw [zFactor_def, duplF_def, hx_eq]
  push_cast
  have hnum0 : (x.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  field_simp [hdR, hnum0]

/-- Doubling upper bound on naive height for `x(Q) > p - 1` (no `Squarefree` needed). -/
theorem two_nsmul_naiveHeight_lt_of_x_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) {x y : ℚ}
    {hns : (curvePQRat p q).toAffine.Nonsingular x y} (hx : (p : ℚ) - 1 < x)
    {x₂ y₂ : ℚ} {hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂}
    (h2 : 2 • Point.some x y hns = Point.some x₂ y₂ hns₂) :
    (2 • Point.some x y hns).naiveHeight < 4 * (Point.some x y hns).naiveHeight + Real.log 5 := by
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq
  have hpQ : (17 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp17
  have hx1 : 1 < x := by linarith
  have hx2_gt : (p : ℚ) - 1 < x₂ := x_two_nsmul_gt_of_some hp hq hp5 hq5 hpq h2
  have hx2_1 : 1 < x₂ := by linarith
  have hy : y ≠ 0 := y_ne_zero_of_some hp hq hp5 hq5 hns
  obtain ⟨hM_pos, hG_pos, hx2_eq⟩ := duplF_div_duplG_eq hns hy hns₂ h2
  have hGF : duplG p q x.num (x.den : ℤ) < duplF p q x.num (x.den : ℤ) := by
    have hG_posQ : (0 : ℚ) < (duplG p q x.num (x.den : ℤ) : ℚ) := Int.cast_pos.mpr hG_pos
    rw [hx2_eq, one_lt_div hG_posQ] at hx2_1
    exact_mod_cast hx2_1
  have hmul_le : Height.mulHeight₁ x₂ ≤ (duplF p q x.num (x.den : ℤ) : ℝ) := by
    rw [hx2_eq]
    have hle := Rat.mulHeight₁_intCast_div_le (duplF p q x.num (x.den : ℤ)) hG_pos.ne'
    have hF_pos : (0 : ℝ) < (duplF p q x.num (x.den : ℤ) : ℝ) :=
      Int.cast_pos.mpr (lt_trans hG_pos hGF)
    have hG_posR : (0 : ℝ) < (duplG p q x.num (x.den : ℤ) : ℝ) := Int.cast_pos.mpr hG_pos
    have hGF_R : (duplG p q x.num (x.den : ℤ) : ℝ) < (duplF p q x.num (x.den : ℤ) : ℝ) := by
      exact_mod_cast hGF
    rw [abs_of_pos hF_pos, abs_of_pos hG_posR, max_eq_left hGF_R.le] at hle
    exact hle
  obtain ⟨ha_pos, _, hmhx⟩ := mulHeight₁_of_gt_one hx1
  have hxR : (p : ℝ) - 1 < (x : ℝ) := by exact_mod_cast hx
  have hz5 := (one_lt_zFactor_and_lt_five hp17 hpq hxR).2
  have haR : (0 : ℝ) < (x.num : ℝ) := Int.cast_pos.mpr ha_pos
  have ha4 : (0 : ℝ) < (x.num : ℝ) ^ 4 := pow_pos haR 4
  have hF_lt : (duplF p q x.num (x.den : ℤ) : ℝ) < 5 * (x.num : ℝ) ^ 4 := by
    rw [duplF_eq_num_pow_mul_zFactor (by linarith)]
    nlinarith [mul_lt_mul_of_pos_left hz5 ha4]
  have hmh_lt : Height.mulHeight₁ x₂ < 5 * (x.num : ℝ) ^ 4 := lt_of_le_of_lt hmul_le hF_lt
  rw [h2, naiveHeight_some_eq_log_mulHeight₁, naiveHeight_some_eq_log_mulHeight₁, hmhx]
  have hlog_lt : Real.log (Height.mulHeight₁ x₂) < Real.log (5 * (x.num : ℝ) ^ 4) :=
    Real.log_lt_log (Height.mulHeight₁_pos x₂) hmh_lt
  rw [Real.log_mul (by norm_num) ha4.ne', Real.log_pow] at hlog_lt
  norm_num at hlog_lt
  linarith

private theorem isCoprime_div_gcd {A B : ℤ} (hB : B ≠ 0) :
    IsCoprime (A / (Int.gcd A B : ℤ)) (B / (Int.gcd A B : ℤ)) := by
  set g : ℤ := (Int.gcd A B : ℤ)
  have hg_ne : g ≠ 0 := by
    intro h0
    have : Int.gcd A B = 0 := Int.ofNat_eq_zero.mp h0
    exact hB (Int.gcd_eq_zero_iff.mp this).2
  have hA : A = g * (A / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left A B)).symm
  have hB' : B = g * (B / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right A B)).symm
  have hbez := Int.gcd_eq_gcd_ab A B
  refine ⟨Int.gcdA A B, Int.gcdB A B, ?_⟩
  apply mul_left_cancel₀ hg_ne
  calc g * (Int.gcdA A B * (A / g) + Int.gcdB A B * (B / g))
      = g * (A / g) * Int.gcdA A B + g * (B / g) * Int.gcdB A B := by ring
    _ = A * Int.gcdA A B + B * Int.gcdB A B := by rw [← hA, ← hB']
    _ = g * 1 := by rw [mul_one, ← hbez]

private theorem mulHeight₁_dupl_ge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) (hsq : Squarefree (deltaPrime p q))
    {x y : ℚ} (hns : (curvePQRat p q).toAffine.Nonsingular x y)
    {x₂ y₂ : ℚ} (hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂)
    (h2 : 2 • Point.some x y hns = Point.some x₂ y₂ hns₂) :
    (duplF p q x.num (x.den : ℤ) : ℝ) / 4 ≤ Height.mulHeight₁ x₂ := by
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq
  have hpQ : (17 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp17
  have hx2_gt : (p : ℚ) - 1 < x₂ := x_two_nsmul_gt_of_some hp hq hp5 hq5 hpq h2
  have hx2_1 : 1 < x₂ := by linarith
  have hy : y ≠ 0 := y_ne_zero_of_some hp hq hp5 hq5 hns
  obtain ⟨_, hG_pos, hx2_eq⟩ := duplF_div_duplG_eq hns hy hns₂ h2
  set a : ℤ := x.num
  set d : ℤ := (x.den : ℤ)
  set c : ℤ := y.num
  set e : ℤ := (y.den : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr x.den_pos
  have he_pos : 0 < e := Int.natCast_pos.mpr y.den_pos
  have hc0 : c ≠ 0 := Rat.num_ne_zero.mpr hy
  have hmQ : ((c ^ 2 * d ^ 3 : ℤ) : ℚ) = ((e ^ 2 * duplM p q a d : ℤ) : ℚ) := by
    have heqn : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 :=
      (curvePQRat_equation_iff p q x y).mp hns.1
    rw [duplM_def]
    push_cast
    have hxd : x = (a : ℚ) / (d : ℚ) := (Rat.num_div_den x).symm
    have hyd : y = (c : ℚ) / (e : ℚ) := (Rat.num_div_den y).symm
    have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
    have he0 : (e : ℚ) ≠ 0 := Int.cast_ne_zero.mpr he_pos.ne'
    rw [hxd, hyd] at heqn
    field_simp [hd0, he0] at heqn
    linear_combination heqn
  have hm : c ^ 2 * d ^ 3 = e ^ 2 * duplM p q a d := Int.cast_injective hmQ
  have hgcd := gcd_duplF_duplG_dvd_four hp hp5 hsq x.isCoprime_num_den y.isCoprime_num_den hc0
    hd_pos hm
  set g : ℕ := Int.gcd (duplF p q a d) (duplG p q a d)
  have hG_ne_zero : duplG p q a d ≠ 0 := hG_pos.ne'
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦
    hG_ne_zero (Int.gcd_eq_zero_iff.mp h0).2
  have hg_le4 : g ≤ 4 := Nat.le_of_dvd (by decide) hgcd
  set F' : ℤ := duplF p q a d / (g : ℤ)
  set G' : ℤ := duplG p q a d / (g : ℤ)
  have hgZ_pos : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
  have hF_eq : duplF p q a d = (g : ℤ) * F' :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
  have hG_eq : duplG p q a d = (g : ℤ) * G' :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have hx2_eq' : x₂ = (F' : ℚ) / (G' : ℚ) := by
    rw [hx2_eq, hF_eq, hG_eq]
    push_cast
    have hgQ : ((g : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hgZ_pos.ne'
    field_simp [hgQ]
  have hG'_pos : 0 < G' := by
    have : 0 < (g : ℤ) * G' := hG_eq ▸ hG_pos
    exact pos_of_mul_pos_right this hgZ_pos.le
  have hGF' : G' < F' := by
    have hGQ : (0 : ℚ) < (G' : ℚ) := Int.cast_pos.mpr hG'_pos
    rw [hx2_eq', one_lt_div hGQ] at hx2_1
    exact_mod_cast hx2_1
  have hcop : IsCoprime F' G' := isCoprime_div_gcd hG_pos.ne'
  rw [hx2_eq', Rat.mulHeight₁_intCast_div_of_isCoprime hcop]
  have hF'_pos : (0 : ℝ) < (F' : ℝ) := Int.cast_pos.mpr (lt_trans hG'_pos hGF')
  have hG'_posR : (0 : ℝ) < (G' : ℝ) := Int.cast_pos.mpr hG'_pos
  have hGF'_R : (G' : ℝ) < (F' : ℝ) := by exact_mod_cast hGF'
  rw [abs_of_pos hF'_pos, abs_of_pos hG'_posR, max_eq_left hGF'_R.le]
  have hF_eqR : (duplF p q a d : ℝ) = (g : ℝ) * (F' : ℝ) := by
    have : (duplF p q a d : ℝ) = ((g : ℤ) : ℝ) * (F' : ℝ) := by exact_mod_cast hF_eq
    simpa using this
  have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hgR_le : (g : ℝ) ≤ 4 := by exact_mod_cast hg_le4
  have hmul : (g : ℝ) * (F' : ℝ) ≤ 4 * (F' : ℝ) := mul_le_mul_of_nonneg_right hgR_le hF'_pos.le
  linarith

/-- Doubling lower bound on naive height for `x(Q) > p - 1` under `Squarefree (deltaPrime p q)`. -/
theorem two_nsmul_naiveHeight_gt_of_x_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) (hsq : Squarefree (deltaPrime p q))
    {x y : ℚ} {hns : (curvePQRat p q).toAffine.Nonsingular x y} (hx : (p : ℚ) - 1 < x)
    {x₂ y₂ : ℚ} {hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂}
    (h2 : 2 • Point.some x y hns = Point.some x₂ y₂ hns₂) :
    4 * (Point.some x y hns).naiveHeight - Real.log 4 < (2 • Point.some x y hns).naiveHeight := by
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq
  have hpQ : (17 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp17
  have hx1 : 1 < x := by linarith
  obtain ⟨ha_pos, _, hmhx⟩ := mulHeight₁_of_gt_one hx1
  have hxR : (p : ℝ) - 1 < (x : ℝ) := by exact_mod_cast hx
  have hz1 := (one_lt_zFactor_and_lt_five hp17 hpq hxR).1
  have haR : (0 : ℝ) < (x.num : ℝ) := Int.cast_pos.mpr ha_pos
  have ha4 : (0 : ℝ) < (x.num : ℝ) ^ 4 := pow_pos haR 4
  have hF_gt : (x.num : ℝ) ^ 4 < (duplF p q x.num (x.den : ℤ) : ℝ) := by
    rw [duplF_eq_num_pow_mul_zFactor (by linarith)]
    nlinarith [mul_lt_mul_of_pos_left hz1 ha4]
  have hge := mulHeight₁_dupl_ge hp hq hp5 hq5 hpq hsq hns hns₂ h2
  have hmh_gt : (x.num : ℝ) ^ 4 / 4 < Height.mulHeight₁ x₂ := by linarith
  rw [h2, naiveHeight_some_eq_log_mulHeight₁, naiveHeight_some_eq_log_mulHeight₁, hmhx]
  have hlog_gt : Real.log ((x.num : ℝ) ^ 4 / 4) < Real.log (Height.mulHeight₁ x₂) :=
    Real.log_lt_log (by positivity) hmh_gt
  rw [Real.log_div ha4.ne' (by norm_num), Real.log_pow] at hlog_gt
  norm_num at hlog_gt
  linarith

/-- Doubling lower bound on naive height for any `Q ≠ 0` under `Squarefree (deltaPrime p q)`. -/
theorem two_nsmul_naiveHeight_gt_of_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) (hsq : Squarefree (deltaPrime p q))
    {Q : (curvePQRat p q).toAffine.Point} (hQ : Q ≠ 0) :
    Real.log ((p : ℝ) ^ 4 / 2) - Real.log 4 < (2 • Q).naiveHeight := by
  rcases Q with _ | ⟨x, y, hns⟩
  · exact absurd rfl hQ
  have h2ne := two_nsmul_ne_zero_of_ne_zero hp hq hp5 hq5 (Point.some_ne_zero hns)
  rcases h2 : 2 • Point.some x y hns with _ | ⟨x₂, y₂, hns₂⟩
  · exact absurd h2 h2ne
  have hge := mulHeight₁_dupl_ge hp hq hp5 hq5 hpq hsq hns hns₂ h2
  have hd_pos : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
  have hF2 := two_mul_duplF_gt hpq x.num hd_pos
  have hd1 : (1 : ℤ) ≤ (x.den : ℤ) ^ 4 := one_le_pow₀ (Int.natCast_pos.mpr x.den_pos)
  have hp4_pos : 0 < (p : ℤ) ^ 4 := by
    have : 0 < p ^ 4 := lt_of_le_of_lt (Nat.zero_le _) hpq
    exact_mod_cast this
  have hF_gtZ : (p : ℤ) ^ 4 < 2 * duplF p q x.num (x.den : ℤ) := by
    have : (p : ℤ) ^ 4 ≤ (p : ℤ) ^ 4 * (x.den : ℤ) ^ 4 :=
      le_mul_of_one_le_right hp4_pos.le hd1
    omega
  have hF_gtR : (p : ℝ) ^ 4 / 2 < (duplF p q x.num (x.den : ℤ) : ℝ) := by
    have hcast : (p : ℝ) ^ 4 < 2 * (duplF p q x.num (x.den : ℤ) : ℝ) := by exact_mod_cast hF_gtZ
    linarith
  have hmh_gt : (p : ℝ) ^ 4 / 2 / 4 < Height.mulHeight₁ x₂ := by linarith
  have hpR_pos : 0 < (p : ℝ) ^ 4 / 2 / 4 := by
    have : (0 : ℝ) < (p : ℝ) ^ 4 := by exact_mod_cast hp4_pos
    positivity
  have hlog_gt : Real.log ((p : ℝ) ^ 4 / 2 / 4) < Real.log (Height.mulHeight₁ x₂) :=
    Real.log_lt_log hpR_pos hmh_gt
  rw [Real.log_div (by positivity) (by norm_num)] at hlog_gt
  rw [naiveHeight_some_eq_log_mulHeight₁]
  exact hlog_gt

/-! ### Telescoping to `silvCanonicalHeight`: Theorems 2.2 and 2.3 -/

private theorem two_pow_add_one_nsmul_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) {P : (curvePQRat p q).toAffine.Point}
    {x₂ y₂ : ℚ} {hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂}
    (h2P : 2 • P = Point.some x₂ y₂ hns₂) (hx₂ : (p : ℚ) - 1 < x₂) :
    ∀ k : ℕ, ∃ x y, ∃ hns : (curvePQRat p q).toAffine.Nonsingular x y,
      (2 ^ (k + 1)) • P = Point.some x y hns ∧ (p : ℚ) - 1 < x := by
  intro k
  induction k with
  | zero => exact ⟨x₂, y₂, hns₂, by simpa using h2P, hx₂⟩
  | succ k ih =>
    rcases ih with ⟨x, y, hns, hpow, hx⟩
    have hstep : (2 ^ (k + 2)) • P = 2 • ((2 ^ (k + 1)) • P) := by
      rw [← mul_nsmul', pow_succ']
    obtain ⟨x', y', hns', h2', hx'⟩ :=
      exists_two_nsmul_some_and_x_gt hp hq hp5 hq5 hpq (hpow ▸ Point.some_ne_zero hns)
    exact ⟨x', y', hns', hstep ▸ h2', hx'⟩

/-- General canonical height upper bound from a single doubling with `x(2P) > p - 1`
(does not require `Squarefree (deltaPrime p q)`). -/
theorem silvCanonicalHeight_le_of_x_two_nsmul_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4)
    {P : (curvePQRat p q).toAffine.Point} {x₂ y₂ : ℚ}
    {hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂}
    (h2P : 2 • P = Point.some x₂ y₂ hns₂) (hx₂ : (p : ℚ) - 1 < x₂) :
    silvCanonicalHeight P ≤ (1 / 8 : ℝ) * (2 • P).naiveHeight + (1 / 24 : ℝ) * Real.log 5 := by
  have : (curvePQRat p q).IsElliptic :=
    isElliptic_curvePQRat_of_deltaPrime_ne_zero (deltaPrime_ne_zero hp hp5 q)
  have hseq := two_pow_add_one_nsmul_eq hp hq hp5 hq5 hpq h2P hx₂
  let u : ℕ → ℝ := fun n ↦ ((2 ^ n) • P).naiveHeight / 4 ^ n
  have hbound : ∀ k : ℕ, u (k + 1) ≤ u 1 + (1 / 12 : ℝ) * Real.log 5 * (1 - (1 / 4 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      dsimp [u]
      norm_num
    | succ k ih =>
      rcases hseq k with ⟨xk, yk, hnsk, hpowk, hxk⟩
      have hstep : (2 ^ (k + 2)) • P = 2 • ((2 ^ (k + 1)) • P) := by
        rw [← mul_nsmul', pow_succ']
      have h2ne := two_nsmul_ne_zero_of_ne_zero hp hq hp5 hq5 (hpowk ▸ Point.some_ne_zero hnsk)
      rcases h2P_pt : 2 • ((2 ^ (k + 1)) • P) with _ | ⟨x', y', hns'⟩
      · exact absurd h2P_pt h2ne
      have hgt := two_nsmul_naiveHeight_lt_of_x_gt hp hq hp5 hq5 hpq hxk (hpowk ▸ h2P_pt)
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k + 2) := by positivity
      have hsucc : u (k + 2) ≤ u (k + 1) + Real.log 5 / (4 : ℝ) ^ (k + 2) := by
        dsimp [u]
        rw [hstep, hpowk, div_le_iff₀ h4pos]
        have h4pow : (4 : ℝ) ^ (k + 2) = 4 * (4 : ℝ) ^ (k + 1) := by ring
        have h1 : ((Point.some xk yk hnsk).naiveHeight / (4 : ℝ) ^ (k + 1) +
            Real.log 5 / (4 : ℝ) ^ (k + 2)) * (4 : ℝ) ^ (k + 2) =
            4 * (Point.some xk yk hnsk).naiveHeight + Real.log 5 := by
          rw [h4pow]
          field_simp
        rw [h1]
        exact hgt.le
      have hid : (1 / 12 : ℝ) * Real.log 5 * (1 - (1 / 4 : ℝ) ^ k) +
          Real.log 5 / (4 : ℝ) ^ (k + 2) =
          (1 / 12 : ℝ) * Real.log 5 * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
        have h1 : (1 / 4 : ℝ) ^ k = 1 / (4 : ℝ) ^ k := one_div_pow (4 : ℝ) k
        have h2 : (1 / 4 : ℝ) ^ (k + 1) = 1 / (4 : ℝ) ^ (k + 1) := one_div_pow (4 : ℝ) (k + 1)
        have h4pow : (4 : ℝ) ^ (k + 2) = 16 * (4 : ℝ) ^ k := by ring
        have h4pow1 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by ring
        have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
        rw [h1, h2, h4pow, h4pow1]
        field_simp [h4k]
        ring
      linarith
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlim_le : ∀ k : ℕ, u (k + 1) ≤ u 1 + (1 / 12 : ℝ) * Real.log 5 := by
    intro k
    have hk := hbound k
    have hge : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
    nlinarith
  have htend : Tendsto (fun k : ℕ ↦ u (k + 1)) atTop (𝓝 P.canonicalHeight) :=
    (Point.tendsto_naiveHeight_two_pow_nsmul_div_four_pow P).comp (tendsto_add_atTop_nat 1)
  have hcan : P.canonicalHeight ≤ u 1 + (1 / 12 : ℝ) * Real.log 5 :=
    le_of_tendsto htend (Eventually.of_forall hlim_le)
  have hu1 : u 1 = (2 • P).naiveHeight / 4 := by
    dsimp [u]
    norm_num
  rw [hu1] at hcan
  rw [silvCanonicalHeight_def]
  linarith

/-- Sharper one-doubling upper bound for `P₁ = (0, q)`. -/
theorem silvCanonicalHeight_zero_q_le_oneDoubling {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4)
    (hns : (curvePQRat p q).toAffine.Nonsingular (0 : ℚ) (q : ℚ)) :
    silvCanonicalHeight (Point.some (0 : ℚ) (q : ℚ) hns) ≤ oneDoublingUB1 p := by
  have h2ne := two_nsmul_ne_zero_of_ne_zero hp hq hp5 hq5 (Point.some_ne_zero hns)
  rcases h2eq : 2 • Point.some (0 : ℚ) (q : ℚ) hns with _ | ⟨x₂, y₂, hns₂⟩
  · exact absurd h2eq h2ne
  have hx2 : x₂ = (p : ℚ) ^ 4 / (4 * (q : ℚ) ^ 2) := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := x_two_nsmul_eq hns hq0 hns₂ h2eq
    rw [h]
    field_simp [hq0]
    ring
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq
  have h4q : 4 * q ^ 2 < p ^ 2 := four_sq_lt_sq_of_mul_pow_four_lt hpq
  have h4qQ : (0 : ℚ) < 4 * (q : ℚ) ^ 2 := by
    have : 0 < q := by omega
    positivity
  have hx2_gt : (p : ℚ) - 1 < x₂ := by
    rw [hx2, lt_div_iff₀ h4qQ]
    have h4qQ' : 4 * (q : ℚ) ^ 2 < (p : ℚ) ^ 2 := by exact_mod_cast h4q
    have hpQ : (17 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp17
    have hmul : ((p : ℚ) - 1) * (4 * (q : ℚ) ^ 2) < ((p : ℚ) - 1) * (p : ℚ) ^ 2 :=
      mul_lt_mul_of_pos_left h4qQ' (by linarith)
    have hp34 : ((p : ℚ) - 1) * (p : ℚ) ^ 2 < (p : ℚ) ^ 4 := by
      have hpos : 0 < (p : ℚ) ^ 2 * ((p : ℚ) ^ 2 - (p : ℚ) + 1) :=
        mul_pos (by positivity) (by nlinarith)
      linarith
    linarith
  have hcan := silvCanonicalHeight_le_of_x_two_nsmul_gt hp hq hp5 hq5 hpq h2eq hx2_gt
  have hmh_le : Height.mulHeight₁ x₂ ≤ (p : ℝ) ^ 4 := by
    have hx2Z : x₂ = (((p : ℤ) ^ 4 : ℤ) : ℚ) / ((4 * (q : ℤ) ^ 2 : ℤ) : ℚ) := by
      rw [hx2]
      push_cast
      rfl
    rw [hx2Z]
    have hden0 : (4 * (q : ℤ) ^ 2 : ℤ) ≠ 0 := by
      have : 0 < q := by omega
      positivity
    have hle := Rat.mulHeight₁_intCast_div_le ((p : ℤ) ^ 4) hden0
    have hp4R : (0 : ℝ) < (p : ℝ) ^ 4 := by
      have : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
      positivity
    have hq2R : (0 : ℝ) < 4 * (q : ℝ) ^ 2 := by
      have : 0 < q := by omega
      positivity
    have h4qp4 : 4 * (q : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by
      have h4qR : 4 * (q : ℝ) ^ 2 < (p : ℝ) ^ 2 := by exact_mod_cast h4q
      have hpQ : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
      have hp24 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by
        have hnonneg : 0 ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 1) :=
          mul_nonneg (sq_nonneg _) (by nlinarith)
        linarith
      linarith
    have habs1 : |(((p : ℤ) ^ 4 : ℤ) : ℝ)| = (p : ℝ) ^ 4 := by
      push_cast
      exact abs_of_pos hp4R
    have habs2 : |((4 * (q : ℤ) ^ 2 : ℤ) : ℝ)| = 4 * (q : ℝ) ^ 2 := by
      push_cast
      exact abs_of_pos hq2R
    rw [habs1, habs2, max_eq_left h4qp4] at hle
    exact hle
  have hnaive_le : (2 • Point.some (0 : ℚ) (q : ℚ) hns).naiveHeight ≤ 4 * Real.log p := by
    rw [h2eq, naiveHeight_some_eq_log_mulHeight₁]
    have hlog := Real.log_le_log (Height.mulHeight₁_pos x₂) hmh_le
    rw [Real.log_pow] at hlog
    exact hlog
  rw [oneDoublingUB1_def]
  linarith

/-- **Theorem 2.2 (`main.tex:171-177`, first bound)**: `ĥ(P₁) ≤ theorem22_ub1 p`. -/
theorem theorem2_2_zero_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p) (hq5 : 5 < q)
    (hpq : 32 * q ^ 4 < p ^ 4)
    (hns : (curvePQRat p q).toAffine.Nonsingular (0 : ℚ) (q : ℚ)) :
    silvCanonicalHeight (Point.some (0 : ℚ) (q : ℚ) hns) ≤ theorem22_ub1 p :=
  (silvCanonicalHeight_zero_q_le_oneDoubling hp hq hp5 hq5 hpq hns).trans
    (oneDoublingUB1_le_theorem22_ub1 (seventeen_le_of_mul_pow_four_lt hq hq5 hpq))

/-- Sharper one-doubling upper bound for `P₂ = (-p, q)`. -/
theorem silvCanonicalHeight_neg_p_q_le_oneDoubling {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4)
    (hns : (curvePQRat p q).toAffine.Nonsingular (-(p : ℚ)) (q : ℚ)) :
    silvCanonicalHeight (Point.some (-(p : ℚ)) (q : ℚ) hns) ≤ oneDoublingUB2 p := by
  have h2ne := two_nsmul_ne_zero_of_ne_zero hp hq hp5 hq5 (Point.some_ne_zero hns)
  rcases h2eq : 2 • Point.some (-(p : ℚ)) (q : ℚ) hns with _ | ⟨x₂, y₂, hns₂⟩
  · exact absurd h2eq h2ne
  have hx2 : x₂ = ((p : ℚ) ^ 4 + 2 * (p : ℚ) * (q : ℚ) ^ 2) / (q : ℚ) ^ 2 := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := x_two_nsmul_eq hns hq0 hns₂ h2eq
    rw [h]
    field_simp [hq0]
    ring
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq
  have h4q : 4 * q ^ 2 < p ^ 2 := four_sq_lt_sq_of_mul_pow_four_lt hpq
  have hqQ_pos : (0 : ℚ) < (q : ℚ) ^ 2 := by
    have : 0 < q := by omega
    positivity
  have hx2_gt : (p : ℚ) - 1 < x₂ := by
    rw [hx2, lt_div_iff₀ hqQ_pos]
    have hdiff : ((p : ℚ) ^ 4 + 2 * (p : ℚ) * (q : ℚ) ^ 2) - ((p : ℚ) - 1) * (q : ℚ) ^ 2 =
        (p : ℚ) ^ 4 + ((p : ℚ) + 1) * (q : ℚ) ^ 2 := by ring
    have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have hpos : 0 < (p : ℚ) ^ 4 + ((p : ℚ) + 1) * (q : ℚ) ^ 2 := by positivity
    linarith
  have hcan := silvCanonicalHeight_le_of_x_two_nsmul_gt hp hq hp5 hq5 hpq h2eq hx2_gt
  have hmh_le : Height.mulHeight₁ x₂ ≤ 2 * (p : ℝ) ^ 4 := by
    have hx2Z : x₂ = (((p : ℤ) ^ 4 + 2 * (p : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℚ) /
        (((q : ℤ) ^ 2 : ℤ) : ℚ) := by
      rw [hx2]
      push_cast
      rfl
    rw [hx2Z]
    have hden0 : ((q : ℤ) ^ 2 : ℤ) ≠ 0 := by
      have : 0 < q := by omega
      positivity
    have hle := Rat.mulHeight₁_intCast_div_le ((p : ℤ) ^ 4 + 2 * (p : ℤ) * (q : ℤ) ^ 2) hden0
    have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by
      have : 0 < q := by omega
      positivity
    have h4qR : 4 * (q : ℝ) ^ 2 < (p : ℝ) ^ 2 := by exact_mod_cast h4q
    have hnum_pos : (0 : ℝ) < (p : ℝ) ^ 4 + 2 * (p : ℝ) * (q : ℝ) ^ 2 := by positivity
    have hq_le_num : (q : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 + 2 * (p : ℝ) * (q : ℝ) ^ 2 := by nlinarith
    have hnum_le : (p : ℝ) ^ 4 + 2 * (p : ℝ) * (q : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ 4 := by nlinarith
    have habs1 : |(((p : ℤ) ^ 4 + 2 * (p : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| =
        (p : ℝ) ^ 4 + 2 * (p : ℝ) * (q : ℝ) ^ 2 := by
      push_cast
      exact abs_of_pos hnum_pos
    have habs2 : |(((q : ℤ) ^ 2 : ℤ) : ℝ)| = (q : ℝ) ^ 2 := by
      push_cast
      exact abs_of_pos hq2_pos
    rw [habs1, habs2, max_eq_left hq_le_num] at hle
    exact hle.trans hnum_le
  have hnaive_le : (2 • Point.some (-(p : ℚ)) (q : ℚ) hns).naiveHeight ≤
      Real.log 2 + 4 * Real.log p := by
    rw [h2eq, naiveHeight_some_eq_log_mulHeight₁]
    have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
    have hlog := Real.log_le_log (Height.mulHeight₁_pos x₂) hmh_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    exact hlog
  rw [oneDoublingUB2_def]
  linarith

/-- **Theorem 2.2 (`main.tex:171-177`, second bound)**: `ĥ(P₂) ≤ theorem22_ub2 p`. -/
theorem theorem2_2_neg_p_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p) (hq5 : 5 < q)
    (hpq : 32 * q ^ 4 < p ^ 4)
    (hns : (curvePQRat p q).toAffine.Nonsingular (-(p : ℚ)) (q : ℚ)) :
    silvCanonicalHeight (Point.some (-(p : ℚ)) (q : ℚ) hns) ≤ theorem22_ub2 p :=
  (silvCanonicalHeight_neg_p_q_le_oneDoubling hp hq hp5 hq5 hpq hns).trans
    (oneDoublingUB2_le_theorem22_ub2 (seventeen_le_of_mul_pow_four_lt hq hq5 hpq))

/-- **Theorem 2.3 (`main.tex:196-201`, repaired)**: for primes `p, q > 5` with `32 q⁴ < p⁴` and
`Squarefree (deltaPrime p q)` (`main.tex:158`), every nonzero rational point `P ∈ E_{(p,q)}(ℚ)`
satisfies `theorem23_lb p < ĥ(P)`. -/
theorem theorem2_3_lb {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p) (hq5 : 5 < q)
    (hpq : 32 * q ^ 4 < p ^ 4) (hsq : Squarefree (deltaPrime p q))
    {P : (curvePQRat p q).toAffine.Point} (hP : P ≠ 0) :
    theorem23_lb p < silvCanonicalHeight P := by
  have : (curvePQRat p q).IsElliptic :=
    isElliptic_curvePQRat_of_deltaPrime_ne_zero (deltaPrime_ne_zero hp hp5 q)
  obtain ⟨x₂, y₂, hns₂, h2P, hx₂⟩ := exists_two_nsmul_some_and_x_gt hp hq hp5 hq5 hpq hP
  have hseq := two_pow_add_one_nsmul_eq hp hq hp5 hq5 hpq h2P hx₂
  let u : ℕ → ℝ := fun n ↦ ((2 ^ n) • P).naiveHeight / 4 ^ n
  have hbound : ∀ k : ℕ, u 1 - (1 / 12 : ℝ) * Real.log 4 * (1 - (1 / 4 : ℝ) ^ k) ≤ u (k + 1) := by
    intro k
    induction k with
    | zero =>
      dsimp [u]
      norm_num
    | succ k ih =>
      rcases hseq k with ⟨xk, yk, hnsk, hpowk, hxk⟩
      have hstep : (2 ^ (k + 2)) • P = 2 • ((2 ^ (k + 1)) • P) := by
        rw [← mul_nsmul', pow_succ']
      have h2ne := two_nsmul_ne_zero_of_ne_zero hp hq hp5 hq5 (hpowk ▸ Point.some_ne_zero hnsk)
      rcases h2' : 2 • ((2 ^ (k + 1)) • P) with _ | ⟨x', y', hns'⟩
      · exact absurd h2' h2ne
      have hgt := two_nsmul_naiveHeight_gt_of_x_gt hp hq hp5 hq5 hpq hsq hxk (hpowk ▸ h2')
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k + 2) := by positivity
      have hsucc : u (k + 1) - Real.log 4 / (4 : ℝ) ^ (k + 2) ≤ u (k + 2) := by
        dsimp [u]
        rw [hstep, hpowk, le_div_iff₀ h4pos]
        have h4pow : (4 : ℝ) ^ (k + 2) = 4 * (4 : ℝ) ^ (k + 1) := by ring
        have h1 : ((Point.some xk yk hnsk).naiveHeight / (4 : ℝ) ^ (k + 1) -
            Real.log 4 / (4 : ℝ) ^ (k + 2)) * (4 : ℝ) ^ (k + 2) =
            4 * (Point.some xk yk hnsk).naiveHeight - Real.log 4 := by
          rw [h4pow]
          field_simp
        rw [h1]
        exact hgt.le
      have hid : (1 / 12 : ℝ) * Real.log 4 * (1 - (1 / 4 : ℝ) ^ k) +
          Real.log 4 / (4 : ℝ) ^ (k + 2) =
          (1 / 12 : ℝ) * Real.log 4 * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
        have h1 : (1 / 4 : ℝ) ^ k = 1 / (4 : ℝ) ^ k := one_div_pow (4 : ℝ) k
        have h2 : (1 / 4 : ℝ) ^ (k + 1) = 1 / (4 : ℝ) ^ (k + 1) := one_div_pow (4 : ℝ) (k + 1)
        have h4pow : (4 : ℝ) ^ (k + 2) = 16 * (4 : ℝ) ^ k := by ring
        have h4pow1 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by ring
        have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
        rw [h1, h2, h4pow, h4pow1]
        field_simp [h4k]
        ring
      linarith
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlim_ge : ∀ k : ℕ, u 1 - (1 / 12 : ℝ) * Real.log 4 ≤ u (k + 1) := by
    intro k
    have hk := hbound k
    have hge : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
    nlinarith
  have htend : Tendsto (fun k : ℕ ↦ u (k + 1)) atTop (𝓝 P.canonicalHeight) :=
    (Point.tendsto_naiveHeight_two_pow_nsmul_div_four_pow P).comp (tendsto_add_atTop_nat 1)
  have hcan : u 1 - (1 / 12 : ℝ) * Real.log 4 ≤ P.canonicalHeight :=
    ge_of_tendsto htend (Eventually.of_forall hlim_ge)
  have hu1_eq : u 1 = (2 • P).naiveHeight / 4 := by
    dsimp [u]
    norm_num
  have h2P_gt := two_nsmul_naiveHeight_gt_of_ne_zero hp hq hp5 hq5 hpq hsq hP
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [theorem23_lb_def, silvCanonicalHeight_def]
  linarith

end Papers.arxiv_2206_05740
