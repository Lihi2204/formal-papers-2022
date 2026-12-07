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

public import Papers.arxiv_2206_05740.Points
public import Papers.arxiv_2206_05740.HeightBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.Height.Rat

/-!
# Errata, non-vacuity, and counterexamples for $E_{(p,q)} : y^2 = x^3 - p^2 x + q^2$

This module collects non-vacuity witnesses and machine-checked counterexamples to the unguarded
auxiliary claims in the source preprint, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_05740.nonvacuity_17_7`: non-vacuity of the repaired hypotheses at
  $(p, q) = (17, 7)$ with $\Delta'(17, 7) = 157 \cdot 479 \cdot 1283$.
* `Papers.arxiv_2206_05740.two_dvd_den_x_two_pointP1_17_7`: $2 \mid \mathrm{den}(x(2 P_1))$ at
  $(17, 7)$.
* `Papers.arxiv_2206_05740.not_squarefree_deltaPrime_113_17`: $11^2 \mid \Delta'(113, 17)$,
  refuting universal squarefreeness of $\Delta'$.
* `Papers.arxiv_2206_05740.errata_theorem23_identity_point`,
  `Papers.arxiv_2206_05740.errata_theorem23_137_41`: counterexamples to unguarded Theorem 2.3
  at $P = \mathcal{O}$ for $(17, 7)$ and at the infinite-order point $(-1, 143)$ for $(137, 41)$.
* `Papers.arxiv_2206_05740.errata_unhalved_height_gt_ub1`: unhalved canonical height at
  $(17, 7)$ exceeds `theorem22_ub1 17`.
* `Papers.arxiv_2206_05740.errata_paper_rhs_gt_three_17`,
  `Papers.arxiv_2206_05740.errata_paper_rhs_gt_three_37`: the Theorem 3.1 upper bound
  ratio exceeds $3$ for $p = 17$ and $p = 37$.
* `Papers.arxiv_2206_05740.errata_orthogonal_regulator_eq`: equality holds in
  $R(e_0, e_1) \le Q(e_0) Q(e_1)$ for orthogonal $\mathbb{Z}$-basis vectors.

## Source correspondence

* Section 2 (`main.tex:148`, `158`, `187`, `196-201`) and Section 3 (`main.tex:222`, `231-232`).
-/

public section

namespace Papers.arxiv_2206_05740

open WeierstrassCurve Affine Filter
open scoped Topology

/-! ### Non-vacuity and `2`-adic behavior at `(p, q) = (17, 7)` -/

private theorem squarefree_deltaPrime_17_7 : Squarefree (deltaPrime 17 7) := by
  have hval : deltaPrime 17 7 = ((157 * 479 * 1283 : ℕ) : ℤ) := by
    rw [deltaPrime_def]
    norm_num
  rw [hval]
  intro x hx
  by_contra hnu
  have hzero : x ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_dvd_iff] at hx
    norm_num at hx
  have hx1 : 1 < x.natAbs := by
    have h1 : x.natAbs ≠ 1 := fun h1 ↦ hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
    have h0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hzero
    omega
  have hnat : x.natAbs ^ 2 ∣ 157 * 479 * 1283 := by
    rw [← Int.natCast_dvd_natCast]
    simpa [sq, Int.natAbs_mul_self] using hx
  set r : ℕ := x.natAbs.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ x.natAbs := Nat.minFac_dvd x.natAbs
  have hr2 : r ^ 2 ∣ 157 * 479 * 1283 := dvd_trans (pow_dvd_pow_of_dvd hr_dvd 2) hnat
  have hr1 : r ∣ 157 * 479 * 1283 := dvd_trans (dvd_pow_self r (by norm_num)) hr2
  have hp157 : Nat.Prime 157 := by norm_num
  have hp479 : Nat.Prime 479 := by norm_num
  have hp1283 : Nat.Prime 1283 := by norm_num
  rcases hr.dvd_mul.mp hr1 with hr12 | hr3
  · rcases hr.dvd_mul.mp hr12 with hr1' | hr2'
    · have hreq : r = 157 := ((Nat.dvd_prime hp157).mp hr1').resolve_left hr.ne_one
      rw [hreq] at hr2
      norm_num at hr2
    · have hreq : r = 479 := ((Nat.dvd_prime hp479).mp hr2').resolve_left hr.ne_one
      rw [hreq] at hr2
      norm_num at hr2
  · have hreq : r = 1283 := ((Nat.dvd_prime hp1283).mp hr3).resolve_left hr.ne_one
    rw [hreq] at hr2
    norm_num at hr2

/-- Non-vacuity witness at `(p, q) = (17, 7)`: both primes exceed `5`, `p > 2 * 2^(1/4) * q`,
and `deltaPrime 17 7 = 157 * 479 * 1283` is squarefree. -/
theorem nonvacuity_17_7 :
    Nat.Prime 17 ∧ Nat.Prime 7 ∧ 5 < 17 ∧ 5 < 7 ∧
      (17 : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ∧
      Squarefree (deltaPrime 17 7) := by
  refine ⟨by norm_num, by norm_num, by omega, by omega, ?_, squarefree_deltaPrime_17_7⟩
  exact rpow_lt_of_mul_pow_four_lt (by norm_num)

private theorem two_pointP1_17_7_x_eq :
    ∃ x₂ y₂, ∃ hns₂ : (curvePQRat 17 7).toAffine.Nonsingular x₂ y₂,
      2 • pointP1 17 7 (by omega) = Point.some x₂ y₂ hns₂ ∧ x₂ = 83521 / 196 := by
  obtain ⟨x₂, y₂, hns₂, h2P, _⟩ := exists_two_nsmul_some_and_x_gt (p := 17) (q := 7)
    (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    (pointP1_ne_zero 17 7 (by omega))
  have h2P' : 2 • Point.some (0 : ℚ) (7 : ℚ) (pointP1_nonsingular 17 7 (by omega)) =
      Point.some x₂ y₂ hns₂ := by
    simpa [pointP1_def] using h2P
  obtain ⟨_, _, hx2⟩ := duplF_div_duplG_eq (pointP1_nonsingular 17 7 (by omega))
    (by norm_num : (7 : ℚ) ≠ 0) hns₂ h2P'
  rw [duplF_def, duplG_def, duplM_def] at hx2
  norm_num at hx2
  exact ⟨x₂, y₂, hns₂, h2P, hx2⟩

/-- At `(17, 7)`, `x(2 P₁) = 83521 / 196` has even denominator (`2 ∣ x₂.den`), illustrating why
the Theorem 2.2 proof requires local height analysis at `r = 2`. -/
theorem two_dvd_den_x_two_pointP1_17_7 :
    ∃ x₂ y₂, ∃ hns₂ : (curvePQRat 17 7).toAffine.Nonsingular x₂ y₂,
      2 • pointP1 17 7 (by omega) = Point.some x₂ y₂ hns₂ ∧ 2 ∣ x₂.den := by
  obtain ⟨x₂, y₂, hns₂, h2P, hx2⟩ := two_pointP1_17_7_x_eq
  refine ⟨x₂, y₂, hns₂, h2P, ?_⟩
  rw [hx2]
  norm_num

/-! ### Non-squarefreeness of `Δ'` at `(p, q) = (113, 17)` -/

/-- Counterexample to the claim that `Δ' = 4 p⁶ - 27 q⁴` is always squarefree:
`(113, 17)` satisfies all hypotheses while `11² ∣ deltaPrime 113 17`. -/
theorem not_squarefree_deltaPrime_113_17 :
    Nat.Prime 113 ∧ Nat.Prime 17 ∧ 5 < 113 ∧ 5 < 17 ∧
      (113 : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (17 : ℝ) ∧
      ¬ Squarefree (deltaPrime 113 17) := by
  refine ⟨by norm_num, by norm_num, by omega, by omega,
    rpow_lt_of_mul_pow_four_lt (by norm_num), ?_⟩
  intro hsq
  have hd : (11 : ℤ) * 11 ∣ deltaPrime 113 17 := by
    rw [deltaPrime_def]
    norm_num
  exact absurd (Int.isUnit_iff.mp (hsq 11 hd)) (by norm_num)

/-- Universal squarefreeness of `deltaPrime p q` fails under the paper's hypotheses. -/
theorem not_squarefree_deltaPrime_forall :
    ¬ (∀ p q : ℕ, p.Prime → q.Prime → 5 < p → 5 < q →
      (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) → Squarefree (deltaPrime p q)) := by
  intro h
  obtain ⟨hp, hq, hp5, hq5, hpq, hnsq⟩ := not_squarefree_deltaPrime_113_17
  exact hnsq (h 113 17 hp hq hp5 hq5 hpq)

/-! ### Counterexamples to unguarded Theorem 2.3 -/

/-- Counterexample to unguarded Theorem 2.3 at the identity point `0` on
`E_{(17,7)}(ℚ)`: `ĥ(0) = 0 < theorem23_lb 17`. -/
theorem errata_theorem23_identity_point :
    silvCanonicalHeight (0 : (curvePQRat 17 7).toAffine.Point) < theorem23_lb 17 := by
  rw [silvCanonicalHeight_zero, theorem23_lb_def]
  have h16 : (2 : ℝ) ^ 4 < (17 : ℝ) ^ 4 / 2 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 4) < Real.log ((17 : ℝ) ^ 4 / 2) :=
    Real.log_lt_log (by positivity) h16
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num at hlog
  linarith

/-- Unguarded Theorem 2.3 fails for `P = 0` even when `Squarefree (deltaPrime p q)` holds. -/
theorem not_theorem23_with_squarefree_at_zero :
    ¬ (∀ p q : ℕ, p.Prime → q.Prime → 5 < p → 5 < q →
      (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) → Squarefree (deltaPrime p q) →
      ∀ P : (curvePQRat p q).toAffine.Point, theorem23_lb p < silvCanonicalHeight P) := by
  intro h
  obtain ⟨hp, hq, hp5, hq5, hpq, hsq⟩ := nonvacuity_17_7
  exact absurd (h 17 7 hp hq hp5 hq5 hpq hsq 0) (not_lt_of_gt errata_theorem23_identity_point)

/-- Nonsingularity of `(-1, 143)` on `curvePQRat 137 41`. -/
theorem nonsingular_neg_one_143 :
    (curvePQRat 137 41).toAffine.Nonsingular (-1 : ℚ) (143 : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', curvePQRat_equation_iff]
  refine ⟨by norm_num, Or.inr ?_⟩
  simp only [curvePQRat_a₁, curvePQRat_a₃, zero_mul, add_zero]
  norm_num

/-- Infinite-order point `Q = (-1, 143)` on `E_{(137,41)}(ℚ)`. -/
@[nolint defsWithUnderscore]
def counterexamplePoint_137_41 : (curvePQRat 137 41).toAffine.Point :=
  .some (-1 : ℚ) (143 : ℚ) nonsingular_neg_one_143

theorem counterexamplePoint_137_41_def :
    counterexamplePoint_137_41 = .some (-1 : ℚ) (143 : ℚ) nonsingular_neg_one_143 := by
  rfl

/-- Nonsingularity of `(727947 / 169, 620768777 / 2197)` on `curvePQRat 137 41`. -/
theorem nonsingular_double_137_41 :
    (curvePQRat 137 41).toAffine.Nonsingular (727947 / 169 : ℚ) (620768777 / 2197 : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', curvePQRat_equation_iff]
  refine ⟨by norm_num, Or.inr ?_⟩
  simp only [curvePQRat_a₁, curvePQRat_a₃, zero_mul, add_zero]
  norm_num

/-- Exact doubling formula `2 • (-1, 143) = (727947 / 169, 620768777 / 2197)` on
`E_{(137,41)}`. -/
theorem two_nsmul_counterexamplePoint_137_41 :
    2 • counterexamplePoint_137_41 =
      .some (727947 / 169 : ℚ) (620768777 / 2197 : ℚ) nonsingular_double_137_41 := by
  rw [counterexamplePoint_137_41_def, two_nsmul]
  have hy : (143 : ℚ) ≠ (curvePQRat 137 41).toAffine.negY (-1 : ℚ) (143 : ℚ) := by
    rw [curvePQRat_negY]
    norm_num
  rw [Point.add_self_of_Y_ne hy, Point.some.injEq]
  simp only [addX, addY, negY, negAddY, slope_of_Y_ne rfl hy, curvePQRat_a₁, curvePQRat_a₂,
    curvePQRat_a₃, curvePQRat_a₄]
  norm_num

/-- Counterexample to unguarded Theorem 2.3 without `Squarefree (deltaPrime p q)`: at
`(137, 41)` (where `11² ∣ deltaPrime 137 41`), the infinite-order point `Q = (-1, 143)` satisfies
`ĥ(Q) < theorem23_lb 137`. -/
theorem errata_theorem23_137_41 :
    Nat.Prime 137 ∧ Nat.Prime 41 ∧ 5 < 137 ∧ 5 < 41 ∧
      (137 : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (41 : ℝ) ∧
      counterexamplePoint_137_41 ≠ 0 ∧
      ¬ IsOfFinAddOrder counterexamplePoint_137_41 ∧
      silvCanonicalHeight counterexamplePoint_137_41 < theorem23_lb 137 := by
  have hp137 : Nat.Prime 137 := by norm_num
  have hq41 : Nat.Prime 41 := by norm_num
  have hp5 : 5 < 137 := by omega
  have hq5 : 5 < 41 := by omega
  have hpq4 : 32 * 41 ^ 4 < 137 ^ 4 := by norm_num
  have hpq : (137 : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (41 : ℝ) :=
    rpow_lt_of_mul_pow_four_lt hpq4
  have hQ0 : counterexamplePoint_137_41 ≠ 0 := by
    rw [counterexamplePoint_137_41_def]
    exact Point.some_ne_zero _
  have hinf : ¬ IsOfFinAddOrder counterexamplePoint_137_41 := by
    intro hfin
    have : (curvePQRat 137 41).IsElliptic := curvePQRat_isElliptic hp137 hp5 41
    have hmem : counterexamplePoint_137_41 ∈
        AddCommGroup.torsion (curvePQRat 137 41).toAffine.Point := hfin
    rw [torsion_curvePQRat_eq_bot hp137 hq41 hp5 hq5, AddSubgroup.mem_bot] at hmem
    exact hQ0 hmem
  have hcan_le := silvCanonicalHeight_le_of_x_two_nsmul_gt hp137 hq41 hp5 hq5 hpq4
    two_nsmul_counterexamplePoint_137_41 (by norm_num)
  have hnaive : (2 • counterexamplePoint_137_41).naiveHeight ≤ Real.log 727947 := by
    rw [two_nsmul_counterexamplePoint_137_41, Point.naiveHeight_eq_logHeight₁,
      Height.logHeight₁_eq_log_mulHeight₁, Point.xRep_some]
    change Real.log (Height.mulHeight₁ (727947 / 169 : ℚ)) ≤ Real.log 727947
    have hmul_le : Height.mulHeight₁ (727947 / 169 : ℚ) ≤ 727947 := by
      have hdiv : (727947 / 169 : ℚ) = ((727947 : ℤ) : ℚ) / ((169 : ℤ) : ℚ) := by norm_num
      rw [hdiv]
      have hle := Rat.mulHeight₁_intCast_div_le 727947 (by norm_num : (169 : ℤ) ≠ 0)
      norm_num at hle
      exact hle
    exact Real.log_le_log (Height.mulHeight₁_pos _) hmul_le
  have hlog_lt : Real.log ((727947 : ℝ) ^ 3 * 5 * (2 : ℝ) ^ 11) <
      Real.log ((137 : ℝ) ^ 12) := by
    refine Real.log_lt_log (by positivity) ?_
    norm_num
  have hrhs_lt : (1 / 8 : ℝ) * Real.log 727947 + (1 / 24 : ℝ) * Real.log 5 <
      theorem23_lb 137 := by
    rw [theorem23_lb_def, Real.log_div (by positivity) (by norm_num), Real.log_pow]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num)] at hlog_lt
    simp only [Real.log_pow] at hlog_lt
    norm_num at hlog_lt ⊢
    linarith
  exact ⟨hp137, hq41, hp5, hq5, hpq, hQ0, hinf, by linarith⟩

/-- Even restricted to nonzero points `P ≠ 0`, Theorem 2.3 fails without
`Squarefree (deltaPrime p q)`. -/
theorem not_theorem23_unguarded :
    ¬ (∀ p q : ℕ, p.Prime → q.Prime → 5 < p → 5 < q →
      (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) →
      ∀ P : (curvePQRat p q).toAffine.Point, P ≠ 0 → theorem23_lb p < silvCanonicalHeight P) := by
  intro h
  obtain ⟨hp, hq, hp5, hq5, hpq, hQ0, _, hlt⟩ := errata_theorem23_137_41
  exact absurd (h 137 41 hp hq hp5 hq5 hpq counterexamplePoint_137_41 hQ0) (not_lt_of_gt hlt)

/-! ### Canonical height normalization mismatch (`main.tex:148` vs `154-207`) -/

private theorem two_nsmul_ne_zero_of_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) {Q : (curvePQRat p q).toAffine.Point} (hQ : Q ≠ 0) :
    2 • Q ≠ 0 := by
  have : (curvePQRat p q).IsElliptic := curvePQRat_isElliptic hp hp5 q
  intro h2
  have htor : Q ∈ AddCommGroup.torsion (curvePQRat p q).toAffine.Point :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by positivity, h2⟩
  rw [torsion_curvePQRat_eq_bot hp hq hp5 hq5, AddSubgroup.mem_bot] at htor
  exact hQ htor

private theorem two_pow_add_one_nsmul_x_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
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

private theorem canonicalHeight_ge_of_x_two_nsmul_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) (hsq : Squarefree (deltaPrime p q))
    {P : (curvePQRat p q).toAffine.Point} {x₂ y₂ : ℚ}
    {hns₂ : (curvePQRat p q).toAffine.Nonsingular x₂ y₂}
    (h2P : 2 • P = Point.some x₂ y₂ hns₂) (hx₂ : (p : ℚ) - 1 < x₂) :
    (2 • P).naiveHeight / 4 - (1 / 12 : ℝ) * Real.log 4 ≤ P.canonicalHeight := by
  have : (curvePQRat p q).IsElliptic := curvePQRat_isElliptic hp hp5 q
  have hseq := two_pow_add_one_nsmul_x_gt hp hq hp5 hq5 hpq h2P hx₂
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
  have hu1 : u 1 = (2 • P).naiveHeight / 4 := by
    dsimp [u]
    norm_num
  linarith

/-- At `(17, 7)`, the unhalved canonical height `P₁.canonicalHeight` exceeds `theorem22_ub1 17`,
demonstrating the factor-of-`1/2` normalization mismatch. -/
theorem errata_unhalved_height_gt_ub1 :
    theorem22_ub1 17 < (pointP1 17 7 (by omega)).canonicalHeight := by
  obtain ⟨hp17, hq7, hp5, hq5, _, hsq⟩ := nonvacuity_17_7
  obtain ⟨x₂, y₂, hns₂, h2P, hx2⟩ := two_pointP1_17_7_x_eq
  have hx2_gt : (17 : ℚ) - 1 < x₂ := by
    rw [hx2]
    norm_num
  have hcan := canonicalHeight_ge_of_x_two_nsmul_gt hp17 hq7 hp5 hq5 (by norm_num) hsq h2P hx2_gt
  have hnaive : (2 • pointP1 17 7 (by omega)).naiveHeight = 4 * Real.log 17 := by
    rw [h2P, Point.naiveHeight_eq_logHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
      Point.xRep_some]
    change Real.log (Height.mulHeight₁ x₂) = 4 * Real.log 17
    have hdiv : x₂ = ((83521 : ℤ) : ℚ) / ((196 : ℤ) : ℚ) := by
      rw [hx2]
      norm_num
    have hcop : IsCoprime (83521 : ℤ) 196 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    rw [hdiv, Rat.mulHeight₁_intCast_div_of_isCoprime hcop]
    norm_num
    rw [show (83521 : ℝ) = (17 : ℝ) ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog_lt : Real.log ((2 : ℝ) ^ 15) < Real.log ((17 : ℝ) ^ 8) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [theorem22_ub1_def, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num at hlog_lt ⊢
  linarith

/-- Corollary of `errata_unhalved_height_gt_ub1`: `P₁.canonicalHeight ≤ theorem22_ub1 17`
fails. -/
theorem not_unhalved_height_le_ub1 :
    ¬ (pointP1 17 7 (by omega)).canonicalHeight ≤ theorem22_ub1 17 :=
  not_le_of_gt errata_unhalved_height_gt_ub1

/-! ### Proof numeric gap in `main.tex:231-232` for `17 ≤ p < 41` -/

private theorem paper_rhs_gt_three_of_log_bounds {p : ℕ} (hp : 16 ≤ p)
    (hlow : 4 * Real.log 2 ≤ Real.log p)
    (hhigh : Real.log p ≤ (323 / 62 : ℝ) * Real.log 2) :
    3 < (2 / Real.sqrt 3) * Real.sqrt (theorem22_ub1 p * theorem22_ub2 p) /
      theorem23_lb p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have ha_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log 2
  set L : ℝ := Real.log p
  set t : ℝ := L / a
  have hL : L = t * a := (div_mul_cancel₀ L ha_pos.ne').symm
  have ht_ge : 4 ≤ t := by
    rw [le_div_iff₀ ha_pos]
    exact hlow
  have ht_le : t ≤ 323 / 62 := by
    rw [div_le_iff₀ ha_pos]
    exact hhigh
  have hub1 : theorem22_ub1 p = (2 / 3 : ℝ) * L + (11 / 24 : ℝ) * a := by
    rw [theorem22_ub1_def, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    change (1 / 2 : ℝ) * L + (1 / 24 : ℝ) * ((11 : ℕ) * a + (4 : ℕ) * L) = _
    norm_num
    ring
  have hub2 : theorem22_ub2 p = (7 / 6 : ℝ) * L + (11 / 6 : ℝ) * a := by
    rw [theorem22_ub2_def, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    change (1 / 2 : ℝ) * L + (1 / 6 : ℝ) * ((11 : ℕ) * a + (4 : ℕ) * L) = _
    norm_num
    ring
  have hlb : theorem23_lb p = (1 / 2 : ℝ) * L - (11 / 24 : ℝ) * a := by
    rw [theorem23_lb_def, Real.log_div (by positivity) (by norm_num), Real.log_pow]
    change (1 / 8 : ℝ) * ((4 : ℕ) * L - a) - (1 / 3 : ℝ) * a = _
    norm_num
    ring
  have hlb_pos : 0 < theorem23_lb p := by
    rw [hlb, hL]
    nlinarith
  have hub1_nonneg : 0 ≤ theorem22_ub1 p := by
    rw [hub1, hL]
    nlinarith
  have hub2_nonneg : 0 ≤ theorem22_ub2 p := by
    rw [hub2, hL]
    nlinarith
  have hquad : 0 < -2096 * t ^ 2 + 11176 * t - 1331 := by
    have hconc : 0 ≤ (t - 4) * (323 / 62 - t) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hdiff_sq : 27 * theorem23_lb p ^ 2 < 4 * (theorem22_ub1 p * theorem22_ub2 p) := by
    have hid : 4 * (theorem22_ub1 p * theorem22_ub2 p) - 27 * theorem23_lb p ^ 2 =
        (a ^ 2 / 576) * (-2096 * t ^ 2 + 11176 * t - 1331) := by
      rw [hub1, hub2, hlb, hL]
      ring
    have ha2 : 0 < a ^ 2 / 576 := by positivity
    linarith [mul_pos ha2 hquad]
  have hsqrt : 3 * Real.sqrt 3 * theorem23_lb p <
      2 * Real.sqrt (theorem22_ub1 p * theorem22_ub2 p) := by
    have hlhs_sq : (3 * Real.sqrt 3 * theorem23_lb p) ^ 2 = 27 * theorem23_lb p ^ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hrhs_sq : (2 * Real.sqrt (theorem22_ub1 p * theorem22_ub2 p)) ^ 2 =
        4 * (theorem22_ub1 p * theorem22_ub2 p) := by
      nlinarith [Real.sq_sqrt (mul_nonneg hub1_nonneg hub2_nonneg)]
    have hlt_sq : (3 * Real.sqrt 3 * theorem23_lb p) ^ 2 <
        (2 * Real.sqrt (theorem22_ub1 p * theorem22_ub2 p)) ^ 2 := by
      linarith
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg (theorem22_ub1 p * theorem22_ub2 p)]
  rw [lt_div_iff₀ hlb_pos, div_mul_eq_mul_div,
    lt_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 3)]
  linarith

/-- At `p = 17`, the Theorem 3.1 height ratio `(2 / √3) √(UB1 · UB2) / LB` exceeds `3`. -/
theorem errata_paper_rhs_gt_three_17 :
    3 < (2 / Real.sqrt 3) * Real.sqrt (theorem22_ub1 17 * theorem22_ub2 17) /
      theorem23_lb 17 := by
  have hlow : 4 * Real.log 2 ≤ Real.log 17 := by
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 4)
      (by norm_num : (2 : ℝ) ^ 4 ≤ 17)
    rw [Real.log_pow] at hle
    simpa using hle
  have hhigh : Real.log 17 ≤ (323 / 62 : ℝ) * Real.log 2 := by
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 17)
      (by norm_num : (17 : ℝ) ≤ (2 : ℝ) ^ 5)
    rw [Real.log_pow] at hle
    norm_num at hle
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  exact paper_rhs_gt_three_of_log_bounds (by omega) hlow hhigh

/-- At `p = 37`, the Theorem 3.1 height ratio `(2 / √3) √(UB1 · UB2) / LB` still exceeds `3`
(since `37^62 < 2^323`), confirming that the bound `< 3` requires `p ≥ 41`. -/
theorem errata_paper_rhs_gt_three_37 :
    3 < (2 / Real.sqrt 3) * Real.sqrt (theorem22_ub1 37 * theorem22_ub2 37) /
      theorem23_lb 37 := by
  have hlow : 4 * Real.log 2 ≤ Real.log 37 := by
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 4)
      (by norm_num : (2 : ℝ) ^ 4 ≤ 37)
    rw [Real.log_pow] at hle
    simpa using hle
  have hhigh : Real.log 37 ≤ (323 / 62 : ℝ) * Real.log 2 := by
    have hpow : (37 : ℝ) ^ 62 ≤ ((2 : ℝ) ^ 80) ^ 4 * (2 : ℝ) ^ 3 := by norm_num
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (37 : ℝ) ^ 62) hpow
    rw [Real.log_mul (by positivity) (by positivity)] at hle
    simp only [Real.log_pow] at hle
    norm_num at hle
    linarith
  exact paper_rhs_gt_three_of_log_bounds (by omega) hlow hhigh

/-- The upper bound `(2 / √3) √(UB1 · UB2) / LB < 3` fails for some primes `p > 5` with
`p > 2 · 2^(1/4) · q` (in particular `p = 17` and `p = 37`). -/
theorem not_paper_rhs_lt_three_forall :
    ¬ (∀ p q : ℕ, p.Prime → q.Prime → 5 < p → 5 < q →
      (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) →
      (2 / Real.sqrt 3) * Real.sqrt (theorem22_ub1 p * theorem22_ub2 p) /
        theorem23_lb p < 3) := by
  intro h
  obtain ⟨hp, hq, hp5, hq5, hpq, _⟩ := nonvacuity_17_7
  exact absurd (h 17 7 hp hq hp5 hq5 hpq) (not_lt_of_gt errata_paper_rhs_gt_three_17)

/-! ### Orthogonal bilinear pairing counterexample to `R < ĥ(P'₁) ĥ(P'₂)` (`main.tex:222`) -/

/-- Standard Euclidean `ℤ`-bilinear pairing `B(u, v) = u₀ v₀ + u₁ v₁` on `ℤ²`. -/
@[nolint defsWithUnderscore]
def euclideanBilin : LinearMap.BilinMap ℤ (Fin 2 → ℤ) ℝ :=
  LinearMap.mk₂ ℤ (fun u v : Fin 2 → ℤ ↦ (u 0 : ℝ) * (v 0 : ℝ) + (u 1 : ℝ) * (v 1 : ℝ))
    (fun m₁ m₂ n ↦ by simp only [Pi.add_apply, Int.cast_add]; ring)
    (fun c m n ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring)
    (fun m n₁ n₂ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring)
    (fun c m n ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring)

theorem euclideanBilin_def :
    euclideanBilin =
      LinearMap.mk₂ ℤ (fun u v : Fin 2 → ℤ ↦ (u 0 : ℝ) * (v 0 : ℝ) + (u 1 : ℝ) * (v 1 : ℝ))
        (fun m₁ m₂ n ↦ by simp only [Pi.add_apply, Int.cast_add]; ring)
        (fun c m n ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring)
        (fun m n₁ n₂ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring)
        (fun c m n ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring) := by
  rfl

@[simp]
theorem euclideanBilin_apply (u v : Fin 2 → ℤ) :
    euclideanBilin u v = (u 0 : ℝ) * (v 0 : ℝ) + (u 1 : ℝ) * (v 1 : ℝ) := by
  rfl

/-- Associated Euclidean quadratic form `Q(u) = B(u, u) = u₀² + u₁²` on `ℤ²`. -/
@[nolint defsWithUnderscore]
def euclideanQuad (u : Fin 2 → ℤ) : ℝ :=
  euclideanBilin u u

theorem euclideanQuad_def (u : Fin 2 → ℤ) :
    euclideanQuad u = euclideanBilin u u := by
  rfl

@[simp]
theorem euclideanQuad_apply (u : Fin 2 → ℤ) :
    euclideanQuad u = (u 0 : ℝ) * (u 0 : ℝ) + (u 1 : ℝ) * (u 1 : ℝ) := by
  rfl

/-- For the positive-definite `ℤ`-bilinear form `euclideanBilin` and orthogonal `ℤ`-basis
`e₀ = ![1, 0]`, `e₁ = ![0, 1]`, the regulator equals `Q(e₀) * Q(e₁)`, so strict inequality
fails in general (whereas `≤` holds universally in Theorem 3.1). -/
theorem errata_orthogonal_regulator_eq :
    (∀ u v, euclideanBilin u v = euclideanBilin v u) ∧
      (∀ u, 0 ≤ euclideanQuad u) ∧
      (∀ u, euclideanQuad u = 0 ↔ u = 0) ∧
      LinearIndependent ℤ ![![(1 : ℤ), 0], ![0, 1]] ∧
      Submodule.span ℤ (Set.range ![![(1 : ℤ), 0], ![0, 1]]) = ⊤ ∧
      euclideanQuad ![1, 0] * euclideanQuad ![0, 1] -
          (1 / 4 : ℝ) *
            (euclideanQuad (![1, 0] + ![0, 1]) - euclideanQuad ![1, 0] -
              euclideanQuad ![0, 1]) ^ 2 =
        euclideanQuad ![1, 0] * euclideanQuad ![0, 1] ∧
      ¬ euclideanQuad ![1, 0] * euclideanQuad ![0, 1] -
          (1 / 4 : ℝ) *
            (euclideanQuad (![1, 0] + ![0, 1]) - euclideanQuad ![1, 0] -
              euclideanQuad ![0, 1]) ^ 2 <
        euclideanQuad ![1, 0] * euclideanQuad ![0, 1] := by
  refine ⟨fun u v ↦ by simp only [euclideanBilin_apply]; ring,
    fun u ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _), fun u ↦ ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hu
      simp only [euclideanQuad_apply] at hu
      have h0sq : 0 ≤ (u 0 : ℝ) * (u 0 : ℝ) := mul_self_nonneg _
      have h1sq : 0 ≤ (u 1 : ℝ) * (u 1 : ℝ) := mul_self_nonneg _
      have h0 : (u 0 : ℝ) = 0 := mul_self_eq_zero.mp (by linarith)
      have h1 : (u 1 : ℝ) = 0 := mul_self_eq_zero.mp (by linarith)
      ext i
      fin_cases i
      · exact Int.cast_eq_zero.mp h0
      · exact Int.cast_eq_zero.mp h1
    · rintro rfl
      simp
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
    have hg0 : g 0 = 0 := by simpa using congrFun hg 0
    have hg1 : g 1 = 0 := by simpa using congrFun hg 1
    intro i
    fin_cases i <;> assumption
  · rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • ![(1 : ℤ), 0] + v 1 • ![(0 : ℤ), 1] := by
      ext i
      fin_cases i <;> simp
    rw [hv]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · norm_num [euclideanQuad_apply]
  · norm_num [euclideanQuad_apply]

end Papers.arxiv_2206_05740
