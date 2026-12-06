module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Khazali, H. Daghigh, A. Alidadi,
   "Generators for the elliptic curve $E_{(p,q)} : y^2 = x^3 - p^2x + q^2$", arXiv:2206.05740v1,
   https://arxiv.org/abs/2206.05740. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05740.Curve
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# The rational points $P_1, P_2$, $2$-indivisibility, and odd index on $E_{(p,q)}$

This file defines the two canonical rational points
$P_1 = (0, q)$ and $P_2 = (-p, q)$ on $E_{(p,q)}(\mathbb{Q}) : y^2 = x^3 - p^2 x + q^2$,
computes $P_1 + P_2 = (p, -q)$, proves that $P_1$, $P_2$, and $P_1 + P_2$ are not in
$2 E_{(p,q)}(\mathbb{Q})$ when $p, q > 5$ are primes satisfying $p > 2 \cdot 2^{1/4} q$,
deduces $\mathbb{Z}$-linear independence of $\{P_1, P_2\}$ (both in $E_{(p,q)}(\mathbb{Q})$ and
modulo torsion), and proves that any index determinant $v$ of $\langle P_1, P_2 \rangle$ inside a
rank-2 sublattice $\langle Q_1, Q_2 \rangle$ is odd ($2 \nmid v$).

## Main declarations

* `Papers.arxiv_2206_05740.pointP1`, `pointP2`: the points $P_1 = (0, q)$ and $P_2 = (-p, q)$.
* `Papers.arxiv_2206_05740.pointP1_add_pointP2`: $P_1 + P_2 = (p, -q)$.
* `Papers.arxiv_2206_05740.not_mem_two_smul_pointP1`, `not_mem_two_smul_pointP2`,
  `not_mem_two_smul_pointP1_add_pointP2`: $2$-indivisibility of $P_1$, $P_2$, and $P_1 + P_2$.
* `Papers.arxiv_2206_05740.linearIndependent_pointP1_pointP2`,
  `linearIndependent_pointP1_pointP2_modTorsion`: $\mathbb{Z}$-linear independence of
  $P_1$ and $P_2$.
* `Papers.arxiv_2206_05740.not_two_dvd_det_of_span`: oddness of the index ($2 \nmid v$).

## Source correspondence

* Section 1 (`main.tex:128-137`): introduction of $P_1 = (0, q)$, $P_2 = (-p, q)$, and their
  linear independence.
* Section 3 (`main.tex:227-233`): oddness $2 \nmid v$ of the index in the proof of Theorem 1.1.
-/

public section

namespace Papers.arxiv_2206_05740

open WeierstrassCurve Affine

/-! ### The points `P₁ = (0, q)`, `P₂ = (-p, q)`, and `P₁ + P₂ = (p, -q)` -/

/-- The point `(0, q)` is nonsingular on `curvePQRat p q` whenever `0 < q`. -/
theorem pointP1_nonsingular (p q : ℕ) (hq : 0 < q) :
    (curvePQRat p q).toAffine.Nonsingular 0 (q : ℚ) := by
  rw [nonsingular_iff', curvePQRat_equation_iff]
  refine ⟨by ring, Or.inr ?_⟩
  simp only [curvePQRat_a₁, curvePQRat_a₃, zero_mul, add_zero]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hq.ne')

/-- The canonical rational point `P₁ = (0, q)` on `E_{(p,q)}(ℚ)`. -/
@[nolint defsWithUnderscore]
def pointP1 (p q : ℕ) (hq : 0 < q) : (curvePQRat p q).toAffine.Point :=
  .some 0 (q : ℚ) (pointP1_nonsingular p q hq)

theorem pointP1_def (p q : ℕ) (hq : 0 < q) :
    pointP1 p q hq = .some 0 (q : ℚ) (pointP1_nonsingular p q hq) := by
  rfl

@[simp]
theorem pointP1_xRep (p q : ℕ) (hq : 0 < q) :
    (pointP1 p q hq).xRep = ![0, 1] := by
  rw [pointP1_def, Point.xRep_some]

@[simp]
theorem pointP1_ne_zero (p q : ℕ) (hq : 0 < q) :
    pointP1 p q hq ≠ 0 := by
  rw [pointP1_def]
  exact Point.some_ne_zero _

/-- The point `(-p, q)` is nonsingular on `curvePQRat p q` whenever `0 < q`. -/
theorem pointP2_nonsingular (p q : ℕ) (hq : 0 < q) :
    (curvePQRat p q).toAffine.Nonsingular (-(p : ℚ)) (q : ℚ) := by
  rw [nonsingular_iff', curvePQRat_equation_iff]
  refine ⟨by ring, Or.inr ?_⟩
  simp only [curvePQRat_a₁, curvePQRat_a₃, zero_mul, add_zero]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hq.ne')

/-- The canonical rational point `P₂ = (-p, q)` on `E_{(p,q)}(ℚ)`. -/
@[nolint defsWithUnderscore]
def pointP2 (p q : ℕ) (hq : 0 < q) : (curvePQRat p q).toAffine.Point :=
  .some (-(p : ℚ)) (q : ℚ) (pointP2_nonsingular p q hq)

theorem pointP2_def (p q : ℕ) (hq : 0 < q) :
    pointP2 p q hq = .some (-(p : ℚ)) (q : ℚ) (pointP2_nonsingular p q hq) := by
  rfl

@[simp]
theorem pointP2_xRep (p q : ℕ) (hq : 0 < q) :
    (pointP2 p q hq).xRep = ![-(p : ℚ), 1] := by
  rw [pointP2_def, Point.xRep_some]

@[simp]
theorem pointP2_ne_zero (p q : ℕ) (hq : 0 < q) :
    pointP2 p q hq ≠ 0 := by
  rw [pointP2_def]
  exact Point.some_ne_zero _

/-- The point `(p, -q)` is nonsingular on `curvePQRat p q` whenever `0 < q`. -/
theorem pointP1_add_pointP2_nonsingular (p q : ℕ) (hq : 0 < q) :
    (curvePQRat p q).toAffine.Nonsingular (p : ℚ) (-(q : ℚ)) := by
  rw [nonsingular_iff', curvePQRat_equation_iff]
  refine ⟨by ring, Or.inr ?_⟩
  simp only [curvePQRat_a₁, curvePQRat_a₃, zero_mul, add_zero]
  exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne'))

/-- For `0 < p` and `0 < q`, `P₁ + P₂ = (p, -q)` on `E_{(p,q)}(ℚ)`. -/
theorem pointP1_add_pointP2 {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    pointP1 p q hq + pointP2 p q hq =
      .some (p : ℚ) (-(q : ℚ)) (pointP1_add_pointP2_nonsingular p q hq) := by
  have hx : (0 : ℚ) ≠ -(p : ℚ) := by
    intro h
    have hp0 : (p : ℚ) = 0 := by linarith
    exact hp.ne' (Nat.cast_eq_zero.mp hp0)
  rw [pointP1_def, pointP2_def, Point.add_of_X_ne hx, Point.some.injEq]
  have hslope : (curvePQRat p q).toAffine.slope 0 (-(p : ℚ)) (q : ℚ) (q : ℚ) = 0 := by
    rw [slope_of_X_ne hx, sub_self, zero_div]
  rw [hslope]
  constructor
  · simp [addX]
  · simp [addY, negY, negAddY, addX]

@[simp]
theorem pointP1_add_pointP2_xRep {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (pointP1 p q hq + pointP2 p q hq).xRep = ![(p : ℚ), 1] := by
  rw [pointP1_add_pointP2 hp hq, Point.xRep_some]

@[simp]
theorem pointP1_add_pointP2_ne_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    pointP1 p q hq + pointP2 p q hq ≠ 0 := by
  rw [pointP1_add_pointP2 hp hq]
  exact Point.some_ne_zero _

/-! ### 2-indivisibility of `P₁`, `P₂`, and `P₁ + P₂` -/

private theorem two_smul_eq_xRep_coords {p q : ℕ} {R : (curvePQRat p q).toAffine.Point}
    {x₀ : ℚ} (h2R : 2 • R ≠ 0) (hx₀ : (2 • R).xRep = ![x₀, 1]) :
    ∃ x y : ℚ,
      y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 ∧
      (x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x = x₀ * (4 * y ^ 2) := by
  rcases R with _ | ⟨x, y, hns⟩
  · exact absurd (by simp : 2 • (0 : (curvePQRat p q).toAffine.Point) = 0) h2R
  have hyne : y ≠ (curvePQRat p q).toAffine.negY x y := by
    intro heq
    apply h2R
    rw [two_nsmul]
    exact Point.add_self_of_Y_eq heq
  have hy0 : y ≠ 0 := by
    intro h0
    apply hyne
    rw [curvePQRat_negY, h0, neg_zero]
  have heqn : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 :=
    (curvePQRat_equation_iff p q x y).mp hns.left
  have hx2 := hx₀
  rw [two_nsmul, Point.xRep_add_self_of_Y_ne hns hyne] at hx2
  have hxeq :
      (x ^ 4 - (curvePQRat p q).toAffine.b₄ * x ^ 2 - 2 * (curvePQRat p q).toAffine.b₆ * x -
        (curvePQRat p q).toAffine.b₈) /
          (4 * x ^ 3 + (curvePQRat p q).toAffine.b₂ * x ^ 2 +
            2 * (curvePQRat p q).toAffine.b₄ * x + (curvePQRat p q).toAffine.b₆) = x₀ := by
    simpa [Matrix.vecCons_inj] using hx2
  have hden : 4 * x ^ 3 + (curvePQRat p q).toAffine.b₂ * x ^ 2 +
      2 * (curvePQRat p q).toAffine.b₄ * x + (curvePQRat p q).toAffine.b₆ = 4 * y ^ 2 := by
    simp only [curvePQRat_b₂, curvePQRat_b₄, curvePQRat_b₆]
    linarith [heqn]
  have hden_ne : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
  rw [hden, div_eq_iff hden_ne] at hxeq
  have hnum : x ^ 4 - (curvePQRat p q).toAffine.b₄ * x ^ 2 -
      2 * (curvePQRat p q).toAffine.b₆ * x - (curvePQRat p q).toAffine.b₈ =
      (x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x := by
    simp only [curvePQRat_b₄, curvePQRat_b₆, curvePQRat_b₈]
    ring
  rw [hnum] at hxeq
  exact ⟨x, y, heqn, hxeq⟩

private theorem rat_den_eq_one_of_dvd_num_pow_four (x : ℚ) (h : (x.den : ℤ) ∣ x.num ^ 4) :
    x.den = 1 := by
  have hden_dvd : x.den ∣ x.num.natAbs ^ 4 := by
    rw [← Int.natCast_dvd_natCast]
    have ha4 : ((x.num.natAbs ^ 4 : ℕ) : ℤ) = x.num ^ 4 := by
      push_cast
      rw [show |x.num| ^ 4 = (|x.num| ^ 2) ^ 2 by ring, sq_abs]
      ring
    simpa [ha4] using h
  have hcop : Nat.Coprime x.den (x.num.natAbs ^ 4) := (x.reduced.pow_left 4).symm
  exact Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hden_dvd))

/-- `P₁ = (0, q)` is not in `2 • E_{(p,q)}(ℚ)` for any prime `p > 5` and `q > 0`. -/
theorem not_mem_two_smul_pointP1 {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hq : 0 < q) :
    ¬ ∃ R : (curvePQRat p q).toAffine.Point, 2 • R = pointP1 p q hq := by
  rintro ⟨R, hR⟩
  have h2R : 2 • R ≠ 0 := hR ▸ pointP1_ne_zero p q hq
  have hx₀ : (2 • R).xRep = ![0, 1] := hR ▸ pointP1_xRep p q hq
  obtain ⟨x, _, _, hxeq⟩ := two_smul_eq_xRep_coords h2R hx₀
  rw [zero_mul] at hxeq
  set a : ℤ := x.num
  set d : ℤ := (x.den : ℤ)
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr x.den_pos
  have hxd : x = (a : ℚ) / (d : ℚ) := (Rat.num_div_den x).symm
  have hint : (a ^ 2 + (p : ℤ) ^ 2 * d ^ 2) ^ 2 = 8 * (q : ℤ) ^ 2 * a * d ^ 3 := by
    have hq0 : (((a ^ 2 + (p : ℤ) ^ 2 * d ^ 2) ^ 2 -
        8 * (q : ℤ) ^ 2 * a * d ^ 3 : ℤ) : ℚ) = 0 := by
      have hmul : (((a ^ 2 + (p : ℤ) ^ 2 * d ^ 2) ^ 2 -
          8 * (q : ℤ) ^ 2 * a * d ^ 3 : ℤ) : ℚ) =
          (d : ℚ) ^ 4 * ((x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x) := by
        rw [hxd]
        push_cast
        field_simp [hd_pos.ne']
      rw [hmul, hxeq, mul_zero]
    have hsub : (a ^ 2 + (p : ℤ) ^ 2 * d ^ 2) ^ 2 - 8 * (q : ℤ) ^ 2 * a * d ^ 3 = 0 :=
      Int.cast_injective hq0
    linarith
  have hd_dvd_a4 : d ∣ a ^ 4 := by
    have h1 : a ^ 4 = d * (8 * (q : ℤ) ^ 2 * a * d ^ 2 -
        2 * a ^ 2 * (p : ℤ) ^ 2 * d - (p : ℤ) ^ 4 * d ^ 3) := by
      linarith
    exact ⟨_, h1⟩
  have hden1 : x.den = 1 := rat_den_eq_one_of_dvd_num_pow_four x hd_dvd_a4
  have hd1 : d = 1 := by simp [d, hden1]
  simp only [hd1, one_pow, mul_one] at hint
  have hmod : (((a ^ 2 + (p : ℤ) ^ 2) ^ 2 : ℤ) : ZMod 8) = 0 := by
    have h1 : (((a ^ 2 + (p : ℤ) ^ 2) ^ 2 : ℤ) : ZMod 8) =
        ((8 * (q : ℤ) ^ 2 * a : ℤ) : ZMod 8) := congrArg Int.cast hint
    rw [h1]
    push_cast
    simp [show (8 : ZMod 8) = 0 by decide]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp2 : (p : ZMod 8) ^ 2 = 1 := by
    rcases hp_odd with ⟨k, rfl⟩
    have hodd2 : ∀ u : ZMod 8, (2 * u + 1) ^ 2 = 1 := by decide
    push_cast
    exact hodd2 _
  have hne0 : ∀ u : ZMod 8, (u ^ 2 + 1) ^ 2 ≠ 0 := by decide
  push_cast at hmod
  rw [hp2] at hmod
  exact hne0 (a : ZMod 8) hmod

/-- `P₂ = (-p, q)` is not in `2 • E_{(p,q)}(ℚ)` when `q > 0` and `32 * q ^ 4 < p ^ 4`. -/
theorem not_mem_two_smul_pointP2 {p q : ℕ} (hq : 0 < q) (hpq : 32 * q ^ 4 < p ^ 4) :
    ¬ ∃ R : (curvePQRat p q).toAffine.Point, 2 • R = pointP2 p q hq := by
  rintro ⟨R, hR⟩
  have h2R : 2 • R ≠ 0 := hR ▸ pointP2_ne_zero p q hq
  have hx₀ : (2 • R).xRep = ![-(p : ℚ), 1] := hR ▸ pointP2_xRep p q hq
  obtain ⟨x, y, _, hxeq⟩ := two_smul_eq_xRep_coords h2R hx₀
  have hp_pos : 0 < p := by
    have : 0 < p ^ 4 := lt_trans (by positivity) hpq
    exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at this
  have hnum_le : (x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x ≤ 0 := by
    rw [hxeq]
    have hy2 : 0 ≤ 4 * y ^ 2 := by positivity
    nlinarith [show (0 : ℚ) ≤ (p : ℚ) from Nat.cast_nonneg p]
  have hid :
      2 * (p : ℚ) ^ 2 * ((x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x) - (p : ℚ) ^ 6 =
        2 * (p : ℚ) ^ 2 * x ^ 4 + (2 * (p : ℚ) ^ 2 * x - 4 * (q : ℚ) ^ 2) ^ 2 +
          ((p : ℚ) ^ 6 - 16 * (q : ℚ) ^ 4) := by
    ring
  have hp6_gt : 16 * (q : ℚ) ^ 4 < (p : ℚ) ^ 6 := by
    have hq4 : (32 : ℚ) * (q : ℚ) ^ 4 < (p : ℚ) ^ 4 := by exact_mod_cast hpq
    have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pos
    have hp46 : (p : ℚ) ^ 4 ≤ (p : ℚ) ^ 6 := by
      have : (p : ℚ) ^ 4 * 1 ≤ (p : ℚ) ^ 4 * (p : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith [show (p : ℚ) ^ 4 * (p : ℚ) ^ 2 = (p : ℚ) ^ 6 by ring]
    have hqpos : (0 : ℚ) < (q : ℚ) ^ 4 := by positivity
    linarith
  have h1 : 0 < 2 * (p : ℚ) ^ 2 * ((x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x) -
      (p : ℚ) ^ 6 := by
    rw [hid]
    have h2px4 : 0 ≤ 2 * (p : ℚ) ^ 2 * x ^ 4 := by positivity
    have hsq : 0 ≤ (2 * (p : ℚ) ^ 2 * x - 4 * (q : ℚ) ^ 2) ^ 2 := sq_nonneg _
    linarith
  have hp_q_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos
  have h2 : 2 * (p : ℚ) ^ 2 * ((x ^ 2 + (p : ℚ) ^ 2) ^ 2 - 8 * (q : ℚ) ^ 2 * x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum_le
  have hp6_pos : (0 : ℚ) < (p : ℚ) ^ 6 := pow_pos hp_q_pos 6
  linarith

/-- `P₁ + P₂ = (p, -q)` is not in `2 • E_{(p,q)}(ℚ)` for primes `p, q > 5` with
`32 * q ^ 4 < p ^ 4`. -/
theorem not_mem_two_smul_pointP1_add_pointP2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) :
    ¬ ∃ R : (curvePQRat p q).toAffine.Point,
      2 • R = pointP1 p q (by omega) + pointP2 p q (by omega) := by
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq
  have h2qp : 2 * q < p := two_mul_lt_of_mul_pow_four_lt hpq
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  rintro ⟨R, hR⟩
  have h2R : 2 • R ≠ 0 := hR ▸ pointP1_add_pointP2_ne_zero hp_pos hq_pos
  have hx₀ : (2 • R).xRep = ![(p : ℚ), 1] := hR ▸ pointP1_add_pointP2_xRep hp_pos hq_pos
  obtain ⟨x, y, heqn, hxeq⟩ := two_smul_eq_xRep_coords h2R hx₀
  have hpoly : (x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 =
      4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ)) := by
    rw [heqn] at hxeq
    linarith
  set a : ℤ := x.num
  set d : ℤ := (x.den : ℤ)
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr x.den_pos
  have hxd : x = (a : ℚ) / (d : ℚ) := (Rat.num_div_den x).symm
  have hint : (a ^ 2 - 2 * (p : ℤ) * a * d - (p : ℤ) ^ 2 * d ^ 2) ^ 2 =
      4 * (q : ℤ) ^ 2 * d ^ 3 * (2 * a + (p : ℤ) * d) := by
    have hq0 : (((a ^ 2 - 2 * (p : ℤ) * a * d - (p : ℤ) ^ 2 * d ^ 2) ^ 2 -
        4 * (q : ℤ) ^ 2 * d ^ 3 * (2 * a + (p : ℤ) * d) : ℤ) : ℚ) = 0 := by
      have hmul : (((a ^ 2 - 2 * (p : ℤ) * a * d - (p : ℤ) ^ 2 * d ^ 2) ^ 2 -
          4 * (q : ℤ) ^ 2 * d ^ 3 * (2 * a + (p : ℤ) * d) : ℤ) : ℚ) =
          (d : ℚ) ^ 4 * ((x ^ 2 - 2 * (p : ℚ) * x - (p : ℚ) ^ 2) ^ 2 -
            4 * (q : ℚ) ^ 2 * (2 * x + (p : ℚ))) := by
        rw [hxd]
        push_cast
        field_simp [hd_pos.ne']
      rw [hmul, hpoly, sub_self, mul_zero]
    have hsub : (a ^ 2 - 2 * (p : ℤ) * a * d - (p : ℤ) ^ 2 * d ^ 2) ^ 2 -
        4 * (q : ℤ) ^ 2 * d ^ 3 * (2 * a + (p : ℤ) * d) = 0 := Int.cast_injective hq0
    linarith
  have hd_dvd_a4 : d ∣ a ^ 4 := by
    have h1 : a ^ 4 = d * (4 * (q : ℤ) ^ 2 * d ^ 2 * (2 * a + (p : ℤ) * d) +
        4 * (p : ℤ) * a ^ 3 - 2 * (p : ℤ) ^ 2 * a ^ 2 * d -
        4 * (p : ℤ) ^ 3 * a * d ^ 2 - (p : ℤ) ^ 4 * d ^ 3) := by
      linarith
    exact ⟨_, h1⟩
  have hden1 : x.den = 1 := rat_den_eq_one_of_dvd_num_pow_four x hd_dvd_a4
  have hd1 : d = 1 := by simp [d, hden1]
  rw [hd1, one_pow, mul_one, mul_one, mul_one] at hint
  have h2_sq : (2 : ℤ) ∣ (a ^ 2 - 2 * (p : ℤ) * a - (p : ℤ) ^ 2) ^ 2 := by
    rw [hint]
    exact ⟨(q : ℤ) ^ 2 * 2 * (2 * a + (p : ℤ)), by ring⟩
  have hp2_int : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  have h2_dvd : (2 : ℤ) ∣ a ^ 2 - 2 * (p : ℤ) * a - (p : ℤ) ^ 2 :=
    hp2_int.dvd_of_dvd_pow h2_sq
  obtain ⟨m, hm⟩ := h2_dvd
  have hm_sq : m ^ 2 = (q : ℤ) ^ 2 * (2 * a + (p : ℤ)) := by
    have h4 : 4 * m ^ 2 = 4 * ((q : ℤ) ^ 2 * (2 * a + (p : ℤ))) := by
      calc
        4 * m ^ 2 = (2 * m) ^ 2 := by ring
        _ = (a ^ 2 - 2 * (p : ℤ) * a - (p : ℤ) ^ 2) ^ 2 := by rw [← hm]
        _ = 4 * ((q : ℤ) ^ 2 * (2 * a + (p : ℤ))) := by linarith
    exact mul_left_cancel₀ (by norm_num) h4
  have hq_prime : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr hq
  have hq_dvd_m : (q : ℤ) ∣ m :=
    hq_prime.dvd_of_dvd_pow (n := 2) ⟨(q : ℤ) * (2 * a + (p : ℤ)), by linarith⟩
  obtain ⟨k, hk⟩ := hq_dvd_m
  have hk_sq : 2 * a + (p : ℤ) = k ^ 2 := by
    have hq0 : (q : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hq_pos.ne')
    have hmul : (q : ℤ) ^ 2 * k ^ 2 = (q : ℤ) ^ 2 * (2 * a + (p : ℤ)) := by
      calc
        (q : ℤ) ^ 2 * k ^ 2 = ((q : ℤ) * k) ^ 2 := by ring
        _ = m ^ 2 := by rw [← hk]
        _ = (q : ℤ) ^ 2 * (2 * a + (p : ℤ)) := hm_sq
    exact (mul_left_cancel₀ hq0 hmul).symm
  have hk_eq : k ^ 4 - 6 * (p : ℤ) * k ^ 2 + (p : ℤ) ^ 2 = 8 * (q : ℤ) * k := by
    have h2a : 2 * a = k ^ 2 - (p : ℤ) := by linarith
    have h1 : 2 * ((q : ℤ) * k) = a ^ 2 - 2 * (p : ℤ) * a - (p : ℤ) ^ 2 := by rw [← hk, ← hm]
    calc
      k ^ 4 - 6 * (p : ℤ) * k ^ 2 + (p : ℤ) ^ 2
          = (k ^ 2 - (p : ℤ)) ^ 2 - 4 * (p : ℤ) * (k ^ 2 - (p : ℤ)) - 4 * (p : ℤ) ^ 2 := by ring
      _ = (2 * a) ^ 2 - 4 * (p : ℤ) * (2 * a) - 4 * (p : ℤ) ^ 2 := by rw [← h2a]
      _ = 4 * (a ^ 2 - 2 * (p : ℤ) * a - (p : ℤ) ^ 2) := by ring
      _ = 4 * (2 * ((q : ℤ) * k)) := by rw [h1]
      _ = 8 * (q : ℤ) * k := by ring
  have hk_dvd_p2 : k ∣ (p : ℤ) ^ 2 :=
    ⟨8 * (q : ℤ) - k ^ 3 + 6 * (p : ℤ) * k, by linarith⟩
  have hk_nat_dvd : k.natAbs ∣ p ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    simpa [Int.natAbs_dvd] using hk_dvd_p2
  have hk_cases : k.natAbs = 1 ∨ k.natAbs = p ∨ k.natAbs = p ^ 2 := by
    obtain ⟨i, hi, hki⟩ := (Nat.dvd_prime_pow hp).mp hk_nat_dvd
    interval_cases i
    · exact Or.inl (by simpa using hki)
    · exact Or.inr (Or.inl (by simpa using hki))
    · exact Or.inr (Or.inr hki)
  have hk2 : k ^ 2 = (k.natAbs : ℤ) ^ 2 := (Int.natAbs_sq k).symm
  have hk4 : k ^ 4 = (k.natAbs : ℤ) ^ 4 := by
    calc
      k ^ 4 = (k ^ 2) ^ 2 := by ring
      _ = ((k.natAbs : ℤ) ^ 2) ^ 2 := by rw [hk2]
      _ = (k.natAbs : ℤ) ^ 4 := by ring
  have h8qk_le : 8 * (q : ℤ) * k ≤ 8 * (q : ℤ) * (k.natAbs : ℤ) :=
    mul_le_mul_of_nonneg_left Int.le_natAbs (by positivity)
  have h2qpz : 2 * (q : ℤ) < (p : ℤ) := by exact_mod_cast h2qp
  have hp17z : (17 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp17
  rcases hk_cases with h1 | hp1 | hp2
  · rw [hk4, hk2, h1] at hk_eq
    rw [h1] at h8qk_le
    simp only [Nat.cast_one, one_pow, mul_one] at hk_eq h8qk_le
    nlinarith
  · rw [hk4, hk2, hp1] at hk_eq
    rw [hp1] at h8qk_le
    have hlt : 8 * (q : ℤ) * (p : ℤ) < 4 * (p : ℤ) ^ 2 := by nlinarith
    have hsub : 0 < (p : ℤ) * ((p : ℤ) - 6) - 3 := by nlinarith
    have hmul : 0 < (p : ℤ) ^ 2 * ((p : ℤ) * ((p : ℤ) - 6) - 3) :=
      mul_pos (by positivity) hsub
    have hgt : 4 * (p : ℤ) ^ 2 < (p : ℤ) ^ 4 - 6 * (p : ℤ) ^ 3 + (p : ℤ) ^ 2 := by linarith
    linarith
  · rw [hk4, hk2, hp2] at hk_eq
    rw [hp2] at h8qk_le
    push_cast at hk_eq h8qk_le
    have hlt : 8 * (q : ℤ) * (p : ℤ) ^ 2 < 4 * (p : ℤ) ^ 3 := by
      have hp2pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      nlinarith
    have hp3_ge : (10 : ℤ) ≤ (p : ℤ) ^ 3 := by nlinarith
    have h5_ge : 4 * (p : ℤ) ^ 5 ≤ (p : ℤ) ^ 5 * ((p : ℤ) ^ 3 - 6) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith : (4 : ℤ) ≤ (p : ℤ) ^ 3 - 6)
        (pow_nonneg (Nat.cast_nonneg p) 5)
      linarith
    have hp3_le_5 : (p : ℤ) ^ 3 ≤ (p : ℤ) ^ 5 := by
      have h1 : 1 ≤ (p : ℤ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg p) 3)
      linarith [show (p : ℤ) ^ 3 * (p : ℤ) ^ 2 = (p : ℤ) ^ 5 by ring]
    have hp2pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
    have hpow : ((p : ℤ) ^ 2) ^ 4 - 6 * (p : ℤ) * ((p : ℤ) ^ 2) ^ 2 + (p : ℤ) ^ 2 =
        (p : ℤ) ^ 5 * ((p : ℤ) ^ 3 - 6) + (p : ℤ) ^ 2 := by
      ring
    rw [hpow] at hk_eq
    linarith

/-! ### Linear independence and odd index `2 ∤ v` -/

private theorem two_smul_contradiction_of_parity {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4)
    {u₁ u₂ : ℤ} {R : (curvePQRat p q).toAffine.Point}
    (hu : ¬ ((2 : ℤ) ∣ u₁ ∧ (2 : ℤ) ∣ u₂))
    (hsum : u₁ • pointP1 p q (by omega) + u₂ • pointP2 p q (by omega) = 2 • R) : False := by
  have hq_pos : 0 < q := by omega
  have hr₁ : u₁ % 2 = 0 ∨ u₁ % 2 = 1 := by omega
  have hr₂ : u₂ % 2 = 0 ∨ u₂ % 2 = 1 := by omega
  have hnot00 : ¬ (u₁ % 2 = 0 ∧ u₂ % 2 = 0) := by
    intro ⟨h1, h2⟩
    exact hu ⟨Int.dvd_of_emod_eq_zero h1, Int.dvd_of_emod_eq_zero h2⟩
  let P₁ := pointP1 p q hq_pos
  let P₂ := pointP2 p q hq_pos
  let Q := (u₁ / 2) • P₁ + (u₂ / 2) • P₂
  have hsplit : u₁ • P₁ + u₂ • P₂ = (Q + Q) + ((u₁ % 2) • P₁ + (u₂ % 2) • P₂) := by
    have h1 : u₁ = 2 * (u₁ / 2) + u₁ % 2 := (Int.mul_ediv_add_emod u₁ 2).symm
    have h2 : u₂ = 2 * (u₂ / 2) + u₂ % 2 := (Int.mul_ediv_add_emod u₂ 2).symm
    nth_rewrite 1 [h1, h2]
    dsimp only [Q]
    module
  have hrem : (u₁ % 2) • P₁ + (u₂ % 2) • P₂ = 2 • (R - Q) := by
    rw [two_nsmul]
    have heq : (Q + Q) + ((u₁ % 2) • P₁ + (u₂ % 2) • P₂) = R + R := by
      rw [← hsplit, hsum, two_nsmul]
    calc
      (u₁ % 2) • P₁ + (u₂ % 2) • P₂
          = (Q + Q) + ((u₁ % 2) • P₁ + (u₂ % 2) • P₂) - (Q + Q) := by abel
      _ = (R + R) - (Q + Q) := by rw [heq]
      _ = (R - Q) + (R - Q) := by abel
  rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2
  · exact hnot00 ⟨h1, h2⟩
  · simp only [h1, h2, zero_zsmul, one_zsmul, zero_add] at hrem
    exact not_mem_two_smul_pointP2 hq_pos hpq ⟨_, hrem.symm⟩
  · simp only [h1, h2, one_zsmul, zero_zsmul, add_zero] at hrem
    exact not_mem_two_smul_pointP1 hp hp5 hq_pos ⟨_, hrem.symm⟩
  · simp only [h1, h2, one_zsmul] at hrem
    exact not_mem_two_smul_pointP1_add_pointP2 hp hq hp5 hq5 hpq ⟨_, hrem.symm⟩

private theorem eq_zero_of_mk_eq_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) {P : (curvePQRat p q).toAffine.Point}
    (hP : (Submodule.Quotient.mk P : PointModTorsion (curvePQRat p q).toAffine) = 0) :
    P = 0 := by
  rw [Submodule.Quotient.mk_eq_zero] at hP
  have hmem : P ∈ AddCommGroup.torsion (curvePQRat p q).toAffine.Point := by
    change P ∈ (Submodule.torsion ℤ (curvePQRat p q).toAffine.Point).toAddSubgroup at hP
    rwa [Submodule.torsion_int] at hP
  have htors : AddCommGroup.torsion (curvePQRat p q).toAffine.Point = ⊥ :=
    torsion_curvePQRat_eq_bot hp hq hp5 hq5
  rwa [htors, AddSubgroup.mem_bot] at hmem

/-- `P₁` and `P₂` are `ℤ`-linearly independent in `E_{(p,q)}(ℚ)` for primes `p, q > 5` with
`32 * q ^ 4 < p ^ 4`. -/
theorem linearIndependent_pointP1_pointP2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) :
    LinearIndependent ℤ ![pointP1 p q (by omega), pointP2 p q (by omega)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  set a : ℤ := g 0
  set b : ℤ := g 1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  set d : ℕ := Int.gcd a b
  have hd_pos : 0 < d := Int.gcd_pos_iff.mpr hab
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
  have hcop : ¬ ((2 : ℤ) ∣ a' ∧ (2 : ℤ) ∣ b') := by
    rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    have ha2 : (2 * (d : ℤ)) ∣ a := ⟨x, by linarith⟩
    have hb2 : (2 * (d : ℤ)) ∣ b := ⟨y, by linarith⟩
    have hnat : 2 * d ∣ d := by
      simpa [d] using Int.dvd_gcd ha2 hb2
    have hle : 2 * d ≤ d := Nat.le_of_dvd hd_pos hnat
    omega
  have hmul : d • (a' • pointP1 p q (by omega) + b' • pointP2 p q (by omega)) = 0 := by
    have h1 : d • (a' • pointP1 p q (by omega) + b' • pointP2 p q (by omega)) =
        ((d : ℤ) * a') • pointP1 p q (by omega) + ((d : ℤ) * b') • pointP2 p q (by omega) := by
      rw [← natCast_zsmul]
      module
    rw [show (d : ℤ) * a' = a from ha'.symm, show (d : ℤ) * b' = b from hb'.symm] at h1
    rw [h1, hg]
  have htors_mem : a' • pointP1 p q (by omega) + b' • pointP2 p q (by omega) ∈
      AddCommGroup.torsion (curvePQRat p q).toAffine.Point :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d, hd_pos, hmul⟩
  have htors_bot : AddCommGroup.torsion (curvePQRat p q).toAffine.Point = ⊥ :=
    torsion_curvePQRat_eq_bot hp hq hp5 hq5
  have heq0 : a' • pointP1 p q (by omega) + b' • pointP2 p q (by omega) = 0 := by
    rwa [htors_bot, AddSubgroup.mem_bot] at htors_mem
  have h20 : a' • pointP1 p q (by omega) + b' • pointP2 p q (by omega) =
      2 • (0 : (curvePQRat p q).toAffine.Point) := by
    rw [heq0, nsmul_zero]
  exact two_smul_contradiction_of_parity hp hq hp5 hq5 hpq hcop h20

/-- `P₁` and `P₂` remain `ℤ`-linearly independent in `PointModTorsion` for primes `p, q > 5`
with `32 * q ^ 4 < p ^ 4`. -/
theorem linearIndependent_pointP1_pointP2_modTorsion {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) :
    LinearIndependent ℤ
      ![(Submodule.Quotient.mk (pointP1 p q (by omega)) :
          PointModTorsion (curvePQRat p q).toAffine),
        (Submodule.Quotient.mk (pointP2 p q (by omega)) :
          PointModTorsion (curvePQRat p q).toAffine)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have hmk : (Submodule.Quotient.mk
      (g 0 • pointP1 p q (by omega) + g 1 • pointP2 p q (by omega)) :
      PointModTorsion (curvePQRat p q).toAffine) = 0 := by
    simpa [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] using hg
  have heq0 : g 0 • pointP1 p q (by omega) + g 1 • pointP2 p q (by omega) = 0 :=
    eq_zero_of_mk_eq_zero hp hq hp5 hq5 hmk
  have hsum : ∑ i : Fin 2, g i • ![pointP1 p q (by omega), pointP2 p q (by omega)] i = 0 := by
    rw [Fin.sum_univ_two]
    simpa using heq0
  exact Fintype.linearIndependent_iff.mp
    (linearIndependent_pointP1_pointP2 hp hq hp5 hq5 hpq) g hsum

/-- If `P₁ = m₁₁ • Q₁ + m₁₂ • Q₂` and `P₂ = m₂₁ • Q₁ + m₂₂ • Q₂` in `E_{(p,q)}(ℚ)`, then
the index determinant `m₁₁ * m₂₂ - m₁₂ * m₂₁` is odd. -/
theorem not_two_dvd_det_of_span {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4)
    {Q₁ Q₂ : (curvePQRat p q).toAffine.Point} {m₁₁ m₁₂ m₂₁ m₂₂ : ℤ}
    (h₁ : pointP1 p q (by omega) = m₁₁ • Q₁ + m₁₂ • Q₂)
    (h₂ : pointP2 p q (by omega) = m₂₁ • Q₁ + m₂₂ • Q₂) :
    ¬ (2 : ℤ) ∣ (m₁₁ * m₂₂ - m₁₂ * m₂₁) := by
  intro hdvd
  have hq_pos : 0 < q := by omega
  have hzmod : ((m₁₁ * m₂₂ - m₁₂ * m₂₁ : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
  have hcases : ∀ x₁ x₂ y₁ y₂ : ZMod 2, x₁ * y₂ - x₂ * y₁ = 0 →
      (x₁ = 0 ∧ x₂ = 0) ∨ (y₁ = 0 ∧ y₂ = 0) ∨ (x₁ + y₁ = 0 ∧ x₂ + y₂ = 0) := by
    decide
  push_cast at hzmod
  rcases hcases _ _ _ _ hzmod with ⟨h11, h12⟩ | ⟨h21, h22⟩ | ⟨hs1, hs2⟩
  · obtain ⟨u₁, hu₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h11
    obtain ⟨u₂, hu₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h12
    apply not_mem_two_smul_pointP1 hp hp5 hq_pos
    refine ⟨u₁ • Q₁ + u₂ • Q₂, ?_⟩
    rw [h₁, hu₁, hu₂, two_nsmul]
    module
  · obtain ⟨u₁, hu₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h21
    obtain ⟨u₂, hu₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h22
    apply not_mem_two_smul_pointP2 hq_pos hpq
    refine ⟨u₁ • Q₁ + u₂ • Q₂, ?_⟩
    rw [h₂, hu₁, hu₂, two_nsmul]
    module
  · have hs1' : (((m₁₁ + m₂₁ : ℤ) : ZMod 2)) = 0 := by push_cast; exact hs1
    have hs2' : (((m₁₂ + m₂₂ : ℤ) : ZMod 2)) = 0 := by push_cast; exact hs2
    obtain ⟨u₁, hu₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hs1'
    obtain ⟨u₂, hu₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hs2'
    apply not_mem_two_smul_pointP1_add_pointP2 hp hq hp5 hq5 hpq
    refine ⟨u₁ • Q₁ + u₂ • Q₂, ?_⟩
    have hadd : pointP1 p q (by omega) + pointP2 p q (by omega) =
        (m₁₁ + m₂₁) • Q₁ + (m₁₂ + m₂₂) • Q₂ := by
      rw [h₁, h₂]
      module
    rw [hadd, hu₁, hu₂, two_nsmul]
    module

/-- Quotient-group version of `not_two_dvd_det_of_span`: if `⟦P₁⟧ = m₁₁ • q₁ + m₁₂ • q₂` and
`⟦P₂⟧ = m₂₁ • q₁ + m₂₂ • q₂` in `PointModTorsion`, then `m₁₁ * m₂₂ - m₁₂ * m₂₁` is odd. -/
theorem not_two_dvd_det_of_span_modTorsion {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4)
    {q₁ q₂ : PointModTorsion (curvePQRat p q).toAffine} {m₁₁ m₁₂ m₂₁ m₂₂ : ℤ}
    (h₁ : (Submodule.Quotient.mk (pointP1 p q (by omega)) :
        PointModTorsion (curvePQRat p q).toAffine) = m₁₁ • q₁ + m₁₂ • q₂)
    (h₂ : (Submodule.Quotient.mk (pointP2 p q (by omega)) :
        PointModTorsion (curvePQRat p q).toAffine) = m₂₁ • q₁ + m₂₂ • q₂) :
    ¬ (2 : ℤ) ∣ (m₁₁ * m₂₂ - m₁₂ * m₂₁) := by
  obtain ⟨Q₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨Q₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  have lift_eq : ∀ {A B : (curvePQRat p q).toAffine.Point},
      (Submodule.Quotient.mk A : PointModTorsion (curvePQRat p q).toAffine) =
        Submodule.Quotient.mk B → A = B := by
    intro A B hAB
    apply sub_eq_zero.mp
    apply eq_zero_of_mk_eq_zero hp hq hp5 hq5
    rw [Submodule.Quotient.mk_sub, hAB, sub_self]
  have h1' : pointP1 p q (by omega) = m₁₁ • Q₁ + m₁₂ • Q₂ := by
    apply lift_eq
    simpa [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] using h₁
  have h2' : pointP2 p q (by omega) = m₂₁ • Q₁ + m₂₂ • Q₂ := by
    apply lift_eq
    simpa [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] using h₂
  exact not_two_dvd_det_of_span hp hq hp5 hq5 hpq h1' h2'

end Papers.arxiv_2206_05740
