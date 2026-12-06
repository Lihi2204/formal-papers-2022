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

public import Papers.arxiv_2206_05740.Points
public import Papers.arxiv_2206_05740.HeightBounds
import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.LinearAlgebra.Matrix.PosDef.Northcott
import TauCeti.NumberTheory.Height.Rat

/-!
# Basis extension and proof of Theorem 1.1 for $E_{(p,q)}$

This file connects `HeightBounds` and `Points` via a $2$-dimensional Gauss lattice reduction
proof of Theorem 3.1, proves the logarithmic bounds for $p \ge 17$ (and $p \ge 41$
for the paper's upper bounds), and deduces Theorem 1.1: $P_1 = (0, q)$ and
$P_2 = (-p, q)$ extend to a $\mathbb{Z}$-basis of $E_{(p,q)}(\mathbb{Q})$ whenever $p, q > 5$
are primes with $p > 2 \cdot 2^{1/4} q$ and squarefree $\Delta' = 4 p^6 - 27 q^4$.

## Source correspondence

* Section 2 (`main.tex:171-194`): Theorem 2.2 on `pointP1` and `pointP2`, and
  negativity of `⟨P₁, P₂⟩`.
* Section 3 (`main.tex:210-233`): Theorem 3.1, logarithmic bounds, and
  Theorem 1.1.
-/

public section

namespace Papers.arxiv_2206_05740

open WeierstrassCurve Affine
open scoped Matrix

private theorem four_mul_log_two_lt_log {p : ℕ} (hp : 17 ≤ p) :
    4 * Real.log 2 < Real.log p := by
  have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h : Real.log ((2 : ℝ) ^ 4) < Real.log p := Real.log_lt_log (by positivity) (by linarith)
  rwa [Real.log_pow] at h

private theorem theorem23_lb_eq {p : ℕ} (hp : 0 < p) :
    theorem23_lb p = (1 / 2 : ℝ) * Real.log p - (11 / 24 : ℝ) * Real.log 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [theorem23_lb_def, Real.log_div (pow_ne_zero 4 hp_pos.ne') (by norm_num), Real.log_pow]
  norm_num; ring

/-! ### Theorem 2.2 point wrappers and negativity of `⟨P₁, P₂⟩` -/

/-- Sharper one-doubling canonical height upper bound for `pointP1 = (0, q)`. -/
theorem silvCanonicalHeight_pointP1_le_oneDoubling {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) :
    silvCanonicalHeight (pointP1 p q (by omega)) ≤ oneDoublingUB1 p := by
  rw [pointP1_def]; exact silvCanonicalHeight_zero_q_le_oneDoubling hp hq hp5 hq5 hpq _

/-- **Theorem 2.2 (`main.tex:171-177`, first bound)** for `pointP1 = (0, q)`. -/
theorem theorem2_2_pointP1 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) :
    silvCanonicalHeight (pointP1 p q (by omega)) ≤ theorem22_ub1 p := by
  rw [pointP1_def]; exact theorem2_2_zero_q hp hq hp5 hq5 hpq _

/-- Sharper one-doubling canonical height upper bound for `pointP2 = (-p, q)`. -/
theorem silvCanonicalHeight_pointP2_le_oneDoubling {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) :
    silvCanonicalHeight (pointP2 p q (by omega)) ≤ oneDoublingUB2 p := by
  rw [pointP2_def]; exact silvCanonicalHeight_neg_p_q_le_oneDoubling hp hq hp5 hq5 hpq _

/-- **Theorem 2.2 (`main.tex:171-177`, second bound)** for `pointP2 = (-p, q)`. -/
theorem theorem2_2_pointP2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) :
    silvCanonicalHeight (pointP2 p q (by omega)) ≤ theorem22_ub2 p := by
  rw [pointP2_def]; exact theorem2_2_neg_p_q hp hq hp5 hq5 hpq _

/-- **Theorem 2.2** (`main.tex:171-177`) in the literal hypothesis form `p > 2 · 2^(1/4) · q`. -/
theorem theorem2_2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p) (hq5 : 5 < q)
    (hpq : (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ)) :
    silvCanonicalHeight (pointP1 p q (by omega)) ≤ theorem22_ub1 p ∧
      silvCanonicalHeight (pointP2 p q (by omega)) ≤ theorem22_ub2 p :=
  have hpq' : 32 * q ^ 4 < p ^ 4 := mul_pow_four_lt_of_rpow_lt (by omega) hpq
  ⟨theorem2_2_pointP1 hp hq hp5 hq5 hpq', theorem2_2_pointP2 hp hq hp5 hq5 hpq'⟩

/-- **Theorem 2.3 (`main.tex:196-201`, repaired)** in the literal hypothesis form
`p > 2 · 2^(1/4) · q`, requiring `Squarefree (deltaPrime p q)` (`main.tex:158`) and `P ≠ 0`. -/
theorem theorem2_3 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p) (hq5 : 5 < q)
    (hpq : (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ))
    (hsq : Squarefree (deltaPrime p q)) {P : (curvePQRat p q).toAffine.Point} (hP : P ≠ 0) :
    theorem23_lb p < silvCanonicalHeight P :=
  theorem2_3_lb hp hq hp5 hq5 (mul_pow_four_lt_of_rpow_lt (by omega) hpq) hsq hP

/-- Sharper one-doubling canonical height upper bound for `pointP1 + pointP2 = (p, -q)`:
`x(2(P₁ + P₂)) = (p⁴ - 2 p q²) / q² > p - 1` and `mulHeight₁(x(2(P₁ + P₂))) ≤ p⁴`. -/
theorem silvCanonicalHeight_pointP1_add_pointP2_le_oneDoubling {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4) :
    silvCanonicalHeight (pointP1 p q (by omega) + pointP2 p q (by omega)) ≤ oneDoublingUB1 p := by
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq
  have hadd := pointP1_add_pointP2 (show 0 < p by omega) (show 0 < q by omega)
  have : (curvePQRat p q).IsElliptic := curvePQRat_isElliptic hp hp5 q
  have hns := pointP1_add_pointP2_nonsingular p q (show 0 < q by omega)
  have h2ne : 2 • Point.some (p : ℚ) (-(q : ℚ)) hns ≠ 0 := by
    intro h2
    have htor : Point.some (p : ℚ) (-(q : ℚ)) hns ∈
        AddCommGroup.torsion (curvePQRat p q).toAffine.Point :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by positivity, h2⟩
    rw [torsion_curvePQRat_eq_bot hp hq hp5 hq5, AddSubgroup.mem_bot] at htor
    exact Point.some_ne_zero hns htor
  rcases h2eq : 2 • Point.some (p : ℚ) (-(q : ℚ)) hns with _ | ⟨x₂, y₂, hns₂⟩
  · exact absurd h2eq h2ne
  obtain ⟨_, _, hx2_dupl⟩ :=
    duplF_div_duplG_eq hns (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hns₂ h2eq
  have hx2 : x₂ = ((p : ℚ) ^ 4 - 2 * (p : ℚ) * (q : ℚ) ^ 2) / (q : ℚ) ^ 2 := by
    rw [hx2_dupl, Rat.num_natCast, Rat.den_natCast, duplF_def, duplG_def, duplM_def]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (show q ≠ 0 by omega)]; ring
  have h4q : 4 * q ^ 2 < p ^ 2 := by
    nlinarith [show (4 * q ^ 2) ^ 2 < (p ^ 2) ^ 2 by nlinarith]
  have h4qQ : 4 * (q : ℚ) ^ 2 < (p : ℚ) ^ 2 := by exact_mod_cast h4q
  have hpQ : (17 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp17
  have hx2_gt : (p : ℚ) - 1 < x₂ := by
    rw [hx2, lt_div_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) ^ 2)]
    have h1 : 4 * (3 * (p : ℚ) * (q : ℚ) ^ 2) < 3 * (p : ℚ) ^ 3 := by nlinarith
    have h2 := mul_lt_mul_of_pos_right (by linarith : (3 : ℚ) < 4 * p)
      (by positivity : (0 : ℚ) < p ^ 3)
    have hq0 : (0 : ℚ) ≤ (q : ℚ) ^ 2 := by positivity
    linarith
  have h2P : 2 • (pointP1 p q (by omega) + pointP2 p q (by omega)) = Point.some x₂ y₂ hns₂ := by
    rw [hadd, h2eq]
  have hcan := silvCanonicalHeight_le_of_x_two_nsmul_gt hp hq hp5 hq5 hpq h2P hx2_gt
  have hmh_le : Height.mulHeight₁ x₂ ≤ (p : ℝ) ^ 4 := by
    rw [show x₂ = (((p : ℤ) ^ 4 - 2 * (p : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℚ) /
        (((q : ℤ) ^ 2 : ℤ) : ℚ) by rw [hx2]; push_cast; rfl]
    have hle := Rat.mulHeight₁_intCast_div_le
      ((p : ℤ) ^ 4 - 2 * (p : ℤ) * (q : ℤ) ^ 2) (by positivity : ((q : ℤ) ^ 2 : ℤ) ≠ 0)
    have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
    have h4qR : 4 * (q : ℝ) ^ 2 < (p : ℝ) ^ 2 := by exact_mod_cast h4q
    have hnum_lt : 2 * (p : ℝ) * (q : ℝ) ^ 2 < (p : ℝ) ^ 3 := by nlinarith
    have hp34 := mul_lt_mul_of_pos_right (by linarith : (1 : ℝ) < p)
      (by positivity : (0 : ℝ) < p ^ 3)
    have hnum_pos : (0 : ℝ) < (p : ℝ) ^ 4 - 2 * (p : ℝ) * (q : ℝ) ^ 2 := by linarith
    have hnum_le : (p : ℝ) ^ 4 - 2 * (p : ℝ) * (q : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by
      linarith [show (0 : ℝ) ≤ 2 * (p : ℝ) * (q : ℝ) ^ 2 by positivity]
    have hq2_le : (q : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by
      nlinarith [show (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 by nlinarith]
    have habs1 : |(((p : ℤ) ^ 4 - 2 * (p : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℝ)| =
        (p : ℝ) ^ 4 - 2 * (p : ℝ) * (q : ℝ) ^ 2 := by push_cast; exact abs_of_pos hnum_pos
    have habs2 : |(((q : ℤ) ^ 2 : ℤ) : ℝ)| = (q : ℝ) ^ 2 := by
      push_cast; exact abs_of_pos (by positivity)
    rw [habs1, habs2] at hle
    exact hle.trans (max_le hnum_le hq2_le)
  have hnaive_le :
      (2 • (pointP1 p q (by omega) + pointP2 p q (by omega))).naiveHeight ≤ 4 * Real.log p := by
    rw [h2P, Point.naiveHeight_eq_logHeight₁, Height.logHeight₁_eq_log_mulHeight₁, Point.xRep_some]
    have hlog := Real.log_le_log (Height.mulHeight₁_pos x₂) hmh_le
    rwa [Real.log_pow] at hlog
  rw [oneDoublingUB1_def]; linarith

/-- Under `Squarefree (deltaPrime p q)` and `32 q⁴ < p⁴`, the Néron–Tate pairing
`⟨P₁, P₂⟩` is strictly negative (and hence nonzero). -/
theorem silvNeronTatePairing_pointP1_pointP2_neg {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) (hpq : 32 * q ^ 4 < p ^ 4)
    (hsq : Squarefree (deltaPrime p q)) :
    have : (curvePQRat p q).IsElliptic := curvePQRat_isElliptic hp hp5 q
    silvNeronTatePairing (curvePQRat p q).toAffine (pointP1 p q (by omega))
      (pointP2 p q (by omega)) < 0 := by
  dsimp only
  have : (curvePQRat p q).IsElliptic := curvePQRat_isElliptic hp hp5 q
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq
  have hlb1 := theorem2_3_lb hp hq hp5 hq5 hpq hsq (pointP1_ne_zero p q (by omega))
  have hlb2 := theorem2_3_lb hp hq hp5 hq5 hpq hsq (pointP2_ne_zero p q (by omega))
  have hub12 := silvCanonicalHeight_pointP1_add_pointP2_le_oneDoubling hp hq hp5 hq5 hpq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5_lt : Real.log 5 < 3 * Real.log 2 := by
    have h : Real.log 5 < Real.log ((2 : ℝ) ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at h
  have h4log2_lt := four_mul_log_two_lt_log hp17
  have hdiff_pos : oneDoublingUB1 p < 2 * theorem23_lb p := by
    rw [oneDoublingUB1_def, theorem23_lb_eq (by omega)]; linarith
  rw [silvNeronTatePairing_apply]; linarith

/-! ### Silverman canonical height on `PointModTorsion` and regulator pairing -/

section RegulatorPair

variable {F : Type*} [Field F] [Height.AdmissibleAbsValues F] [DecidableEq F]

/-- Silverman's normalized canonical height descended to `PointModTorsion W`. -/
@[nolint defsWithUnderscore]
noncomputable def silvCanonicalHeightModTorsion (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x : PointModTorsion W) : ℝ :=
  silvNeronTatePairingModTorsion W x x

theorem silvCanonicalHeightModTorsion_def (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x : PointModTorsion W) :
    silvCanonicalHeightModTorsion W x = silvNeronTatePairingModTorsion W x x := by rfl

private theorem silvNeronTatePairingModTorsion_self_eq_half (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (x : PointModTorsion W) :
    silvNeronTatePairingModTorsion W x x = (1 / 2 : ℝ) * neronTatePairingModTorsion W x x := by
  induction x using Submodule.Quotient.induction_on with | _ P =>
    rw [silvNeronTatePairingModTorsion_mk, silvNeronTatePairing_self, silvCanonicalHeight_def,
      neronTatePairingModTorsion_mk, neronTatePairing_self]

@[simp]
theorem silvCanonicalHeightModTorsion_mk (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (P : W.Point) :
    silvCanonicalHeightModTorsion W (Submodule.Quotient.mk P) = silvCanonicalHeight P := by
  rw [silvCanonicalHeightModTorsion_def, silvNeronTatePairingModTorsion_mk,
    silvNeronTatePairing_self]

@[simp]
theorem silvCanonicalHeightModTorsion_zero (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    silvCanonicalHeightModTorsion W 0 = 0 := by simp [silvCanonicalHeightModTorsion_def]

@[simp]
theorem silvCanonicalHeightModTorsion_neg (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x : PointModTorsion W) :
    silvCanonicalHeightModTorsion W (-x) = silvCanonicalHeightModTorsion W x := by
  simp [silvCanonicalHeightModTorsion_def]

@[simp]
theorem silvCanonicalHeightModTorsion_zsmul (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (n : ℤ) (x : PointModTorsion W) :
    silvCanonicalHeightModTorsion W (n • x) = (n : ℝ) ^ 2 * silvCanonicalHeightModTorsion W x := by
  simp only [silvCanonicalHeightModTorsion_def, map_zsmul, LinearMap.smul_apply]
  rw [zsmul_eq_mul, zsmul_eq_mul]; ring

theorem silvCanonicalHeightModTorsion_nonneg (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x : PointModTorsion W) : 0 ≤ silvCanonicalHeightModTorsion W x :=
  silvNeronTatePairingModTorsion_self_nonneg x

@[simp]
theorem silvCanonicalHeightModTorsion_eq_zero_iff (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    [_root_.Northcott (Point.canonicalHeight (W := W))] (x : PointModTorsion W) :
    silvCanonicalHeightModTorsion W x = 0 ↔ x = 0 :=
  silvNeronTatePairingModTorsion_self_eq_zero_iff x

/-- Polarization identity for `silvNeronTatePairingModTorsion`. -/
theorem silvNeronTatePairingModTorsion_apply (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x y : PointModTorsion W) :
    silvNeronTatePairingModTorsion W x y =
      (silvCanonicalHeightModTorsion W (x + y) - silvCanonicalHeightModTorsion W x -
        silvCanonicalHeightModTorsion W y) / 2 := by
  simp only [silvCanonicalHeightModTorsion_def, map_add, LinearMap.add_apply,
    silvNeronTatePairingModTorsion_comm y x]; ring

/-- The $2 \times 2$ Néron–Tate regulator determinant `R(x, y)` on `PointModTorsion W`. -/
@[nolint defsWithUnderscore]
noncomputable def silvRegulatorPair (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x y : PointModTorsion W) : ℝ :=
  silvCanonicalHeightModTorsion W x * silvCanonicalHeightModTorsion W y -
    (1 / 4 : ℝ) * (silvCanonicalHeightModTorsion W (x + y) -
      silvCanonicalHeightModTorsion W x - silvCanonicalHeightModTorsion W y) ^ 2

theorem silvRegulatorPair_def (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x y : PointModTorsion W) :
    silvRegulatorPair W x y =
      silvCanonicalHeightModTorsion W x * silvCanonicalHeightModTorsion W y -
        (1 / 4 : ℝ) * (silvCanonicalHeightModTorsion W (x + y) -
          silvCanonicalHeightModTorsion W x - silvCanonicalHeightModTorsion W y) ^ 2 := by rfl

/-- `silvRegulatorPair W x y` equals `⟨x, x⟩ ⟨y, y⟩ - ⟨x, y⟩²`. -/
theorem silvRegulatorPair_eq_pairing (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x y : PointModTorsion W) :
    silvRegulatorPair W x y =
      silvNeronTatePairingModTorsion W x x * silvNeronTatePairingModTorsion W y y -
        (silvNeronTatePairingModTorsion W x y) ^ 2 := by
  have hpol : silvCanonicalHeightModTorsion W (x + y) - silvCanonicalHeightModTorsion W x -
      silvCanonicalHeightModTorsion W y = 2 * silvNeronTatePairingModTorsion W x y := by
    linarith [silvNeronTatePairingModTorsion_apply W x y]
  rw [silvRegulatorPair_def, hpol, silvCanonicalHeightModTorsion_def,
    silvCanonicalHeightModTorsion_def]; ring

/-- Cauchy–Schwarz upper bound `R(x, y) ≤ ĥ(x) ĥ(y)`. -/
theorem silvRegulatorPair_le_mul (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x y : PointModTorsion W) :
    silvRegulatorPair W x y ≤
      silvCanonicalHeightModTorsion W x * silvCanonicalHeightModTorsion W y := by
  rw [silvRegulatorPair_eq_pairing, silvCanonicalHeightModTorsion_def,
    silvCanonicalHeightModTorsion_def]
  nlinarith [sq_nonneg (silvNeronTatePairingModTorsion W x y)]

/-- Strict inequality `R(x, y) < ĥ(x) ĥ(y)` whenever `⟨x, y⟩ ≠ 0`. -/
theorem silvRegulatorPair_lt_mul_of_pairing_ne_zero (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    {x y : PointModTorsion W} (hxy : silvNeronTatePairingModTorsion W x y ≠ 0) :
    silvRegulatorPair W x y <
      silvCanonicalHeightModTorsion W x * silvCanonicalHeightModTorsion W y := by
  rw [silvRegulatorPair_eq_pairing, silvCanonicalHeightModTorsion_def,
    silvCanonicalHeightModTorsion_def]
  linarith [sq_pos_of_ne_zero hxy]

/-- Change-of-basis transformation `R(m₁₁ q₁ + m₁₂ q₂, m₂₁ q₁ + m₂₂ q₂) = (det M)² R(q₁, q₂)`. -/
theorem silvRegulatorPair_linearComb (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (q₁ q₂ : PointModTorsion W) (m₁₁ m₁₂ m₂₁ m₂₂ : ℤ) :
    silvRegulatorPair W (m₁₁ • q₁ + m₁₂ • q₂) (m₂₁ • q₁ + m₂₂ • q₂) =
      ((m₁₁ * m₂₂ - m₁₂ * m₂₁ : ℤ) : ℝ) ^ 2 * silvRegulatorPair W q₁ q₂ := by
  rw [silvRegulatorPair_eq_pairing, silvRegulatorPair_eq_pairing]
  simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
    silvNeronTatePairingModTorsion_comm q₂ q₁]
  push_cast; ring

/-- `silvRegulatorPair W x y > 0` whenever `x, y` are `ℤ`-linearly independent (under Northcott
finiteness), via positive definiteness of their `2 × 2` Gram matrix. -/
theorem silvRegulatorPair_pos_of_linearIndependent (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    [_root_.Northcott (Point.canonicalHeight (W := W))] {x y : PointModTorsion W}
    (hxy : LinearIndependent ℤ ![x, y]) : 0 < silvRegulatorPair W x y := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ silvNeronTatePairingModTorsion W (![x, y] i) (![x, y] j)
  have hSymm : A.IsSymm := by ext i j; simp [A, silvNeronTatePairingModTorsion_comm]
  have hquad : ∀ z : Fin 2 → ℤ,
      (fun i ↦ (z i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (z i : ℝ)) =
        silvNeronTatePairingModTorsion W (z 0 • x + z 1 • y) (z 0 • x + z 1 • y) := by
    intro z; dsimp only [A]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, LinearMap.add_apply, map_zsmul,
      LinearMap.smul_apply, zsmul_eq_mul, silvNeronTatePairingModTorsion_comm y x]; ring
  have hinj : Function.Injective (fun z : Fin 2 → ℤ ↦ z 0 • x + z 1 • y) := by
    intro z₁ z₂ hz; dsimp only at hz
    have hdiff : (z₁ 0 - z₂ 0) • x + (z₁ 1 - z₂ 1) • y = 0 := by
      rw [show (z₁ 0 - z₂ 0) • x + (z₁ 1 - z₂ 1) • y =
        (z₁ 0 • x + z₁ 1 • y) - (z₂ 0 • x + z₂ 1 • y) by module, hz, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hxy (fun i ↦ z₁ i - z₂ i)
      (by rw [Fin.sum_univ_two]; simpa using hdiff)
    ext i; exact sub_eq_zero.mp (h0 i)
  have hNorth : Northcott (fun z : Fin 2 → ℤ ↦
      (fun i ↦ (z i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (z i : ℝ))) := ⟨fun C ↦ by
    simp_rw [hquad]
    refine ((Northcott.finite_le (h := fun p : PointModTorsion W ↦
      neronTatePairingModTorsion W p p) (2 * C)).preimage hinj.injOn).subset fun z hz ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    rw [silvNeronTatePairingModTorsion_self_eq_half] at hz; linarith⟩
  have hdet_pos : 0 < A.det := (hSymm.posDef_of_northcott hNorth).det_pos
  have hdet_eq : A.det = silvRegulatorPair W x y := by
    rw [Matrix.det_fin_two, silvRegulatorPair_eq_pairing]; dsimp only [A]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      silvNeronTatePairingModTorsion_comm y x]; ring
  rwa [← hdet_eq]

end RegulatorPair

/-! ### Basis existence and Theorem 3.1 -/

private theorem finrank_span_pair_le {M : Type*} [AddCommGroup M] (p₁ p₂ : M) :
    Module.finrank ℤ (Submodule.span ℤ ({p₁, p₂} : Set M)) ≤ 2 := by
  classical
  exact (finrank_span_le_card (R := ℤ) ({p₁, p₂} : Set M)).trans
    (by simpa using Finset.card_insert_le p₁ {p₂})

/-- Given any elliptic curve `E` over `ℚ` and `ℤ`-linearly independent `p₁, p₂` modulo torsion,
there exist `r ≥ 2` and a `ℤ`-basis `Q` of `PointModTorsion E.toAffine` whose first two basis
elements span a plane containing `p₁` and `p₂`. -/
theorem exists_basis_modTorsion_of_linearIndependent (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {p₁ p₂ : PointModTorsion E.toAffine} (hli : LinearIndependent ℤ ![p₁, p₂]) :
    ∃ (r : ℕ) (hr : 2 ≤ r) (Q : Module.Basis (Fin r) ℤ (PointModTorsion E.toAffine)),
      p₁ ∈ Submodule.span ℤ ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _) ∧
        p₂ ∈ Submodule.span ℤ ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _) := by
  let M := PointModTorsion E.toAffine
  have : Module.Finite ℤ E.toAffine.Point :=
    WeierstrassCurve.Affine.moduleFinite_point_of_numberField
  have : Module.Finite ℤ M := Module.Finite.quotient ℤ (Submodule.torsion ℤ E.toAffine.Point)
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let bM := Module.finBasis ℤ M
  let N : Submodule ℤ M := Submodule.span ℤ ({p₁, p₂} : Set M)
  obtain ⟨n, r, hnr, bO, bN, a, hsnf⟩ := Submodule.exists_smith_normal_form_of_le bM N ⊤ le_top
  let Q : Module.Basis (Fin r) ℤ M := bO.map Submodule.topEquiv
  have hp₁N : p₁ ∈ N := Submodule.subset_span (Set.mem_insert p₁ _)
  have hp₂N : p₂ ∈ N := Submodule.subset_span (Set.mem_insert_of_mem p₁ (Set.mem_singleton p₂))
  have hliN : LinearIndependent ℤ ![(⟨p₁, hp₁N⟩ : N), ⟨p₂, hp₂N⟩] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    exact Fintype.linearIndependent_iff.mp hli g
      (by simpa [Fin.sum_univ_two] using congrArg Subtype.val hg)
  have : Module.Free ℤ N := Module.Free.of_basis bN
  have : Module.Finite ℤ N := Module.Finite.of_basis bN
  have hn_eq : Module.finrank ℤ N = n := by simpa using Module.finrank_eq_card_basis bN
  have hn2 : n = 2 := le_antisymm (hn_eq ▸ finrank_span_pair_le p₁ p₂)
    (by rw [← hn_eq]; simpa using hliN.fintype_card_le_finrank)
  let P2 : Submodule ℤ M := Submodule.span ℤ ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set M)
  have hQ0 : Q ⟨0, by omega⟩ ∈ P2 := Submodule.subset_span (Set.mem_insert _ _)
  have hQ1 : Q ⟨1, by omega⟩ ∈ P2 :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hbN_mem : ∀ i : Fin n, (bN i : M) ∈ P2 := by
    intro i; have hcoe : (bN i : M) = a i • Q (Fin.castLE hnr i) := by simpa [Q] using hsnf i
    rw [hcoe]; refine Submodule.smul_mem P2 (a i) ?_
    have hi : (i : ℕ) < 2 := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | hi1
    · rwa [show Fin.castLE hnr i = ⟨0, by omega⟩ from Fin.ext (Nat.lt_one_iff.mp hi0)]
    · rwa [show Fin.castLE hnr i = ⟨1, by omega⟩ from Fin.ext hi1]
  have hNP2 : N ≤ P2 := by
    intro x hx; obtain ⟨c, hc⟩ := bN.mem_submodule_iff.mp hx; rw [hc]
    exact Submodule.sum_mem P2 fun i _ ↦ Submodule.smul_mem P2 _ (hbN_mem i)
  exact ⟨r, hn2 ▸ hnr, Q, hNP2 hp₁N, hNP2 hp₂N⟩

private theorem set_range_pair {M : Type*} (x y : M) : Set.range ![x, y] = ({x, y} : Set M) := by
  ext w; simp; tauto

private theorem closure_toIntSubmodule_pair {M : Type*} [AddCommGroup M] (x y : M) :
    (AddSubgroup.closure ({x, y} : Set M)).toIntSubmodule =
      Submodule.span ℤ (Set.range ![x, y]) := by
  ext z
  change z ∈ AddSubgroup.closure ({x, y} : Set M) ↔ z ∈ Submodule.span ℤ (Set.range ![x, y])
  rw [AddSubgroup.mem_closure_pair, set_range_pair, Submodule.mem_span_pair]

/-- Expresses the relative index `[⟨q₁, q₂⟩ : ⟨p₁, p₂⟩]` as `|m₁₁ m₂₂ - m₁₂ m₂₁|`. -/
theorem relIndex_span_eq_natAbs_det {M : Type*} [AddCommGroup M]
    {p₁ p₂ q₁ q₂ : M} (hp : LinearIndependent ℤ ![p₁, p₂]) (hq : LinearIndependent ℤ ![q₁, q₂])
    {m₁₁ m₁₂ m₂₁ m₂₂ : ℤ}
    (h₁ : p₁ = m₁₁ • q₁ + m₁₂ • q₂) (h₂ : p₂ = m₂₁ • q₁ + m₂₂ • q₂) :
    (AddSubgroup.closure ({p₁, p₂} : Set M)).relIndex (AddSubgroup.closure {q₁, q₂}) =
      (m₁₁ * m₂₂ - m₁₂ * m₂₁).natAbs := by
  let L₁ : AddSubgroup M := AddSubgroup.closure {p₁, p₂}
  let L₂ : AddSubgroup M := AddSubgroup.closure {q₁, q₂}
  have hq₁ : q₁ ∈ L₂ := AddSubgroup.subset_closure (Set.mem_insert q₁ _)
  have hq₂ : q₂ ∈ L₂ := AddSubgroup.subset_closure (Set.mem_insert_of_mem q₁ (Set.mem_singleton q₂))
  have hL₁L₂ : L₁ ≤ L₂ := by
    rw [AddSubgroup.closure_le]; rintro x (rfl | rfl)
    · rw [h₁]; exact L₂.add_mem (L₂.zsmul_mem hq₁ m₁₁) (L₂.zsmul_mem hq₂ m₁₂)
    · rw [h₂]; exact L₂.add_mem (L₂.zsmul_mem hq₁ m₂₁) (L₂.zsmul_mem hq₂ m₂₂)
  let b₁ : Module.Basis (Fin 2) ℤ L₁.toIntSubmodule :=
    (Module.Basis.span hp).map (LinearEquiv.ofEq _ _ (closure_toIntSubmodule_pair p₁ p₂).symm)
  let b₂ : Module.Basis (Fin 2) ℤ L₂.toIntSubmodule :=
    (Module.Basis.span hq).map (LinearEquiv.ofEq _ _ (closure_toIntSubmodule_pair q₁ q₂).symm)
  rw [AddSubgroup.relIndex_eq_natAbs_det L₁ L₂ hL₁L₂ b₁ b₂, Module.Basis.det_apply,
    Matrix.det_fin_two]
  have hb10 : (b₁ 0 : M) = p₁ := by simp [b₁]
  have hb11 : (b₁ 1 : M) = p₂ := by simp [b₁]
  have hb20 : (b₂ 0 : M) = q₁ := by simp [b₂]
  have hb21 : (b₂ 1 : M) = q₂ := by simp [b₂]
  have hrepr₀ : b₂.repr ⟨(b₁ 0 : M), hL₁L₂ (SetLike.coe_mem _)⟩ =
      m₁₁ • Finsupp.single 0 1 + m₁₂ • Finsupp.single 1 1 := by
    apply b₂.repr.symm.injective; apply Subtype.coe_injective; simp [hb10, hb20, hb21, h₁]
  have hrepr₁ : b₂.repr ⟨(b₁ 1 : M), hL₁L₂ (SetLike.coe_mem _)⟩ =
      m₂₁ • Finsupp.single 0 1 + m₂₂ • Finsupp.single 1 1 := by
    apply b₂.repr.symm.injective; apply Subtype.coe_injective; simp [hb11, hb20, hb21, h₂]
  simp [Module.Basis.toMatrix_apply, hrepr₀, hrepr₁]; ring_nf

private theorem mem_span_pair_iff {M : Type*} [AddCommGroup M] (x q₁ q₂ : M) :
    x ∈ Submodule.span ℤ ({q₁, q₂} : Set M) ↔ ∃ a b : ℤ, x = a • q₁ + b • q₂ := by
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, hab.symm⟩, fun ⟨a, b, hab⟩ ↦ ⟨a, b, hab.symm⟩⟩

private theorem linearIndependent_pair_of_basis {ι M : Type*} [AddCommGroup M]
    (Q : Module.Basis ι ℤ M) {i j : ι} (hij : i ≠ j) :
    LinearIndependent ℤ ![Q i, Q j] := by
  let f : Fin 2 → ι := ![i, j]
  have hf : Function.Injective f := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [f]
  convert Q.linearIndependent.comp f hf; ext k; fin_cases k <;> rfl

private theorem det_ne_zero_of_linearIndependent_comb {M : Type*} [AddCommGroup M]
    {p₁ p₂ u₁ u₂ : M} (hp : LinearIndependent ℤ ![p₁, p₂]) {n₁₁ n₁₂ n₂₁ n₂₂ : ℤ}
    (h₁ : p₁ = n₁₁ • u₁ + n₁₂ • u₂) (h₂ : p₂ = n₂₁ • u₁ + n₂₂ • u₂) :
    n₁₁ * n₂₂ - n₁₂ * n₂₁ ≠ 0 := by
  intro hdet
  have hp_eq : n₂₂ • p₁ - n₁₂ • p₂ = (n₁₁ * n₂₂ - n₁₂ * n₂₁) • u₁ := by rw [h₁, h₂]; module
  have hp_eq2 : (-n₂₁) • p₁ + n₁₁ • p₂ = (n₁₁ * n₂₂ - n₁₂ * n₂₁) • u₂ := by rw [h₁, h₂]; module
  rw [hdet, zero_zsmul] at hp_eq hp_eq2
  have hc1 := Fintype.linearIndependent_iff.mp hp ![n₂₂, -n₁₂]
    (by rw [Fin.sum_univ_two]; simpa [sub_eq_add_neg, neg_smul] using hp_eq)
  have hc2 := Fintype.linearIndependent_iff.mp hp ![-n₂₁, n₁₁]
    (by rw [Fin.sum_univ_two]; simpa [neg_smul] using hp_eq2)
  have hn12 : n₁₂ = 0 := neg_eq_zero.mp (by simpa using hc1 1)
  have hp1_zero : p₁ = 0 := by rw [h₁, show n₁₁ = 0 by simpa using hc2 1, hn12]; simp
  exact hp.ne_zero 0 (by simpa using hp1_zero)

private theorem exists_min_in_sublattice (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {q₁ q₂ : PointModTorsion E.toAffine} (hq_li : LinearIndependent ℤ ![q₁, q₂]) :
    ∃ u₁ ∈ AddSubgroup.closure ({q₁, q₂} : Set _), u₁ ≠ 0 ∧
      ∀ x ∈ AddSubgroup.closure ({q₁, q₂} : Set _), x ≠ 0 →
        silvCanonicalHeightModTorsion E.toAffine u₁ ≤
          silvCanonicalHeightModTorsion E.toAffine x := by
  classical
  let L : AddSubgroup (PointModTorsion E.toAffine) := AddSubgroup.closure {q₁, q₂}
  let S : Set (PointModTorsion E.toAffine) :=
    {x | x ∈ L ∧ x ≠ 0 ∧
      silvCanonicalHeightModTorsion E.toAffine x ≤ silvCanonicalHeightModTorsion E.toAffine q₁}
  have hS_ne : S.Nonempty :=
    ⟨q₁, AddSubgroup.subset_closure (Set.mem_insert q₁ _), hq_li.ne_zero 0, le_rfl⟩
  have hS_fin : S.Finite := by
    have hN := Northcott.finite_le (h := fun x : PointModTorsion E.toAffine ↦
      neronTatePairingModTorsion E.toAffine x x)
      (2 * silvCanonicalHeightModTorsion E.toAffine q₁)
    refine hN.subset fun x hx ↦ ?_
    change neronTatePairingModTorsion E.toAffine x x ≤ _
    have h1 := hx.2.2
    rw [silvCanonicalHeightModTorsion_def, silvNeronTatePairingModTorsion_self_eq_half] at h1
    linarith
  obtain ⟨u₁, hu₁S_fs, hu₁_min_fs⟩ := Finset.exists_min_image hS_fin.toFinset
    (silvCanonicalHeightModTorsion E.toAffine) (hS_fin.toFinset_nonempty.mpr hS_ne)
  have hu₁S : u₁ ∈ S := (Set.Finite.mem_toFinset hS_fin).mp hu₁S_fs
  refine ⟨u₁, hu₁S.1, hu₁S.2.1, fun x hxL hxne ↦ ?_⟩
  by_cases hxle : silvCanonicalHeightModTorsion E.toAffine x ≤
      silvCanonicalHeightModTorsion E.toAffine q₁
  · exact hu₁_min_fs x ((Set.Finite.mem_toFinset hS_fin).mpr ⟨hxL, hxne, hxle⟩)
  · exact hu₁S.2.2.trans (le_of_not_ge hxle)

/-- **Theorem 3.1** (`main.tex:214-225`, repaired with `≤`): if `P'₁, P'₂` are `ℤ`-linearly
independent modulo torsion inside `⟨Q₁, Q₂⟩`, and every infinite-order point `P` satisfies
`lam < ĥ(P)` for `lam > 0`, then the index `v = [⟨Q₁, Q₂⟩ : ⟨P'₁, P'₂⟩]` satisfies `0 < v`,
`v ≤ (2 / √3) √R(P'₁, P'₂) / lam`, and `v ≤ (2 / √3) √(ĥ(P'₁) ĥ(P'₂)) / lam`. -/
theorem theorem3_1 (E : WeierstrassCurve ℚ) [E.IsElliptic] {r : ℕ} (hr : 2 ≤ r)
    (Q : Module.Basis (Fin r) ℤ (PointModTorsion E.toAffine))
    {p₁ p₂ : PointModTorsion E.toAffine} (hli : LinearIndependent ℤ ![p₁, p₂])
    (hp₁ : p₁ ∈ Submodule.span ℤ ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _))
    (hp₂ : p₂ ∈ Submodule.span ℤ ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _))
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ P : E.toAffine.Point, ¬ IsOfFinAddOrder P → lam < silvCanonicalHeight P) :
    let v := (AddSubgroup.closure ({p₁, p₂} : Set _)).relIndex
      (AddSubgroup.closure ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _))
    0 < v ∧
      (v : ℝ) ≤ (2 / Real.sqrt 3) * Real.sqrt (silvRegulatorPair E.toAffine p₁ p₂) / lam ∧
      silvRegulatorPair E.toAffine p₁ p₂ ≤
        silvCanonicalHeightModTorsion E.toAffine p₁ *
          silvCanonicalHeightModTorsion E.toAffine p₂ ∧
      (v : ℝ) ≤ (2 / Real.sqrt 3) * Real.sqrt (silvCanonicalHeightModTorsion E.toAffine p₁ *
        silvCanonicalHeightModTorsion E.toAffine p₂) / lam := by
  let q₁ := Q ⟨0, by omega⟩; let q₂ := Q ⟨1, by omega⟩
  have hq_li : LinearIndependent ℤ ![q₁, q₂] :=
    linearIndependent_pair_of_basis Q (by intro h; simp [Fin.ext_iff] at h)
  have hlam_mod : ∀ x : PointModTorsion E.toAffine, x ≠ 0 →
      lam < silvCanonicalHeightModTorsion E.toAffine x := by
    intro x hx; induction x using Submodule.Quotient.induction_on with | _ P =>
      have hnt : ¬ IsOfFinAddOrder P := fun hfin ↦ hx <| by
        rw [Submodule.Quotient.mk_eq_zero]
        change P ∈ (Submodule.torsion ℤ E.toAffine.Point).toAddSubgroup
        rwa [Submodule.torsion_int, AddCommGroup.mem_torsion]
      simpa [silvCanonicalHeightModTorsion_mk] using hlam P hnt
  let L : AddSubgroup (PointModTorsion E.toAffine) := AddSubgroup.closure {q₁, q₂}
  have hq1L : q₁ ∈ L := AddSubgroup.subset_closure (Set.mem_insert q₁ _)
  have hq2L : q₂ ∈ L := AddSubgroup.subset_closure (Set.mem_insert_of_mem q₁ (Set.mem_singleton q₂))
  obtain ⟨u₁, hu₁_L, hu₁_ne, hu₁_min_L⟩ := exists_min_in_sublattice E hq_li
  have hu₁_span : u₁ ∈ Submodule.span ℤ ({q₁, q₂} : Set _) := by
    have hmem : u₁ ∈ L.toIntSubmodule := hu₁_L
    rwa [closure_toIntSubmodule_pair, set_range_pair] at hmem
  obtain ⟨a, b, hu₁_eq⟩ := (mem_span_pair_iff u₁ q₁ q₂).mp hu₁_span
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0; exact hu₁_ne (by rw [hu₁_eq, h0.1, h0.2]; simp)
  set d : ℕ := Int.gcd a b
  have hd_pos : 0 < d := Int.gcd_pos_iff.mpr hab_ne
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b; obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
  have hd_eq_one : d = 1 := by
    let u₁' : PointModTorsion E.toAffine := a' • q₁ + b' • q₂
    have hu₁'_L : u₁' ∈ L := L.add_mem (L.zsmul_mem hq1L a') (L.zsmul_mem hq2L b')
    have hu₁_d : u₁ = (d : ℤ) • u₁' := by
      rw [hu₁_eq]; dsimp [u₁']; rw [smul_add, ← mul_smul, ← mul_smul, ← ha', ← hb']
    have hu₁'_ne : u₁' ≠ 0 := fun h0 ↦ hu₁_ne (by rw [hu₁_d, h0, smul_zero])
    have hmin := hu₁_min_L u₁' hu₁'_L hu₁'_ne
    have hpos' := lt_trans hlam_pos (hlam_mod u₁' hu₁'_ne)
    rw [hu₁_d, silvCanonicalHeightModTorsion_zsmul] at hmin
    have hdR_le : ((d : ℤ) : ℝ) ^ 2 ≤ 1 := by nlinarith
    have hd2_le : d ^ 2 ≤ 1 := by exact_mod_cast hdR_le
    nlinarith
  have hbez : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
    have h := Int.gcd_eq_gcd_ab a b; dsimp [d] at hd_eq_one; rw [hd_eq_one] at h; exact h.symm
  let s : ℤ := -(Int.gcdB a b); let t : ℤ := Int.gcdA a b
  let v₀ : PointModTorsion E.toAffine := s • q₁ + t • q₂
  have hu₁_h_pos := lt_trans hlam_pos (hlam_mod u₁ hu₁_ne)
  let k : ℤ := round (silvNeronTatePairingModTorsion E.toAffine u₁ v₀ /
    silvCanonicalHeightModTorsion E.toAffine u₁)
  let u₂ : PointModTorsion E.toAffine := v₀ - k • u₁
  let c₁ : ℤ := s - k * a; let c₂ : ℤ := t - k * b
  have hu₂_eq : u₂ = c₁ • q₁ + c₂ • q₂ := by dsimp [u₂, v₀, c₁, c₂]; rw [hu₁_eq]; module
  have hdet_u : a * c₂ - b * c₁ = 1 := by dsimp [c₁, c₂, s, t]; linarith
  have hq₁_comb : q₁ = c₂ • u₁ + (-b) • u₂ := by
    have h1 : c₂ • u₁ + (-b) • u₂ = (a * c₂ - b * c₁) • q₁ := by rw [hu₁_eq, hu₂_eq]; module
    rw [h1, hdet_u, one_zsmul]
  have hq₂_comb : q₂ = (-c₁) • u₁ + a • u₂ := by
    have h1 : (-c₁) • u₁ + a • u₂ = (a * c₂ - b * c₁) • q₂ := by rw [hu₁_eq, hu₂_eq]; module
    rw [h1, hdet_u, one_zsmul]
  have hu_li : LinearIndependent ℤ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hg_q : (g 0 * a + g 1 * c₁) • q₁ + (g 0 * b + g 1 * c₂) • q₂ = 0 := by
      have h1 : g 0 • u₁ + g 1 • u₂ =
          (g 0 * a + g 1 * c₁) • q₁ + (g 0 * b + g 1 * c₂) • q₂ := by
        rw [hu₁_eq, hu₂_eq]; module
      simpa [← h1] using hg
    have hq_c := Fintype.linearIndependent_iff.mp hq_li ![g 0 * a + g 1 * c₁, g 0 * b + g 1 * c₂]
      (by rw [Fin.sum_univ_two]; simpa using hg_q)
    have hz1 : g 0 * a + g 1 * c₁ = 0 := by simpa using hq_c 0
    have hz2 : g 0 * b + g 1 * c₂ = 0 := by simpa using hq_c 1
    have hg0 : g 0 = 0 := by
      calc g 0 = c₂ * (g 0 * a + g 1 * c₁) - c₁ * (g 0 * b + g 1 * c₂) +
            g 0 * (1 - (a * c₂ - b * c₁)) := by ring
        _ = 0 := by rw [hz1, hz2, hdet_u]; ring
    have hg1 : g 1 = 0 := by
      calc g 1 = a * (g 0 * b + g 1 * c₂) - b * (g 0 * a + g 1 * c₁) +
            g 1 * (1 - (a * c₂ - b * c₁)) := by ring
        _ = 0 := by rw [hz1, hz2, hdet_u]; ring
    intro i; fin_cases i <;> assumption
  have hu₂_ne : u₂ ≠ 0 := hu_li.ne_zero 1
  have hu₂_L : u₂ ∈ L := by rw [hu₂_eq]; exact L.add_mem (L.zsmul_mem hq1L c₁) (L.zsmul_mem hq2L c₂)
  have hLu_eq : AddSubgroup.closure ({u₁, u₂} : Set _) = L := by
    refine le_antisymm ?_ ?_ <;> rw [AddSubgroup.closure_le]
    · rintro x (rfl | rfl) <;> assumption
    · let Lu := AddSubgroup.closure ({u₁, u₂} : Set _)
      have hu1 : u₁ ∈ Lu := AddSubgroup.subset_closure (Set.mem_insert u₁ _)
      have hu2 : u₂ ∈ Lu :=
        AddSubgroup.subset_closure (Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂))
      rintro x (rfl | rfl)
      · rw [hq₁_comb]; exact Lu.add_mem (Lu.zsmul_mem hu1 c₂) (Lu.zsmul_mem hu2 (-b))
      · rw [hq₂_comb]; exact Lu.add_mem (Lu.zsmul_mem hu1 (-c₁)) (Lu.zsmul_mem hu2 a)
  have hspan_u_eq : Submodule.span ℤ ({u₁, u₂} : Set _) = Submodule.span ℤ ({q₁, q₂} : Set _) := by
    rw [← set_range_pair u₁ u₂, ← closure_toIntSubmodule_pair, hLu_eq,
      closure_toIntSubmodule_pair, set_range_pair]
  obtain ⟨n₁₁, n₁₂, hp₁_u⟩ := (mem_span_pair_iff p₁ u₁ u₂).mp (hspan_u_eq ▸ hp₁)
  obtain ⟨n₂₁, n₂₂, hp₂_u⟩ := (mem_span_pair_iff p₂ u₁ u₂).mp (hspan_u_eq ▸ hp₂)
  let v := (AddSubgroup.closure ({p₁, p₂} : Set _)).relIndex L
  have hv_eq : v = (n₁₁ * n₂₂ - n₁₂ * n₂₁).natAbs := by
    dsimp [v]; rw [← hLu_eq]; exact relIndex_span_eq_natAbs_det hli hu_li hp₁_u hp₂_u
  have hv_pos : 0 < v :=
    hv_eq ▸ Int.natAbs_pos.mpr (det_ne_zero_of_linearIndependent_comb hli hp₁_u hp₂_u)
  have hpair_u : |silvNeronTatePairingModTorsion E.toAffine u₁ u₂| ≤
      (1 / 2 : ℝ) * silvCanonicalHeightModTorsion E.toAffine u₁ := by
    have hB : silvNeronTatePairingModTorsion E.toAffine u₁ u₂ =
        silvNeronTatePairingModTorsion E.toAffine u₁ v₀ -
          (k : ℝ) * silvCanonicalHeightModTorsion E.toAffine u₁ := by
      dsimp [u₂]; rw [map_sub, map_zsmul, zsmul_eq_mul, silvCanonicalHeightModTorsion_def]
    have hround := abs_sub_round (silvNeronTatePairingModTorsion E.toAffine u₁ v₀ /
      silvCanonicalHeightModTorsion E.toAffine u₁)
    rw [show silvNeronTatePairingModTorsion E.toAffine u₁ v₀ /
        silvCanonicalHeightModTorsion E.toAffine u₁ - (k : ℝ) =
        silvNeronTatePairingModTorsion E.toAffine u₁ u₂ /
          silvCanonicalHeightModTorsion E.toAffine u₁ by
      rw [hB]; field_simp [hu₁_h_pos.ne'], abs_div, abs_of_pos hu₁_h_pos,
      div_le_iff₀ hu₁_h_pos] at hround
    exact hround
  have hpair_sq : (silvNeronTatePairingModTorsion E.toAffine u₁ u₂) ^ 2 ≤
      (1 / 4 : ℝ) * (silvCanonicalHeightModTorsion E.toAffine u₁) ^ 2 := by
    nlinarith [sq_abs (silvNeronTatePairingModTorsion E.toAffine u₁ u₂),
      abs_nonneg (silvNeronTatePairingModTorsion E.toAffine u₁ u₂)]
  have hu₂_ge := hu₁_min_L u₂ hu₂_L hu₂_ne
  have hRu_ge : (3 / 4 : ℝ) * (silvCanonicalHeightModTorsion E.toAffine u₁) ^ 2 ≤
      silvRegulatorPair E.toAffine u₁ u₂ := by
    rw [silvRegulatorPair_eq_pairing, ← silvCanonicalHeightModTorsion_def,
      ← silvCanonicalHeightModTorsion_def]; nlinarith
  have hlam_u1 := hlam_mod u₁ hu₁_ne
  have hRu_lam : (3 / 4 : ℝ) * lam ^ 2 ≤ silvRegulatorPair E.toAffine u₁ u₂ := by
    nlinarith [show lam ^ 2 ≤ (silvCanonicalHeightModTorsion E.toAffine u₁) ^ 2 by nlinarith]
  have hv_sq_le : (v : ℝ) ^ 2 * ((3 / 4 : ℝ) * lam ^ 2) ≤ silvRegulatorPair E.toAffine p₁ p₂ := by
    have hRp : silvRegulatorPair E.toAffine p₁ p₂ =
        (v : ℝ) ^ 2 * silvRegulatorPair E.toAffine u₁ u₂ := by
      rw [hv_eq, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← silvRegulatorPair_linearComb,
        ← hp₁_u, ← hp₂_u]
    rw [hRp]; exact mul_le_mul_of_nonneg_left hRu_lam (sq_nonneg _)
  have hv_sqrt : (v : ℝ) * (Real.sqrt 3 / 2 * lam) ≤
      Real.sqrt (silvRegulatorPair E.toAffine p₁ p₂) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (v : ℝ) * (Real.sqrt 3 / 2 * lam))]
    refine Real.sqrt_le_sqrt (le_of_eq_of_le ?_ hv_sq_le)
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hv_R : (v : ℝ) ≤
      (2 / Real.sqrt 3) * Real.sqrt (silvRegulatorPair E.toAffine p₁ p₂) / lam := by
    have h1 := (le_div_iff₀ (by positivity : 0 < Real.sqrt 3 / 2 * lam)).mpr hv_sqrt
    rwa [show Real.sqrt (silvRegulatorPair E.toAffine p₁ p₂) / (Real.sqrt 3 / 2 * lam) =
      (2 / Real.sqrt 3) * Real.sqrt (silvRegulatorPair E.toAffine p₁ p₂) / lam by
      field_simp [hsqrt3_pos.ne', hlam_pos.ne']] at h1
  have hR_le := silvRegulatorPair_le_mul E.toAffine p₁ p₂
  have hv_mul : (v : ℝ) ≤ (2 / Real.sqrt 3) * Real.sqrt
      (silvCanonicalHeightModTorsion E.toAffine p₁ * silvCanonicalHeightModTorsion E.toAffine p₂) /
      lam := by
    refine hv_R.trans ?_; gcongr
  exact ⟨hv_pos, hv_R, hR_le, hv_mul⟩

/-- Strict form of Theorem 3.1 when `⟨p₁, p₂⟩ ≠ 0`. -/
theorem theorem3_1_strict_of_pairing_ne_zero (E : WeierstrassCurve ℚ) [E.IsElliptic] {r : ℕ}
    (hr : 2 ≤ r) (Q : Module.Basis (Fin r) ℤ (PointModTorsion E.toAffine))
    {p₁ p₂ : PointModTorsion E.toAffine} (hli : LinearIndependent ℤ ![p₁, p₂])
    (hp₁ : p₁ ∈ Submodule.span ℤ ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _))
    (hp₂ : p₂ ∈ Submodule.span ℤ ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _))
    (hpair : silvNeronTatePairingModTorsion E.toAffine p₁ p₂ ≠ 0)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ P : E.toAffine.Point, ¬ IsOfFinAddOrder P → lam < silvCanonicalHeight P) :
    let v := (AddSubgroup.closure ({p₁, p₂} : Set _)).relIndex
      (AddSubgroup.closure ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _))
    0 < v ∧
      (v : ℝ) ≤ (2 / Real.sqrt 3) * Real.sqrt (silvRegulatorPair E.toAffine p₁ p₂) / lam ∧
      silvRegulatorPair E.toAffine p₁ p₂ <
        silvCanonicalHeightModTorsion E.toAffine p₁ *
          silvCanonicalHeightModTorsion E.toAffine p₂ ∧
      (v : ℝ) < (2 / Real.sqrt 3) * Real.sqrt (silvCanonicalHeightModTorsion E.toAffine p₁ *
        silvCanonicalHeightModTorsion E.toAffine p₂) / lam := by
  obtain ⟨hv_pos, hv_R, _, _⟩ := theorem3_1 E hr Q hli hp₁ hp₂ hlam_pos hlam
  have hR_lt := silvRegulatorPair_lt_mul_of_pairing_ne_zero E.toAffine hpair
  have hR_nonneg := (silvRegulatorPair_pos_of_linearIndependent E.toAffine hli).le
  have hsqrt_lt := Real.sqrt_lt_sqrt hR_nonneg hR_lt
  have hv_lt : ((AddSubgroup.closure ({p₁, p₂} : Set _)).relIndex
      (AddSubgroup.closure ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _)) : ℝ) <
      (2 / Real.sqrt 3) * Real.sqrt (silvCanonicalHeightModTorsion E.toAffine p₁ *
        silvCanonicalHeightModTorsion E.toAffine p₂) / lam :=
    lt_of_le_of_lt hv_R
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsqrt_lt (by positivity)) hlam_pos)
  exact ⟨hv_pos, hv_R, hR_lt, hv_lt⟩

/-- Point-level formulation of Theorem 3.1 for `P'₁, P'₂ : E(ℚ)`. -/
theorem theorem3_1_points (E : WeierstrassCurve ℚ) [E.IsElliptic] {r : ℕ} (hr : 2 ≤ r)
    (Q : Module.Basis (Fin r) ℤ (PointModTorsion E.toAffine)) (P'₁ P'₂ : E.toAffine.Point)
    (hli : LinearIndependent ℤ ![(Submodule.Quotient.mk P'₁ : PointModTorsion E.toAffine),
      Submodule.Quotient.mk P'₂])
    (hp₁ : (Submodule.Quotient.mk P'₁ : PointModTorsion E.toAffine) ∈
      Submodule.span ℤ ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _))
    (hp₂ : (Submodule.Quotient.mk P'₂ : PointModTorsion E.toAffine) ∈
      Submodule.span ℤ ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _))
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ P : E.toAffine.Point, ¬ IsOfFinAddOrder P → lam < silvCanonicalHeight P) :
    let p₁ : PointModTorsion E.toAffine := Submodule.Quotient.mk P'₁
    let p₂ : PointModTorsion E.toAffine := Submodule.Quotient.mk P'₂
    let v := (AddSubgroup.closure ({p₁, p₂} : Set _)).relIndex
      (AddSubgroup.closure ({Q ⟨0, by omega⟩, Q ⟨1, by omega⟩} : Set _))
    let R := silvCanonicalHeight P'₁ * silvCanonicalHeight P'₂ -
      (1 / 4 : ℝ) * (silvCanonicalHeight (P'₁ + P'₂) -
        silvCanonicalHeight P'₁ - silvCanonicalHeight P'₂) ^ 2
    0 < v ∧
      (v : ℝ) ≤ (2 / Real.sqrt 3) * Real.sqrt R / lam ∧
      R ≤ silvCanonicalHeight P'₁ * silvCanonicalHeight P'₂ ∧
      (v : ℝ) ≤ (2 / Real.sqrt 3) *
        Real.sqrt (silvCanonicalHeight P'₁ * silvCanonicalHeight P'₂) / lam := by
  have h := theorem3_1 E hr Q hli hp₁ hp₂ hlam_pos hlam
  simpa [silvRegulatorPair_def, ← Submodule.Quotient.mk_add] using h

/-! ### Numeric bounds and Theorem 1.1 -/

/-- Positivity of the Theorem 2.3 lower bound `theorem23_lb p` for all `17 ≤ p`. -/
theorem theorem23_lb_pos {p : ℕ} (hp : 17 ≤ p) : 0 < theorem23_lb p := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4log2_lt := four_mul_log_two_lt_log hp
  rw [theorem23_lb_eq (by omega)]; linarith

private theorem sqrt_mul_lt_of_sq_lt {A C : ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (hsq : 4 * A < 27 * C ^ 2) : (2 / Real.sqrt 3) * Real.sqrt A / C < 3 := by
  rw [div_lt_iff₀ hC]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 / Real.sqrt 3) * Real.sqrt A),
    ← Real.sqrt_sq (by positivity : 0 ≤ 3 * C)]
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hA]; linarith

/-- Sharp index bound `(2 / √3) √(oneDoublingUB1 p * oneDoublingUB2 p) / theorem23_lb p < 3`
for every `17 ≤ p`. -/
theorem sharp_rhs_lt_three {p : ℕ} (hp : 17 ≤ p) :
    (2 / Real.sqrt 3) * Real.sqrt (oneDoublingUB1 p * oneDoublingUB2 p) /
      theorem23_lb p < 3 := by
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : Real.log 5 < 3 * Real.log 2 := by
    have h : Real.log 5 < Real.log ((2 : ℝ) ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at h
  have hL := four_mul_log_two_lt_log hp
  have h5nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hub1_pos : 0 ≤ oneDoublingUB1 p := by rw [oneDoublingUB1_def]; linarith
  have hub2_pos : 0 ≤ oneDoublingUB2 p := by rw [oneDoublingUB2_def]; linarith
  apply sqrt_mul_lt_of_sq_lt (mul_nonneg hub1_pos hub2_pos) (theorem23_lb_pos hp)
  have hub1_lt : oneDoublingUB1 p < (1 / 2 : ℝ) * Real.log p + (1 / 8 : ℝ) * Real.log 2 := by
    rw [oneDoublingUB1_def]; linarith
  have hub2_lt : oneDoublingUB2 p < (1 / 2 : ℝ) * Real.log p + (1 / 4 : ℝ) * Real.log 2 := by
    rw [oneDoublingUB2_def]; linarith
  have hprod_lt : 4 * (oneDoublingUB1 p * oneDoublingUB2 p) <
      4 * (((1 / 2 : ℝ) * Real.log p + (1 / 8 : ℝ) * Real.log 2) *
        ((1 / 2 : ℝ) * Real.log p + (1 / 4 : ℝ) * Real.log 2)) := by
    have h1 : 0 < (1 / 2 : ℝ) * Real.log p + (1 / 8 : ℝ) * Real.log 2 := by linarith
    nlinarith
  let L : ℝ := Real.log p; let a : ℝ := Real.log 2; let d : ℝ := L - 4 * a
  have hd : 0 < d := by dsimp [d, L, a]; linarith
  have hid : 27 * ((1 / 2 : ℝ) * L - (11 / 24 : ℝ) * a) ^ 2 -
      4 * (((1 / 2 : ℝ) * L + (1 / 8 : ℝ) * a) * ((1 / 2 : ℝ) * L + (1 / 4 : ℝ) * a)) =
      (2883 / 64 : ℝ) * a ^ 2 + (263 / 8 : ℝ) * a * d + (23 / 4 : ℝ) * d ^ 2 := by
    dsimp [d]; ring
  have hrhs_pos : 0 < (2883 / 64 : ℝ) * a ^ 2 + (263 / 8 : ℝ) * a * d + (23 / 4 : ℝ) * d ^ 2 := by
    linarith [show 0 < (2883 / 64 : ℝ) * a ^ 2 by positivity,
      show 0 ≤ (263 / 8 : ℝ) * a * d by positivity, show 0 ≤ (23 / 4 : ℝ) * d ^ 2 by positivity]
  rw [theorem23_lb_eq (by omega)]
  change 4 * (oneDoublingUB1 p * oneDoublingUB2 p) < 27 * ((1 / 2 : ℝ) * L - (11 / 24 : ℝ) * a) ^ 2
  linarith

/-- Paper's original upper-bound calculation `(2 / √3) √(UB1 * UB2) / LB < 3` for `41 ≤ p`. -/
theorem paper_rhs_lt_three_of_fortyone_le {p : ℕ} (hp : 41 ≤ p) :
    (2 / Real.sqrt 3) * Real.sqrt (theorem22_ub1 p * theorem22_ub2 p) /
      theorem23_lb p < 3 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp3_gt : (2 : ℝ) ^ 16 < (p : ℝ) ^ 3 := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (2 : ℕ) ^ 16 < 41 ^ 3) (Nat.pow_le_pow_left hp 3)
  have hL : (16 / 3 : ℝ) * Real.log 2 < Real.log p := by
    have hlog := Real.log_lt_log (by positivity) hp3_gt
    rw [Real.log_pow, Real.log_pow] at hlog; norm_num at hlog; linarith
  have hub1_eq : theorem22_ub1 p = (2 / 3 : ℝ) * Real.log p + (11 / 24 : ℝ) * Real.log 2 := by
    rw [theorem22_ub1_def, Real.log_mul (by positivity) (pow_ne_zero 4 hp_pos.ne'),
      Real.log_pow, Real.log_pow]; norm_num; ring
  have hub2_eq : theorem22_ub2 p = (7 / 6 : ℝ) * Real.log p + (11 / 6 : ℝ) * Real.log 2 := by
    rw [theorem22_ub2_def, Real.log_mul (by positivity) (pow_ne_zero 4 hp_pos.ne'),
      Real.log_pow, Real.log_pow]; norm_num; ring
  have hub1_nonneg : 0 ≤ theorem22_ub1 p := by rw [hub1_eq]; linarith
  have hub2_nonneg : 0 ≤ theorem22_ub2 p := by rw [hub2_eq]; linarith
  apply sqrt_mul_lt_of_sq_lt (mul_nonneg hub1_nonneg hub2_nonneg) (theorem23_lb_pos (by omega))
  rw [hub1_eq, hub2_eq, theorem23_lb_eq (by omega)]
  let L : ℝ := Real.log p; let a : ℝ := Real.log 2; let d : ℝ := L - (16 / 3 : ℝ) * a
  have hd : 0 < d := by dsimp [d, L, a]; linarith
  have hid : 27 * ((1 / 2 : ℝ) * L - (11 / 24 : ℝ) * a) ^ 2 -
      4 * (((2 / 3 : ℝ) * L + (11 / 24 : ℝ) * a) * ((7 / 6 : ℝ) * L + (11 / 6 : ℝ) * a)) =
      (12107 / 5184 : ℝ) * a ^ 2 + (4193 / 216 : ℝ) * a * d + (131 / 36 : ℝ) * d ^ 2 := by
    dsimp [d]; ring
  have hrhs_pos : 0 < (12107 / 5184 : ℝ) * a ^ 2 + (4193 / 216 : ℝ) * a * d +
      (131 / 36 : ℝ) * d ^ 2 := by
    linarith [show 0 < (12107 / 5184 : ℝ) * a ^ 2 by positivity,
      show 0 ≤ (4193 / 216 : ℝ) * a * d by positivity,
      show 0 ≤ (131 / 36 : ℝ) * d ^ 2 by positivity]
  change 4 * (((2 / 3 : ℝ) * L + (11 / 24 : ℝ) * a) * ((7 / 6 : ℝ) * L + (11 / 6 : ℝ) * a)) <
    27 * ((1 / 2 : ℝ) * L - (11 / 24 : ℝ) * a) ^ 2
  linarith

/-- **Theorem 1.1** (`main.tex:133-137`) modulo torsion: for primes `p, q > 5` with
`p > 2 · 2^(1/4) · q` and `Squarefree (deltaPrime p q)` (`main.tex:158`), the classes of
`P₁ = (0, q)` and `P₂ = (-p, q)` extend to a `ℤ`-basis of
`PointModTorsion (curvePQRat p q).toAffine`. -/
theorem theorem1_1_modTorsion {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) (hpq : (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ))
    (hsq : Squarefree (deltaPrime p q)) :
    have : (curvePQRat p q).IsElliptic := curvePQRat_isElliptic hp hp5 q
    ∃ (r : ℕ) (hr : 2 ≤ r)
      (b : Module.Basis (Fin r) ℤ (PointModTorsion (curvePQRat p q).toAffine)),
      b ⟨0, by omega⟩ = Submodule.Quotient.mk (pointP1 p q (by omega)) ∧
        b ⟨1, by omega⟩ = Submodule.Quotient.mk (pointP2 p q (by omega)) := by
  dsimp only
  have : (curvePQRat p q).IsElliptic := curvePQRat_isElliptic hp hp5 q
  have hpq' : 32 * q ^ 4 < p ^ 4 := mul_pow_four_lt_of_rpow_lt (by omega) hpq
  have hp17 : 17 ≤ p := seventeen_le_of_mul_pow_four_lt hq hq5 hpq'
  let M := PointModTorsion (curvePQRat p q).toAffine
  let p₁ : M := Submodule.Quotient.mk (pointP1 p q (by omega))
  let p₂ : M := Submodule.Quotient.mk (pointP2 p q (by omega))
  have hli : LinearIndependent ℤ ![p₁, p₂] :=
    linearIndependent_pointP1_pointP2_modTorsion hp hq hp5 hq5 hpq'
  obtain ⟨r, hr, Q, hp₁, hp₂⟩ := exists_basis_modTorsion_of_linearIndependent (curvePQRat p q) hli
  have hlam : ∀ P : (curvePQRat p q).toAffine.Point,
      ¬ IsOfFinAddOrder P → theorem23_lb p < silvCanonicalHeight P :=
    fun P hP ↦ theorem2_3_lb hp hq hp5 hq5 hpq' hsq (fun h0 ↦ hP (h0 ▸ IsOfFinAddOrder.zero))
  obtain ⟨hv_pos, _, _, hv_mul⟩ :=
    theorem3_1 (curvePQRat p q) hr Q hli hp₁ hp₂ (theorem23_lb_pos hp17) hlam
  let q₁ : M := Q ⟨0, by omega⟩; let q₂ : M := Q ⟨1, by omega⟩
  obtain ⟨m₁₁, m₁₂, hm₁⟩ := (mem_span_pair_iff p₁ q₁ q₂).mp hp₁
  obtain ⟨m₂₁, m₂₂, hm₂⟩ := (mem_span_pair_iff p₂ q₁ q₂).mp hp₂
  have hv_det := relIndex_span_eq_natAbs_det hli
    (linearIndependent_pair_of_basis Q (by intro h; simp [Fin.ext_iff] at h)) hm₁ hm₂
  have hodd := not_two_dvd_det_of_span_modTorsion hp hq hp5 hq5 hpq' hm₁ hm₂
  have hub1 : silvCanonicalHeightModTorsion (curvePQRat p q).toAffine p₁ ≤ oneDoublingUB1 p := by
    simpa [p₁, silvCanonicalHeightModTorsion_mk] using
      silvCanonicalHeight_pointP1_le_oneDoubling hp hq hp5 hq5 hpq'
  have hub2 : silvCanonicalHeightModTorsion (curvePQRat p q).toAffine p₂ ≤ oneDoublingUB2 p := by
    simpa [p₂, silvCanonicalHeightModTorsion_mk] using
      silvCanonicalHeight_pointP2_le_oneDoubling hp hq hp5 hq5 hpq'
  have hub1_nonneg := silvCanonicalHeightModTorsion_nonneg (curvePQRat p q).toAffine p₁
  have hub2_nonneg := silvCanonicalHeightModTorsion_nonneg (curvePQRat p q).toAffine p₂
  have h1ub : 0 ≤ oneDoublingUB1 p := hub1_nonneg.trans hub1
  have hlb_nonneg := (theorem23_lb_pos hp17).le
  have hv_lt3R : ((AddSubgroup.closure ({p₁, p₂} : Set M)).relIndex
      (AddSubgroup.closure {q₁, q₂}) : ℝ) < 3 := by
    refine lt_of_le_of_lt hv_mul (lt_of_le_of_lt ?_ (sharp_rhs_lt_three hp17))
    have hsqrt3_pos : 0 ≤ 2 / Real.sqrt 3 := by positivity
    gcongr
  have hv_lt3 : (m₁₁ * m₂₂ - m₁₂ * m₂₁).natAbs < 3 := by rw [← hv_det]; exact_mod_cast hv_lt3R
  have hv_pos' : 0 < (m₁₁ * m₂₂ - m₁₂ * m₂₁).natAbs := hv_det ▸ hv_pos
  have hmod_odd : (m₁₁ * m₂₂ - m₁₂ * m₂₁).natAbs % 2 ≠ 0 := fun h2 ↦
    hodd (Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero h2))
  have hv_one : (m₁₁ * m₂₂ - m₁₂ * m₂₁).natAbs = 1 := by omega
  set d : ℤ := m₁₁ * m₂₂ - m₁₂ * m₂₁
  have hd_sq : d * d = 1 := by
    rcases Int.natAbs_eq_iff.mp hv_one with h1 | h1 <;> rw [h1] <;> norm_num
  let T : M →ₗ[ℤ] M := Q.constr ℤ fun i ↦ if i.1 = 0 then p₁ else if i.1 = 1 then p₂ else Q i
  let S : M →ₗ[ℤ] M := Q.constr ℤ fun i ↦
    if i.1 = 0 then (d * m₂₂) • q₁ + (-(d * m₁₂)) • q₂
    else if i.1 = 1 then (-(d * m₂₁)) • q₁ + (d * m₁₁) • q₂
    else Q i
  have hT0 : T q₁ = p₁ := by simp [T, q₁, Q.constr_basis]
  have hT1 : T q₂ = p₂ := by simp [T, q₂, Q.constr_basis]
  have hS0 : S q₁ = (d * m₂₂) • q₁ + (-(d * m₁₂)) • q₂ := by simp [S, q₁, Q.constr_basis]
  have hS1 : S q₂ = (-(d * m₂₁)) • q₁ + (d * m₁₁) • q₂ := by simp [S, q₂, Q.constr_basis]
  have hTS : T.comp S = LinearMap.id := by
    apply Q.ext; intro i; simp only [LinearMap.comp_apply, LinearMap.id_apply]
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; change T (S q₁) = q₁
      rw [hS0, map_add, map_zsmul, map_zsmul, hT0, hT1, hm₁, hm₂]
      rw [show (d * m₂₂) • (m₁₁ • q₁ + m₁₂ • q₂) + (-(d * m₁₂)) • (m₂₁ • q₁ + m₂₂ • q₂) =
        (d * d) • q₁ by dsimp [d]; module, hd_sq, one_zsmul]
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; change T (S q₂) = q₂
        rw [hS1, map_add, map_zsmul, map_zsmul, hT0, hT1, hm₁, hm₂]
        rw [show (-(d * m₂₁)) • (m₁₁ • q₁ + m₁₂ • q₂) + (d * m₁₁) • (m₂₁ • q₁ + m₂₂ • q₂) =
          (d * d) • q₂ by dsimp [d]; module, hd_sq, one_zsmul]
      · simp only [S, T, Q.constr_basis, hi0, hi1, ↓reduceIte]
  have hST : S.comp T = LinearMap.id := by
    apply Q.ext; intro i; simp only [LinearMap.comp_apply, LinearMap.id_apply]
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; change S (T q₁) = q₁
      rw [hT0, hm₁, map_add, map_zsmul, map_zsmul, hS0, hS1]
      rw [show m₁₁ • ((d * m₂₂) • q₁ + (-(d * m₁₂)) • q₂) +
        m₁₂ • ((-(d * m₂₁)) • q₁ + (d * m₁₁) • q₂) = (d * d) • q₁ by dsimp [d]; module,
        hd_sq, one_zsmul]
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; change S (T q₂) = q₂
        rw [hT1, hm₂, map_add, map_zsmul, map_zsmul, hS0, hS1]
        rw [show m₂₁ • ((d * m₂₂) • q₁ + (-(d * m₁₂)) • q₂) +
          m₂₂ • ((-(d * m₂₁)) • q₁ + (d * m₁₁) • q₂) = (d * d) • q₂ by dsimp [d]; module,
          hd_sq, one_zsmul]
      · simp only [T, S, Q.constr_basis, hi0, hi1, ↓reduceIte]
  exact ⟨r, hr, Q.map (LinearEquiv.ofLinearMap T S hTS hST), hT0, hT1⟩

/-- **Theorem 1.1** (`main.tex:133-137`): for primes `p, q > 5` with `p > 2 · 2^(1/4) · q` and
`Squarefree (deltaPrime p q)` (`main.tex:158`), the points `P₁ = (0, q)` and `P₂ = (-p, q)` extend
to a `ℤ`-basis of the full Mordell–Weil group `E_{(p,q)}(ℚ)`. -/
theorem theorem1_1 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p) (hq5 : 5 < q)
    (hpq : (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ))
    (hsq : Squarefree (deltaPrime p q)) :
    ∃ (r : ℕ) (hr : 2 ≤ r)
      (b : Module.Basis (Fin r) ℤ (curvePQRat p q).toAffine.Point),
      b ⟨0, by omega⟩ = pointP1 p q (by omega) ∧
        b ⟨1, by omega⟩ = pointP2 p q (by omega) := by
  have : (curvePQRat p q).IsElliptic := curvePQRat_isElliptic hp hp5 q
  obtain ⟨r, hr, bM, hb0, hb1⟩ := theorem1_1_modTorsion hp hq hp5 hq5 hpq hsq
  have htors : Submodule.torsion ℤ (curvePQRat p q).toAffine.Point = ⊥ := by
    apply Submodule.toAddSubgroup_injective
    rw [Submodule.torsion_int, Submodule.bot_toAddSubgroup]
    exact torsion_curvePQRat_eq_bot hp hq hp5 hq5
  let eQuot : (curvePQRat p q).toAffine.Point ≃ₗ[ℤ]
      PointModTorsion (curvePQRat p q).toAffine :=
    (Submodule.quotEquivOfEqBot _ htors).symm
  refine ⟨r, hr, bM.map eQuot.symm, eQuot.injective ?_, eQuot.injective ?_⟩
  · simpa [Module.Basis.map_apply, eQuot, Submodule.quotEquivOfEqBot_symm_apply] using hb0
  · simpa [Module.Basis.map_apply, eQuot, Submodule.quotEquivOfEqBot_symm_apply] using hb1

end Papers.arxiv_2206_05740
