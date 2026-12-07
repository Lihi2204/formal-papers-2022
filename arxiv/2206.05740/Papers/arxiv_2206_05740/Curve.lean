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

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Basic.Real.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.InfiniteOrder
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

/-!
# The family $E_{(p,q)} : y^2 = x^3 - p^2 x + q^2$, global minimality, and trivial torsion

This file sets up the integral and rational Weierstrass models of
$$E_{(p,q)} : y^2 = x^3 - p^2 x + q^2$$
for primes $p, q > 5$, establishes Silverman's canonical height normalization
$\hat{h}(P) = \frac{1}{2} h_{\mathrm{can}}(P)$, proves global minimality (Proposition 2.1), and
proves triviality of the rational torsion subgroup $E_{(p,q)}(\mathbb{Q})_\mathrm{tors}$.

## Main declarations

* `Papers.arxiv_2206_05740.curvePQ`, `curvePQRat`, `deltaPrime`: integral/rational models and
  $\Delta' = 4 p^6 - 27 q^4$.
* `Papers.arxiv_2206_05740.silvCanonicalHeight`, `silvNeronTatePairing`: Silverman-normalized
  canonical height $\hat{h}(P) = \frac{1}{2} P.\mathrm{canonicalHeight}$ and pairing.
* `Papers.arxiv_2206_05740.isGlobalMinimal_curvePQRat`: Proposition 2.1.
* `Papers.arxiv_2206_05740.torsion_curvePQRat_eq_bot`: triviality of
  $E_{(p,q)}(\mathbb{Q})_\mathrm{tors}$.

## Source correspondence

* Section 1 (`main.tex:128-137`) and Section 2 (`main.tex:142-168`): curve definition,
  invariants (`main.tex:157, 168`), $3, 5 \nmid \Delta'$, Proposition 2.1,
  Silverman canonical height normalization, and trivial torsion.

## Formalization Notes

* `main.tex:148` defines $\hat{h}(P) = \lim_{n \to \infty} h(2^n P) / 4^n$ without the factor
  $\frac{1}{2}$, whereas `main.tex:154-207` uses Silverman's normalization with the $\frac{1}{2}$
  factor. Here `silvCanonicalHeight` uses $\frac{1}{2} P.\mathrm{canonicalHeight}$.
-/

public section

namespace Papers.arxiv_2206_05740

open WeierstrassCurve Affine IsDedekindDomain IsLocalRing

/-! ### Curve definitions and Weierstrass invariants -/

/-- Integral Weierstrass model `E_{(p,q)} : y² = x³ - p² x + q²` over `ℤ`. -/
@[nolint defsWithUnderscore]
abbrev curvePQ (p q : ℕ) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, -((p : ℤ) ^ 2), (q : ℤ) ^ 2⟩

/-- Rational Weierstrass model `E_{(p,q)} : y² = x³ - p² x + q²` over `ℚ`. -/
@[nolint defsWithUnderscore]
abbrev curvePQRat (p q : ℕ) : WeierstrassCurve ℚ :=
  (curvePQ p q).baseChange ℚ

/-- Reduced discriminant `Δ' = 4 p⁶ - 27 q⁴` satisfying `Δ = 16 Δ'`. -/
@[nolint defsWithUnderscore]
def deltaPrime (p q : ℕ) : ℤ :=
  4 * (p : ℤ) ^ 6 - 27 * (q : ℤ) ^ 4

theorem curvePQ_def (p q : ℕ) :
    curvePQ p q = ⟨0, 0, 0, -((p : ℤ) ^ 2), (q : ℤ) ^ 2⟩ :=
  rfl

theorem curvePQRat_def (p q : ℕ) :
    curvePQRat p q = (curvePQ p q).baseChange ℚ :=
  rfl

theorem deltaPrime_def (p q : ℕ) :
    deltaPrime p q = 4 * (p : ℤ) ^ 6 - 27 * (q : ℤ) ^ 4 := by
  rfl

@[scoped simp]
theorem curvePQ_a₁ (p q : ℕ) : (curvePQ p q).a₁ = 0 := rfl

@[scoped simp]
theorem curvePQ_a₂ (p q : ℕ) : (curvePQ p q).a₂ = 0 := rfl

@[scoped simp]
theorem curvePQ_a₃ (p q : ℕ) : (curvePQ p q).a₃ = 0 := rfl

@[scoped simp]
theorem curvePQ_a₄ (p q : ℕ) : (curvePQ p q).a₄ = -((p : ℤ) ^ 2) := rfl

@[scoped simp]
theorem curvePQ_a₆ (p q : ℕ) : (curvePQ p q).a₆ = (q : ℤ) ^ 2 := rfl

@[scoped simp]
theorem curvePQ_b₂ (p q : ℕ) : (curvePQ p q).b₂ = 0 := by
  simp [b₂]

@[scoped simp]
theorem curvePQ_b₄ (p q : ℕ) : (curvePQ p q).b₄ = -2 * (p : ℤ) ^ 2 := by
  simp [b₄]

@[scoped simp]
theorem curvePQ_b₆ (p q : ℕ) : (curvePQ p q).b₆ = 4 * (q : ℤ) ^ 2 := by
  simp [b₆]

@[scoped simp]
theorem curvePQ_b₈ (p q : ℕ) : (curvePQ p q).b₈ = -((p : ℤ) ^ 4) := by
  simp [b₈]; ring

@[scoped simp]
theorem curvePQ_c₄ (p q : ℕ) : (curvePQ p q).c₄ = 48 * (p : ℤ) ^ 2 := by
  simp [c₄]; ring

@[scoped simp]
theorem curvePQ_c₆ (p q : ℕ) : (curvePQ p q).c₆ = -864 * (q : ℤ) ^ 2 := by
  simp [c₆]; ring

@[scoped simp]
theorem curvePQ_Δ (p q : ℕ) : (curvePQ p q).Δ = 16 * deltaPrime p q := by
  simp [Δ, deltaPrime]; ring

@[scoped simp]
theorem curvePQRat_a₁ (p q : ℕ) : (curvePQRat p q).a₁ = 0 := rfl

@[scoped simp]
theorem curvePQRat_a₂ (p q : ℕ) : (curvePQRat p q).a₂ = 0 := rfl

@[scoped simp]
theorem curvePQRat_a₃ (p q : ℕ) : (curvePQRat p q).a₃ = 0 := rfl

theorem curvePQRat_a₄ (p q : ℕ) : (curvePQRat p q).a₄ = -((p : ℚ) ^ 2) := by
  simp [curvePQRat]

theorem curvePQRat_a₆ (p q : ℕ) : (curvePQRat p q).a₆ = (q : ℚ) ^ 2 := by
  simp [curvePQRat]

@[scoped simp]
theorem curvePQRat_b₂ (p q : ℕ) : (curvePQRat p q).b₂ = 0 := by
  simp [curvePQRat, WeierstrassCurve.baseChange]

@[scoped simp]
theorem curvePQRat_b₄ (p q : ℕ) : (curvePQRat p q).b₄ = -2 * (p : ℚ) ^ 2 := by
  simp [curvePQRat, WeierstrassCurve.baseChange]

@[scoped simp]
theorem curvePQRat_b₆ (p q : ℕ) : (curvePQRat p q).b₆ = 4 * (q : ℚ) ^ 2 := by
  simp [curvePQRat, WeierstrassCurve.baseChange]

@[scoped simp]
theorem curvePQRat_b₈ (p q : ℕ) : (curvePQRat p q).b₈ = -((p : ℚ) ^ 4) := by
  simp [curvePQRat, WeierstrassCurve.baseChange]

@[scoped simp]
theorem curvePQRat_Δ (p q : ℕ) : (curvePQRat p q).Δ = 16 * (deltaPrime p q : ℚ) := by
  simp [curvePQRat, WeierstrassCurve.baseChange]

theorem curvePQRat_equation_iff (p q : ℕ) (x y : ℚ) :
    (curvePQRat p q).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 := by
  rw [Affine.equation_iff]
  simp only [curvePQRat_a₁, curvePQRat_a₂, curvePQRat_a₃, curvePQRat_a₄, curvePQRat_a₆]
  ring_nf

theorem curvePQRat_negY (p q : ℕ) (x y : ℚ) :
    (curvePQRat p q).toAffine.negY x y = -y := by
  simp [Affine.negY]

/-! ### Divisibility of `Δ'` by `3`, `5`, and ellipticity -/

/-- When `3 ∤ p`, `3 ∤ deltaPrime p q`. -/
theorem not_three_dvd_deltaPrime {p q : ℕ} (hp3 : ¬ 3 ∣ p) :
    ¬ (3 : ℤ) ∣ deltaPrime p q := by
  intro h
  have h1 : ((deltaPrime p q : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  have hpz : (p : ZMod 3) ≠ 0 := fun hp0 ↦
    hp3 ((ZMod.natCast_eq_zero_iff p 3).mp hp0)
  have hp6 : (p : ZMod 3) ^ 6 = 1 := by
    have hp_cases : (p : ZMod 3) = 1 ∨ (p : ZMod 3) = 2 := by
      have : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
      exact this _ hpz
    rcases hp_cases with h2 | h2 <;> rw [h2] <;> decide
  rw [deltaPrime] at h1
  push_cast at h1
  rw [hp6] at h1
  have h27 : (27 : ZMod 3) = 0 := by decide
  rw [mul_one, h27, zero_mul, sub_zero] at h1
  exact absurd h1 (by decide)

/-- When `5 ∤ p` and `5 ∤ q`, `5 ∤ deltaPrime p q`. -/
theorem not_five_dvd_deltaPrime {p q : ℕ} (hp5 : ¬ 5 ∣ p) (hq5 : ¬ 5 ∣ q) :
    ¬ (5 : ℤ) ∣ deltaPrime p q := by
  intro h
  have h1 : ((deltaPrime p q : ℤ) : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h
  have hpz : (p : ZMod 5) ≠ 0 := fun h0 ↦ hp5 ((ZMod.natCast_eq_zero_iff p 5).mp h0)
  have hqz : (q : ZMod 5) ≠ 0 := fun h0 ↦ hq5 ((ZMod.natCast_eq_zero_iff q 5).mp h0)
  have hcheck : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → (4 * x ^ 6 - 27 * y ^ 4 : ZMod 5) ≠ 0 := by
    decide
  rw [deltaPrime] at h1
  push_cast at h1
  exact hcheck _ _ hpz hqz h1

/-- When `p` is prime and `5 < p`, `deltaPrime p q ≠ 0`. -/
theorem deltaPrime_ne_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (q : ℕ) :
    deltaPrime p q ≠ 0 := by
  intro h0
  apply not_three_dvd_deltaPrime (p := p) (q := q)
  · intro hd
    have := (Nat.dvd_prime hp).mp hd
    omega
  · rw [h0]
    exact dvd_zero 3

/-- For primes `p, q > 5` (in fact whenever `deltaPrime p q ≠ 0`), `curvePQRat p q` is elliptic. -/
theorem isElliptic_curvePQRat_of_deltaPrime_ne_zero {p q : ℕ} (h : deltaPrime p q ≠ 0) :
    (curvePQRat p q).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, curvePQRat_Δ]
  exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr h)

/-- `curvePQRat p q` is elliptic whenever `p` is prime with `5 < p` (and any `q`). -/
theorem curvePQRat_isElliptic {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (q : ℕ) :
    (curvePQRat p q).IsElliptic :=
  isElliptic_curvePQRat_of_deltaPrime_ne_zero (deltaPrime_ne_zero hp hp5 q)

/-- `p > 2 * 2^(1/4) * q` as an integer fourth-power inequality `32 * q ^ 4 < p ^ 4`. -/
theorem mul_pow_four_lt_of_rpow_lt {p q : ℕ} (hq : 0 < q)
    (hpq : (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ)) :
    32 * q ^ 4 < p ^ 4 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hrpos : (0 : ℝ) < 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) := by positivity
  have h4 : (2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ)) ^ 4 < (p : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpq hrpos.le (by norm_num)
  have hlhs : (2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ)) ^ 4 = 32 * (q : ℝ) ^ 4 := by
    rw [mul_pow, mul_pow]
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h2]
    ring
  rw [hlhs] at h4
  exact_mod_cast h4

/-- Conversely, `32 * q ^ 4 < p ^ 4` implies `(p : ℝ) > 2 * 2^(1/4) * q`. -/
theorem rpow_lt_of_mul_pow_four_lt {p q : ℕ} (h : 32 * q ^ 4 < p ^ 4) :
    (p : ℝ) > 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) := by
  have h4 : (2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ)) ^ 4 < (p : ℝ) ^ 4 := by
    have hlhs : (2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ)) ^ 4 = 32 * (q : ℝ) ^ 4 := by
      rw [mul_pow, mul_pow]
      have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h2]
      ring
    rw [hlhs]
    exact_mod_cast h
  by_contra hle
  push Not at hle
  have h4' : (p : ℝ) ^ 4 ≤ (2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg p) hle 4
  linarith

/-- If `q` is prime with `5 < q` and `32 * q ^ 4 < p ^ 4`, then `17 ≤ p`. -/
theorem seventeen_le_of_mul_pow_four_lt {p q : ℕ} (hq : q.Prime) (hq5 : 5 < q)
    (h : 32 * q ^ 4 < p ^ 4) :
    17 ≤ p := by
  have hq6 : q ≠ 6 := fun h6 ↦ by subst h6; exact absurd hq (by decide)
  have hq7 : 7 ≤ q := by omega
  have h1 : 32 * 7 ^ 4 ≤ 32 * q ^ 4 := by gcongr
  have h2 : (16 : ℕ) ^ 4 < 32 * 7 ^ 4 := by norm_num
  by_contra hp
  have hp16 : p ≤ 16 := by omega
  have hp4 : p ^ 4 ≤ 16 ^ 4 := Nat.pow_le_pow_left hp16 4
  linarith

/-- If `32 * q ^ 4 < p ^ 4` and `0 < q`, then `2 * q < p` (and in particular `p ≠ q`). -/
theorem two_mul_lt_of_mul_pow_four_lt {p q : ℕ} (h : 32 * q ^ 4 < p ^ 4) :
    2 * q < p := by
  by_contra hle
  have hle' : p ≤ 2 * q := by omega
  have h4 : p ^ 4 ≤ (2 * q) ^ 4 := Nat.pow_le_pow_left hle' 4
  have h16 : (2 * q) ^ 4 = 16 * q ^ 4 := by ring
  omega

/-! ### Silverman canonical height normalization -/

section CanonicalHeight

variable {F : Type*} [Field F] [Height.AdmissibleAbsValues F] [DecidableEq F]
  {W : WeierstrassCurve.Affine F}

/-- Silverman's normalized canonical height `ĥ(P) = (1 / 2) * P.canonicalHeight`, i.e.,
`lim_{n → ∞} (1 / 2) * h(x(2^n P)) / 4^n`. -/
@[nolint defsWithUnderscore]
noncomputable def silvCanonicalHeight (P : W.Point) : ℝ :=
  (1 / 2 : ℝ) * P.canonicalHeight

theorem silvCanonicalHeight_def (P : W.Point) :
    silvCanonicalHeight P = (1 / 2 : ℝ) * P.canonicalHeight := by
  rfl

/-- Silverman's normalized Néron–Tate pairing `⟨P, Q⟩ = (1 / 2) * neronTatePairing W P Q`. -/
@[nolint defsWithUnderscore]
noncomputable def silvNeronTatePairing (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    LinearMap.BilinMap ℤ W.Point ℝ :=
  (1 / 2 : ℝ) • neronTatePairing W

theorem silvNeronTatePairing_def (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    silvNeronTatePairing W = (1 / 2 : ℝ) • neronTatePairing W := by
  rfl

@[simp]
theorem silvCanonicalHeight_zero : silvCanonicalHeight (0 : W.Point) = 0 := by
  simp [silvCanonicalHeight]

@[simp]
theorem silvCanonicalHeight_neg (P : W.Point) :
    silvCanonicalHeight (-P) = silvCanonicalHeight P := by
  simp [silvCanonicalHeight]

theorem silvCanonicalHeight_nonneg [W.IsElliptic] (P : W.Point) :
    0 ≤ silvCanonicalHeight P :=
  mul_nonneg (by norm_num) P.canonicalHeight_nonneg

@[simp]
theorem silvCanonicalHeight_zsmul [W.IsElliptic] (n : ℤ) (P : W.Point) :
    silvCanonicalHeight (n • P) = (n : ℝ) ^ 2 * silvCanonicalHeight P := by
  simp only [silvCanonicalHeight, Point.canonicalHeight_zsmul]
  ring

@[simp]
theorem silvCanonicalHeight_nsmul [W.IsElliptic] (n : ℕ) (P : W.Point) :
    silvCanonicalHeight (n • P) = (n : ℝ) ^ 2 * silvCanonicalHeight P := by
  simp only [silvCanonicalHeight, Point.canonicalHeight_nsmul]
  ring

theorem silvCanonicalHeight_eq_zero_of_isOfFinAddOrder {P : W.Point}
    (h : IsOfFinAddOrder P) : silvCanonicalHeight P = 0 := by
  simp [silvCanonicalHeight, Point.canonicalHeight_eq_zero_of_isOfFinAddOrder h]

theorem silvCanonicalHeight_eq_zero_iff_isOfFinAddOrder [W.IsElliptic]
    [_root_.Northcott (Point.canonicalHeight (W := W))] (P : W.Point) :
    silvCanonicalHeight P = 0 ↔ IsOfFinAddOrder P := by
  rw [silvCanonicalHeight, mul_eq_zero, or_iff_right (by norm_num),
    Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder]

theorem silvNeronTatePairing_apply [W.IsElliptic] (P Q : W.Point) :
    silvNeronTatePairing W P Q =
      (silvCanonicalHeight (P + Q) - silvCanonicalHeight P - silvCanonicalHeight Q) / 2 := by
  simp only [silvCanonicalHeight, silvNeronTatePairing, LinearMap.smul_apply, smul_eq_mul,
    neronTatePairing_apply]
  ring

@[simp]
theorem silvNeronTatePairing_self [W.IsElliptic] (P : W.Point) :
    silvNeronTatePairing W P P = silvCanonicalHeight P := by
  simp [silvNeronTatePairing, silvCanonicalHeight]

theorem silvNeronTatePairing_comm [W.IsElliptic] (P Q : W.Point) :
    silvNeronTatePairing W P Q = silvNeronTatePairing W Q P := by
  simp [silvNeronTatePairing, neronTatePairing_comm]

theorem silvCanonicalHeight_add_add_sub [W.IsElliptic] (P Q : W.Point) :
    silvCanonicalHeight (P + Q) + silvCanonicalHeight (P - Q) =
      2 * (silvCanonicalHeight P + silvCanonicalHeight Q) := by
  simp only [silvCanonicalHeight]
  linarith [Point.canonicalHeight_parallelogram_law P Q]

/-- Silverman's normalized pairing descended to `PointModTorsion W`. -/
@[nolint defsWithUnderscore]
noncomputable def silvNeronTatePairingModTorsion (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    LinearMap.BilinMap ℤ (PointModTorsion W) ℝ :=
  (1 / 2 : ℝ) • neronTatePairingModTorsion W

@[simp]
theorem silvNeronTatePairingModTorsion_mk [W.IsElliptic] (P Q : W.Point) :
    silvNeronTatePairingModTorsion W (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q) =
      silvNeronTatePairing W P Q := by
  simp [silvNeronTatePairingModTorsion, silvNeronTatePairing]

theorem silvNeronTatePairingModTorsion_comm [W.IsElliptic] (x y : PointModTorsion W) :
    silvNeronTatePairingModTorsion W x y = silvNeronTatePairingModTorsion W y x := by
  simp [silvNeronTatePairingModTorsion, neronTatePairingModTorsion_comm]

theorem silvNeronTatePairingModTorsion_self_nonneg [W.IsElliptic] (x : PointModTorsion W) :
    0 ≤ silvNeronTatePairingModTorsion W x x :=
  mul_nonneg (by norm_num) (neronTatePairingModTorsion_self_nonneg x)

@[simp]
theorem silvNeronTatePairingModTorsion_self_eq_zero_iff [W.IsElliptic]
    [_root_.Northcott (Point.canonicalHeight (W := W))] (x : PointModTorsion W) :
    silvNeronTatePairingModTorsion W x x = 0 ↔ x = 0 := by
  rw [silvNeronTatePairingModTorsion, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_eq_zero, or_iff_right (by norm_num),
    neronTatePairingModTorsion_self_eq_zero_iff]

end CanonicalHeight

/-! ### Proposition 2.1: global minimality of `curvePQRat p q` -/

section MinimalCriteria

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

private theorem isMinimal_of_exp_neg_four_lt_valuation_c₄
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (hc₄ : WithZero.exp (-4) < valuation K (maximalIdeal R) W.c₄) :
    IsMinimal R W := by
  refine ⟨⟨by simpa using ‹IsIntegral R W›, ?_⟩⟩
  intro C hC _
  simp only [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (C • W),
    valuation_Δ_aux_eq_of_isIntegral R W]
  have hint : valuation K (maximalIdeal R) (C • W).c₄ ≤ 1 := by
    simpa [← integralModel_c₄_eq R (C • W)] using valuation_le_one _ _
  rw [variableChange_c₄, map_mul, map_pow] at hint
  rw [variableChange_Δ, map_mul, map_pow]
  refine mul_le_of_le_one_left' (pow_le_one' (not_lt.1 fun hu ↦ hint.not_gt ?_) 12)
  have hu' := (WithZero.lt_mul_exp_iff_le one_ne_zero).not.2 hu.not_ge
  rw [one_mul, not_lt] at hu'
  calc
    1 = WithZero.exp 1 ^ 4 * WithZero.exp (-4) := by
      rw [← WithZero.exp_nsmul, ← WithZero.exp_add]
      norm_num
    _ < WithZero.exp 1 ^ 4 * valuation K (maximalIdeal R) W.c₄ :=
      mul_lt_mul_of_pos_left hc₄ (by simp)
    _ ≤ _ := mul_le_mul_left (pow_le_pow_left₀ zero_le hu' 4) _

private theorem isMinimal_baseChange_of_not_pow_four_dvd_span_c₄
    (W : WeierstrassCurve ℤ) {v : HeightOneSpectrum ℤ}
    (h : ¬ v.asIdeal ^ 4 ∣ Ideal.span {W.c₄}) :
    IsMinimal (Localization.AtPrime v.asIdeal) (W.baseChange ℚ) := by
  have hW : (W.map (algebraMap ℤ (Localization.AtPrime v.asIdeal))).baseChange ℚ =
      W.baseChange ℚ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, map_map,
      ← IsScalarTower.algebraMap_eq]
  have : IsIntegral (Localization.AtPrime v.asIdeal) (W.baseChange ℚ) :=
    ⟨⟨W.map _, hW.symm⟩⟩
  refine isMinimal_of_exp_neg_four_lt_valuation_c₄ _ _ ?_
  rwa [HeightOneSpectrum.valuation_maximalIdeal_localizationAtPrime, WeierstrassCurve.baseChange,
    map_c₄, HeightOneSpectrum.valuation_of_algebraMap, ← not_le,
    show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, HeightOneSpectrum.intValuation_le_pow_iff_dvd]

end MinimalCriteria

/-- **Proposition 2.1**: for primes `p, q > 5`, the Weierstrass equation
`y² = x³ - p² x + q²` is globally minimal over `ℤ`. -/
theorem isGlobalMinimal_curvePQRat {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) :
    have : (curvePQRat p q).IsElliptic :=
      isElliptic_curvePQRat_of_deltaPrime_ne_zero (deltaPrime_ne_zero hp hp5 q)
    WeierstrassCurve.IsGlobalMinimal ℤ (curvePQRat p q) := by
  have : (curvePQRat p q).IsElliptic :=
    isElliptic_curvePQRat_of_deltaPrime_ne_zero (deltaPrime_ne_zero hp hp5 q)
  refine IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  let g : ℤ := Submodule.IsPrincipal.generator v.asIdeal
  have hg : v.asIdeal = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator _).symm
  have hgp : Prime g := by
    rw [← Ideal.span_singleton_prime]
    · rw [← hg]; exact v.isPrime
    · intro h0
      apply v.ne_bot
      rw [hg, h0, Ideal.span_singleton_zero]
  let ℓ : ℕ := g.natAbs
  have hℓp : Nat.Prime ℓ := Int.prime_iff_natAbs_prime.mp hgp
  have hℓ : v.asIdeal = Ideal.span {(ℓ : ℤ)} := by
    rw [hg, Ideal.span_singleton_eq_span_singleton]
    exact Int.associated_natAbs g
  by_cases h2 : ℓ = 2
  · rw [h2] at hℓ
    refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ (curvePQ p q) ?_
    intro hd
    rw [hℓ, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hd
    rw [curvePQ_Δ] at hd
    have h212 : ((2 : ℕ) : ℤ) ^ 12 = 16 * 256 := by norm_num
    rw [h212, mul_dvd_mul_iff_left (by norm_num)] at hd
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hodd : ¬ (2 : ℤ) ∣ deltaPrime p q := by
      intro h2d
      have h1 : ((deltaPrime p q : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2d
      have hpz : (p : ZMod 2) = 1 := by
        rcases hp_odd with ⟨k, rfl⟩
        push_cast; simp [show (2 : ZMod 2) = 0 by decide]
      have hqz : (q : ZMod 2) = 1 := by
        rcases hq_odd with ⟨k, rfl⟩
        push_cast; simp [show (2 : ZMod 2) = 0 by decide]
      rw [deltaPrime] at h1
      push_cast at h1
      rw [hpz, hqz] at h1
      revert h1; decide
    exact hodd (dvd_trans (by norm_num : (2 : ℤ) ∣ 256) hd)
  · refine isMinimal_baseChange_of_not_pow_four_dvd_span_c₄ (curvePQ p q) ?_
    intro hc
    rw [hℓ, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      curvePQ_c₄] at hc
    have hc_nat : ℓ ^ 4 ∣ 48 * p ^ 2 := by
      exact_mod_cast Int.natCast_dvd.mp hc
    have hℓ_odd : 2 < ℓ := by
      have := hℓp.two_le; omega
    have hcop2 : Nat.Coprime (ℓ ^ 4) 16 := by
      have h2ℓ : ¬ 2 ∣ ℓ := fun h ↦ by
        have := (Nat.dvd_prime hℓp).mp h |>.resolve_left (by omega)
        exact h2 this.symm
      have hcop : Nat.Coprime ℓ 2 :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2ℓ).symm
      simpa using hcop.pow 4 4
    have hc1 : ℓ ^ 4 ∣ 3 * p ^ 2 := by
      have h48 : 48 * p ^ 2 = 16 * (3 * p ^ 2) := by ring
      rw [h48] at hc_nat
      exact hcop2.dvd_of_dvd_mul_left hc_nat
    have hℓ_dvd : ℓ ∣ 3 * p ^ 2 := dvd_trans (dvd_pow_self ℓ (by norm_num)) hc1
    rcases (hℓp.dvd_mul.mp hℓ_dvd) with h3 | hp2
    · have hℓ3 : ℓ = 3 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hℓp.ne_one
      rw [hℓ3] at hc1
      have hp3 : ¬ 3 ∣ p := fun h ↦ by
        have := ((Nat.dvd_prime hp).mp h).resolve_left (by omega); omega
      have : 3 ^ 3 ∣ p ^ 2 := by
        rcases hc1 with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        nlinarith
      exact hp3 (Nat.Prime.dvd_of_dvd_pow (by decide) (dvd_trans (by norm_num : 3 ∣ 3 ^ 3) this))
    · have hℓp_eq : ℓ = p :=
        ((Nat.dvd_prime hp).mp (hℓp.dvd_of_dvd_pow hp2)).resolve_left hℓp.ne_one
      rw [hℓp_eq] at hc1
      have hc2 : p ^ 4 ≤ 3 * p ^ 2 := Nat.le_of_dvd (by positivity) hc1
      have : p ^ 2 ≤ 3 := by nlinarith
      nlinarith

/-! ### Triviality of the rational torsion subgroup -/

private theorem zmod3_sq_eq_one (u : ZMod 3) (hu : u ≠ 0) : u ^ 2 = 1 := by
  revert u hu; decide

private theorem card_zmod3_eq_seven :
    Fintype.card {xy : ZMod 3 × ZMod 3 // xy.2 ^ 2 = xy.1 ^ 3 - 1 * xy.1 + 1} + 1 = 7 := by
  decide

private theorem zmod5_sq_cases (u : ZMod 5) (hu : u ≠ 0) : u ^ 2 = 1 ∨ u ^ 2 = 4 := by
  revert u hu; decide

private theorem card_zmod5_eq (a b : ZMod 5) (ha : a = 1 ∨ a = 4) (hb : b = 1 ∨ b = 4) :
    Fintype.card {xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 = xy.1 ^ 3 - a * xy.1 + b} + 1 = 8 ∨
      Fintype.card {xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 = xy.1 ^ 3 - a * xy.1 + b} + 1 = 9 := by
  revert a b ha hb; decide

private theorem card_point_curvePQ_zmod (p q ℓ : ℕ) [Fact ℓ.Prime]
    [((curvePQ p q).map (Int.castRingHom (ZMod ℓ))).IsElliptic] :
    Nat.card ((curvePQ p q).map (Int.castRingHom (ZMod ℓ))).toAffine.Point =
      Fintype.card {xy : ZMod ℓ × ZMod ℓ //
        xy.2 ^ 2 = xy.1 ^ 3 - (p : ZMod ℓ) ^ 2 * xy.1 + (q : ZMod ℓ) ^ 2} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod ℓ × ZMod ℓ ↦
        xy.2 ^ 2 = xy.1 ^ 3 - (p : ZMod ℓ) ^ 2 * xy.1 + (q : ZMod ℓ) ^ 2)
      fun xy ↦ by
        rw [equation_iff]
        simp only [curvePQ, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_neg,
          map_pow, Int.coe_castRingHom, Int.cast_natCast]
        ring_nf),
    Nat.card_eq_fintype_card]

private theorem card_point_curvePQ_zmod_three {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q)
    [((curvePQ p q).map (Int.castRingHom (ZMod 3))).IsElliptic] :
    Nat.card ((curvePQ p q).map (Int.castRingHom (ZMod 3))).toAffine.Point = 7 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [card_point_curvePQ_zmod]
  have hp3 : (p : ZMod 3) ≠ 0 := fun h0 ↦ by
    have := ((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p 3).mp h0)).resolve_left (by omega)
    omega
  have hq3 : (q : ZMod 3) ≠ 0 := fun h0 ↦ by
    have := ((Nat.dvd_prime hq).mp ((ZMod.natCast_eq_zero_iff q 3).mp h0)).resolve_left (by omega)
    omega
  rw [zmod3_sq_eq_one _ hp3, zmod3_sq_eq_one _ hq3]
  exact card_zmod3_eq_seven

private theorem card_point_curvePQ_zmod_five {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 < p) (hq5 : 5 < q)
    [((curvePQ p q).map (Int.castRingHom (ZMod 5))).IsElliptic] :
    Nat.card ((curvePQ p q).map (Int.castRingHom (ZMod 5))).toAffine.Point = 8 ∨
      Nat.card ((curvePQ p q).map (Int.castRingHom (ZMod 5))).toAffine.Point = 9 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [card_point_curvePQ_zmod]
  have hp5z : (p : ZMod 5) ≠ 0 := fun h0 ↦ by
    have := ((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p 5).mp h0)).resolve_left (by omega)
    omega
  have hq5z : (q : ZMod 5) ≠ 0 := fun h0 ↦ by
    have := ((Nat.dvd_prime hq).mp ((ZMod.natCast_eq_zero_iff q 5).mp h0)).resolve_left (by omega)
    omega
  exact card_zmod5_eq _ _ (zmod5_sq_cases _ hp5z) (zmod5_sq_cases _ hq5z)

/-- No rational point on `curvePQRat p q` has exact order `3` when `3 ∤ p`. -/
private theorem no_three_torsion {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    {Q : (curvePQRat p q).toAffine.Point} (hQ0 : Q ≠ 0) (hQ3 : 3 • Q = 0) : False := by
  have h2Q0 : 2 • Q ≠ 0 := by
    intro h2
    have h1 : Q = 3 • Q - 2 • Q := by module
    rw [hQ3, h2, sub_zero] at h1
    exact hQ0 h1
  rcases Q with _ | ⟨x, y, hns⟩
  · exact hQ0 rfl
  have hyne : y ≠ (curvePQRat p q).toAffine.negY x y := by
    intro heq
    apply h2Q0
    rw [two_nsmul]
    exact Point.add_self_of_Y_eq heq
  have hx2 : (2 • Point.some _ _ hns).xRep = (Point.some x y hns).xRep := by
    have heq : 2 • Point.some _ _ hns = -Point.some x y hns := by
      rw [eq_neg_iff_add_eq_zero, ← hQ3]
      module
    rw [heq, Point.xRep_neg]
  rw [two_nsmul, Point.xRep_add_self_of_Y_ne hns hyne, Point.xRep_some] at hx2
  have hx_eq :
      (x ^ 4 - (curvePQRat p q).toAffine.b₄ * x ^ 2 - 2 * (curvePQRat p q).toAffine.b₆ * x -
        (curvePQRat p q).toAffine.b₈) /
          (4 * x ^ 3 + (curvePQRat p q).toAffine.b₂ * x ^ 2 +
            2 * (curvePQRat p q).toAffine.b₄ * x + (curvePQRat p q).toAffine.b₆) = x := by
    simpa [Matrix.vecCons_inj] using hx2
  have heqn : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x + (q : ℚ) ^ 2 :=
    (curvePQRat_equation_iff p q x y).mp hns.left
  have hy0 : y ≠ 0 := by
    intro h0
    apply hyne
    rw [curvePQRat_negY, h0, neg_zero]
  have hden : 4 * x ^ 3 + (curvePQRat p q).toAffine.b₂ * x ^ 2 +
      2 * (curvePQRat p q).toAffine.b₄ * x + (curvePQRat p q).toAffine.b₆ ≠ 0 := by
    have hval : 4 * x ^ 3 + (curvePQRat p q).toAffine.b₂ * x ^ 2 +
        2 * (curvePQRat p q).toAffine.b₄ * x + (curvePQRat p q).toAffine.b₆ = 4 * y ^ 2 := by
      simp only [curvePQRat_b₂, curvePQRat_b₄, curvePQRat_b₆]
      linarith [heqn]
    rw [hval]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
  rw [div_eq_iff hden] at hx_eq
  have hpoly : 3 * x ^ 4 - 6 * (p : ℚ) ^ 2 * x ^ 2 + 12 * (q : ℚ) ^ 2 * x - (p : ℚ) ^ 4 = 0 := by
    simp only [curvePQRat_b₂, curvePQRat_b₄, curvePQRat_b₆, curvePQRat_b₈] at hx_eq
    linarith
  set a : ℤ := x.num
  set d : ℤ := (x.den : ℤ)
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr x.den_pos
  have hxd : x = (a : ℚ) / (d : ℚ) := (Rat.num_div_den x).symm
  have hint : 3 * a ^ 4 - 6 * (p : ℤ) ^ 2 * a ^ 2 * d ^ 2 +
      12 * (q : ℤ) ^ 2 * a * d ^ 3 - (p : ℤ) ^ 4 * d ^ 4 = 0 := by
    have hq : ((3 * a ^ 4 - 6 * (p : ℤ) ^ 2 * a ^ 2 * d ^ 2 +
        12 * (q : ℤ) ^ 2 * a * d ^ 3 - (p : ℤ) ^ 4 * d ^ 4 : ℤ) : ℚ) = 0 := by
      have h1 : ((3 * a ^ 4 - 6 * (p : ℤ) ^ 2 * a ^ 2 * d ^ 2 +
          12 * (q : ℤ) ^ 2 * a * d ^ 3 - (p : ℤ) ^ 4 * d ^ 4 : ℤ) : ℚ) =
          (d : ℚ) ^ 4 * (3 * x ^ 4 - 6 * (p : ℚ) ^ 2 * x ^ 2 +
            12 * (q : ℚ) ^ 2 * x - (p : ℚ) ^ 4) := by
        rw [hxd]
        push_cast
        field_simp [hd_pos.ne']
      rw [h1, hpoly, mul_zero]
    exact Int.cast_injective hq
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := by
    intro hd
    have hd' : 3 ∣ p := Int.natCast_dvd_natCast.mp hd
    have := ((Nat.dvd_prime hp).mp hd').resolve_left (by omega)
    omega
  have h3_dvd_d : (3 : ℤ) ∣ d := by
    have hpd : (p : ℤ) ^ 4 * d ^ 4 =
        3 * (a ^ 4 - 2 * (p : ℤ) ^ 2 * a ^ 2 * d ^ 2 + 4 * (q : ℤ) ^ 2 * a * d ^ 3) := by
      linarith
    have h3pd : (3 : ℤ) ∣ (p : ℤ) ^ 4 * d ^ 4 := ⟨_, hpd⟩
    have hp3_prime : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
    rcases hp3_prime.dvd_or_dvd h3pd with hp4 | hd4
    · exact absurd (hp3_prime.dvd_of_dvd_pow hp4) hp3
    · exact hp3_prime.dvd_of_dvd_pow hd4
  have h3_dvd_den : 3 ∣ x.den := Int.natCast_dvd_natCast.mp h3_dvd_d
  obtain ⟨k, hk⟩ := h3_dvd_d
  have h3_dvd_a : (3 : ℤ) ∣ a := by
    have ha4 : a ^ 4 = 3 * (6 * (p : ℤ) ^ 2 * a ^ 2 * k ^ 2 -
        36 * (q : ℤ) ^ 2 * a * k ^ 3 + 9 * (p : ℤ) ^ 4 * k ^ 4) := by
      have hmul : 3 * a ^ 4 = 3 * (3 * (6 * (p : ℤ) ^ 2 * a ^ 2 * k ^ 2 -
          36 * (q : ℤ) ^ 2 * a * k ^ 3 + 9 * (p : ℤ) ^ 4 * k ^ 4)) := by
        rw [hk] at hint
        linarith
      exact mul_left_cancel₀ (by norm_num) hmul
    have hp3_prime : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
    exact hp3_prime.dvd_of_dvd_pow ⟨_, ha4⟩
  have h3_dvd_num : 3 ∣ x.num.natAbs := Int.natCast_dvd.mp h3_dvd_a
  have hcop := x.reduced
  have h31 : 3 ∣ 1 := hcop ▸ Nat.dvd_gcd h3_dvd_num h3_dvd_den
  omega

/-- For any primes `p, q > 5`, the rational torsion subgroup of `E_{(p,q)}(ℚ)` is trivial. -/
theorem torsion_curvePQRat_eq_bot {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p)
    (hq5 : 5 < q) :
    have : (curvePQRat p q).IsElliptic :=
      isElliptic_curvePQRat_of_deltaPrime_ne_zero (deltaPrime_ne_zero hp hp5 q)
    AddCommGroup.torsion (curvePQRat p q).toAffine.Point = ⊥ := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_three))
  let w := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_five))
  have hv : v.asIdeal = Ideal.span {(3 : ℤ)} := rfl
  have hw : w.asIdeal = Ideal.span {(5 : ℤ)} := rfl
  have hp3 : ¬ 3 ∣ p := fun h ↦ by
    have := ((Nat.dvd_prime hp).mp h).resolve_left (by omega); omega
  have hp5' : ¬ 5 ∣ p := fun h ↦ by
    have := ((Nat.dvd_prime hp).mp h).resolve_left (by omega); omega
  have hq5' : ¬ 5 ∣ q := fun h ↦ by
    have := ((Nat.dvd_prime hq).mp h).resolve_left (by omega); omega
  have hΔ3 : (curvePQ p q).Δ ∉ v.asIdeal := by
    rw [curvePQ_Δ, hv, Ideal.mem_span_singleton]
    intro h
    have hprime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
    rcases hprime3.dvd_or_dvd h with h16 | hdp
    · revert h16; decide
    · exact not_three_dvd_deltaPrime hp3 hdp
  have hΔ5 : (curvePQ p q).Δ ∉ w.asIdeal := by
    rw [curvePQ_Δ, hw, Ideal.mem_span_singleton]
    intro h
    have hprime5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_five
    rcases hprime5.dvd_or_dvd h with h16 | hdp
    · revert h16; decide
    · exact not_five_dvd_deltaPrime hp5' hq5' hdp
  have hv_ell : (integralModel (v.valuation ℚ).valuationSubring (curvePQRat p q)).IsElliptic :=
    (curvePQ p q).isElliptic_integralModel_baseChange (K := ℚ) v hΔ3
  have hw_ell : (integralModel (w.valuation ℚ).valuationSubring (curvePQRat p q)).IsElliptic :=
    (curvePQ p q).isElliptic_integralModel_baseChange (K := ℚ) w hΔ5
  have hz3_ell : ((curvePQ p q).map (Int.castRingHom (ZMod 3))).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, map_Δ, curvePQ_Δ]
    intro h0
    apply hΔ3
    rw [hv, Ideal.mem_span_singleton]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by simpa using h0)
  have hz5_ell : ((curvePQ p q).map (Int.castRingHom (ZMod 5))).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, map_Δ, curvePQ_Δ]
    intro h0
    apply hΔ5
    rw [hw, Ideal.mem_span_singleton]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by simpa using h0)
  have h3_count := card_point_curvePQ_zmod_three hp hq hp5 hq5
  have h5_count := card_point_curvePQ_zmod_five hp hq hp5 hq5
  apply le_antisymm ?_ bot_le
  intro P hP
  apply AddSubgroup.mem_bot.mpr
  by_contra hP0
  have h1 : addOrderOf P ≠ 1 := fun h ↦ hP0 (AddMonoid.addOrderOf_eq_one_iff.mp h)
  set ℓ := (addOrderOf P).minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime h1
  have hℓP : ℓ ∣ addOrderOf P := Nat.minFac_dvd _
  have hkill3 : 7 • Point.reductionHom (v.valuation ℚ) P = 0 := by
    simpa only [h3_count] using (curvePQ p q).card_nsmul_reductionHom_baseChange_eq_zero v 3 hv P
  have h3 : ℓ ∣ 3 * 7 := Point.prime_dvd_mul_of_dvd_addOrderOf v hP hℓ hℓP
    (hv ▸ Ideal.mem_span_singleton_self _) hkill3
  have hℓ3 : ℓ = 3 := by
    rcases h5_count with h5_8 | h5_9
    · have hkill5 : 8 • Point.reductionHom (w.valuation ℚ) P = 0 := by
        simpa only [h5_8] using (curvePQ p q).card_nsmul_reductionHom_baseChange_eq_zero w 5 hw P
      have h5 : ℓ ∣ 5 * 8 := Point.prime_dvd_mul_of_dvd_addOrderOf w hP hℓ hℓP
        (hw ▸ Ideal.mem_span_singleton_self _) hkill5
      have hcop : Nat.Coprime (3 * 7) (5 * 8) := by decide
      exfalso
      exact hℓ.not_dvd_one (hcop ▸ Nat.dvd_gcd h3 h5)
    · have hkill5 : 9 • Point.reductionHom (w.valuation ℚ) P = 0 := by
        simpa only [h5_9] using (curvePQ p q).card_nsmul_reductionHom_baseChange_eq_zero w 5 hw P
      have h5 : ℓ ∣ 5 * 9 := Point.prime_dvd_mul_of_dvd_addOrderOf w hP hℓ hℓP
        (hw ▸ Ideal.mem_span_singleton_self _) hkill5
      have hgcd : Nat.gcd (3 * 7) (5 * 9) = 3 := by decide
      have hd3 : ℓ ∣ 3 := hgcd ▸ Nat.dvd_gcd h3 h5
      exact ((Nat.dvd_prime Nat.prime_three).mp hd3).resolve_left hℓ.ne_one
  have h3P : 3 ∣ addOrderOf P := hℓ3 ▸ hℓP
  set Q := (addOrderOf P / 3) • P
  have hQo : addOrderOf Q = 3 := addOrderOf_nsmul_addOrderOf_sub hP.addOrderOf_pos.ne' h3P
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hQo
    omega
  have hQ3 : 3 • Q = 0 := hQo ▸ addOrderOf_nsmul_eq_zero Q
  exact no_three_torsion hp hp5 hQ0 hQ3

end Papers.arxiv_2206_05740
