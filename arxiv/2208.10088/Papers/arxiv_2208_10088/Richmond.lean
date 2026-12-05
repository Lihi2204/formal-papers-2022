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

public import Papers.arxiv_2208_10088.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6: Fourth Method ($n = 97$) and Richmond's (1944) Transformation

This module formalizes Section 6 of Tomita and Couto (`arXiv:2208.10088v1`, lines 315–349): the
tuple-order counterexample for $97(x^4 + y^4) = z^4 + w^4$, the tangent-plane derivation and
$p = 1$ specialization, and Richmond's (1944) general degree-$9$ algebraic transformation for
$a x^4 + b y^4 + c z^4 + d w^4 = 0$ when $a b c d = k^2$.

## Main declarations

- `Papers.arxiv_2208_10088.example97_errata_swapped_tuple`,
  `Papers.arxiv_2208_10088.example97_seed_primitive`,
  `Papers.arxiv_2208_10088.example97_derived_primitive`:
  compiled tuple-order counterexample in Section 6 and verification of the primitive solutions
  for $97(x^4 + y^4) = z^4 + w^4$.
- `Papers.arxiv_2208_10088.sec6Poly`, `Papers.arxiv_2208_10088.sec6Q`,
  `Papers.arxiv_2208_10088.sec6R`, `Papers.arxiv_2208_10088.sec6T`,
  `Papers.arxiv_2208_10088.sec6Poly_expansion`,
  `Papers.arxiv_2208_10088.sec6_linear_quad_coeff_vanish`,
  `Papers.arxiv_2208_10088.sec6_cubic_quartic_coeff_vanish`,
  `Papers.arxiv_2208_10088.sec6_parametric_rational_sol`,
  `Papers.arxiv_2208_10088.sec6_specialization_one`:
  exact tangent-plane expansion, coefficient vanishing, parametric rational family, and $p = 1$
  specialization in Section 6.
- `Papers.arxiv_2208_10088.richmondGenStep`, `Papers.arxiv_2208_10088.richmondGenStep_eq_zero`,
  `Papers.arxiv_2208_10088.richmondFourthPowerStep`,
  `Papers.arxiv_2208_10088.richmondFourthPowerStep_isRationalFourthPowerSumEq`,
  `Papers.arxiv_2208_10088.richmondFourthPowerStep_isFourthPowerSumEq`,
  `Papers.arxiv_2208_10088.example97_richmondGenStep_recovers_sec6`:
  Richmond's (1944) general step over integral domains, specialization to
  $n(x^4 + y^4) = z^4 + w^4$, and recovery of the Section 6 solution from $(10, 37, 112, 71)$.

## Source correspondence

* Section 6 (`main.tex`, lines 315–350):
  Richmond's (1944) transformation, the tangent-plane derivation for $97(x^4 + y^4) = z^4 + w^4$,
  and the specialization at $p = 1$.

## Formalization Notes

* Section 6 (`main.tex`, lines 323 and 346):
  The printed tuples $(112, 71, 10, 37)$ and $(174887242544, 240033770927, 68026751110,
  68835707869)$ have $(x, y)$ and $(z, w)$ swapped relative to $97(x^4 + y^4) = z^4 + w^4$
  (`example97_errata_swapped_tuple`); the corrected tuples $(10, 37, 112, 71)$ and
  $(68026751110, 68835707869, 174887242544, 240033770927)$ are primitive solutions
  (`example97_seed_primitive`, `example97_derived_primitive`, matching Table 4 line 375).
-/

public section

namespace Papers.arxiv_2208_10088

/-! ### Section 6: Fourth method and $97(x^4 + y^4) = z^4 + w^4$ -/

/-- Counterexample showing that $(112, 71, 10, 37)$ and
$(174887242544, 240033770927, 68026751110, 68835707869)$ do not satisfy
$97(x^4 + y^4) = z^4 + w^4$. -/
theorem example97_errata_swapped_tuple :
    ¬ IsFourthPowerSumEq 97 112 71 10 37 ∧
      ¬ IsFourthPowerSumEq 97 174887242544 240033770927 68026751110 68835707869 := by
  rw [isFourthPowerSumEq_iff, isFourthPowerSumEq_iff]
  constructor <;> norm_num

/-- Verification that $(10, 37, 112, 71)$ is a primitive solution of
$97(x^4 + y^4) = z^4 + w^4$. -/
theorem example97_seed_primitive : IsPrimitiveFourthPowerSol 97 10 37 112 71 := by
  rw [isPrimitiveFourthPowerSol_iff, isFourthPowerSumEq_iff]
  norm_num

/-- Verification that $(68026751110, 68835707869, 174887242544, 240033770927)$ is a primitive
solution of $97(x^4 + y^4) = z^4 + w^4$. -/
theorem example97_derived_primitive :
    IsPrimitiveFourthPowerSol 97 68026751110 68835707869 174887242544 240033770927 := by
  rw [isPrimitiveFourthPowerSol_iff, isFourthPowerSumEq_iff]
  norm_num

/-- The quartic polynomial $(pt + 112)^4 + (qt + 71)^4 - 97(rt + 10)^4 - 97(t + 37)^4$. -/
@[expose] def sec6Poly (p q r t : ℚ) : ℚ :=
  (p * t + 112) ^ 4 + (q * t + 71) ^ 4 - 97 * (r * t + 10) ^ 4 - 97 * (t + 37) ^ 4

/-- Unfolding lemma for `sec6Poly`. -/
theorem sec6Poly_def (p q r t : ℚ) :
    sec6Poly p q r t =
      (p * t + 112) ^ 4 + (q * t + 71) ^ 4 - 97 * (r * t + 10) ^ 4 - 97 * (t + 37) ^ 4 :=
  rfl

/-- Exact polynomial expansion of `sec6Poly` in powers of $t$. -/
theorem sec6Poly_expansion (p q r t : ℚ) :
    sec6Poly p q r t =
      (q ^ 4 + p ^ 4 - 97 * r ^ 4 - 97) * t ^ 4 +
        (-3880 * r ^ 3 + 284 * q ^ 3 - 14356 + 448 * p ^ 3) * t ^ 3 +
        (-796758 - 58200 * r ^ 2 + 30246 * q ^ 2 + 75264 * p ^ 2) * t ^ 2 +
        (-19653364 + 5619712 * p - 388000 * r + 1431644 * q) * t := by
  rw [sec6Poly_def]
  ring1

/-- The linear parameterization $q(p) = (-135744p + 491693) / 42103$. -/
@[expose] def sec6Q (p : ℚ) : ℚ :=
  (-135744 * p + 491693) / 42103

/-- Unfolding lemma for `sec6Q`. -/
theorem sec6Q_def (p : ℚ) : sec6Q p = (-135744 * p + 491693) / 42103 := rfl

/-- The linear parameterization $r(p) = (7672p - 22422) / 2965$. -/
@[expose] def sec6R (p : ℚ) : ℚ :=
  (7672 * p - 22422) / 2965

/-- Unfolding lemma for `sec6R`. -/
theorem sec6R_def (p : ℚ) : sec6R p = (7672 * p - 22422) / 2965 := rfl

/-- The rational root $t(p) = -1238771307200 / (68835707869p - 174887242544)$. -/
@[expose] def sec6T (p : ℚ) : ℚ :=
  -1238771307200 / (68835707869 * p - 174887242544)

/-- Unfolding lemma for `sec6T`. -/
theorem sec6T_def (p : ℚ) :
    sec6T p = -1238771307200 / (68835707869 * p - 174887242544) :=
  rfl

/-- Substitution of $q = \mathrm{sec6Q}(p)$ and $r = \mathrm{sec6R}(p)$ makes both the $t$ and
$t^2$ coefficients of `sec6Poly` vanish identically for all $p \in \mathbb{Q}$. -/
theorem sec6_linear_quad_coeff_vanish (p : ℚ) :
    (-19653364 + 5619712 * p - 388000 * sec6R p + 1431644 * sec6Q p = 0) ∧
      (-796758 - 58200 * (sec6R p) ^ 2 + 30246 * (sec6Q p) ^ 2 + 75264 * p ^ 2 = 0) := by
  rw [sec6Q_def, sec6R_def]
  constructor <;> ring1

/-- Whenever $68835707869 p - 174887242544 \neq 0$, substituting $t = \mathrm{sec6T}(p)$ makes the
remaining linear combination of the $t^4$ and $t^3$ coefficients vanish. -/
theorem sec6_cubic_quartic_coeff_vanish {p : ℚ} (hp : 68835707869 * p - 174887242544 ≠ 0) :
    ((sec6Q p) ^ 4 + p ^ 4 - 97 * (sec6R p) ^ 4 - 97) * sec6T p +
      (-3880 * (sec6R p) ^ 3 + 284 * (sec6Q p) ^ 3 - 14356 + 448 * p ^ 3) = 0 := by
  rw [sec6Q_def, sec6R_def, sec6T_def]
  apply mul_right_cancel₀ hp
  calc
    ((((-135744 * p + 491693) / 42103) ^ 4 + p ^ 4 -
          97 * ((7672 * p - 22422) / 2965) ^ 4 - 97) *
        (-1238771307200 / (68835707869 * p - 174887242544)) +
      (-3880 * ((7672 * p - 22422) / 2965) ^ 3 +
          284 * ((-135744 * p + 491693) / 42103) ^ 3 - 14356 + 448 * p ^ 3)) *
      (68835707869 * p - 174887242544)
    = (((-135744 * p + 491693) / 42103) ^ 4 + p ^ 4 -
          97 * ((7672 * p - 22422) / 2965) ^ 4 - 97) * (-1238771307200) +
      (-3880 * ((7672 * p - 22422) / 2965) ^ 3 +
          284 * ((-135744 * p + 491693) / 42103) ^ 3 - 14356 + 448 * p ^ 3) *
      (68835707869 * p - 174887242544) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hp]
    _ = 0 * (68835707869 * p - 174887242544) := by ring1

/-- Parametric rational solution family for $97(x^4 + y^4) = z^4 + w^4$ derived from `sec6Q`,
`sec6R`, and `sec6T`. -/
theorem sec6_parametric_rational_sol {p : ℚ} (hp : 68835707869 * p - 174887242544 ≠ 0) :
    IsRationalFourthPowerSumEq 97
      (sec6R p * sec6T p + 10) (sec6T p + 37) (p * sec6T p + 112) (sec6Q p * sec6T p + 71) := by
  rw [isRationalFourthPowerSumEq_iff]
  have hexp := sec6Poly_expansion p (sec6Q p) (sec6R p) (sec6T p)
  rw [sec6Poly_def] at hexp
  obtain ⟨hc1, hc2⟩ := sec6_linear_quad_coeff_vanish p
  have hc34 := sec6_cubic_quartic_coeff_vanish hp
  have hzero : (p * sec6T p + 112) ^ 4 + (sec6Q p * sec6T p + 71) ^ 4 -
      97 * (sec6R p * sec6T p + 10) ^ 4 - 97 * (sec6T p + 37) ^ 4 = 0 := by
    calc
      (p * sec6T p + 112) ^ 4 + (sec6Q p * sec6T p + 71) ^ 4 -
          97 * (sec6R p * sec6T p + 10) ^ 4 - 97 * (sec6T p + 37) ^ 4
        = (((sec6Q p) ^ 4 + p ^ 4 - 97 * (sec6R p) ^ 4 - 97) * sec6T p +
            (-3880 * (sec6R p) ^ 3 + 284 * (sec6Q p) ^ 3 - 14356 + 448 * p ^ 3)) *
            (sec6T p) ^ 3 +
          (-796758 - 58200 * (sec6R p) ^ 2 + 30246 * (sec6Q p) ^ 2 + 75264 * p ^ 2) *
            (sec6T p) ^ 2 +
          (-19653364 + 5619712 * p - 388000 * sec6R p + 1431644 * sec6Q p) * sec6T p := by
        rw [hexp]; ring1
      _ = 0 := by rw [hc34, hc2, hc1]; ring1
  linear_combination -hzero

/-- Specialization of the parametric family at $p = 1$, giving $(q, r) =
(355949 / 42103, -2950 / 593)$ and recovering $(-68026751110, 68835707869, 174887242544,
240033770927)$ after clearing denominators. -/
theorem sec6_specialization_one :
    sec6Q 1 = 355949 / 42103 ∧
      sec6R 1 = -2950 / 593 ∧
      sec6T 1 = 49550852288 / 4242061387 ∧
      (sec6R 1 * sec6T 1 + 10, sec6T 1 + 37, 1 * sec6T 1 + 112, sec6Q 1 * sec6T 1 + 71) =
        (3 * (-68026751110) / 4242061387, 3 * 68835707869 / 4242061387,
          3 * 174887242544 / 4242061387, 3 * 240033770927 / 4242061387) := by
  simp only [sec6Q_def, sec6R_def, sec6T_def, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Richmond's (1944) general degree-9 step -/

/-- Richmond's (1944) degree-$9$ polynomial transformation mapping a solution $(x, y, z, w)$ of
$a x^4 + b y^4 + c z^4 + d w^4 = 0$ (with $a b c d = k^2$) to a new solution. -/
@[expose] def richmondGenStep {R : Type*} [CommRing R] (a b c d k x y z w : R) : R × R × R × R :=
  let A : R := a * c * d * x ^ 4 * z ^ 2 * w ^ 2
  let B : R := b * c * d * y ^ 4 * z ^ 2 * w ^ 2
  let C : R := k * c * x ^ 2 * y ^ 2 * z ^ 4
  let D : R := k * d * x ^ 2 * y ^ 2 * w ^ 4
  (x * (A + 3 * B + C - D), y * (-3 * A - B + C - D),
    z * (A - B + C + 3 * D), w * (A - B - 3 * C - D))

/-- Unfolding lemma for `richmondGenStep`. -/
theorem richmondGenStep_def {R : Type*} [CommRing R] (a b c d k x y z w : R) :
    richmondGenStep a b c d k x y z w =
      let A : R := a * c * d * x ^ 4 * z ^ 2 * w ^ 2
      let B : R := b * c * d * y ^ 4 * z ^ 2 * w ^ 2
      let C : R := k * c * x ^ 2 * y ^ 2 * z ^ 4
      let D : R := k * d * x ^ 2 * y ^ 2 * w ^ 4
      (x * (A + 3 * B + C - D), y * (-3 * A - B + C - D),
        z * (A - B + C + 3 * D), w * (A - B - 3 * C - D)) :=
  rfl

private lemma richmond_abcd_core {R : Type*} [CommRing R] (A B C D : R) (h : A * B = C * D) :
    (C + D) * (A * (A + 3 * B + C - D) ^ 4 + B * (-3 * A - B + C - D) ^ 4) =
      (A + B) * (C * (A - B + C + 3 * D) ^ 4 + D * (A - B - 3 * C - D) ^ 4) := by
  have hid : (C + D) * (A * (A + 3 * B + C - D) ^ 4 + B * (-3 * A - B + C - D) ^ 4) -
      (A + B) * (C * (A - B + C + 3 * D) ^ 4 + D * (A - B - 3 * C - D) ^ 4) =
      (96 * ((A ^ 3 + B ^ 3) * (C + D) + (A + B) * (C ^ 3 + D ^ 3)) +
        160 * (A * B + C * D) * (A + B) * (C + D) -
        64 * (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2)) * (A * B - C * D) := by
    ring1
  rw [h, sub_self, mul_zero] at hid
  exact sub_eq_zero.mp hid

/-- Universal invariance of $a x^4 + b y^4 + c z^4 + d w^4 = 0$ under Richmond's degree-$9$
transformation over any integral domain whenever $a b c d = k^2$. -/
theorem richmondGenStep_eq_zero {R : Type*} [CommRing R] [IsDomain R] {a b c d k x y z w : R}
    (habcd : a * b * c * d = k ^ 2)
    (hsol : a * x ^ 4 + b * y ^ 4 + c * z ^ 4 + d * w ^ 4 = 0) :
    let q := richmondGenStep a b c d k x y z w
    a * q.1 ^ 4 + b * q.2.1 ^ 4 + c * q.2.2.1 ^ 4 + d * q.2.2.2 ^ 4 = 0 := by
  dsimp only [richmondGenStep]
  set A : R := a * c * d * x ^ 4 * z ^ 2 * w ^ 2
  set B : R := b * c * d * y ^ 4 * z ^ 2 * w ^ 2
  set C : R := k * c * x ^ 2 * y ^ 2 * z ^ 4
  set D : R := k * d * x ^ 2 * y ^ 2 * w ^ 4
  set L1 : R := A + 3 * B + C - D
  set L2 : R := -3 * A - B + C - D
  set L3 : R := A - B + C + 3 * D
  set L4 : R := A - B - 3 * C - D
  by_cases hdeg : c * d * k * x ^ 2 * y ^ 2 * z ^ 2 * w ^ 2 * (a * x ^ 4 + b * y ^ 4) = 0
  · simp only [mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hdeg
    rcases hdeg with ((((((hc | hd) | hk) | hx) | hy) | hz) | hw) | hxy
    · have hA : A = 0 := by simp [A, hc]
      have hB : B = 0 := by simp [B, hc]
      have hC : C = 0 := by simp [C, hc]
      have hD4 : d * w ^ 4 = -(a * x ^ 4 + b * y ^ 4) := by
        rw [hc] at hsol; linear_combination hsol
      have hcalc : a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4 =
          (a * x ^ 4 + b * y ^ 4 + d * w ^ 4) * D ^ 4 := by
        simp only [L1, L2, L3, L4, hA, hB, hC, hc]; ring1
      rw [hcalc, hD4]; ring1
    · have hA : A = 0 := by simp [A, hd]
      have hB : B = 0 := by simp [B, hd]
      have hD : D = 0 := by simp [D, hd]
      have hC4 : c * z ^ 4 = -(a * x ^ 4 + b * y ^ 4) := by
        rw [hd] at hsol; linear_combination hsol
      have hcalc : a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4 =
          (a * x ^ 4 + b * y ^ 4 + c * z ^ 4) * C ^ 4 := by
        simp only [L1, L2, L3, L4, hA, hB, hD, hd]; ring1
      rw [hcalc, hC4]; ring1
    · have hC : C = 0 := by simp [C, hk]
      have hD : D = 0 := by simp [D, hk]
      have habcd0 : a * b * c * d = 0 := by rw [habcd, hk]; ring1
      simp only [mul_eq_zero] at habcd0
      rcases habcd0 with ((ha | hb) | hc) | hd
      · have hA : A = 0 := by simp [A, ha]
        have hcalc : a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4 =
            (a * x ^ 4 + b * y ^ 4 + c * z ^ 4 + d * w ^ 4) * B ^ 4 := by
          simp only [L1, L2, L3, L4, hA, hC, hD, ha]; ring1
        rw [hcalc, hsol]; ring1
      · have hB : B = 0 := by simp [B, hb]
        have hcalc : a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4 =
            (a * x ^ 4 + b * y ^ 4 + c * z ^ 4 + d * w ^ 4) * A ^ 4 := by
          simp only [L1, L2, L3, L4, hB, hC, hD, hb]; ring1
        rw [hcalc, hsol]; ring1
      · have hA : A = 0 := by simp [A, hc]
        have hB : B = 0 := by simp [B, hc]
        simp [L1, L2, L3, L4, hA, hB, hC, hD]
      · have hA : A = 0 := by simp [A, hd]
        have hB : B = 0 := by simp [B, hd]
        simp [L1, L2, L3, L4, hA, hB, hC, hD]
    · have hA : A = 0 := by simp [A, hx]
      have hC : C = 0 := by simp [C, hx]
      have hD : D = 0 := by simp [D, hx]
      have hcz4 : c * z ^ 4 = -(b * y ^ 4 + d * w ^ 4) := by
        rw [hx] at hsol; linear_combination hsol
      have hcalc : a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4 =
          (b * y ^ 4 + c * z ^ 4 + d * w ^ 4) * B ^ 4 := by
        simp only [L1, L2, L3, L4, hA, hC, hD, hx]; ring1
      rw [hcalc, hcz4]; ring1
    · have hB : B = 0 := by simp [B, hy]
      have hC : C = 0 := by simp [C, hy]
      have hD : D = 0 := by simp [D, hy]
      have hcz4 : c * z ^ 4 = -(a * x ^ 4 + d * w ^ 4) := by
        rw [hy] at hsol; linear_combination hsol
      have hcalc : a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4 =
          (a * x ^ 4 + c * z ^ 4 + d * w ^ 4) * A ^ 4 := by
        simp only [L1, L2, L3, L4, hB, hC, hD, hy]; ring1
      rw [hcalc, hcz4]; ring1
    · have hA : A = 0 := by simp [A, hz]
      have hB : B = 0 := by simp [B, hz]
      have hC : C = 0 := by simp [C, hz]
      have hD4 : d * w ^ 4 = -(a * x ^ 4 + b * y ^ 4) := by
        rw [hz] at hsol; linear_combination hsol
      have hcalc : a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4 =
          (a * x ^ 4 + b * y ^ 4 + d * w ^ 4) * D ^ 4 := by
        simp only [L1, L2, L3, L4, hA, hB, hC, hz]; ring1
      rw [hcalc, hD4]; ring1
    · have hA : A = 0 := by simp [A, hw]
      have hB : B = 0 := by simp [B, hw]
      have hD : D = 0 := by simp [D, hw]
      have hC4 : c * z ^ 4 = -(a * x ^ 4 + b * y ^ 4) := by
        rw [hw] at hsol; linear_combination hsol
      have hcalc : a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4 =
          (a * x ^ 4 + b * y ^ 4 + c * z ^ 4) * C ^ 4 := by
        simp only [L1, L2, L3, L4, hA, hB, hD, hw]; ring1
      rw [hcalc, hC4]; ring1
    · have hczdw : c * z ^ 4 + d * w ^ 4 = 0 := by linear_combination hsol - hxy
      have hAB0 : A + B = 0 := by
        have hAB : A + B = c * d * z ^ 2 * w ^ 2 * (a * x ^ 4 + b * y ^ 4) := by
          dsimp only [A, B]; ring1
        rw [hAB, hxy, mul_zero]
      have hCD0 : C + D = 0 := by
        have hCD : C + D = k * x ^ 2 * y ^ 2 * (c * z ^ 4 + d * w ^ 4) := by
          dsimp only [C, D]; ring1
        rw [hCD, hczdw, mul_zero]
      have hBneg : B = -A := eq_neg_of_add_eq_zero_right hAB0
      have hDneg : D = -C := eq_neg_of_add_eq_zero_right hCD0
      have hcalc : a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4 =
          ((a * x ^ 4 + b * y ^ 4) + (c * z ^ 4 + d * w ^ 4)) * (-2 * A + 2 * C) ^ 4 := by
        simp only [L1, L2, L3, L4, hBneg, hDneg]; ring1
      rw [hcalc, hxy, hczdw]; ring1
  · have hABCD : A * B = C * D := by
      have hdiff : A * B - C * D =
          c * d * x ^ 4 * y ^ 4 * z ^ 4 * w ^ 4 * (a * b * c * d - k ^ 2) := by
        dsimp only [A, B, C, D]; ring1
      rw [habcd, sub_self, mul_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    have hcore := richmond_abcd_core A B C D hABCD
    have hAB : A + B = c * d * z ^ 2 * w ^ 2 * (a * x ^ 4 + b * y ^ 4) := by
      dsimp only [A, B]; ring1
    have hCD : C + D = k * x ^ 2 * y ^ 2 * (c * z ^ 4 + d * w ^ 4) := by
      dsimp only [C, D]; ring1
    have hczdw : c * z ^ 4 + d * w ^ 4 = -(a * x ^ 4 + b * y ^ 4) := by
      linear_combination hsol
    have hfac1 : A * L1 ^ 4 + B * L2 ^ 4 =
        c * d * z ^ 2 * w ^ 2 * (a * (x * L1) ^ 4 + b * (y * L2) ^ 4) := by
      dsimp only [A, B]; ring1
    have hfac2 : C * L3 ^ 4 + D * L4 ^ 4 =
        k * x ^ 2 * y ^ 2 * (c * (z * L3) ^ 4 + d * (w * L4) ^ 4) := by
      dsimp only [C, D]; ring1
    have htot : -(c * d * k * x ^ 2 * y ^ 2 * z ^ 2 * w ^ 2 * (a * x ^ 4 + b * y ^ 4)) *
        (a * (x * L1) ^ 4 + b * (y * L2) ^ 4 + c * (z * L3) ^ 4 + d * (w * L4) ^ 4) =
        (C + D) * (A * L1 ^ 4 + B * L2 ^ 4) - (A + B) * (C * L3 ^ 4 + D * L4 ^ 4) := by
      rw [hfac1, hfac2, hAB, hCD, hczdw]
      ring1
    rw [hcore, sub_self] at htot
    exact (mul_eq_zero.mp htot).resolve_left (neg_ne_zero.mpr hdeg)

/-- Specialization of Richmond's degree-$9$ step to $n(x^4 + y^4) = z^4 + w^4$, using
$(a, b, c, d, k) = (n, n, -1, -1, n)$. -/
@[expose] def richmondFourthPowerStep {R : Type*} [CommRing R] (n x y z w : R) : R × R × R × R :=
  richmondGenStep n n (-1) (-1) n x y z w

/-- Unfolding lemma for `richmondFourthPowerStep`. -/
theorem richmondFourthPowerStep_def {R : Type*} [CommRing R] (n x y z w : R) :
    richmondFourthPowerStep n x y z w = richmondGenStep n n (-1) (-1) n x y z w := rfl

/-- `richmondFourthPowerStep` preserves rational solutions of $n(x^4 + y^4) = z^4 + w^4$. -/
theorem richmondFourthPowerStep_isRationalFourthPowerSumEq {n x y z w : ℚ}
    (h : IsRationalFourthPowerSumEq n x y z w) :
    let q := richmondFourthPowerStep n x y z w
    IsRationalFourthPowerSumEq n q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rw [isRationalFourthPowerSumEq_iff] at h ⊢
  have habcd : n * n * (-1 : ℚ) * (-1 : ℚ) = n ^ 2 := by ring1
  have hsol : n * x ^ 4 + n * y ^ 4 + (-1 : ℚ) * z ^ 4 + (-1 : ℚ) * w ^ 4 = 0 := by
    linear_combination h
  have hres := richmondGenStep_eq_zero habcd hsol
  rw [richmondFourthPowerStep_def]
  linear_combination hres

/-- `richmondFourthPowerStep` preserves integer solutions of $n(x^4 + y^4) = z^4 + w^4$. -/
theorem richmondFourthPowerStep_isFourthPowerSumEq {n x y z w : ℤ}
    (h : IsFourthPowerSumEq n x y z w) :
    let q := richmondFourthPowerStep n x y z w
    IsFourthPowerSumEq n q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rw [isFourthPowerSumEq_iff] at h ⊢
  have habcd : n * n * (-1 : ℤ) * (-1 : ℤ) = n ^ 2 := by ring1
  have hsol : n * x ^ 4 + n * y ^ 4 + (-1 : ℤ) * z ^ 4 + (-1 : ℤ) * w ^ 4 = 0 := by
    linear_combination h
  have hres := richmondGenStep_eq_zero habcd hsol
  rw [richmondFourthPowerStep_def]
  linear_combination hres

/-- Applying Richmond's step with $(a, b, c, d, k) = (97, 97, -1, -1, -97)$ to the seed
$(10, 37, 112, 71)$ yields $5336164 \cdot (68026751110, -68835707869, -174887242544,
-240033770927)$, directly recovering the $p = 1$ solution. -/
theorem example97_richmondGenStep_recovers_sec6 :
    richmondGenStep (97 : ℤ) 97 (-1) (-1) (-97) 10 37 112 71 =
      (5336164 * 68026751110, 5336164 * (-68835707869),
        5336164 * (-174887242544), 5336164 * (-240033770927)) := by
  simp only [richmondGenStep_def, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2208_10088
