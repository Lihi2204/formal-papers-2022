module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Formation of
  singularities for a family of 1D quasilinear wave equations", arXiv:2203.04807 (v1),
  https://arxiv.org/abs/2203.04807. Public domain dedication under CC0 1.0
  (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
  https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
  Lean 4; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algebraic, Pointwise, and Derivative Identities for $L^p$ Energy Estimates

This file establishes the algebraic identities, pointwise inequalities, sharpness counterexample,
and $C^1$ derivative formulas for $|f|^p$ ($p \ge 2$) used in the $L^{2/\lambda}$ energy and
flux estimates for the 1D quasilinear wave equation
$u_{tt} - c(u)^2 u_{xx} = \lambda c(u) c'(u) u_x^2$.

## Main declarations

### Key algebraic identities
- `Papers.arxiv_2203_04807.abs_rpow_mul_sq`: $|R|^{p-2} R^2 = |R|^p$ for $0 < p$ (in particular
  $2 \le p$).
- `Papers.arxiv_2203_04807.abs_rpow_sum_identity`: fundamental sum identity for $|R|^p - |S|^p$.
- `Papers.arxiv_2203_04807.abs_rpow_diff_identity`: fundamental difference identity for
  $|S|^p + |R|^p$.
- `Papers.arxiv_2203_04807.flux_sum_rhs_identity`,
  `Papers.arxiv_2203_04807.flux_diff_rhs_identity`:
  simplified combined right-hand sides for $p = 2 / \lambda$ ($\lambda > 0$).
- `Papers.arxiv_2203_04807.flux_sum_direct_identity`,
  `Papers.arxiv_2203_04807.flux_diff_direct_identity`:
  direct algebraic simplification of the summed and subtracted Riemann-variable right-hand sides
  for $p = 2 / \lambda$ ($\lambda > 0$).

### Pointwise $L^p$ inequalities and sharpness
- `Papers.arxiv_2203_04807.abs_mul_sub_abs_rpow_sub_le`:
  $|S (R - S) (|R|^{p-2} - |S|^{p-2})| \le 4 (|R|^p + |S|^p)$ for $2 \le p$.
- `Papers.arxiv_2203_04807.abs_mul_sub_abs_rpow_add_le`:
  $|S (S - R) (|R|^{p-2} + |S|^{p-2})| \le 4 (|R|^p + |S|^p)$ for $2 \le p$.
- `Papers.arxiv_2203_04807.abs_mul_mul_sub_abs_rpow_sub_le`,
  `Papers.arxiv_2203_04807.abs_mul_mul_sub_abs_rpow_add_le`:
  consequences including the factor $|R|$.
- `Papers.arxiv_2203_04807.abs_add_rpow_le`, `Papers.arxiv_2203_04807.abs_sub_rpow_le`,
  `Papers.arxiv_2203_04807.abs_add_rpow_le_two_pow`:
  convexity bounds for $|a \pm b|^p$ ($1 \le p$).
- `Papers.arxiv_2203_04807.exists_not_abs_mul_sub_rpow_sub_le_of_lt_two`:
  counterexample showing failure of the pointwise bound when $0 < p < 2$.

### Derivative and regularity formulas for $|f|^p$
- `Papers.arxiv_2203_04807.hasDerivAt_abs_rpow`:
  $\frac{d}{dx} |x|^p = p |x|^{p-2} x$ for $2 \le p$.
- `Papers.arxiv_2203_04807.hasDerivAt_comp_abs_rpow`: chain rule for $|f(t)|^p$ ($2 \le p$).
- `Papers.arxiv_2203_04807.continuous_abs_rpow_mul_self`: continuity of $x \mapsto |x|^{p-2} x$
  for $2 \le p$.
- `Papers.arxiv_2203_04807.contDiff_one_abs_rpow`: $C^1$ regularity of $x \mapsto |x|^p$
  for $2 \le p$.

## Source correspondence

Formalizes the algebraic identities, pointwise inequalities, and counterexample from
Yuusuke Sugiyama, *Formation of singularities for a family of 1D quasilinear wave equations*
(arXiv:2203.04807):
- Eqs. (2.11)–(2.13) and Lemma 2.2 proof (Section 2.2): `abs_rpow_sum_identity`,
  `flux_sum_rhs_identity`, `flux_sum_direct_identity`, `abs_mul_sub_abs_rpow_sub_le`.
- Remark 2.3 following Lemma 2.2 (Section 2.2): `exists_not_abs_mul_sub_rpow_sub_le_of_lt_two`.
- Section 3.1 pointwise estimate: `abs_mul_mul_sub_abs_rpow_sub_le`.
- Section 4.1 (eq. (4.1) derivation): `abs_rpow_diff_identity`, `flux_diff_rhs_identity`,
  `flux_diff_direct_identity`, `abs_mul_sub_abs_rpow_add_le`, `abs_mul_mul_sub_abs_rpow_add_le`.

## Formalization Notes

- In Section 2.2 (line 424 of `main.tex`), the proof of Lemma 2.2 writes "$p \ge 2$ for
  $0 < \lambda \le 2$"; in fact $p = 2/\lambda \ge 2$ holds for $0 < \lambda \le 1$ (which is
  the hypothesis of Lemma 2.2), whereas for $\lambda \in (1, 2]$ one has $1 \le p < 2$.
- In Section 3.1 (line 556 of `main.tex`), the inline pointwise inequality omits the factor $|R|$
  on the right-hand side (`4(|R|^p + |S|^p)` instead of `4|R|(|R|^p + |S|^p)`), although the
  displayed integral bound immediately above correctly includes $\sup \|R(t)\|_{L^\infty}$.
- In Section 4.1 (line 660 of `main.tex`), the prose states "subtracting eq. (2.12) from
  eq. (2.11)", whereas the displayed identity is `(2.12) - (2.11)`
  (yielding $\frac{1}{p}(\partial_t(|S|^p - |R|^p) + \partial_x(c(u)(|S|^p + |R|^p)))$);
  `flux_diff_direct_identity` formalizes this exact subtraction.
-/

public section

namespace Papers.arxiv_2203_04807

/-! ### Key algebraic identities -/

/-- For every real number $R$ and positive exponent $p > 0$ (in particular $p \ge 2$),
$|R|^{p-2} R^2 = |R|^p$. -/
theorem abs_rpow_mul_sq (R : ℝ) {p : ℝ} (hp : 0 < p) :
    |R| ^ (p - 2) * R ^ 2 = |R| ^ p := by
  by_cases hR : R = 0
  · subst hR
    simp [Real.zero_rpow hp.ne']
  · have hpos : 0 < |R| := abs_pos.mpr hR
    rw [← sq_abs, ← Real.rpow_two |R|, ← Real.rpow_add hpos]
    ring_nf

/-- Fundamental sum identity relating $(R - S)(|R|^p - |S|^p)$ and
$(R - S)^2 (|R|^{p-2} R + |S|^{p-2} S)$ for $p > 0$ (in particular $p \ge 2$). -/
theorem abs_rpow_sum_identity (R S : ℝ) {p : ℝ} (hp : 0 < p) :
    (R - S) * (|R| ^ p - |S| ^ p) - (R - S) ^ 2 * (|R| ^ (p - 2) * R + |S| ^ (p - 2) * S) =
      R * S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2)) := by
  rw [← abs_rpow_mul_sq R hp, ← abs_rpow_mul_sq S hp]
  ring

/-- Fundamental difference identity relating $(S - R)(|S|^p + |R|^p)$ and
$(R - S)^2 (|S|^{p-2} S - |R|^{p-2} R)$ for $p > 0$ (in particular $p \ge 2$). -/
theorem abs_rpow_diff_identity (R S : ℝ) {p : ℝ} (hp : 0 < p) :
    (S - R) * (|S| ^ p + |R| ^ p) - (R - S) ^ 2 * (|S| ^ (p - 2) * S - |R| ^ (p - 2) * R) =
      R * S * (S - R) * (|S| ^ (p - 2) + |R| ^ (p - 2)) := by
  rw [← abs_rpow_mul_sq R hp, ← abs_rpow_mul_sq S hp]
  ring

/-- Combined right-hand side simplification for the summed $L^p$ flux identity when
$p = 2 / \lambda$ with $\lambda > 0$. -/
theorem flux_sum_rhs_identity (R S : ℝ) {lam : ℝ} (hlam_pos : 0 < lam) :
    -(1 / (2 * (2 / lam))) * (R - S) * (|R| ^ (2 / lam) - |S| ^ (2 / lam)) +
        (1 / 2) * R * S * (R - S) * (|R| ^ (2 / lam - 2) - |S| ^ (2 / lam - 2)) +
        (lam / 4) * (R - S) ^ 2 * (|R| ^ (2 / lam - 2) * R + |S| ^ (2 / lam - 2) * S) =
      (1 / 2 - lam / 4) * R * S * (R - S) * (|R| ^ (2 / lam - 2) - |S| ^ (2 / lam - 2)) := by
  set p : ℝ := 2 / lam
  have hp : 0 < p := div_pos two_pos hlam_pos
  have hcoeff : 1 / (2 * p) = lam / 4 := by
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    dsimp [p]
    field_simp
    ring
  rw [hcoeff]
  have hid := abs_rpow_sum_identity R S hp
  calc -(lam / 4) * (R - S) * (|R| ^ p - |S| ^ p) +
          (1 / 2) * R * S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2)) +
          (lam / 4) * (R - S) ^ 2 * (|R| ^ (p - 2) * R + |S| ^ (p - 2) * S)
      = -(lam / 4) * ((R - S) * (|R| ^ p - |S| ^ p) -
            (R - S) ^ 2 * (|R| ^ (p - 2) * R + |S| ^ (p - 2) * S)) +
          (1 / 2) * R * S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2)) := by ring
    _ = -(lam / 4) * (R * S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2))) +
          (1 / 2) * R * S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2)) := by rw [hid]
    _ = (1 / 2 - lam / 4) * R * S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2)) := by ring

/-- Combined right-hand side simplification for the subtracted $L^p$ flux identity when
$p = 2 / \lambda$ with $\lambda > 0$. -/
theorem flux_diff_rhs_identity (R S : ℝ) {lam : ℝ} (hlam_pos : 0 < lam) :
    -(1 / (2 * (2 / lam))) * (S - R) * (|S| ^ (2 / lam) + |R| ^ (2 / lam)) +
        (1 / 2) * R * S * (S - R) * (|R| ^ (2 / lam - 2) + |S| ^ (2 / lam - 2)) +
        (lam / 4) * (R - S) ^ 2 * (|S| ^ (2 / lam - 2) * S - |R| ^ (2 / lam - 2) * R) =
      (1 / 2 - lam / 4) * R * S * (S - R) * (|R| ^ (2 / lam - 2) + |S| ^ (2 / lam - 2)) := by
  set p : ℝ := 2 / lam
  have hp : 0 < p := div_pos two_pos hlam_pos
  have hcoeff : 1 / (2 * p) = lam / 4 := by
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    dsimp [p]
    field_simp
    ring
  rw [hcoeff]
  have hid := abs_rpow_diff_identity R S hp
  calc -(lam / 4) * (S - R) * (|S| ^ p + |R| ^ p) +
          (1 / 2) * R * S * (S - R) * (|R| ^ (p - 2) + |S| ^ (p - 2)) +
          (lam / 4) * (R - S) ^ 2 * (|S| ^ (p - 2) * S - |R| ^ (p - 2) * R)
      = -(lam / 4) * ((S - R) * (|S| ^ p + |R| ^ p) -
            (R - S) ^ 2 * (|S| ^ (p - 2) * S - |R| ^ (p - 2) * R)) +
          (1 / 2) * R * S * (S - R) * (|R| ^ (p - 2) + |S| ^ (p - 2)) := by ring
    _ = -(lam / 4) * (R * S * (S - R) * (|S| ^ (p - 2) + |R| ^ (p - 2))) +
          (1 / 2) * R * S * (S - R) * (|R| ^ (p - 2) + |S| ^ (p - 2)) := by rw [hid]
    _ = (1 / 2 - lam / 4) * R * S * (S - R) * (|R| ^ (p - 2) + |S| ^ (p - 2)) := by ring

/-- Direct algebraic simplification of the sum of the $|R|^p$ and $|S|^p$ flux right-hand sides
when $p = 2 / \lambda$ with $\lambda > 0$. -/
theorem flux_sum_direct_identity (R S : ℝ) {lam : ℝ} (hlam_pos : 0 < lam) :
    (-(1 / (2 * (2 / lam))) * (R - S) * |R| ^ (2 / lam) +
        (1 / 2) * (R * S - S ^ 2) * |R| ^ (2 / lam - 2) * R +
        (lam / 4) * (R - S) ^ 2 * |R| ^ (2 / lam - 2) * R) +
      (-(1 / (2 * (2 / lam))) * (S - R) * |S| ^ (2 / lam) +
        (1 / 2) * (S * R - R ^ 2) * |S| ^ (2 / lam - 2) * S +
        (lam / 4) * (S - R) ^ 2 * |S| ^ (2 / lam - 2) * S) =
      (1 / 2 - lam / 4) * R * S * (R - S) * (|R| ^ (2 / lam - 2) - |S| ^ (2 / lam - 2)) := by
  rw [← flux_sum_rhs_identity R S hlam_pos]
  ring

/-- Direct algebraic simplification of the difference of the $|S|^p$ and $|R|^p$ flux right-hand
sides when $p = 2 / \lambda$ with $\lambda > 0$. -/
theorem flux_diff_direct_identity (R S : ℝ) {lam : ℝ} (hlam_pos : 0 < lam) :
    (-(1 / (2 * (2 / lam))) * (S - R) * |S| ^ (2 / lam) +
        (1 / 2) * (S * R - R ^ 2) * |S| ^ (2 / lam - 2) * S +
        (lam / 4) * (S - R) ^ 2 * |S| ^ (2 / lam - 2) * S) -
      (-(1 / (2 * (2 / lam))) * (R - S) * |R| ^ (2 / lam) +
        (1 / 2) * (R * S - S ^ 2) * |R| ^ (2 / lam - 2) * R +
        (lam / 4) * (R - S) ^ 2 * |R| ^ (2 / lam - 2) * R) =
      (1 / 2 - lam / 4) * R * S * (S - R) * (|R| ^ (2 / lam - 2) + |S| ^ (2 / lam - 2)) := by
  rw [← flux_diff_rhs_identity R S hlam_pos]
  ring

/-! ### Pointwise $L^p$ inequalities and sharpness -/

private lemma rpow_mul_self_of_pos {a q : ℝ} (ha : 0 < a) :
    a ^ q * a = a ^ (q + 1) := by
  rw [Real.rpow_add ha, Real.rpow_one]

private lemma abs_mul_abs_rpow_le_rpow_add {x y p : ℝ} (hp : 2 ≤ p) :
    |x| * |y| * |x| ^ (p - 2) ≤ |x| ^ p + |y| ^ p := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hmul : |x| * |x| ^ (p - 2) = |x| ^ (p - 1) := by
    by_cases hx : x = 0
    · subst hx
      have hp1 : p - 1 ≠ 0 := by linarith
      simp [Real.zero_rpow hp1]
    · have hpos : 0 < |x| := abs_pos.mpr hx
      rw [mul_comm, rpow_mul_self_of_pos hpos]
      ring_nf
  have h1 : |x| * |y| * |x| ^ (p - 2) = |x| ^ (p - 1) * |y| := by
    calc |x| * |y| * |x| ^ (p - 2)
        = (|x| * |x| ^ (p - 2)) * |y| := by ring
      _ = |x| ^ (p - 1) * |y| := by rw [hmul]
  rw [h1]
  have hp1 : 0 ≤ p - 1 := by linarith
  by_cases hxy : |x| ≤ |y|
  · have hle : |x| ^ (p - 1) ≤ |y| ^ (p - 1) := Real.rpow_le_rpow hx0 hxy hp1
    have hprod : |x| ^ (p - 1) * |y| ≤ |y| ^ (p - 1) * |y| :=
      mul_le_mul_of_nonneg_right hle hy0
    have hy_pow : |y| ^ (p - 1) * |y| = |y| ^ p := by
      by_cases hy : y = 0
      · subst hy
        have hp0 : p ≠ 0 := by linarith
        simp [Real.zero_rpow hp0]
      · have hpos : 0 < |y| := abs_pos.mpr hy
        rw [rpow_mul_self_of_pos hpos]
        ring_nf
    have hxp : 0 ≤ |x| ^ p := Real.rpow_nonneg hx0 p
    linarith
  · push Not at hxy
    have hprod : |x| ^ (p - 1) * |y| ≤ |x| ^ (p - 1) * |x| :=
      mul_le_mul_of_nonneg_left hxy.le (Real.rpow_nonneg hx0 _)
    have hx_pow : |x| ^ (p - 1) * |x| = |x| ^ p := by
      by_cases hx : x = 0
      · subst hx
        have hp0 : p ≠ 0 := by linarith
        simp [Real.zero_rpow hp0]
      · have hpos : 0 < |x| := abs_pos.mpr hx
        rw [rpow_mul_self_of_pos hpos]
        ring_nf
    have hyp : 0 ≤ |y| ^ p := Real.rpow_nonneg hy0 p
    linarith

private lemma abs_sq_mul_abs_rpow_le_rpow_add {x y p : ℝ} (hp : 2 ≤ p) :
    |x| * |x| * |y| ^ (p - 2) ≤ |x| ^ p + |y| ^ p := by
  have hp2 : 0 ≤ p - 2 := by linarith
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hy0 : 0 ≤ |y| := abs_nonneg y
  by_cases hxy : |y| ≤ |x|
  · have hle : |y| ^ (p - 2) ≤ |x| ^ (p - 2) := Real.rpow_le_rpow hy0 hxy hp2
    have hprod : |x| * |x| * |y| ^ (p - 2) ≤ |x| * |x| * |x| ^ (p - 2) :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg hx0 hx0)
    have hxeq : |x| * |x| * |x| ^ (p - 2) = |x| ^ p := by
      rw [mul_comm (|x| * |x|), ← sq, sq_abs, abs_rpow_mul_sq x (by linarith)]
    have hyp : 0 ≤ |y| ^ p := Real.rpow_nonneg hy0 p
    linarith
  · push Not at hxy
    have hsq_le : |x| * |x| ≤ |y| * |y| :=
      mul_le_mul hxy.le hxy.le hx0 hy0
    have hprod : |x| * |x| * |y| ^ (p - 2) ≤ |y| * |y| * |y| ^ (p - 2) :=
      mul_le_mul_of_nonneg_right hsq_le (Real.rpow_nonneg hy0 _)
    have hyeq : |y| * |y| * |y| ^ (p - 2) = |y| ^ p := by
      rw [mul_comm (|y| * |y|), ← sq, sq_abs, abs_rpow_mul_sq y (by linarith)]
    have hxp : 0 ≤ |x| ^ p := Real.rpow_nonneg hx0 p
    linarith

private lemma abs_mul_add_abs_rpow_add_le (R S : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    |S| * (|R| + |S|) * (|R| ^ (p - 2) + |S| ^ (p - 2)) ≤ 4 * (|R| ^ p + |S| ^ p) := by
  have h1 : |R| * |S| * |R| ^ (p - 2) ≤ |R| ^ p + |S| ^ p :=
    abs_mul_abs_rpow_le_rpow_add hp
  have h2 : |S| * |R| * |S| ^ (p - 2) ≤ |S| ^ p + |R| ^ p :=
    abs_mul_abs_rpow_le_rpow_add hp
  have h3 : |S| * |S| * |R| ^ (p - 2) ≤ |S| ^ p + |R| ^ p :=
    abs_sq_mul_abs_rpow_le_rpow_add hp
  have h4 : |S| * |S| * |S| ^ (p - 2) = |S| ^ p := by
    rw [mul_comm (|S| * |S|), ← sq, sq_abs, abs_rpow_mul_sq S (by linarith)]
  have hRp : 0 ≤ |R| ^ p := Real.rpow_nonneg (abs_nonneg R) p
  have hexp :
      |S| * (|R| + |S|) * (|R| ^ (p - 2) + |S| ^ (p - 2)) =
        |R| * |S| * |R| ^ (p - 2) + |S| * |R| * |S| ^ (p - 2) +
          |S| * |S| * |R| ^ (p - 2) + |S| * |S| * |S| ^ (p - 2) := by
    ring
  linarith

/-- Pointwise bound $|S (R - S) (|R|^{p-2} - |S|^{p-2})| \le 4 (|R|^p + |S|^p)$ for $p \ge 2$. -/
theorem abs_mul_sub_abs_rpow_sub_le (R S : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    |S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2))| ≤ 4 * (|R| ^ p + |S| ^ p) := by
  have hsub1 : |R - S| ≤ |R| + |S| := abs_sub R S
  have hRp : 0 ≤ |R| ^ (p - 2) := Real.rpow_nonneg (abs_nonneg R) _
  have hSp : 0 ≤ |S| ^ (p - 2) := Real.rpow_nonneg (abs_nonneg S) _
  have hsub2 : abs (|R| ^ (p - 2) - |S| ^ (p - 2)) ≤ |R| ^ (p - 2) + |S| ^ (p - 2) := by
    calc abs (|R| ^ (p - 2) - |S| ^ (p - 2))
        ≤ abs (|R| ^ (p - 2)) + abs (|S| ^ (p - 2)) := abs_sub _ _
      _ = |R| ^ (p - 2) + |S| ^ (p - 2) := by rw [abs_of_nonneg hRp, abs_of_nonneg hSp]
  calc |S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2))|
      = |S| * |R - S| * abs (|R| ^ (p - 2) - |S| ^ (p - 2)) := by rw [abs_mul, abs_mul]
    _ ≤ |S| * (|R| + |S|) * (|R| ^ (p - 2) + |S| ^ (p - 2)) := by gcongr
    _ ≤ 4 * (|R| ^ p + |S| ^ p) := abs_mul_add_abs_rpow_add_le R S hp

/-- Pointwise bound $|S (S - R) (|R|^{p-2} + |S|^{p-2})| \le 4 (|R|^p + |S|^p)$ for $p \ge 2$. -/
theorem abs_mul_sub_abs_rpow_add_le (R S : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    |S * (S - R) * (|R| ^ (p - 2) + |S| ^ (p - 2))| ≤ 4 * (|R| ^ p + |S| ^ p) := by
  have hsub1 : |S - R| ≤ |R| + |S| := by
    rw [abs_sub_comm]
    exact abs_sub R S
  have hRp : 0 ≤ |R| ^ (p - 2) := Real.rpow_nonneg (abs_nonneg R) _
  have hSp : 0 ≤ |S| ^ (p - 2) := Real.rpow_nonneg (abs_nonneg S) _
  have hadd : abs (|R| ^ (p - 2) + |S| ^ (p - 2)) = |R| ^ (p - 2) + |S| ^ (p - 2) :=
    abs_of_nonneg (add_nonneg hRp hSp)
  calc |S * (S - R) * (|R| ^ (p - 2) + |S| ^ (p - 2))|
      = |S| * |S - R| * abs (|R| ^ (p - 2) + |S| ^ (p - 2)) := by rw [abs_mul, abs_mul]
    _ = |S| * |S - R| * (|R| ^ (p - 2) + |S| ^ (p - 2)) := by rw [hadd]
    _ ≤ |S| * (|R| + |S|) * (|R| ^ (p - 2) + |S| ^ (p - 2)) := by gcongr
    _ ≤ 4 * (|R| ^ p + |S| ^ p) := abs_mul_add_abs_rpow_add_le R S hp

/-- Pointwise bound $|R S (R - S) (|R|^{p-2} - |S|^{p-2})| \le 4 |R| (|R|^p + |S|^p)$
for $p \ge 2$. -/
theorem abs_mul_mul_sub_abs_rpow_sub_le (R S : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    |R * S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2))| ≤ 4 * |R| * (|R| ^ p + |S| ^ p) := by
  have h1 :
      |R * S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2))| =
        |R| * |S * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2))| := by
    rw [← abs_mul]
    ring_nf
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left (abs_mul_sub_abs_rpow_sub_le R S hp) (abs_nonneg R)
  linarith

/-- Pointwise bound $|R S (S - R) (|R|^{p-2} + |S|^{p-2})| \le 4 |R| (|R|^p + |S|^p)$
for $p \ge 2$. -/
theorem abs_mul_mul_sub_abs_rpow_add_le (R S : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    |R * S * (S - R) * (|R| ^ (p - 2) + |S| ^ (p - 2))| ≤ 4 * |R| * (|R| ^ p + |S| ^ p) := by
  have h1 :
      |R * S * (S - R) * (|R| ^ (p - 2) + |S| ^ (p - 2))| =
        |R| * |S * (S - R) * (|R| ^ (p - 2) + |S| ^ (p - 2))| := by
    rw [← abs_mul]
    ring_nf
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left (abs_mul_sub_abs_rpow_add_le R S hp) (abs_nonneg R)
  linarith

/-- Convexity inequality $|a + b|^p \le 2^{p-1} (|a|^p + |b|^p)$ for $p \ge 1$. -/
theorem abs_add_rpow_le (a b : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |a + b| ^ p ≤ 2 ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have hreal : (|a| + |b|) ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
    have ha : 0 ≤ |a| := abs_nonneg a
    have hb : 0 ≤ |b| := abs_nonneg b
    lift |a| to NNReal using ha with x
    lift |b| to NNReal using hb with y
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow x y hp
  have htri : |a + b| ^ p ≤ (|a| + |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)
  exact htri.trans hreal

/-- Convexity inequality $|a - b|^p \le 2^{p-1} (|a|^p + |b|^p)$ for $p \ge 1$. -/
theorem abs_sub_rpow_le (a b : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |a - b| ^ p ≤ 2 ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_rpow_le a (-b) hp

/-- Coarse convexity inequality $|a + b|^p \le 2^p (|a|^p + |b|^p)$ for $p \ge 1$. -/
theorem abs_add_rpow_le_two_pow (a b : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |a + b| ^ p ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
  have h1 := abs_add_rpow_le a b hp
  have h2 : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsum : 0 ≤ |a| ^ p + |b| ^ p :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg a) p) (Real.rpow_nonneg (abs_nonneg b) p)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hsum)

/-- Sharpness counterexample: for every $0 < p < 2$, the pointwise inequality
$|S| (R - S) (|R|^{p-2} - |S|^{p-2}) \le 4 (|R|^p + |S|^p)$ fails for some $R, S \in \mathbb{R}$.
-/
theorem exists_not_abs_mul_sub_rpow_sub_le_of_lt_two {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ R S : ℝ, 4 * (|R| ^ p + |S| ^ p) < |S| * (R - S) * (|R| ^ (p - 2) - |S| ^ (p - 2)) := by
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  let t : ℝ := (1 / 10 : ℝ) ^ (1 / (2 - p))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht_lt_one : t < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr h2p)
  have ht_pow_p : t ^ p ≤ 1 := Real.rpow_le_one ht_pos.le ht_lt_one.le hp0.le
  have ht_pow_2mp : t ^ (2 - p) = 1 / 10 := by
    change ((1 / 10 : ℝ) ^ (1 / (2 - p))) ^ (2 - p) = 1 / 10
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h2p.ne', Real.rpow_one]
  have ht_pow_pm2 : t ^ (p - 2) = 10 := by
    have hneg : p - 2 = -(2 - p) := by ring
    rw [hneg, Real.rpow_neg ht_pos.le, ht_pow_2mp]
    norm_num
  refine ⟨t, -1, ?_⟩
  rw [abs_of_pos ht_pos, abs_neg, abs_one, Real.one_rpow, Real.one_rpow, ht_pow_pm2]
  linarith

/-! ### Derivative and regularity formulas for $|f|^p$ -/

/-- For every exponent $p \ge 2$ and every $x \in \mathbb{R}$, the map $y \mapsto |y|^p$ has
derivative $p |x|^{p-2} x$ at $x$. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |x| ^ (p - 2) * x) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hfilt : (fun y : ℝ ↦ |y| ^ p) =ᶠ[nhds x] (fun y : ℝ ↦ (-y) ^ p) := by
      filter_upwards [gt_mem_nhds hx_neg] with y hy
      rw [abs_of_neg hy]
    have hcomp : HasDerivAt (fun y : ℝ ↦ (-y) ^ p) (p * (-x) ^ (p - 1) * (-1)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
      have h2 : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * (-x) ^ (p - 1)) (-x) :=
        Real.hasDerivAt_rpow_const (Or.inr (by linarith))
      exact h2.comp x h1
    have hval : p * (-x) ^ (p - 1) * (-1) = p * |x| ^ (p - 2) * x := by
      have hpos : 0 < -x := neg_pos.mpr hx_neg
      rw [abs_of_neg hx_neg]
      have hpow : (-x) ^ (p - 1) = (-x) ^ (p - 2) * (-x) := by
        rw [rpow_mul_self_of_pos hpos]
        ring_nf
      rw [hpow]
      ring
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq hfilt
  · have hp0 : p ≠ 0 := by linarith
    have hp1 : 0 < p - 1 := by linarith
    rw [mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hslope :
        (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ p - |0| ^ p)) =ᶠ[nhdsWithin 0 {0}ᶜ]
          (fun t : ℝ ↦ |t| ^ (p - 1) * (t / |t|)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
      have habs_pos : 0 < |t| := abs_pos.mpr ht0
      simp only [zero_add, abs_zero, Real.zero_rpow hp0, sub_zero, smul_eq_mul]
      have hpow : |t| ^ p = |t| ^ (p - 1) * |t| := by
        rw [rpow_mul_self_of_pos habs_pos]
        ring_nf
      have hsq : |t| * |t| = t * t := by
        rw [← sq, ← sq, sq_abs]
      rw [hpow]
      field_simp [ht0, habs_pos.ne']
      nlinarith [hsq]
    refine Filter.Tendsto.congr' hslope.symm ?_
    have hbound : ∀ t : ℝ, ‖|t| ^ (p - 1) * (t / |t|)‖ ≤ |t| ^ (p - 1) := by
      intro t
      by_cases ht : t = 0
      · subst ht
        simp [Real.zero_rpow hp1.ne']
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
          abs_div, abs_abs, div_self (abs_pos.mpr ht).ne', mul_one]
    have htend0 : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le
      have hlim :
          Filter.Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (nhdsWithin 0 {0}ᶜ)
            (nhds (|(0 : ℝ)| ^ (p - 1))) :=
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow hp1.ne'] using hlim
    exact squeeze_zero_norm hbound htend0
  · have hfilt : (fun y : ℝ ↦ |y| ^ p) =ᶠ[nhds x] (fun y : ℝ ↦ y ^ p) := by
      filter_upwards [lt_mem_nhds hx_pos] with y hy
      rw [abs_of_pos hy]
    have hcomp : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inr (by linarith))
    have hval : p * x ^ (p - 1) = p * |x| ^ (p - 2) * x := by
      rw [abs_of_pos hx_pos]
      have hpow : x ^ (p - 1) = x ^ (p - 2) * x := by
        rw [rpow_mul_self_of_pos hx_pos]
        ring_nf
      rw [hpow]
      ring
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq hfilt

/-- Chain rule for $s \mapsto |f(s)|^p$ when $p \ge 2$ and $f$ is differentiable at $t$. -/
theorem hasDerivAt_comp_abs_rpow {p : ℝ} (hp : 2 ≤ p) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ |f s| ^ p) (p * |f t| ^ (p - 2) * f t * f') t :=
  (hasDerivAt_abs_rpow hp (f t)).comp t hf

/-- Continuity of $x \mapsto |x|^{p-2} x$ on $\mathbb{R}$ for every $p \ge 2$. -/
theorem continuous_abs_rpow_mul_self {p : ℝ} (hp : 2 ≤ p) :
    Continuous (fun x : ℝ ↦ |x| ^ (p - 2) * x) := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · simp only [sub_self, Real.rpow_zero, one_mul]
    exact continuous_id
  · have hp2 : 0 ≤ p - 2 := by linarith
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr hp2).mul continuous_id

/-- The power function $x \mapsto |x|^p$ is $C^1$ on $\mathbb{R}$ for every $p \ge 2$. -/
theorem contDiff_one_abs_rpow {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 1 (fun x : ℝ ↦ |x| ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_abs_rpow hp x).differentiableAt, ?_⟩
  have hderiv : deriv (fun x : ℝ ↦ |x| ^ p) = fun x : ℝ ↦ p * (|x| ^ (p - 2) * x) := by
    ext x
    rw [(hasDerivAt_abs_rpow hp x).deriv]
    ring
  rw [hderiv]
  exact continuous_const.mul (continuous_abs_rpow_mul_self hp)

end Papers.arxiv_2203_04807
