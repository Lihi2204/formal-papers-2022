module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v1),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2204_01434.OnePortCircuits

/-!
# Asymptotics of the Lattice Secant Gain, Golden-Ratio Limit, and Concrete Nonlinear Resistor

Formalization of the asymptotic lattice-gain analysis and concrete nonlinear resistor example of
Section V (together with the invertible-function inverse remark of Section III-A) of Thomas
Chaffey and Alberto Padoan, *"Circuit Model Reduction with Scaled Relative Graphs"*
(`arXiv:2204.01434v1`):

- Single-step secant-gain recursion map `latticeGainMap`, rational simplification, strict
  monotonicity on $[0, \infty)$, and strict decrease (`StrictAnti`) and uniform $(0, 1]$ bounds of
  the $n$-stage lattice secant gain sequence `latticeSecantGain`.
- Closed-form positive asymptotic fixed point
  $\lambda_\infty(\lambda) = (-\lambda + \sqrt{\lambda^2 + 4\lambda}) / 2$
  (`latticeAsymptoticGain`), its quadratic identity $\lambda_\infty^2 + \lambda \lambda_\infty =
  \lambda$, fixed-point equation, lower bound $\lambda_\infty \le \lambda_n$, quantitative
  contraction inequality, and geometric convergence $\lambda_n \to \lambda_\infty(\lambda)$.
- Specializations to $\lambda = 1$ ($\lambda_n \to \phi^{-1} = 2 / (1 + \sqrt{5}) =
  (\sqrt{5} - 1) / 2$: `Real.goldenRatio`, `invGoldenRatio`, `tendsto_latticeSecantGain_one`,
  `tendsto_latticeSecantGain_one_invGoldenRatio`) and $\lambda = 2$ ($\lambda_n \to \sqrt{3} - 1$:
  `tendsto_latticeSecantGain_two`).
- Concrete nonlinear resistor admittance $R^{-1}(v) = \tanh(v) + v$ (`tanhPlusIdAdmittance`),
  strict monotonicity, $1$-Lipschitzness, and boundedness $|\tanh(v)| < 1$ of $\tanh$, sector
  bound $[1, 2]$ for $R^{-1}$, sector-bound inversion $[\mu, \lambda] \mapsto [\lambda^{-1},
  \mu^{-1}]$, sector bound $[1/2, 1]$ for $R = (R^{-1})^{-1}$ (`tanhPlusIdResistor`), and the
  explicit continuous strictly increasing inverse function `tanhPlusIdResistorFun`
  (`tanhPlusIdEquiv`, `satisfiesScalarSectorBound_tanhPlusIdResistorFun`,
  `tanhPlusIdResistor_eq_ofFun`).

## Main declarations
- `latticeGainMap`, `latticeGainMap_eq_div`, `latticeSecantGain_pos`, `latticeSecantGain_le_one`,
  `latticeSecantGain_lt_one`, `strictAnti_latticeSecantGain`, `antitone_latticeSecantGain`
- `latticeAsymptoticGain`, `latticeAsymptoticGain_pos`, `latticeAsymptoticGain_sq_eq`,
  `latticeGainMap_fixedPt`, `latticeAsymptoticGain_le_latticeSecantGain`,
  `abs_latticeGainMap_sub_fixedPt_le`, `abs_latticeSecantGain_sub_asymptotic_le`,
  `tendsto_latticeSecantGain`
- `invGoldenRatio`, `invGoldenRatio_eq_goldenRatio_inv`, `latticeAsymptoticGain_one`,
  `tendsto_latticeSecantGain_one`, `tendsto_latticeSecantGain_one_invGoldenRatio`,
  `latticeAsymptoticGain_two`, `tendsto_latticeSecantGain_two`
- `tanhPlusIdAdmittance`, `tanhPlusIdResistor`, `tanhPlusIdEquiv`, `tanhPlusIdResistorFun`,
  `satisfiesScalarSectorBound_tanhPlusIdAdmittance`,
  `satisfiesHilbertSectorBound_tanhPlusIdAdmittance`,
  `satisfiesHilbertSectorBound_opInv_tanhPlusIdAdmittance`,
  `satisfiesScalarSectorBound_tanhPlusIdResistorFun`, `tanhPlusIdResistor_eq_ofFun`

## Source correspondence
- Section III-A (lines 239–242): agreement of functional and relational inverses for the concrete
  invertible nonlinear resistor (`tanhPlusIdEquiv`, `tanhPlusIdResistorFun`,
  `tanhPlusIdResistor_eq_ofFun`).
- Section V (lines 549–556, Footnote 1, and lines 574–575): `latticeGainMap`,
  `latticeSecantGain_pos`, `latticeSecantGain_lt_one`, `strictAnti_latticeSecantGain`,
  `latticeAsymptoticGain`, `tendsto_latticeSecantGain`, `Real.goldenRatio`, `invGoldenRatio`,
  `tendsto_latticeSecantGain_one`, `tendsto_latticeSecantGain_one_invGoldenRatio`,
  `tendsto_latticeSecantGain_two`.
- Section V (line 580): `tanhPlusIdAdmittance`, `tanhPlusIdResistor`,
  `satisfiesHilbertSectorBound_opInv_tanhPlusIdAdmittance`, `tanhPlusIdResistorFun`,
  `satisfiesScalarSectorBound_tanhPlusIdResistorFun`, `tanhPlusIdResistor_eq_ofFun`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2204_01434

open Filter
open scoped InnerProductSpace Topology

/-! ### Single-Step Lattice Secant-Gain Map and Monotonicity of `latticeSecantGain` -/

/-- Single-stage secant-gain update map $x \mapsto (1 + (\lambda + x)^{-1})^{-1}$ for the
$n$-stage nonlinear RC lattice circuit with series resistor sector upper bound $\lambda$. -/
noncomputable def latticeGainMap (lam x : ℝ) : ℝ := (1 + (lam + x)⁻¹)⁻¹
/-- Definitional expansion of `latticeGainMap`. -/
theorem latticeGainMap_def (lam x : ℝ) : latticeGainMap lam x = (1 + (lam + x)⁻¹)⁻¹ := rfl
/-- The recursive step of `latticeSecantGain` is given by `latticeGainMap`. -/
theorem latticeSecantGain_succ_eq_latticeGainMap (lam : ℝ) (n : ℕ) :
    latticeSecantGain lam (n + 1) = latticeGainMap lam (latticeSecantGain lam n) := rfl
/-- Rational simplification of `latticeGainMap lam x` whenever $\lambda + x > 0$:
$(1 + (\lambda + x)^{-1})^{-1} = (\lambda + x) / (\lambda + 1 + x)$. -/
theorem latticeGainMap_eq_div {lam x : ℝ} (hpos : 0 < lam + x) :
    latticeGainMap lam x = (lam + x) / (lam + 1 + x) := by
  have hne : lam + x ≠ 0 := hpos.ne'
  have hden : lam + 1 + x ≠ 0 := by linarith
  rw [latticeGainMap_def]; field_simp [hne, hden]; ring
/-- Equivalent representation $1 - (\lambda + 1 + x)^{-1}$ of `latticeGainMap lam x` when
$\lambda + x > 0$. -/
theorem latticeGainMap_eq_one_sub_inv {lam x : ℝ} (hpos : 0 < lam + x) :
    latticeGainMap lam x = 1 - (lam + 1 + x)⁻¹ := by
  have hden : lam + 1 + x ≠ 0 := by linarith
  rw [latticeGainMap_eq_div hpos]; field_simp [hden]; ring
/-- Difference identity for `latticeGainMap lam` on the domain $\lambda + x > 0$,
$\lambda + y > 0$. -/
theorem latticeGainMap_sub_latticeGainMap {lam x y : ℝ}
    (hx : 0 < lam + x) (hy : 0 < lam + y) :
    latticeGainMap lam x - latticeGainMap lam y =
      (x - y) / ((lam + 1 + x) * (lam + 1 + y)) := by
  have hdx : lam + 1 + x ≠ 0 := by linarith
  have hdy : lam + 1 + y ≠ 0 := by linarith
  rw [latticeGainMap_eq_div hx, latticeGainMap_eq_div hy, div_sub_div _ _ hdx hdy]
  congr 1; ring
/-- Positivity of `latticeGainMap lam x` whenever $\lambda + x > 0$. -/
theorem latticeGainMap_pos {lam x : ℝ} (hpos : 0 < lam + x) :
    0 < latticeGainMap lam x := by
  rw [latticeGainMap_eq_div hpos]; exact div_pos hpos (by linarith)
/-- Upper bound `latticeGainMap lam x < 1` whenever $\lambda + x > 0$. -/
theorem latticeGainMap_lt_one {lam x : ℝ} (hpos : 0 < lam + x) :
    latticeGainMap lam x < 1 := by
  rw [latticeGainMap_eq_div hpos, div_lt_one (by linarith)]; linarith
/-- Strict monotonicity of `latticeGainMap lam` for inputs $x < y$ with $\lambda + x > 0$. -/
theorem latticeGainMap_lt_latticeGainMap {lam x y : ℝ}
    (hx : 0 < lam + x) (hxy : x < y) :
    latticeGainMap lam x < latticeGainMap lam y := by
  have hy : 0 < lam + y := by linarith
  rw [← sub_pos, latticeGainMap_sub_latticeGainMap hy hx]
  exact div_pos (sub_pos.mpr hxy) (mul_pos (by linarith) (by linarith))
/-- Weak monotonicity of `latticeGainMap lam` for inputs $x \le y$ with $\lambda + x > 0$. -/
theorem latticeGainMap_le_latticeGainMap {lam x y : ℝ}
    (hx : 0 < lam + x) (hxy : x ≤ y) :
    latticeGainMap lam x ≤ latticeGainMap lam y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (latticeGainMap_lt_latticeGainMap hx hlt).le
/-- For $\lambda \ge 0$, every term of the lattice secant-gain sequence $\lambda_n$ is strictly
positive. -/
theorem latticeSecantGain_pos {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    0 < latticeSecantGain lam n := by
  induction n with
  | zero => rw [latticeSecantGain_zero]; exact zero_lt_one
  | succ n ih =>
    rw [latticeSecantGain_succ_eq_latticeGainMap]
    exact latticeGainMap_pos (by linarith)
/-- For $\lambda \ge 0$, every term of `latticeSecantGain lam` is nonnegative. -/
theorem latticeSecantGain_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    0 ≤ latticeSecantGain lam n :=
  (latticeSecantGain_pos hlam n).le
/-- For $\lambda \ge 0$ and $n \ge 1$, the lattice secant gain satisfies $\lambda_n < 1$. -/
theorem latticeSecantGain_lt_one {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} (hn : 1 ≤ n) :
    latticeSecantGain lam n < 1 := by
  rcases n with _ | m
  · omega
  · rw [latticeSecantGain_succ_eq_latticeGainMap]
    exact latticeGainMap_lt_one (add_pos_of_nonneg_of_pos hlam (latticeSecantGain_pos hlam m))
/-- For $\lambda \ge 0$ and all $n \in \mathbb{N}$, the lattice secant gain satisfies
$\lambda_n \le 1$. -/
theorem latticeSecantGain_le_one {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    latticeSecantGain lam n ≤ 1 := by
  rcases n with _ | m
  · rw [latticeSecantGain_zero]
  · exact (latticeSecantGain_lt_one hlam (Nat.succ_le_succ (Nat.zero_le m))).le
/-- Closed-form rational expression for $\lambda_{n+1}$ in terms of $\lambda_n$ for
$\lambda \ge 0$. -/
theorem latticeSecantGain_succ_eq_div {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    latticeSecantGain lam (n + 1) =
      (lam + latticeSecantGain lam n) / (lam + 1 + latticeSecantGain lam n) :=
  latticeGainMap_eq_div (add_pos_of_nonneg_of_pos hlam (latticeSecantGain_pos hlam n))
/-- For $\lambda \ge 0$, each stage strictly decreases the lattice secant gain:
$\lambda_{n+1} < \lambda_n$. -/
theorem latticeSecantGain_succ_lt {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    latticeSecantGain lam (n + 1) < latticeSecantGain lam n := by
  induction n with
  | zero =>
    rw [latticeSecantGain_zero]
    exact latticeSecantGain_lt_one hlam le_rfl
  | succ n ih =>
    rw [latticeSecantGain_succ_eq_latticeGainMap,
      latticeSecantGain_succ_eq_latticeGainMap lam n]
    exact latticeGainMap_lt_latticeGainMap
      (add_pos_of_nonneg_of_pos hlam (latticeSecantGain_pos hlam (n + 1))) ih
/-- For $\lambda \ge 0$, the sequence $n \mapsto \lambda_n$ is strictly decreasing. -/
theorem strictAnti_latticeSecantGain {lam : ℝ} (hlam : 0 ≤ lam) :
    StrictAnti (latticeSecantGain lam) :=
  strictAnti_nat_of_succ_lt (latticeSecantGain_succ_lt hlam)
/-- For $\lambda \ge 0$, the sequence $n \mapsto \lambda_n$ is antitone (nonincreasing). -/
theorem antitone_latticeSecantGain {lam : ℝ} (hlam : 0 ≤ lam) :
    Antitone (latticeSecantGain lam) :=
  (strictAnti_latticeSecantGain hlam).antitone
/-- At $\lambda = 0$, the lattice secant gain evaluates in closed form to
$\lambda_n = 1 / (n + 1)$. -/
theorem latticeSecantGain_zero_left (n : ℕ) :
    latticeSecantGain 0 n = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (n : ℝ) + 1 > 0 := by positivity
    have hn2 : (n : ℝ) + 1 + 1 > 0 := by positivity
    rw [latticeSecantGain_succ_eq_div le_rfl n, ih, zero_add, zero_add, Nat.cast_add, Nat.cast_one]
    field_simp [hn1.ne', hn2.ne']

/-! ### Asymptotic Fixed Point, Contraction Bound, and Golden-Ratio Specialization -/

/-- The nonnegative asymptotic secant-gain fixed point
$\lambda_\infty(\lambda) = (-\lambda + \sqrt{\lambda^2 + 4\lambda}) / 2$ of the lattice
recursion $x \mapsto (1 + (\lambda + x)^{-1})^{-1}$ for $\lambda \ge 0$. -/
noncomputable def latticeAsymptoticGain (lam : ℝ) : ℝ :=
  (-lam + Real.sqrt (lam ^ 2 + 4 * lam)) / 2
/-- Definitional expansion of `latticeAsymptoticGain`. -/
theorem latticeAsymptoticGain_def (lam : ℝ) :
    latticeAsymptoticGain lam = (-lam + Real.sqrt (lam ^ 2 + 4 * lam)) / 2 := rfl
/-- At $\lambda = 0$, the asymptotic secant gain is $0$. -/
@[simp] theorem latticeAsymptoticGain_zero : latticeAsymptoticGain 0 = 0 := by
  simp [latticeAsymptoticGain_def]
/-- For $\lambda \ge 0$, the asymptotic secant gain $\lambda_\infty(\lambda)$ is nonnegative. -/
theorem latticeAsymptoticGain_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ latticeAsymptoticGain lam := by
  rw [latticeAsymptoticGain_def]
  have hsq : lam ≤ Real.sqrt (lam ^ 2 + 4 * lam) :=
    calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam).symm
      _ ≤ Real.sqrt (lam ^ 2 + 4 * lam) := Real.sqrt_le_sqrt (by linarith)
  linarith
/-- For $\lambda > 0$, the asymptotic secant gain $\lambda_\infty(\lambda)$ is strictly
positive. -/
theorem latticeAsymptoticGain_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < latticeAsymptoticGain lam := by
  rw [latticeAsymptoticGain_def]
  have hlt : lam < Real.sqrt (lam ^ 2 + 4 * lam) :=
    calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam.le).symm
      _ < Real.sqrt (lam ^ 2 + 4 * lam) := Real.sqrt_lt_sqrt (sq_nonneg lam) (by linarith)
  linarith
/-- For $\lambda \ge 0$, $\lambda_\infty(\lambda)$ satisfies the defining quadratic equation
$\lambda_\infty^2 + \lambda \lambda_\infty = \lambda$. -/
theorem latticeAsymptoticGain_sq_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    (latticeAsymptoticGain lam) ^ 2 + lam * latticeAsymptoticGain lam = lam := by
  rw [latticeAsymptoticGain_def]
  have hrad : 0 ≤ lam ^ 2 + 4 * lam := by positivity
  have hsq : Real.sqrt (lam ^ 2 + 4 * lam) ^ 2 = lam ^ 2 + 4 * lam := Real.sq_sqrt hrad
  calc ((-lam + Real.sqrt (lam ^ 2 + 4 * lam)) / 2) ^ 2 +
        lam * ((-lam + Real.sqrt (lam ^ 2 + 4 * lam)) / 2)
      = (Real.sqrt (lam ^ 2 + 4 * lam) ^ 2 - lam ^ 2) / 4 := by ring
    _ = lam := by rw [hsq]; ring
/-- Multiplicative identity $(1 - \lambda_\infty(\lambda))(\lambda + 1 + \lambda_\infty(\lambda))
= 1$ for all $\lambda \ge 0$. -/
theorem one_sub_latticeAsymptoticGain_mul {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 - latticeAsymptoticGain lam) * (lam + 1 + latticeAsymptoticGain lam) = 1 := by
  linarith [latticeAsymptoticGain_sq_eq hlam]
/-- For every $\lambda \ge 0$, the asymptotic secant gain satisfies
$\lambda_\infty(\lambda) < 1$. -/
theorem latticeAsymptoticGain_lt_one {lam : ℝ} (hlam : 0 ≤ lam) :
    latticeAsymptoticGain lam < 1 := by
  have hden : 0 < lam + 1 + latticeAsymptoticGain lam := by
    linarith [latticeAsymptoticGain_nonneg hlam]
  have hmul := one_sub_latticeAsymptoticGain_mul hlam
  have hsub : 0 < 1 - latticeAsymptoticGain lam := by
    by_contra hle; push Not at hle
    have hnonpos : (1 - latticeAsymptoticGain lam) * (lam + 1 + latticeAsymptoticGain lam) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hden.le
    linarith
  linarith
/-- Rational fixed-point identity
$(\lambda + \lambda_\infty(\lambda)) / (\lambda + 1 + \lambda_\infty(\lambda)) =
\lambda_\infty(\lambda)$ valid for all $\lambda \ge 0$. -/
theorem div_add_one_latticeAsymptoticGain {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam + latticeAsymptoticGain lam) / (lam + 1 + latticeAsymptoticGain lam) =
      latticeAsymptoticGain lam := by
  have hden : lam + 1 + latticeAsymptoticGain lam ≠ 0 := by
    linarith [latticeAsymptoticGain_nonneg hlam]
  rw [div_eq_iff hden]; linarith [latticeAsymptoticGain_sq_eq hlam]
/-- For $\lambda > 0$, $\lambda_\infty(\lambda)$ is a fixed point of `latticeGainMap lam`. -/
theorem latticeGainMap_fixedPt {lam : ℝ} (hlam : 0 < lam) :
    latticeGainMap lam (latticeAsymptoticGain lam) = latticeAsymptoticGain lam := by
  have hpos : 0 < lam + latticeAsymptoticGain lam :=
    add_pos hlam (latticeAsymptoticGain_pos hlam)
  rw [latticeGainMap_eq_div hpos, div_add_one_latticeAsymptoticGain hlam.le]
/-- Exact difference identity between `latticeGainMap lam x` and `latticeAsymptoticGain lam`
for $\lambda \ge 0$ and $\lambda + x > 0$. -/
theorem latticeGainMap_sub_latticeAsymptoticGain {lam x : ℝ}
    (hlam : 0 ≤ lam) (hpos : 0 < lam + x) :
    latticeGainMap lam x - latticeAsymptoticGain lam =
      (x - latticeAsymptoticGain lam) /
        ((lam + 1 + x) * (lam + 1 + latticeAsymptoticGain lam)) := by
  have hdx : lam + 1 + x ≠ 0 := by linarith
  have hdy : lam + 1 + latticeAsymptoticGain lam ≠ 0 := by
    linarith [latticeAsymptoticGain_nonneg hlam]
  calc latticeGainMap lam x - latticeAsymptoticGain lam
      = (lam + x) / (lam + 1 + x) -
          (lam + latticeAsymptoticGain lam) / (lam + 1 + latticeAsymptoticGain lam) := by
        rw [latticeGainMap_eq_div hpos, div_add_one_latticeAsymptoticGain hlam]
    _ = (x - latticeAsymptoticGain lam) /
          ((lam + 1 + x) * (lam + 1 + latticeAsymptoticGain lam)) := by
        rw [div_sub_div _ _ hdx hdy]; congr 1; ring
/-- For $\lambda \ge 0$ and all $n \in \mathbb{N}$, the lattice secant gain is bounded below by
its asymptotic limit: $\lambda_\infty(\lambda) \le \lambda_n$. -/
theorem latticeAsymptoticGain_le_latticeSecantGain {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    latticeAsymptoticGain lam ≤ latticeSecantGain lam n := by
  induction n with
  | zero => rw [latticeSecantGain_zero]; exact (latticeAsymptoticGain_lt_one hlam).le
  | succ n ih =>
    have hpos : 0 < lam + latticeSecantGain lam n :=
      add_pos_of_nonneg_of_pos hlam (latticeSecantGain_pos hlam n)
    rw [latticeSecantGain_succ_eq_latticeGainMap, ← sub_nonneg,
      latticeGainMap_sub_latticeAsymptoticGain hlam hpos]
    exact div_nonneg (sub_nonneg.mpr ih)
      (mul_nonneg (by linarith) (by linarith [latticeAsymptoticGain_nonneg hlam]))
/-- Single-step contraction inequality for `latticeGainMap lam` toward `latticeAsymptoticGain lam`
whenever $\lambda \ge 0$, $x \ge 0$, and $\lambda + x > 0$. -/
theorem abs_latticeGainMap_sub_fixedPt_le_of_pos {lam x : ℝ}
    (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hpos : 0 < lam + x) :
    |latticeGainMap lam x - latticeAsymptoticGain lam| ≤
      (1 + latticeAsymptoticGain lam)⁻¹ * |x - latticeAsymptoticGain lam| := by
  have hL : 0 ≤ latticeAsymptoticGain lam := latticeAsymptoticGain_nonneg hlam
  have h1L : 0 < 1 + latticeAsymptoticGain lam := by linarith
  have hden : 1 + latticeAsymptoticGain lam ≤
      (lam + 1 + x) * (lam + 1 + latticeAsymptoticGain lam) := by nlinarith
  rw [latticeGainMap_sub_latticeAsymptoticGain hlam hpos, abs_div,
    abs_of_pos (lt_of_lt_of_le h1L hden), inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) h1L hden
/-- Single-step contraction inequality for `latticeGainMap lam` on $[0, \infty)$ for
$\lambda > 0$. -/
theorem abs_latticeGainMap_sub_fixedPt_le {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    |latticeGainMap lam x - latticeAsymptoticGain lam| ≤
      (1 + latticeAsymptoticGain lam)⁻¹ * |x - latticeAsymptoticGain lam| :=
  abs_latticeGainMap_sub_fixedPt_le_of_pos hlam.le hx (by linarith)
/-- Geometric contraction bound for the lattice secant-gain sequence toward its asymptotic fixed
point $\lambda_\infty(\lambda)$ for all $\lambda \ge 0$ and $n \in \mathbb{N}$. -/
theorem abs_latticeSecantGain_sub_asymptotic_le {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    |latticeSecantGain lam n - latticeAsymptoticGain lam| ≤
      ((1 + latticeAsymptoticGain lam)⁻¹) ^ n * |1 - latticeAsymptoticGain lam| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < lam + latticeSecantGain lam n :=
      add_pos_of_nonneg_of_pos hlam (latticeSecantGain_pos hlam n)
    have hstep := abs_latticeGainMap_sub_fixedPt_le_of_pos hlam
      (latticeSecantGain_nonneg hlam n) hpos
    have hinv_nonneg : 0 ≤ (1 + latticeAsymptoticGain lam)⁻¹ := by
      positivity [latticeAsymptoticGain_nonneg hlam]
    rw [latticeSecantGain_succ_eq_latticeGainMap, pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hinv_nonneg)
/-- As $n \to \infty$, the $n$-unit lattice secant gain $\lambda_n$ converges to
$\lambda_\infty(\lambda)$ for every $\lambda \ge 0$. -/
theorem tendsto_latticeSecantGain {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (latticeSecantGain lam) atTop (𝓝 (latticeAsymptoticGain lam)) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [latticeAsymptoticGain_zero]
    have hfun : latticeSecantGain 0 = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) :=
      funext latticeSecantGain_zero_left
    rw [hfun]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have hL_pos : 0 < latticeAsymptoticGain lam := latticeAsymptoticGain_pos hlam_pos
    have h1L : 1 < 1 + latticeAsymptoticGain lam := by linarith
    have hinv_nonneg : 0 ≤ (1 + latticeAsymptoticGain lam)⁻¹ := by positivity
    have hinv_lt_one : (1 + latticeAsymptoticGain lam)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1L
    have hgeom : Tendsto (fun n : ℕ ↦
        ((1 + latticeAsymptoticGain lam)⁻¹) ^ n * |1 - latticeAsymptoticGain lam|)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt_one).mul_const
        |1 - latticeAsymptoticGain lam|
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        simpa [Real.norm_eq_abs] using abs_latticeSecantGain_sub_asymptotic_le hlam n)
      hgeom
/-- The inverse of the golden ratio $\phi^{-1} = 2 / (1 + \sqrt{5})$. -/
noncomputable def invGoldenRatio : ℝ := 2 / (1 + Real.sqrt 5)
/-- Definitional expansion of `invGoldenRatio`. -/
theorem invGoldenRatio_def : invGoldenRatio = 2 / (1 + Real.sqrt 5) := rfl
/-- `invGoldenRatio` is the multiplicative inverse of Mathlib's `Real.goldenRatio`. -/
theorem invGoldenRatio_eq_goldenRatio_inv : invGoldenRatio = Real.goldenRatio⁻¹ := by
  rw [invGoldenRatio_def, Real.goldenRatio, inv_div]
/-- Conjugate radical representation $2 / (1 + \sqrt{5}) = (\sqrt{5} - 1) / 2$ of the inverse
golden ratio. -/
theorem invGoldenRatio_eq_sub : invGoldenRatio = (Real.sqrt 5 - 1) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + Real.sqrt 5 := by positivity
  rw [invGoldenRatio_def, div_eq_div_iff hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  nlinarith
/-- At $\lambda = 1$, the asymptotic lattice secant gain equals the inverse of the golden ratio
$2 / (1 + \sqrt{5})$. -/
theorem latticeAsymptoticGain_one : latticeAsymptoticGain 1 = invGoldenRatio := by
  rw [latticeAsymptoticGain_def, invGoldenRatio_eq_sub]
  have hrad : (1 : ℝ) ^ 2 + 4 * 1 = 5 := by norm_num
  rw [hrad]; ring
/-- When $\lambda = 1$, the lattice secant-gain sequence $\lambda_n$ converges to
$2 / (1 + \sqrt{5})$ as $n \to \infty$. -/
theorem tendsto_latticeSecantGain_one :
    Tendsto (latticeSecantGain 1) atTop (𝓝 (2 / (1 + Real.sqrt 5))) := by
  have h := tendsto_latticeSecantGain (by norm_num : (0 : ℝ) ≤ 1)
  rwa [latticeAsymptoticGain_one, invGoldenRatio_def] at h
/-- When $\lambda = 1$, the lattice secant-gain sequence $\lambda_n$ converges to
$\phi^{-1} = \mathrm{Real.goldenRatio}^{-1}$ as $n \to \infty$. -/
theorem tendsto_latticeSecantGain_one_invGoldenRatio :
    Tendsto (latticeSecantGain 1) atTop (𝓝 Real.goldenRatio⁻¹) := by
  rw [← invGoldenRatio_eq_goldenRatio_inv, invGoldenRatio_def]
  exact tendsto_latticeSecantGain_one
/-- At $\lambda = 2$, the asymptotic lattice secant gain evaluates to $\sqrt{3} - 1$. -/
theorem latticeAsymptoticGain_two : latticeAsymptoticGain 2 = Real.sqrt 3 - 1 := by
  rw [latticeAsymptoticGain_def]
  have hrad : (2 : ℝ) ^ 2 + 4 * 2 = 2 ^ 2 * 3 := by norm_num
  rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
/-- When $\lambda = 2$, the lattice secant-gain sequence $\lambda_n$ converges to $\sqrt{3} - 1$
as $n \to \infty$. -/
theorem tendsto_latticeSecantGain_two :
    Tendsto (latticeSecantGain 2) atTop (𝓝 (Real.sqrt 3 - 1)) := by
  have h := tendsto_latticeSecantGain (by norm_num : (0 : ℝ) ≤ 2)
  rwa [latticeAsymptoticGain_two] at h

/-! ### Concrete Nonlinear Resistor $R^{-1}(v) = \tanh(v) + v$ and Sector-Bound Inversion -/

/-- Exact hyperbolic difference identity
$\tanh(u) - \tanh(v) = \sinh(u - v) / (\cosh(u) \cosh(v))$. -/
private lemma tanh_sub_tanh (u v : ℝ) :
    Real.tanh u - Real.tanh v = Real.sinh (u - v) / (Real.cosh u * Real.cosh v) := by
  have hu : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hv : Real.cosh v ≠ 0 := (Real.cosh_pos v).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_sub_div _ _ hu hv,
    Real.sinh_sub]
/-- The real hyperbolic tangent function `Real.tanh` is strictly increasing. -/
private lemma strictMono_tanh : StrictMono Real.tanh := by
  intro u v huv
  rw [← sub_pos, tanh_sub_tanh]
  exact div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr huv))
    (mul_pos (Real.cosh_pos v) (Real.cosh_pos u))
/-- The real hyperbolic tangent function `Real.tanh` is monotone. -/
private lemma monotone_tanh : Monotone Real.tanh := strictMono_tanh.monotone
/-- Derivative of `Real.tanh` at $x \in \mathbb{R}$:
$\frac{d}{dx}\tanh(x) = (\cosh(x)^2)^{-1}$. -/
private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq x
  have hfun : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun, ← one_div, ← hnum]; exact h
/-- The function $x \mapsto x - \tanh(x)$ is monotone (nondecreasing) on $\mathbb{R}$. -/
private lemma monotone_id_sub_tanh : Monotone (fun x : ℝ ↦ x - Real.tanh x) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - Real.tanh t)
      (1 - ((Real.cosh x) ^ 2)⁻¹) x :=
    fun x ↦ (hasDerivAt_id x).sub (hasDerivAt_tanh x)
  refine monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
  rw [(hderiv x).deriv, sub_nonneg]
  have hcosh : 1 ≤ (Real.cosh x) ^ 2 := by nlinarith [Real.one_le_cosh x]
  exact inv_le_one_of_one_le₀ hcosh
/-- The hyperbolic tangent function `Real.tanh` is $1$-Lipschitz on $\mathbb{R}$:
$|\tanh(u) - \tanh(v)| \le |u - v|$. -/
private lemma abs_tanh_sub_tanh_le (u v : ℝ) : |Real.tanh u - Real.tanh v| ≤ |u - v| := by
  rcases le_total v u with hvu | huv
  · have hmono := monotone_tanh hvu
    have hsub := monotone_id_sub_tanh hvu
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hvu)]
    linarith
  · have hmono := monotone_tanh huv
    have hsub := monotone_id_sub_tanh huv
    rw [abs_sub_comm, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr huv)]
    linarith
/-- `Real.tanh` satisfies the scalar incremental sector bound $[0, 1]$. -/
theorem satisfiesScalarSectorBound_tanh : SatisfiesScalarSectorBound 0 1 Real.tanh := by
  intro u v
  rcases le_total v u with hvu | huv
  · have h0 : 0 ≤ Real.tanh u - Real.tanh v := sub_nonneg.mpr (monotone_tanh hvu)
    have h1 : Real.tanh u - Real.tanh v ≤ u - v := by linarith [monotone_id_sub_tanh hvu]
    have hdu : 0 ≤ u - v := sub_nonneg.mpr hvu
    refine ⟨by rw [zero_mul]; exact mul_nonneg hdu h0, ?_⟩
    calc (u - v) * (Real.tanh u - Real.tanh v)
        ≤ (u - v) * (u - v) := mul_le_mul_of_nonneg_left h1 hdu
      _ = 1 * (u - v) ^ 2 := by ring
  · have h0 : 0 ≤ Real.tanh v - Real.tanh u := sub_nonneg.mpr (monotone_tanh huv)
    have h1 : Real.tanh v - Real.tanh u ≤ v - u := by linarith [monotone_id_sub_tanh huv]
    have hdv : 0 ≤ v - u := sub_nonneg.mpr huv
    refine ⟨?_, ?_⟩
    · rw [zero_mul, show (u - v) * (Real.tanh u - Real.tanh v) =
        (v - u) * (Real.tanh v - Real.tanh u) by ring]
      exact mul_nonneg hdv h0
    · calc (u - v) * (Real.tanh u - Real.tanh v)
          = (v - u) * (Real.tanh v - Real.tanh u) := by ring
        _ ≤ (v - u) * (v - u) := mul_le_mul_of_nonneg_left h1 hdv
        _ = 1 * (u - v) ^ 2 := by ring
/-- Concrete nonlinear resistor admittance function $R^{-1}(v) = \tanh(v) + v$. -/
noncomputable def tanhPlusIdAdmittance (v : ℝ) : ℝ := Real.tanh v + v
/-- Definitional expansion of `tanhPlusIdAdmittance`. -/
theorem tanhPlusIdAdmittance_def (v : ℝ) : tanhPlusIdAdmittance v = Real.tanh v + v := rfl
/-- At $v = 0$, the admittance `tanhPlusIdAdmittance` vanishes. -/
@[simp] theorem tanhPlusIdAdmittance_zero : tanhPlusIdAdmittance 0 = 0 := by
  simp [tanhPlusIdAdmittance_def]
/-- The admittance function $v \mapsto \tanh(v) + v$ is strictly increasing. -/
theorem strictMono_tanhPlusIdAdmittance : StrictMono tanhPlusIdAdmittance :=
  fun _ _ h ↦ add_lt_add (strictMono_tanh h) h
/-- The admittance function $v \mapsto \tanh(v) + v$ satisfies the scalar incremental sector
bound $[1, 2]$. -/
theorem satisfiesScalarSectorBound_tanhPlusIdAdmittance :
    SatisfiesScalarSectorBound 1 2 tanhPlusIdAdmittance := by
  intro v₁ v₂
  obtain ⟨hlow, hhigh⟩ := satisfiesScalarSectorBound_tanh v₁ v₂
  dsimp only [tanhPlusIdAdmittance]
  constructor <;> linarith [sq_nonneg (v₁ - v₂)]
/-- As a single-valued relation on $\mathbb{R}$, `tanhPlusIdAdmittance` satisfies the
Hilbert-space incremental sector bound $[1, 2]$. -/
theorem satisfiesHilbertSectorBound_tanhPlusIdAdmittance :
    SatisfiesHilbertSectorBound 1 2 (MonotoneOperator.ofFun tanhPlusIdAdmittance) :=
  (satisfiesScalarSectorBound_iff_hilbertSectorBound (by norm_num : (1 : ℝ) ≤ 2)).mp
    satisfiesScalarSectorBound_tanhPlusIdAdmittance
/-- Relational inversion maps a Hilbert-space incremental sector bound $[\mu, \lambda]$ with
$0 < \mu$ and $0 < \lambda$ to the reciprocal sector bound $[\lambda^{-1}, \mu^{-1}]$. -/
theorem SatisfiesHilbertSectorBound.opInv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {A : H → Set H} (hA : SatisfiesHilbertSectorBound μ lam A) :
    SatisfiesHilbertSectorBound lam⁻¹ μ⁻¹ (MonotoneOperator.opInv A) := by
  rw [satisfiesHilbertSectorBound_iff_norm_sq_le] at hA ⊢
  intro y₁ y₂ u₁ u₂ hu₁ hu₂
  have hsec := hA hu₁ hu₂
  have hprod : 0 < μ * lam := mul_pos hμ hlam
  have hscaled := (div_le_div_iff_of_pos_right hprod).mpr hsec
  have hleft : (‖y₁ - y₂‖ ^ 2 + μ * lam * ‖u₁ - u₂‖ ^ 2) / (μ * lam) =
      ‖u₁ - u₂‖ ^ 2 + lam⁻¹ * μ⁻¹ * ‖y₁ - y₂‖ ^ 2 := by
    field_simp [hμ.ne', hlam.ne']; ring
  have hright : (μ + lam) * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ / (μ * lam) =
      (lam⁻¹ + μ⁻¹) * ⟪y₁ - y₂, u₁ - u₂⟫_ℝ := by
    rw [real_inner_comm]; field_simp [hμ.ne', hlam.ne']
  rwa [hleft, hright] at hscaled
/-- Concrete nonlinear resistor relation $R = (R^{-1})^{-1}$ whose inverse admittance is
$R^{-1}(v) = \tanh(v) + v$. -/
noncomputable def tanhPlusIdResistor : ℝ → Set ℝ :=
  MonotoneOperator.opInv (MonotoneOperator.ofFun tanhPlusIdAdmittance)
/-- Definitional expansion of `tanhPlusIdResistor`. -/
theorem tanhPlusIdResistor_def :
    tanhPlusIdResistor =
      MonotoneOperator.opInv (MonotoneOperator.ofFun tanhPlusIdAdmittance) := rfl
/-- Membership characterization for `tanhPlusIdResistor`:
$v \in R(i) \iff \tanh(v) + v = i$. -/
@[simp, grind =] theorem mem_tanhPlusIdResistor_iff {i v : ℝ} :
    v ∈ tanhPlusIdResistor i ↔ tanhPlusIdAdmittance v = i := by
  simp [tanhPlusIdResistor_def, eq_comm]
/-- The relational inverse $R = (R^{-1})^{-1}$ of $R^{-1}(v) = \tanh(v) + v$ satisfies the
Hilbert-space incremental sector bound $[1/2, 1]$. -/
theorem satisfiesHilbertSectorBound_opInv_tanhPlusIdAdmittance :
    SatisfiesHilbertSectorBound (1 / 2) 1
      (MonotoneOperator.opInv (MonotoneOperator.ofFun tanhPlusIdAdmittance)) := by
  simpa only [one_div, inv_one] using
    satisfiesHilbertSectorBound_tanhPlusIdAdmittance.opInv
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
/-- `tanhPlusIdResistor` satisfies the Hilbert-space incremental sector bound $[1/2, 1]$. -/
theorem satisfiesHilbertSectorBound_tanhPlusIdResistor :
    SatisfiesHilbertSectorBound (1 / 2) 1 tanhPlusIdResistor :=
  satisfiesHilbertSectorBound_opInv_tanhPlusIdAdmittance
/-- `tanhPlusIdResistor` is $(1/2)$-input strictly incrementally positive. -/
theorem isInputStrictlyIncrementallyPositive_tanhPlusIdResistor :
    IsInputStrictlyIncrementallyPositive (1 / 2) tanhPlusIdResistor :=
  satisfiesHilbertSectorBound_tanhPlusIdResistor.isInputStrictlyIncrementallyPositive (by norm_num)
/-- `tanhPlusIdResistor` is $1$-output strictly incrementally positive (incremental secant gain
$\lambda = 1$). -/
theorem isOutputStrictlyIncrementallyPositive_tanhPlusIdResistor :
    IsOutputStrictlyIncrementallyPositive 1 tanhPlusIdResistor :=
  satisfiesHilbertSectorBound_tanhPlusIdResistor.isOutputStrictlyIncrementallyPositive
    (by norm_num) (by norm_num)
/-- `tanhPlusIdResistor` has incremental gain bound $1$. -/
theorem hasIncrementalGainBound_tanhPlusIdResistor :
    HasIncrementalGainBound 1 tanhPlusIdResistor :=
  satisfiesHilbertSectorBound_tanhPlusIdResistor.hasIncrementalGainBound
    (by norm_num) (by norm_num)

/-- For every real $v \in \mathbb{R}$, $|\tanh(v)| < 1$. -/
private lemma abs_tanh_lt_one (v : ℝ) : |Real.tanh v| < 1 := by
  have hcosh : 0 < Real.cosh v := Real.cosh_pos v
  have hsq : |Real.sinh v| ^ 2 < Real.cosh v ^ 2 := by
    rw [sq_abs]
    linarith [Real.cosh_sq_sub_sinh_sq v]
  have hlt : |Real.sinh v| < Real.cosh v := by
    nlinarith [abs_nonneg (Real.sinh v)]
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh, div_lt_one hcosh]
  exact hlt
/-- The admittance function $v \mapsto \tanh(v) + v$ is continuous on $\mathbb{R}$. -/
theorem continuous_tanhPlusIdAdmittance : Continuous tanhPlusIdAdmittance :=
  (continuous_iff_continuousAt.mpr fun v ↦ (hasDerivAt_tanh v).continuousAt).add continuous_id
/-- The admittance function $v \mapsto \tanh(v) + v$ is surjective onto $\mathbb{R}$. -/
theorem surjective_tanhPlusIdAdmittance : Function.Surjective tanhPlusIdAdmittance := by
  intro i
  have hlo : tanhPlusIdAdmittance (i - 1) ≤ i := by
    have hlt := (abs_lt.mp (abs_tanh_lt_one (i - 1))).2
    rw [tanhPlusIdAdmittance_def]
    linarith
  have hhi : i ≤ tanhPlusIdAdmittance (i + 1) := by
    have hlt := (abs_lt.mp (abs_tanh_lt_one (i + 1))).1
    rw [tanhPlusIdAdmittance_def]
    linarith
  exact intermediate_value_univ (i - 1) (i + 1) continuous_tanhPlusIdAdmittance ⟨hlo, hhi⟩
/-- The admittance function $v \mapsto \tanh(v) + v$ is bijective on $\mathbb{R}$. -/
theorem bijective_tanhPlusIdAdmittance : Function.Bijective tanhPlusIdAdmittance :=
  ⟨strictMono_tanhPlusIdAdmittance.injective, surjective_tanhPlusIdAdmittance⟩
/-- Equivalence $\mathbb{R} \simeq \mathbb{R}$ induced by the bijective admittance
$v \mapsto \tanh(v) + v$. -/
noncomputable def tanhPlusIdEquiv : ℝ ≃ ℝ :=
  Equiv.ofBijective tanhPlusIdAdmittance bijective_tanhPlusIdAdmittance
/-- Definitional expansion of `tanhPlusIdEquiv`. -/
theorem tanhPlusIdEquiv_def :
    tanhPlusIdEquiv =
      Equiv.ofBijective tanhPlusIdAdmittance bijective_tanhPlusIdAdmittance := rfl
/-- Evaluation of `tanhPlusIdEquiv` on voltages $v \in \mathbb{R}$. -/
@[simp] theorem tanhPlusIdEquiv_apply (v : ℝ) :
    tanhPlusIdEquiv v = tanhPlusIdAdmittance v := rfl
/-- Explicit continuous functional inverse $R : \mathbb{R} \to \mathbb{R}$ of the nonlinear
admittance $R^{-1}(v) = \tanh(v) + v$. -/
noncomputable def tanhPlusIdResistorFun : ℝ → ℝ := tanhPlusIdEquiv.symm
/-- Definitional expansion of `tanhPlusIdResistorFun`. -/
theorem tanhPlusIdResistorFun_def : tanhPlusIdResistorFun = tanhPlusIdEquiv.symm := rfl
/-- Right-inverse identity $\tanh(R(i)) + R(i) = i$ for `tanhPlusIdResistorFun`. -/
@[simp, grind =] theorem tanhPlusIdAdmittance_resistorFun (i : ℝ) :
    tanhPlusIdAdmittance (tanhPlusIdResistorFun i) = i :=
  tanhPlusIdEquiv.apply_symm_apply i
/-- Left-inverse identity $R(\tanh(v) + v) = v$ for `tanhPlusIdResistorFun`. -/
@[simp, grind =] theorem tanhPlusIdResistorFun_admittance (v : ℝ) :
    tanhPlusIdResistorFun (tanhPlusIdAdmittance v) = v :=
  tanhPlusIdEquiv.symm_apply_apply v
/-- At zero current $i = 0$, the nonlinear resistor voltage `tanhPlusIdResistorFun 0` is $0$. -/
@[simp] theorem tanhPlusIdResistorFun_zero : tanhPlusIdResistorFun 0 = 0 := by
  calc tanhPlusIdResistorFun 0 = tanhPlusIdResistorFun (tanhPlusIdAdmittance 0) := by
        rw [tanhPlusIdAdmittance_zero]
    _ = 0 := tanhPlusIdResistorFun_admittance 0
/-- The inverse resistor function `tanhPlusIdResistorFun` is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_tanhPlusIdResistorFun : StrictMono tanhPlusIdResistorFun := by
  intro i₁ i₂ hi
  rw [← strictMono_tanhPlusIdAdmittance.lt_iff_lt, tanhPlusIdAdmittance_resistorFun,
    tanhPlusIdAdmittance_resistorFun]
  exact hi
/-- The inverse resistor function `tanhPlusIdResistorFun` is $1$-Lipschitz on $\mathbb{R}$:
$|R(i_1) - R(i_2)| \le |i_1 - i_2|$. -/
theorem abs_tanhPlusIdResistorFun_sub_le (i₁ i₂ : ℝ) :
    |tanhPlusIdResistorFun i₁ - tanhPlusIdResistorFun i₂| ≤ |i₁ - i₂| := by
  wlog hle : i₁ ≤ i₂ generalizing i₁ i₂
  · rw [abs_sub_comm (tanhPlusIdResistorFun i₁), abs_sub_comm i₁ i₂]
    exact this i₂ i₁ (le_of_not_ge hle)
  have hv : tanhPlusIdResistorFun i₁ ≤ tanhPlusIdResistorFun i₂ :=
    strictMono_tanhPlusIdResistorFun.monotone hle
  have ht : Real.tanh (tanhPlusIdResistorFun i₁) ≤ Real.tanh (tanhPlusIdResistorFun i₂) :=
    monotone_tanh hv
  have hi₁ := tanhPlusIdAdmittance_resistorFun i₁
  have hi₂ := tanhPlusIdAdmittance_resistorFun i₂
  rw [tanhPlusIdAdmittance_def] at hi₁ hi₂
  rw [abs_sub_comm (tanhPlusIdResistorFun i₁), abs_sub_comm i₁ i₂,
    abs_of_nonneg (sub_nonneg.mpr hv), abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith
/-- The inverse resistor function `tanhPlusIdResistorFun` is continuous on $\mathbb{R}$. -/
theorem continuous_tanhPlusIdResistorFun : Continuous tanhPlusIdResistorFun :=
  Metric.continuous_iff.mpr fun i ε hε ↦ ⟨ε, hε, fun j hj ↦
    lt_of_le_of_lt (by simpa [Real.dist_eq] using abs_tanhPlusIdResistorFun_sub_le j i) hj⟩
/-- The explicit inverse resistor function `tanhPlusIdResistorFun` satisfies the scalar
incremental sector bound $[1/2, 1]$. -/
theorem satisfiesScalarSectorBound_tanhPlusIdResistorFun :
    SatisfiesScalarSectorBound (1 / 2) 1 tanhPlusIdResistorFun := by
  intro i₁ i₂
  set v₁ := tanhPlusIdResistorFun i₁
  set v₂ := tanhPlusIdResistorFun i₂
  have hi₁ : Real.tanh v₁ + v₁ = i₁ := by
    simpa [tanhPlusIdAdmittance_def] using tanhPlusIdAdmittance_resistorFun i₁
  have hi₂ : Real.tanh v₂ + v₂ = i₂ := by
    simpa [tanhPlusIdAdmittance_def] using tanhPlusIdAdmittance_resistorFun i₂
  have hdiff : i₁ - i₂ = (Real.tanh v₁ - Real.tanh v₂) + (v₁ - v₂) := by linarith
  have hlip : (Real.tanh v₁ - Real.tanh v₂) ^ 2 ≤ (v₁ - v₂) ^ 2 := by
    rw [← sq_abs (Real.tanh v₁ - Real.tanh v₂), ← sq_abs (v₁ - v₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_sub_tanh_le v₁ v₂) 2
  have hmono : 0 ≤ (v₁ - v₂) * (Real.tanh v₁ - Real.tanh v₂) := by
    simpa [zero_mul] using (satisfiesScalarSectorBound_tanh v₁ v₂).1
  rw [hdiff]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (Real.tanh v₁ - Real.tanh v₂)]
/-- The relational inverse $R = (R^{-1})^{-1}$ coincides with the graph of the explicit continuous
inverse function `tanhPlusIdResistorFun`. -/
theorem tanhPlusIdResistor_eq_ofFun :
    tanhPlusIdResistor = MonotoneOperator.ofFun tanhPlusIdResistorFun := by
  rw [tanhPlusIdResistor_def]
  exact opInv_ofFun_eq_ofFun_inv tanhPlusIdResistorFun_admittance tanhPlusIdAdmittance_resistorFun

end Papers.arxiv_2204_01434
