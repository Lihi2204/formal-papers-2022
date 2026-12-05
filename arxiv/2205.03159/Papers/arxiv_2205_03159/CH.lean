module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C Paulson, "Wetzel: Formalisation
   of an Undecidable Problem Linked to the Continuum Hypothesis", arXiv:2205.03159,
   https://arxiv.org/abs/2205.03159, DOI: https://doi.org/10.1007/978-3-031-16681-5_6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2205_03159.Defs

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.Denumerable
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Instances.Rat
import Papers.arxiv_2205_03159.NonCH

/-!
# Wetzel's Problem: The `CH` Case and Erdős's Equivalence

This module formalizes Section 4 (`main.tex:283-549`) of Lawrence C. Paulson, *"Wetzel:
Formalisation of an Undecidable Problem Linked to the Continuum Hypothesis"* (`arXiv:2205.03159`),
constructing an uncountable Wetzel family under the Continuum Hypothesis (`𝔠 = ℵ₁`) via
transfinite recursion up to `ω₁` and Newton interpolation series, and combining both directions
into Erdős's full equivalence.

## Main definitions

* `Papers.arxiv_2205_03159.complexRationals`: The dense countable set `D = {p + i q | p, q ∈ ℚ}`
  of complex rationals (`main.tex:292-294, 352`).
* `Papers.arxiv_2205_03159.newtonPoly`, `newtonWeight`, `newtonPartialSum`: Newton basis
  polynomials `p n z = ∏ i < n, (z - w i)`, weights `q n = ∏ i < n, (1 + ‖w i‖)`, and partial
  sums `h n ε z = ∑ i < n, ε i * p i z` (`main.tex:415-418`).
* `Papers.arxiv_2205_03159.newtonCoeff`, `newtonSeries`: Recursively calibrated coefficients
  `ε_n` satisfying `‖ε_n‖ < (n! * q n)⁻¹` (`eqn:epsilon_bound`, `main.tex:329, 444-448`) and the
  resulting entire Newton series `hh z = ∑' i, ε_i * p i z` (`eqn:f_gamma`, `main.tex:318, 454`).

## Main results

* `countable_complexRationals`, `infinite_complexRationals`, `closure_complexRationals`,
  `exists_complexRational_mem_ball_ne`: Properties of `D` (`main.tex:352-364, 433`).
* `norm_newtonPoly_le`, `norm_newtonCoeff_lt`, `tendstoUniformlyOn_newtonSeries`,
  `analyticOnNhd_newtonSeries`, `newtonSeries_apply_mem_complexRationals`,
  `newtonSeries_apply_ne`: Estimates, Weierstrass `M`-test uniform convergence on unit closed
  balls, entire analyticity, interpolation into `D`, and diagonalization (`main.tex:445-500`).
* `exists_poly_interp_avoid_fin`, `exists_entire_extension`: Finite polynomial case and general
  countable-ordinal transfinite extension step (`main.tex:384-396`).
* `erdos_wetzel_CH`: Under `𝔠 = ℵ₁`, there exists an uncountable Wetzel family
  (`proposition Erdos_Wetzel_CH`, `main.tex:345-348`).
* `erdos_wetzel`, `erdos_wetzel_neg_iff`, `erdos_wetzel_lt_iff`: Erdős's equivalence between
  `𝔠 = ℵ₁` and the existence of an uncountable Wetzel family (`theorem Erdos_Wetzel`,
  `main.tex:43, 546`).
-/

public section

namespace Papers.arxiv_2205_03159

open scoped Cardinal Ordinal

/-! ### Complex rationals `D = {p + i q | p, q ∈ ℚ}` (`main.tex:292-294, 350-364`) -/

/-- The set `D = {z ∈ ℂ | Re z ∈ ℚ ∧ Im z ∈ ℚ}` of complex rationals (`main.tex:292, 352`). -/
@[expose] def complexRationals : Set ℂ :=
  {z : ℂ | (∃ p : ℚ, (p : ℝ) = z.re) ∧ (∃ q : ℚ, (q : ℝ) = z.im)}

/-- Parametric characterization of `complexRationals` as `{p + q * I | p, q ∈ ℚ}`
(`main.tex:293, 353`). -/
theorem complexRationals_eq_range :
    complexRationals = Set.range (fun pq : ℚ × ℚ ↦ (pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I) := by
  ext z
  simp only [complexRationals, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨p, q, Complex.ext ?_ ?_⟩
    · simp [hp]
    · simp [hq]
  · rintro ⟨p, q, rfl⟩
    exact ⟨⟨p, by simp⟩, ⟨q, by simp⟩⟩

/-- `complexRationals` is countable (`main.tex:355`). -/
theorem countable_complexRationals : complexRationals.Countable := by
  rw [complexRationals_eq_range]
  exact Set.countable_range _

/-- `complexRationals` is infinite (`main.tex:357`). -/
theorem infinite_complexRationals : complexRationals.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℂ))
    Nat.cast_injective fun n ↦ ?_
  exact ⟨⟨(n : ℚ), by simp⟩, ⟨0, by simp⟩⟩

private lemma complex_norm_le_abs_re_add_abs_im (u : ℂ) : ‖u‖ ≤ |u.re| + |u.im| := by
  rw [Complex.norm_def]
  have hnonneg : 0 ≤ |u.re| + |u.im| := add_nonneg (abs_nonneg u.re) (abs_nonneg u.im)
  rw [Real.sqrt_le_iff]
  refine ⟨hnonneg, ?_⟩
  rw [Complex.normSq_apply]
  nlinarith [sq_abs u.re, sq_abs u.im, abs_nonneg u.re, abs_nonneg u.im]

/-- Every complex number can be approximated arbitrarily closely by elements of `D`
(`main.tex:359`). -/
theorem exists_complexRational_norm_sub_lt (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ complexRationals, ‖w - z‖ < ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  let w : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  have hwD : w ∈ complexRationals := ⟨⟨p, by simp [w]⟩, ⟨q, by simp [w]⟩⟩
  refine ⟨w, hwD, ?_⟩
  have hre : |(w - z).re| < ε / 2 := by
    rw [Complex.sub_re]
    have hwre : w.re = (p : ℝ) := by simp [w]
    rw [hwre, abs_lt]
    constructor <;> linarith
  have him : |(w - z).im| < ε / 2 := by
    rw [Complex.sub_im]
    have hwim : w.im = (q : ℝ) := by simp [w]
    rw [hwim, abs_lt]
    constructor <;> linarith
  calc ‖w - z‖ ≤ |(w - z).re| + |(w - z).im| := complex_norm_le_abs_re_add_abs_im (w - z)
    _ < ε / 2 + ε / 2 := add_lt_add hre him
    _ = ε := add_halves ε

/-- `complexRationals` is dense in `ℂ` (`main.tex:361`). -/
theorem dense_complexRationals : Dense complexRationals := by
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨w, hwD, hlt⟩ := exists_complexRational_norm_sub_lt z hr
  exact ⟨w, by simpa [Metric.mem_ball, dist_eq_norm] using hlt, hwD⟩

/-- The closure of `D` is all of `ℂ` (`main.tex:361`). -/
theorem closure_complexRationals : closure complexRationals = Set.univ :=
  dense_complexRationals.closure_eq

/-- Every open ball `Metric.ball c r` (`r > 0`) contains a complex rational different from any
given forbidden point `y` (proving `DD n ε ≠ ∅` in `main.tex:426, 433`). -/
theorem exists_complexRational_mem_ball_ne (c y : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ complexRationals, w ∈ Metric.ball c r ∧ w ≠ y := by
  let z' : ℂ := if c = y then c + ((r / 2 : ℝ) : ℂ) else c
  have hz'ball : dist z' c < r := by
    by_cases hcy : c = y
    · simp only [z', hcy, ↓reduceIte, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · simp only [z', hcy, ↓reduceIte, dist_self]
      exact hr
  have hz'ne : 0 < dist z' y := by
    by_cases hcy : c = y
    · simp only [z', hcy, ↓reduceIte, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_pos hr
    · simp only [z', hcy, ↓reduceIte]
      exact dist_pos.mpr hcy
  let δ : ℝ := min (r - dist z' c) (dist z' y)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hz'ball) hz'ne
  obtain ⟨w, hwD, hlt⟩ := exists_complexRational_norm_sub_lt z' hδ
  have hwz' : dist w z' < δ := by simpa [dist_eq_norm] using hlt
  refine ⟨w, hwD, ?_, ?_⟩
  · rw [Metric.mem_ball]
    have h1 : dist w z' < r - dist z' c := lt_of_lt_of_le hwz' (min_le_left _ _)
    linarith [dist_triangle w z' c]
  · intro hwy
    have h2 : dist w z' < dist z' y := lt_of_lt_of_le hwz' (min_le_right _ _)
    rw [hwy, dist_comm] at h2
    exact lt_irrefl _ h2

/-! ### Newton interpolation polynomials, weights, and partial sums (`main.tex:415-418`) -/

/-- Newton basis polynomial `p n z = ∏ i < n, (z - w i)` (`main.tex:415`). -/
@[expose] def newtonPoly (w : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.range n, (z - w i)

/-- Growth weight `q n = ∏ i < n, (1 + ‖w i‖)` (`main.tex:416`). -/
@[expose] noncomputable def newtonWeight (w : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + ‖w i‖)

/-- Partial sum `h n ε z = ∑ i < n, ε i * p i z` (`main.tex:417`). -/
@[expose] def newtonPartialSum (w ε : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, ε i * newtonPoly w i z

/-- `newtonPoly w 0 z = 1`. -/
@[simp]
theorem newtonPoly_zero (w : ℕ → ℂ) (z : ℂ) : newtonPoly w 0 z = 1 := by
  simp [newtonPoly]

/-- Recurrence for `newtonPoly`. -/
theorem newtonPoly_succ (w : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    newtonPoly w (n + 1) z = newtonPoly w n z * (z - w n) := by
  simp [newtonPoly, Finset.prod_range_succ]

/-- `newtonPoly w n` vanishes at every earlier node `w m` (`m < n`). -/
theorem newtonPoly_apply_eq_zero_of_lt {w : ℕ → ℂ} {m n : ℕ} (hmn : m < n) :
    newtonPoly w n (w m) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hmn) (sub_self (w m))

/-- For injective `w`, `newtonPoly w n (w n) ≠ 0`. -/
theorem newtonPoly_apply_ne_zero {w : ℕ → ℂ} (hw : Function.Injective w) (n : ℕ) :
    newtonPoly w n (w n) ≠ 0 := by
  rw [newtonPoly, Finset.prod_ne_zero_iff]
  intro i hi
  exact sub_ne_zero.mpr fun hEq ↦ (Finset.mem_range.mp hi).ne' (hw hEq)

/-- Each Newton basis polynomial is globally complex differentiable. -/
theorem differentiable_newtonPoly (w : ℕ → ℂ) (n : ℕ) : Differentiable ℂ (newtonPoly w n) := by
  induction n with
  | zero =>
    have h0 : newtonPoly w 0 = fun _ ↦ (1 : ℂ) := funext (newtonPoly_zero w)
    rw [h0]
    exact differentiable_const (1 : ℂ)
  | succ n ih =>
    have hEq : newtonPoly w (n + 1) = fun z ↦ newtonPoly w n z * (z - w n) :=
      funext (newtonPoly_succ w n)
    rw [hEq]
    exact ih.mul (differentiable_id.sub (differentiable_const (w n)))

/-- `1 ≤ newtonWeight w n`. -/
theorem one_le_newtonWeight (w : ℕ → ℂ) (n : ℕ) : 1 ≤ newtonWeight w n := by
  induction n with
  | zero => simp [newtonWeight]
  | succ n ih =>
    rw [newtonWeight, Finset.prod_range_succ]
    have hfac : 1 ≤ 1 + ‖w n‖ := le_add_of_nonneg_right (norm_nonneg (w n))
    exact one_le_mul_of_one_le_of_one_le ih hfac

/-- `0 < newtonWeight w n`. -/
theorem newtonWeight_pos (w : ℕ → ℂ) (n : ℕ) : 0 < newtonWeight w n :=
  lt_of_lt_of_le zero_lt_one (one_le_newtonWeight w n)

/-- `newtonPartialSum w ε n z` depends only on `ε i` for `i < n`. -/
theorem newtonPartialSum_congr {w ε₁ ε₂ : ℕ → ℂ} {n : ℕ} (h : ∀ i < n, ε₁ i = ε₂ i) (z : ℂ) :
    newtonPartialSum w ε₁ n z = newtonPartialSum w ε₂ n z :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-- Uniform polynomial bound on unit balls (`norm_p_bound`, `main.tex:466-468`):
if `dist z z' ≤ 1`, then `‖p n z'‖ ≤ q n * (1 + ‖z‖) ^ n`. -/
theorem norm_newtonPoly_le (w : ℕ → ℂ) (n : ℕ) {z z' : ℂ} (hdist : dist z z' ≤ 1) :
    ‖newtonPoly w n z'‖ ≤ newtonWeight w n * (1 + ‖z‖) ^ n := by
  have hz' : ‖z'‖ ≤ 1 + ‖z‖ := by
    have htri : ‖z'‖ ≤ ‖z' - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (z' - z) z
    have hdz : ‖z' - z‖ ≤ 1 := by
      rw [dist_comm, dist_eq_norm] at hdist
      exact hdist
    linarith
  induction n with
  | zero =>
    simp [newtonPoly, newtonWeight]
  | succ n ih =>
    rw [newtonPoly_succ, norm_mul, newtonWeight, Finset.prod_range_succ, pow_succ]
    have hfac : ‖z' - w n‖ ≤ (1 + ‖w n‖) * (1 + ‖z‖) := by
      have h1 : ‖z' - w n‖ ≤ ‖z'‖ + ‖w n‖ := norm_sub_le z' (w n)
      nlinarith [norm_nonneg z, norm_nonneg (w n)]
    have hmul : ‖newtonPoly w n z'‖ * ‖z' - w n‖ ≤
        (newtonWeight w n * (1 + ‖z‖) ^ n) * ((1 + ‖w n‖) * (1 + ‖z‖)) :=
      mul_le_mul ih hfac (norm_nonneg _)
        (mul_nonneg (newtonWeight_pos w n).le (pow_nonneg (by positivity) n))
    have heq : (newtonWeight w n * (1 + ‖z‖) ^ n) * ((1 + ‖w n‖) * (1 + ‖z‖)) =
        newtonWeight w n * (1 + ‖w n‖) * ((1 + ‖z‖) ^ n * (1 + ‖z‖)) := by ring
    exact hmul.trans_eq heq

/-! ### Recursive coefficient construction and entire Newton series (`main.tex:424-500`) -/

private noncomputable def nextTargetOfCenter (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (n : ℕ) (c : ℂ) : ℂ :=
  (exists_complexRational_mem_ball_ne c (g n (w n))
    (div_pos (norm_pos_iff.mpr (newtonPoly_apply_ne_zero hw n))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (newtonWeight_pos w n)))).choose

private lemma nextTargetOfCenter_spec (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (n : ℕ) (c : ℂ) :
    nextTargetOfCenter w hw g n c ∈ complexRationals ∧
      nextTargetOfCenter w hw g n c ∈
        Metric.ball c (‖newtonPoly w n (w n)‖ / ((n.factorial : ℝ) * newtonWeight w n)) ∧
      nextTargetOfCenter w hw g n c ≠ g n (w n) :=
  (exists_complexRational_mem_ball_ne c (g n (w n))
    (div_pos (norm_pos_iff.mpr (newtonPoly_apply_ne_zero hw n))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (newtonWeight_pos w n)))).choose_spec

/-- Course-of-values recursively defined coefficients `ε_n` (`coeff`, `main.tex:444-447`) ensuring
`‖ε_n‖ < (n! * q n)⁻¹` (`eqn:epsilon_bound`) and diagonalization at `w n`. -/
noncomputable def newtonCoeff (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) : ℕ → ℂ :=
  Nat.lt_wfRel.wf.fix fun n ih ↦
    let prev : ℕ → ℂ := fun i ↦ if hi : i < n then ih i hi else 0
    let c : ℂ := newtonPartialSum w prev n (w n)
    (nextTargetOfCenter w hw g n c - c) / newtonPoly w n (w n)

private lemma newtonCoeff_eq_nextTarget (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (n : ℕ) :
    newtonCoeff w hw g n =
      (nextTargetOfCenter w hw g n (newtonPartialSum w (newtonCoeff w hw g) n (w n)) -
        newtonPartialSum w (newtonCoeff w hw g) n (w n)) / newtonPoly w n (w n) := by
  conv_lhs => rw [newtonCoeff, WellFounded.fix_eq]
  let prev : ℕ → ℂ := fun i ↦ dite (i < n) (fun _ ↦ newtonCoeff w hw g i) fun _ ↦ 0
  have hprev : newtonPartialSum w prev n (w n) = newtonPartialSum w (newtonCoeff w hw g) n (w n) :=
    newtonPartialSum_congr (fun i hi ↦ by simp only [prev, hi, ↓reduceDIte]) (w n)
  change (nextTargetOfCenter w hw g n (newtonPartialSum w prev n (w n)) -
      newtonPartialSum w prev n (w n)) / newtonPoly w n (w n) = _
  rw [hprev]

/-- Calibration bound on the Newton series coefficients (`eqn:epsilon_bound`, `norm_coeff`,
`main.tex:329, 447`): `‖ε_n‖ < 1 / (n! * q n)`. -/
theorem norm_newtonCoeff_lt (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (n : ℕ) :
    ‖newtonCoeff w hw g n‖ < 1 / ((n.factorial : ℝ) * newtonWeight w n) := by
  rw [newtonCoeff_eq_nextTarget, norm_div]
  have hppos : 0 < ‖newtonPoly w n (w n)‖ := norm_pos_iff.mpr (newtonPoly_apply_ne_zero hw n)
  have hball := (nextTargetOfCenter_spec w hw g n
    (newtonPartialSum w (newtonCoeff w hw g) n (w n))).2.1
  rw [Metric.mem_ball, dist_eq_norm] at hball
  calc ‖nextTargetOfCenter w hw g n (newtonPartialSum w (newtonCoeff w hw g) n (w n)) -
          newtonPartialSum w (newtonCoeff w hw g) n (w n)‖ / ‖newtonPoly w n (w n)‖
      < (‖newtonPoly w n (w n)‖ / ((n.factorial : ℝ) * newtonWeight w n)) /
          ‖newtonPoly w n (w n)‖ :=
        div_lt_div_of_pos_right hball hppos
    _ = 1 / ((n.factorial : ℝ) * newtonWeight w n) := by
        rw [div_div, mul_comm ((n.factorial : ℝ) * newtonWeight w n), ← div_div,
          div_self hppos.ne']

/-- The infinite Newton series `hh z = ∑' i, ε_i * p i z` (`eqn:f_gamma`, `main.tex:318, 454`). -/
noncomputable def newtonSeries (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' i : ℕ, newtonCoeff w hw g i * newtonPoly w i z

/-- Termwise majorant bound on `Metric.closedBall z 1` (`main.tex:476-481`). -/
theorem norm_newtonSeries_term_le (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (n : ℕ) {z z' : ℂ} (hz' : z' ∈ Metric.closedBall z 1) :
    ‖newtonCoeff w hw g n * newtonPoly w n z'‖ ≤ (1 + ‖z‖) ^ n / (n.factorial : ℝ) := by
  have hdist : dist z z' ≤ 1 := by
    rw [Metric.mem_closedBall, dist_comm] at hz'
    exact hz'
  have hcoeff : ‖newtonCoeff w hw g n‖ ≤ 1 / ((n.factorial : ℝ) * newtonWeight w n) :=
    (norm_newtonCoeff_lt w hw g n).le
  have hpoly : ‖newtonPoly w n z'‖ ≤ newtonWeight w n * (1 + ‖z‖) ^ n :=
    norm_newtonPoly_le w n hdist
  have hqpos : 0 < newtonWeight w n := newtonWeight_pos w n
  calc ‖newtonCoeff w hw g n * newtonPoly w n z'‖
      = ‖newtonCoeff w hw g n‖ * ‖newtonPoly w n z'‖ := norm_mul _ _
    _ ≤ (1 / ((n.factorial : ℝ) * newtonWeight w n)) * (newtonWeight w n * (1 + ‖z‖) ^ n) :=
        mul_le_mul hcoeff hpoly (norm_nonneg _)
          (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hqpos.le))
    _ = (1 + ‖z‖) ^ n / (n.factorial : ℝ) := by
        have hqne : newtonWeight w n ≠ 0 := hqpos.ne'
        field_simp [hqne]

/-- Uniform convergence of the Newton partial sums to `newtonSeries` on every closed unit ball via
the Weierstrass `M`-test (`main.tex:473-483`). -/
theorem tendstoUniformlyOn_newtonSeries (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (z : ℂ) :
    TendstoUniformlyOn (fun n ↦ newtonPartialSum w (newtonCoeff w hw g) n)
      (newtonSeries w hw g) Filter.atTop (Metric.closedBall z 1) :=
  tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial (1 + ‖z‖))
    (fun n _ hz' ↦ norm_newtonSeries_term_le w hw g n hz')

/-- The Newton series `newtonSeries w hw g` is entire analytic (`main.tex:455-458`). -/
theorem analyticOnNhd_newtonSeries (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) : AnalyticOnNhd ℂ (newtonSeries w hw g) Set.univ := by
  rw [Complex.analyticOnNhd_iff_differentiableOn isOpen_univ, differentiableOn_univ]
  intro z
  have hdiffOn : DifferentiableOn ℂ (newtonSeries w hw g) (Metric.ball z 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (Real.summable_pow_div_factorial (1 + ‖z‖)) (fun i ↦ ?_) Metric.isOpen_ball
      (fun i z' hz' ↦ norm_newtonSeries_term_le w hw g i (Metric.ball_subset_closedBall hz'))
    exact ((differentiable_const (newtonCoeff w hw g i)).mul
      (differentiable_newtonPoly w i)).differentiableOn
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

private lemma newtonSeries_apply_eq_nextTarget (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (n : ℕ) :
    newtonSeries w hw g (w n) =
      nextTargetOfCenter w hw g n (newtonPartialSum w (newtonCoeff w hw g) n (w n)) := by
  have hfin : newtonSeries w hw g (w n) =
      ∑ i ∈ Finset.range (n + 1), newtonCoeff w hw g i * newtonPoly w i (w n) := by
    refine tsum_eq_sum fun i hi ↦ ?_
    have hlt : n < i := Nat.lt_of_not_ge (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi)
    rw [newtonPoly_apply_eq_zero_of_lt hlt, mul_zero]
  rw [hfin, Finset.sum_range_succ, newtonCoeff_eq_nextTarget,
    div_mul_cancel₀ _ (newtonPoly_apply_ne_zero hw n)]
  change newtonPartialSum w (newtonCoeff w hw g) n (w n) +
      (nextTargetOfCenter w hw g n (newtonPartialSum w (newtonCoeff w hw g) n (w n)) -
        newtonPartialSum w (newtonCoeff w hw g) n (w n)) = _
  ring

/-- At every node `w n`, `newtonSeries w hw g (w n)` lies in `D` (`main.tex:488-491`). -/
theorem newtonSeries_apply_mem_complexRationals (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (n : ℕ) :
    newtonSeries w hw g (w n) ∈ complexRationals := by
  rw [newtonSeries_apply_eq_nextTarget]
  exact (nextTargetOfCenter_spec w hw g n _).1

/-- Diagonalization at every node `w n`: `newtonSeries w hw g (w n) ≠ g n (w n)`
(`main.tex:496-499`). -/
theorem newtonSeries_apply_ne (w : ℕ → ℂ) (hw : Function.Injective w)
    (g : ℕ → ℂ → ℂ) (n : ℕ) :
    newtonSeries w hw g (w n) ≠ g n (w n) := by
  rw [newtonSeries_apply_eq_nextTarget]
  exact (nextTargetOfCenter_spec w hw g n _).2.2

/-! ### Finite polynomial case and countable-ordinal extension step (`main.tex:374-409`) -/

/-- Finite case (`main.tex:395`): for any finite injective list of points `w : Fin k → ℂ` and
functions `g : Fin k → (ℂ → ℂ)`, there exists an entire (polynomial) function `h` mapping every
`w i` into `D` while avoiding `g i (w i)`. -/
theorem exists_poly_interp_avoid_fin :
    ∀ (k : ℕ) (w : Fin k → ℂ), Function.Injective w → ∀ (g : Fin k → ℂ → ℂ),
      ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h Set.univ ∧
        ∀ i : Fin k, h (w i) ∈ complexRationals ∧ h (w i) ≠ g i (w i)
  | 0, _, _, _ => by
    refine ⟨fun _ ↦ 0, ?_, fun i ↦ Fin.elim0 i⟩
    rw [Complex.analyticOnNhd_iff_differentiableOn isOpen_univ, differentiableOn_univ]
    exact differentiable_const 0
  | k + 1, w, hw, g => by
    have hw' : Function.Injective (fun i : Fin k ↦ w i.castSucc) :=
      hw.comp (Fin.castSucc_injective k)
    obtain ⟨h₀, hh₀A, hh₀spec⟩ :=
      exists_poly_interp_avoid_fin k (fun i : Fin k ↦ w i.castSucc) hw'
        (fun i : Fin k ↦ g i.castSucc)
    let P : ℂ → ℂ := fun z ↦ ∏ i : Fin k, (z - w i.castSucc)
    have hPdiff : Differentiable ℂ P := by
      have haux : ∀ s : Finset (Fin k),
          Differentiable ℂ (fun z : ℂ ↦ ∏ i ∈ s, (z - w i.castSucc)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty]
          exact differentiable_const (1 : ℂ)
        | @insert a s ha ih =>
          have hEq : (fun z : ℂ ↦ ∏ i ∈ insert a s, (z - w i.castSucc)) =
              fun z : ℂ ↦ (z - w a.castSucc) * ∏ i ∈ s, (z - w i.castSucc) :=
            funext fun z ↦ Finset.prod_insert ha
          rw [hEq]
          exact (differentiable_id.sub (differentiable_const _)).mul ih
      exact haux Finset.univ
    have hPne : P (w (Fin.last k)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact sub_ne_zero.mpr fun hEq ↦ Fin.castSucc_ne_last i (hw hEq).symm
    obtain ⟨d, hdD, _, hdne⟩ :=
      exists_complexRational_mem_ball_ne 0 (g (Fin.last k) (w (Fin.last k))) zero_lt_one
    let c : ℂ := (d - h₀ (w (Fin.last k))) / P (w (Fin.last k))
    let h : ℂ → ℂ := fun z ↦ h₀ z + c * P z
    refine ⟨h, ?_, ?_⟩
    · rw [Complex.analyticOnNhd_iff_differentiableOn isOpen_univ, differentiableOn_univ]
      have hh₀diff : Differentiable ℂ h₀ :=
        differentiableOn_univ.mp hh₀A.differentiableOn
      exact hh₀diff.add ((differentiable_const c).mul hPdiff)
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · have hval : h (w (Fin.last k)) = d := by
          simp only [h, c]
          rw [div_mul_cancel₀ _ hPne]
          ring
        rw [hval]
        exact ⟨hdD, hdne⟩
      · intro j
        have hP0 : P (w j.castSucc) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (w j.castSucc))
        have hval : h (w j.castSucc) = h₀ (w j.castSucc) := by
          simp only [h, hP0, mul_zero, add_zero]
        rw [hval]
        exact hh₀spec j

/-- Every initial segment `Set.Iio γ` inside `Ordinal.ToType ω₁` is countable. -/
theorem countable_Iio_toType_omega_one (γ : Ordinal.ToType (ω₁ : Ordinal.{0})) :
    (Set.Iio γ).Countable := by
  have hcountOrd : (Set.Iio γ.toOrd.1).Countable :=
    Cardinal.countable_Iio_of_lt_omega_one γ.toOrd.2
  have hinj : Function.Injective (fun α : Set.Iio γ ↦
      (⟨α.1.toOrd.1, Ordinal.ToType.mk.symm.lt_iff_lt.mpr α.2⟩ : Set.Iio γ.toOrd.1)) := by
    intro α₁ α₂ hEq
    have h0 : α₁.1.toOrd.1 = α₂.1.toOrd.1 := congrArg (fun x : Set.Iio γ.toOrd.1 ↦ x.1) hEq
    have h1 : α₁.1.toOrd = α₂.1.toOrd := Subtype.ext h0
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective h1)
  have : Countable (Set.Iio γ.toOrd.1) := hcountOrd.to_subtype
  exact Set.countable_coe_iff.mp hinj.countable

/-- Every closed initial segment `Set.Iic γ` inside `Ordinal.ToType ω₁` is countable. -/
theorem countable_Iic_toType_omega_one (γ : Ordinal.ToType (ω₁ : Ordinal.{0})) :
    (Set.Iic γ).Countable := by
  have hEq : Set.Iic γ = insert γ (Set.Iio γ) := by
    ext α
    simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio, le_iff_eq_or_lt]
  rw [hEq]
  exact (countable_Iio_toType_omega_one γ).insert γ

/-- Transfinite induction step (`main.tex:384-500`): given an enumeration `ζ : ToType ω₁ ≃ ℂ`,
a countable stage `γ : ToType ω₁`, and any family `f : Set.Iio γ → (ℂ → ℂ)`, there exists an
entire analytic function `h` mapping `{ζ α | α < γ}` into `D` and differing from every `f β`
(`β < γ`). -/
theorem exists_entire_extension (ζ : Ordinal.ToType (ω₁ : Ordinal.{0}) ≃ ℂ)
    (γ : Ordinal.ToType (ω₁ : Ordinal.{0})) (f : Set.Iio γ → (ℂ → ℂ)) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h Set.univ ∧
      (∀ α : Set.Iio γ, h (ζ α.1) ∈ complexRationals) ∧
      (∀ β : Set.Iio γ, h ≠ f β) := by
  classical
  by_cases hfin : (Set.Iio γ).Finite
  · -- Finite case (`main.tex:395`): polynomial construction by induction on `k`.
    let _ : Fintype (Set.Iio γ) := hfin.fintype
    let k : ℕ := Fintype.card (Set.Iio γ)
    let e : Fin k ≃ Set.Iio γ := (Fintype.equivFin (Set.Iio γ)).symm
    let w : Fin k → ℂ := fun i ↦ ζ (e i).1
    have hw : Function.Injective w :=
      ζ.injective.comp (Subtype.val_injective.comp e.injective)
    obtain ⟨h, hA, hspec⟩ := exists_poly_interp_avoid_fin k w hw (fun i ↦ f (e i))
    refine ⟨h, hA, fun α ↦ ?_, fun β hEq ↦ ?_⟩
    · have := (hspec (e.symm α)).1
      simpa [w] using this
    · have hne := (hspec (e.symm β)).2
      simp only [w, Equiv.apply_symm_apply] at hne
      exact hne (congrFun hEq (ζ β.1))
  · -- Countably infinite case (`main.tex:397-500`): Newton series `newtonSeries`.
    have hinf : Infinite (Set.Iio γ) := Set.infinite_coe_iff.mpr hfin
    have hcard : Cardinal.mk ℕ = Cardinal.mk (Set.Iio γ) := by
      rw [Cardinal.mk_nat]
      exact le_antisymm (Cardinal.aleph0_le_mk (Set.Iio γ))
        (Cardinal.le_aleph0_iff_set_countable.mpr (countable_Iio_toType_omega_one γ))
    obtain ⟨η⟩ := Cardinal.eq.mp hcard
    let w : ℕ → ℂ := fun n ↦ ζ (η n).1
    have hw : Function.Injective w :=
      ζ.injective.comp (Subtype.val_injective.comp η.injective)
    let g : ℕ → ℂ → ℂ := fun n ↦ f (η n)
    refine ⟨newtonSeries w hw g, analyticOnNhd_newtonSeries w hw g, fun α ↦ ?_, fun β hEq ↦ ?_⟩
    · have := newtonSeries_apply_mem_complexRationals w hw g (η.symm α)
      simpa [w] using this
    · have hne := newtonSeries_apply_ne w hw g (η.symm β)
      simp only [w, g, Equiv.apply_symm_apply] at hne
      exact hne (congrFun hEq (ζ β.1))

/-! ### Concluding the `CH` case and Erdős's equivalence (`main.tex:345-348, 502-548`) -/

/-- Erdős's theorem in the `CH` case (`proposition Erdos_Wetzel_CH`, `main.tex:345-348, 502-541`):
assuming `𝔠 = ℵ₁`, there exists an uncountable Wetzel family of entire analytic functions. -/
theorem erdos_wetzel_CH (hCH : (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1)) :
    ∃ F : Set (ℂ → ℂ), IsWetzel F ∧ ¬ F.Countable := by
  -- Step 1: Enumerate `ℂ` by `Ordinal.ToType ω₁` (`main.tex:290, 367-368`).
  let I := Ordinal.ToType (ω₁ : Ordinal.{0})
  have hIcard : Cardinal.mk I = ℵ₁ := by
    simp only [I, Cardinal.mk_toType, Ordinal.card_omega]
  have hcardEq : Cardinal.mk I = Cardinal.mk ℂ := by
    rw [hIcard, Cardinal.mk_complex, hCH]
  obtain ⟨ζ⟩ := Cardinal.eq.mp hcardEq
  -- Step 2: Construct `fSeq : I → (ℂ → ℂ)` by transfinite recursion along `<` (`main.tex:504`).
  let fSeq : I → (ℂ → ℂ) :=
    (wellFounded_lt (α := I)).fix fun γ ih ↦
      (exists_entire_extension ζ γ (fun β : Set.Iio γ ↦ ih β.1 β.2)).choose
  have hfSeq_spec : ∀ γ : I, AnalyticOnNhd ℂ (fSeq γ) Set.univ ∧
      (∀ α : I, α < γ → fSeq γ (ζ α) ∈ complexRationals) ∧
      (∀ β : I, β < γ → fSeq γ ≠ fSeq β) := by
    intro γ
    have hfix : fSeq γ =
        (exists_entire_extension ζ γ (fun β : Set.Iio γ ↦ fSeq β.1)).choose := by
      change (wellFounded_lt (α := I)).fix (fun γ' ih ↦
        (exists_entire_extension ζ γ' (fun β : Set.Iio γ' ↦ ih β.1 β.2)).choose) γ = _
      rw [WellFounded.fix_eq]
    have hspec :=
      (exists_entire_extension ζ γ (fun β : Set.Iio γ ↦ fSeq β.1)).choose_spec
    rw [hfix]
    exact ⟨hspec.1, fun α hα ↦ hspec.2.1 ⟨α, hα⟩, fun β hβ ↦ hspec.2.2 ⟨β, hβ⟩⟩
  have hfSeq_inj : Function.Injective fSeq := by
    intro α β hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hfSeq_spec β).2.2 α hlt hEq.symm
    · exact (hfSeq_spec α).2.2 β hgt hEq
  -- Step 3: Verify `IsWetzel (Set.range fSeq)` and uncountability (`main.tex:507-540`).
  refine ⟨Set.range fSeq, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨γ, rfl⟩
    exact (hfSeq_spec γ).1
  · intro z
    let α : I := ζ.symm z
    have hsub : (fun g : ℂ → ℂ ↦ g z) '' Set.range fSeq ⊆
        ((fun β : I ↦ fSeq β z) '' Set.Iic α) ∪ complexRationals := by
      rintro _ ⟨_, ⟨β, rfl⟩, rfl⟩
      rcases le_or_gt β α with hle | hgt
      · exact Or.inl ⟨β, hle, rfl⟩
      · refine Or.inr ?_
        have := (hfSeq_spec β).2.1 α hgt
        simpa [α] using this
    exact (((countable_Iic_toType_omega_one α).image _).union countable_complexRationals).mono hsub
  · intro hcount
    have : Countable (Set.range fSeq) := hcount.to_subtype
    have hinj : Function.Injective
        (fun β : I ↦ (⟨fSeq β, Set.mem_range_self β⟩ : Set.range fSeq)) :=
      fun _ _ hEq ↦ hfSeq_inj (congrArg Subtype.val hEq)
    have : Countable I := hinj.countable
    have hle : Cardinal.mk I ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [hIcard] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

/-- Erdős's equivalence (`theorem Erdos_Wetzel`, `main.tex:546`):
`𝔠 = ℵ₁` if and only if there exists an uncountable Wetzel family of entire analytic functions. -/
theorem erdos_wetzel :
    (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) ↔
      ∃ F : Set (ℂ → ℂ), IsWetzel F ∧ ¬ F.Countable := by
  constructor
  · exact erdos_wetzel_CH
  · rintro ⟨F, hW, hunc⟩
    by_contra hne
    have hNCH : (ℵ₁ : Cardinal.{0}) < 𝔠 := continuum_ne_aleph_one_iff.mp hne
    exact hunc (erdos_wetzel_nonCH hW hNCH)

/-- Dual formulation (`main.tex:43, 56, 543`): the answer to Wetzel's question is affirmative
(every Wetzel family is countable) if and only if `𝔠 ≠ ℵ₁` (the Continuum Hypothesis is false). -/
theorem erdos_wetzel_neg_iff :
    (Cardinal.continuum.{0} ≠ Cardinal.aleph.{0} 1) ↔
      ∀ F : Set (ℂ → ℂ), IsWetzel F → F.Countable := by
  rw [ne_eq, erdos_wetzel]
  push Not
  rfl

/-- Strict-inequality formulation: `ℵ₁ < 𝔠` if and only if every Wetzel family is countable. -/
theorem erdos_wetzel_lt_iff :
    ((ℵ₁ : Cardinal.{0}) < 𝔠) ↔ ∀ F : Set (ℂ → ℂ), IsWetzel F → F.Countable := by
  rw [← continuum_ne_aleph_one_iff, erdos_wetzel_neg_iff]

end Papers.arxiv_2205_03159

end
