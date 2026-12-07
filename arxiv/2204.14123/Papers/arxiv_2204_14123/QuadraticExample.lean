module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v2), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.ThresholdPerformance
public import Papers.arxiv_2204_14123.ThresholdOptimality

import Papers.arxiv_2204_14123.CorollaryAndExamples
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Quadratic Staleness Cost Example (Example 2)

This module formalizes Example 2 (quadratic staleness cost $f(\Delta) = \Delta^2$) from Section VI-B
(`main.tex:837-848`) of `arXiv:2204.14123v2`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.quadraticStalenessCost`,
  `Papers.arxiv_2204_14123.quadraticRealCost`, and
  `Papers.arxiv_2204_14123.quadraticCubicPoly`: quadratic staleness cost $f(\Delta) = \Delta^2$,
  continuous average cost relaxation, and cubic first-order derivative numerator.
* `Papers.arxiv_2204_14123.thresholdAvgCostFormula_quadratic`,
  `Papers.arxiv_2204_14123.existsUnique_quadraticOptRealThreshold`, and
  `Papers.arxiv_2204_14123.quadraticOptRealThreshold`: closed-form average cost formula and
  unique minimizing root $\tau' \in (1/2, \infty)$ of the cubic optimality equation.
* `Papers.arxiv_2204_14123.quadratic_opt_threshold_floor_ceil`,
  `Papers.arxiv_2204_14123.quadratic_opt_threshold_floor_ceil_of_sixth_le`,
  `Papers.arxiv_2204_14123.quadratic_opt_threshold_overall`, and
  `Papers.arxiv_2204_14123.quadratic_opt_threshold_overall_of_sixth_le`: optimal integer
  threshold characterization and overall optimality among all online policies $\Pi$, both in the
  clamped form $\{\max(1, \lfloor \tau' \rfloor), \lceil \tau' \rceil\}$ for all $p \ge 0$ and in
  the unclamped form $\{\lfloor \tau' \rfloor, \lceil \tau' \rceil\}$ for $p \ge 1/6$.
* `Papers.arxiv_2204_14123.counterexample_quadratic_small_p`: small-$p$ witnesses at
  $p = 1/12$ and $p = 1/24$ ($\lambda = 1/2$).

## Source correspondence

* Section VI-B, Example 2 (`main.tex:837-848`): `quadraticStalenessCost`, `quadraticRealCost`,
  `quadraticCubicPoly`, `six_mul_sum_sq_Icc_nat`, `thresholdAvgCostFormula_quadratic`,
  `hasDerivAt_quadraticRealCost`, `hasDerivAt_quadraticCubicPoly`,
  `quadraticCubicPoly_strictMonoOn`, `existsUnique_quadraticOptRealThreshold`,
  `quadraticOptRealThreshold`, `quadraticOptRealThreshold_spec`, `quadraticOptRealThreshold_pos`,
  `quadraticCubicPoly_lt_zero_of_lt`, `quadraticCubicPoly_pos_of_gt`,
  `one_le_quadraticOptRealThreshold_iff`, `quadraticRealCost_antitoneOn`,
  `quadraticRealCost_monotoneOn`, `quadratic_opt_threshold_floor_ceil`,
  `quadratic_opt_threshold_floor_ceil_of_sixth_le`, `quadratic_opt_threshold_overall`,
  `quadratic_opt_threshold_overall_of_sixth_le`, `counterexample_quadratic_small_p`.

## Formalization notes

* **Boundary clamping for $0 \le p < 1/6$ (`main.tex:842`)**: When $0 \le p < 1/6$ (witnessed at
  $p = 1/12, \lambda = 1/2$ in `counterexample_quadratic_small_p`), the minimizing cubic root
  $\tau'$ lies in $(1/2, 1)$ and satisfies $\lfloor \tau' \rfloor = 0$, which is not a positive
  integer threshold $\tau \ge 1$. Clamping the candidate set to
  $\{\max(1, \lfloor \tau' \rfloor), \lceil \tau' \rceil\}$ yields the valid optimal threshold
  $\tau^* = 1$ (`quadratic_opt_threshold_floor_ceil`, `quadratic_opt_threshold_overall`), and
  reduces to the unclamped candidate set $\{\lfloor \tau' \rfloor, \lceil \tau' \rceil\}$ whenever
  $p \ge 1/6$ (`one_le_quadraticOptRealThreshold_iff`,
  `quadratic_opt_threshold_floor_ceil_of_sixth_le`,
  `quadratic_opt_threshold_overall_of_sixth_le`).
* **Spurious cubic root in $(0, 1/2)$ for $p < (1 - \lambda)/6$ (`main.tex:843-845`)**: The cubic
  first-order equation $1 - 6p - 6\tau + 6\tau^2 + \lambda(4\tau - 1)(\tau - 1)^2 = 0$ can admit
  an additional root in $(0, 1/2)$ corresponding to a local maximum of the continuous cost when
  $p < (1 - \lambda)/6$ (witnessed at $p = 1/24, \lambda = 1/2$ in
  `counterexample_quadratic_small_p`), while the minimizing root $\tau'$ is unique on
  $(1/2, \infty)$ (`existsUnique_quadraticOptRealThreshold`).
-/

public section

namespace Papers.arxiv_2204_14123

open scoped BigOperators

/-! ### Section VI-B, Example 2: Quadratic Staleness Cost ($f(\Delta) = \Delta^2$) -/

/-- Quadratic staleness cost function $f(\Delta) = \Delta^2$. -/
def quadraticStalenessCost (d : ℕ) : ℝ := (d : ℝ) ^ 2

@[simp]
theorem quadraticStalenessCost_apply (d : ℕ) : quadraticStalenessCost d = (d : ℝ) ^ 2 := by rfl

theorem quadraticStalenessCost_zero : quadraticStalenessCost 0 = 0 := by simp

theorem quadraticStalenessCost_mono : Monotone quadraticStalenessCost := by
  intro a b hab
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  exact pow_le_pow_left₀ h0 hab' 2

/-- Continuous average cost function for quadratic staleness cost $f(\Delta) = \Delta^2$:
$\bar{C}^{\pi(x)} = \frac{\lambda[(x-1)^3/3 + (x-1)^2/2 + (x-1)/6] + p}{\lambda(x-1)+1}$. -/
noncomputable def quadraticRealCost (p lam x : ℝ) : ℝ :=
  (lam * ((x - 1) ^ 3 / 3 + (x - 1) ^ 2 / 2 + (x - 1) / 6) + p) / (lam * (x - 1) + 1)

theorem quadraticRealCost_def (p lam x : ℝ) :
    quadraticRealCost p lam x =
      (lam * ((x - 1) ^ 3 / 3 + (x - 1) ^ 2 / 2 + (x - 1) / 6) + p) / (lam * (x - 1) + 1) := by
  rfl

/-- Cubic polynomial appearing in the numerator of the derivative of `quadraticRealCost`:
$1 - 6p - 6x + 6x^2 + \lambda(4x - 1)(x - 1)^2$. -/
noncomputable def quadraticCubicPoly (p lam x : ℝ) : ℝ :=
  1 - 6 * p - 6 * x + 6 * x ^ 2 + lam * (4 * x - 1) * (x - 1) ^ 2

theorem quadraticCubicPoly_def (p lam x : ℝ) :
    quadraticCubicPoly p lam x =
      1 - 6 * p - 6 * x + 6 * x ^ 2 + lam * (4 * x - 1) * (x - 1) ^ 2 := by rfl

/-- Sum-of-squares identity `6 * ∑ t ∈ Icc 1 (tau - 1), t^2 = (tau - 1) * tau * (2 * tau - 1)`. -/
theorem six_mul_sum_sq_Icc_nat (tau : ℕ) :
    6 * ∑ t ∈ Finset.Icc 1 (tau - 1), t ^ 2 = (tau - 1) * tau * (2 * tau - 1) := by
  induction tau with
  | zero => simp
  | succ tau ih =>
    cases tau with
    | zero => simp
    | succ m =>
      have hsum :
          ∑ t ∈ Finset.Icc 1 ((m + 1 + 1) - 1), t ^ 2 =
            (∑ t ∈ Finset.Icc 1 ((m + 1) - 1), t ^ 2) + (m + 1) ^ 2 := by
        simpa [Nat.add_sub_cancel] using
          Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) (fun t : ℕ ↦ t ^ 2)
      have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2m' : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      rw [hsum, mul_add, ih]
      simp only [Nat.add_sub_cancel]
      rw [h2m, h2m']
      ring

/-- Closed-form specialization of `thresholdAvgCostFormula` to `quadraticStalenessCost`. -/
theorem thresholdAvgCostFormula_quadratic (p lam : ℝ) (tau : ℕ) :
    thresholdAvgCostFormula quadraticStalenessCost p lam tau = quadraticRealCost p lam tau := by
  rw [thresholdAvgCostFormula_def, quadraticRealCost_def]
  have hsum : 6 * ∑ t ∈ Finset.Icc 1 (tau - 1), quadraticStalenessCost t =
      ((tau : ℝ) - 1) * (tau : ℝ) * (2 * (tau : ℝ) - 1) := by
    have hnat : ((6 * ∑ t ∈ Finset.Icc 1 (tau - 1), t ^ 2 : ℕ) : ℝ) =
        (((tau - 1) * tau * (2 * tau - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast (six_mul_sum_sq_Icc_nat tau)
    cases tau with
    | zero => simp
    | succ m =>
      push_cast at hnat ⊢
      have hsub2 : ((2 * (m + 1) - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
        have hle : 1 ≤ 2 * (m + 1) := by omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [hsub2] at hnat
      simp only [quadraticStalenessCost_apply]
      rw [hnat]
      ring
  have hsum' : ∑ t ∈ Finset.Icc 1 (tau - 1), quadraticStalenessCost t =
      (((tau : ℝ) - 1) ^ 3 / 3 + ((tau : ℝ) - 1) ^ 2 / 2 + ((tau : ℝ) - 1) / 6) := by
    linarith
  rw [hsum']

/-- Derivative of `quadraticRealCost p lam` away from `lam * (x - 1) + 1 = 0`. -/
theorem hasDerivAt_quadraticRealCost (p lam x : ℝ) (hd : lam * (x - 1) + 1 ≠ 0) :
    HasDerivAt (quadraticRealCost p lam)
      (lam * quadraticCubicPoly p lam x / (6 * (lam * (x - 1) + 1) ^ 2)) x := by
  have hx1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hcube : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 3 / 3) ((x - 1) ^ 2) x := by
    convert ((hx1.pow 3).div_const 3) using 1
    ring
  have hsq : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 / 2) (x - 1) x := by
    convert ((hx1.pow 2).div_const 2) using 1
    ring
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - 1) / 6) (1 / 6) x := by
    convert (hx1.div_const 6) using 1
  have hnum :
      HasDerivAt (fun y : ℝ ↦ lam * ((y - 1) ^ 3 / 3 + (y - 1) ^ 2 / 2 + (y - 1) / 6) + p)
        (lam * ((x - 1) ^ 2 + (x - 1) + 1 / 6)) x := by
    simpa using (((hcube.add hsq).add hlin).const_mul lam).add_const p
  have hden : HasDerivAt (fun y : ℝ ↦ lam * (y - 1) + 1) lam x := by
    simpa using (hx1.const_mul lam).add_const 1
  have hdiv := hnum.div hden hd
  have heq :
      ((fun y : ℝ ↦ lam * ((y - 1) ^ 3 / 3 + (y - 1) ^ 2 / 2 + (y - 1) / 6) + p) /
        fun y : ℝ ↦ lam * (y - 1) + 1) = quadraticRealCost p lam := by
    ext y; rfl
  rw [heq] at hdiv
  convert hdiv using 1
  rw [quadraticCubicPoly_def]
  field_simp
  ring

/-- Derivative of the cubic optimality polynomial `quadraticCubicPoly p lam`. -/
theorem hasDerivAt_quadraticCubicPoly (p lam x : ℝ) :
    HasDerivAt (quadraticCubicPoly p lam) (6 * (2 * x - 1) * (lam * (x - 1) + 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - 6 * p - 6 * y + 6 * y ^ 2) (-6 + 12 * x) x := by
    have ha : HasDerivAt (fun y : ℝ ↦ 1 - 6 * p - 6 * y) (-6) x := by
      have ha0 := (hasDerivAt_const x (1 - 6 * p)).sub ((hasDerivAt_id x).const_mul 6)
      change HasDerivAt (fun y : ℝ ↦ 1 - 6 * p - 6 * y) (0 - 6 * 1) x at ha0
      convert ha0 using 1
      ring
    have hb : HasDerivAt (fun y : ℝ ↦ 6 * y ^ 2) (12 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul 6) using 1
      ring
    exact ha.add hb
  have h2 : HasDerivAt (fun y : ℝ ↦ lam * (4 * y - 1) * (y - 1) ^ 2)
      (lam * (4 * (x - 1) ^ 2 + (4 * x - 1) * (2 * (x - 1)))) x := by
    have ha : HasDerivAt (fun y : ℝ ↦ lam * (4 * y - 1)) (4 * lam) x := by
      have ha0 : HasDerivAt (fun y : ℝ ↦ 4 * y - 1) 4 x := by
        simpa using ((hasDerivAt_id x).const_mul 4).sub_const 1
      convert ha0.const_mul lam using 1
      ring
    have hb : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1)) x := by
      have hb0 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have hb1 := hb0.pow 2
      change HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) _ x at hb1
      convert hb1 using 1
      ring
    convert ha.mul hb using 1
    ring
  have heq :
      ((fun y : ℝ ↦ 1 - 6 * p - 6 * y + 6 * y ^ 2) +
        fun y : ℝ ↦ lam * (4 * y - 1) * (y - 1) ^ 2) = quadraticCubicPoly p lam := by
    ext y
    simp [quadraticCubicPoly_def]
  rw [← heq]
  convert h1.add h2 using 1
  ring

private theorem denom_pos_of_half_lt {lam x : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hx : 1 / 2 < x) :
    0 < lam * (x - 1) + 1 := by
  nlinarith

private theorem continuous_quadraticCubicPoly (p lam : ℝ) :
    Continuous (quadraticCubicPoly p lam) := by
  unfold quadraticCubicPoly
  fun_prop

theorem quadraticCubicPoly_strictMonoOn {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    StrictMonoOn (quadraticCubicPoly p lam) (Set.Ici (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (1 / 2))
  · exact (continuous_quadraticCubicPoly p lam).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    have hderiv := (hasDerivAt_quadraticCubicPoly p lam x).deriv
    rw [hderiv]
    have hx2 : 0 < 2 * x - 1 := by linarith [hx.out]
    have hden : 0 < lam * (x - 1) + 1 := denom_pos_of_half_lt h0 h1 hx.out
    positivity

/-- Existence and uniqueness of the root of `quadraticCubicPoly p lam` on `(1 / 2, ∞)`. -/
theorem existsUnique_quadraticOptRealThreshold {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hp : 0 ≤ p) :
    ∃! x ∈ Set.Ioi (1 / 2 : ℝ), quadraticCubicPoly p lam x = 0 := by
  have hmono := quadraticCubicPoly_strictMonoOn (p := p) h0 h1
  have hval_half : quadraticCubicPoly p lam (1 / 2) = -1 / 2 - 6 * p + lam / 4 := by
    rw [quadraticCubicPoly_def]
    ring
  have hneg_half : quadraticCubicPoly p lam (1 / 2) < 0 := by linarith
  let M : ℝ := max 1 (p + 1)
  have hM1 : 1 ≤ M := le_max_left 1 (p + 1)
  have hMp : p + 1 ≤ M := le_max_right 1 (p + 1)
  have hhalf_M : (1 / 2 : ℝ) ≤ M := by linarith
  have hM_nonneg : 0 ≤ lam * (4 * M - 1) * (M - 1) ^ 2 := by
    have h4M : 0 ≤ 4 * M - 1 := by linarith
    positivity
  have hquad_pos : 0 < 1 - 6 * p - 6 * M + 6 * M ^ 2 := by
    have h6p : 6 * p ≤ 6 * M - 6 := by linarith
    have hMsq : 0 ≤ 6 * (M - 1) ^ 2 := by positivity
    nlinarith
  have hpos_M : 0 < quadraticCubicPoly p lam M := by
    rw [quadraticCubicPoly_def]
    linarith
  have hivt : ∃ x ∈ Set.Icc (1 / 2) M, quadraticCubicPoly p lam x = 0 :=
    intermediate_value_Icc hhalf_M (continuous_quadraticCubicPoly p lam).continuousOn
      ⟨hneg_half.le, hpos_M.le⟩
  obtain ⟨x, hxIcc, hx0⟩ := hivt
  have hx_ne : x ≠ 1 / 2 := by
    rintro rfl
    linarith
  have hx_gt : 1 / 2 < x := lt_of_le_of_ne hxIcc.1 hx_ne.symm
  refine ⟨x, ⟨hx_gt, hx0⟩, ?_⟩
  intro y ⟨hy_gt, hy0⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hlt := hmono (le_of_lt hy_gt) (le_of_lt hx_gt) hyx
    linarith
  · rfl
  · have hlt := hmono (le_of_lt hx_gt) (le_of_lt hy_gt) hxy
    linarith

/-- Unique continuous optimal threshold $\tau' \in (1/2, \infty)$ solving the cubic optimality
equation $1 - 6p - 6\tau + 6\tau^2 + \lambda(4\tau - 1)(\tau - 1)^2 = 0$ for quadratic staleness
cost. -/
noncomputable def quadraticOptRealThreshold (p lam : ℝ) : ℝ :=
  by
    classical
    exact if h : 0 < lam ∧ lam ≤ 1 ∧ 0 ≤ p then
      Classical.choose (existsUnique_quadraticOptRealThreshold h.1 h.2.1 h.2.2)
    else
      1

theorem quadraticOptRealThreshold_spec {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p) :
    1 / 2 < quadraticOptRealThreshold p lam ∧
      quadraticCubicPoly p lam (quadraticOptRealThreshold p lam) = 0 := by
  classical
  have hcond : 0 < lam ∧ lam ≤ 1 ∧ 0 ≤ p := ⟨h0, h1, hp⟩
  have hspec := Classical.choose_spec (existsUnique_quadraticOptRealThreshold h0 h1 hp)
  have heq : quadraticOptRealThreshold p lam =
      Classical.choose (existsUnique_quadraticOptRealThreshold h0 h1 hp) :=
    dite_eq_left hcond
  rw [heq]
  exact hspec.1

theorem quadraticOptRealThreshold_pos {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p) :
    0 < quadraticOptRealThreshold p lam := by
  linarith [(quadraticOptRealThreshold_spec h0 h1 hp).1]

theorem quadraticCubicPoly_lt_zero_of_lt {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p)
    {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x < quadraticOptRealThreshold p lam) :
    quadraticCubicPoly p lam x < 0 := by
  obtain ⟨htau1, htau0⟩ := quadraticOptRealThreshold_spec h0 h1 hp
  have hlt := quadraticCubicPoly_strictMonoOn (p := p) h0 h1 hx1 (le_of_lt htau1) hx2
  linarith

theorem quadraticCubicPoly_pos_of_gt {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p)
    {x : ℝ} (hx : quadraticOptRealThreshold p lam < x) :
    0 < quadraticCubicPoly p lam x := by
  obtain ⟨htau1, htau0⟩ := quadraticOptRealThreshold_spec h0 h1 hp
  have hlt := quadraticCubicPoly_strictMonoOn (p := p) h0 h1 (le_of_lt htau1)
    (le_of_lt (htau1.trans hx)) hx
  linarith

theorem one_le_quadraticOptRealThreshold_iff {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hp : 0 ≤ p) :
    1 ≤ quadraticOptRealThreshold p lam ↔ 1 / 6 ≤ p := by
  obtain ⟨htau1, htau0⟩ := quadraticOptRealThreshold_spec h0 h1 hp
  have hval1 : quadraticCubicPoly p lam 1 = 1 - 6 * p := by
    rw [quadraticCubicPoly_def]
    ring
  have hmono := quadraticCubicPoly_strictMonoOn (p := p) h0 h1
  constructor
  · intro h1le
    rcases eq_or_lt_of_le h1le with h1eq | h1lt
    · rw [h1eq, htau0] at hval1
      linarith
    · have hlt := hmono (by norm_num : (1 / 2 : ℝ) ≤ 1) (le_of_lt htau1) h1lt
      linarith
  · intro hp6
    by_contra hlt
    push Not at hlt
    have hlt' := hmono (le_of_lt htau1) (by norm_num : (1 / 2 : ℝ) ≤ 1) hlt
    linarith

theorem quadraticRealCost_antitoneOn {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p) :
    AntitoneOn (quadraticRealCost p lam) (Set.Icc (1 / 2) (quadraticOptRealThreshold p lam)) := by
  let tau' := quadraticOptRealThreshold p lam
  have htau1 : 1 / 2 < tau' := (quadraticOptRealThreshold_spec h0 h1 hp).1
  apply antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) tau')
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    exact (by nlinarith [hx.1] : 0 < lam * (x - 1) + 1).ne'
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_quadraticRealCost p lam x
      (denom_pos_of_half_lt h0 h1 hx.1).ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hden : lam * (x - 1) + 1 ≠ 0 := (denom_pos_of_half_lt h0 h1 hx.1).ne'
    rw [(hasDerivAt_quadraticRealCost p lam x hden).deriv]
    have hcub := quadraticCubicPoly_lt_zero_of_lt h0 h1 hp (le_of_lt hx.1) hx.2
    have hnum : lam * quadraticCubicPoly p lam x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h0.le hcub.le
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)

theorem quadraticRealCost_monotoneOn {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p) :
    MonotoneOn (quadraticRealCost p lam) (Set.Ici (quadraticOptRealThreshold p lam)) := by
  let tau' := quadraticOptRealThreshold p lam
  have htau1 : 1 / 2 < tau' := (quadraticOptRealThreshold_spec h0 h1 hp).1
  apply monotoneOn_of_deriv_nonneg (convex_Ici tau')
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    exact (denom_pos_of_half_lt h0 h1 (by linarith [hx.out])).ne'
  · intro x hx
    rw [interior_Ici] at hx
    have hden : lam * (x - 1) + 1 ≠ 0 :=
      (denom_pos_of_half_lt h0 h1 (by linarith [hx.out])).ne'
    exact (hasDerivAt_quadraticRealCost p lam x hden).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hden : lam * (x - 1) + 1 ≠ 0 :=
      (denom_pos_of_half_lt h0 h1 (by linarith [hx.out])).ne'
    rw [(hasDerivAt_quadraticRealCost p lam x hden).deriv]
    have hcub := quadraticCubicPoly_pos_of_gt h0 h1 hp hx.out
    have hnum : 0 ≤ lam * quadraticCubicPoly p lam x := mul_nonneg h0.le hcub.le
    exact div_nonneg hnum (by positivity)

private noncomputable def quadraticRealCostExt (p lam x : ℝ) : ℝ :=
  if x < 1 then quadraticRealCost p lam 1 else quadraticRealCost p lam x

private theorem quadraticRealCostExt_nat (p lam : ℝ) (tau : ℕ) (htau : 1 ≤ tau) :
    quadraticRealCostExt p lam tau =
      thresholdAvgCostFormula quadraticStalenessCost p lam tau := by
  have hnot : ¬ ((tau : ℝ) < 1) := not_lt.mpr (Nat.one_le_cast.mpr htau)
  simp [quadraticRealCostExt, hnot, thresholdAvgCostFormula_quadratic]

private theorem quadraticRealCostExt_antitoneOn {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hp : 0 ≤ p) :
    AntitoneOn (quadraticRealCostExt p lam) (Set.Ioc 0 (quadraticOptRealThreshold p lam)) := by
  intro x hx y hy hxy
  by_cases hy1 : (1 : ℝ) ≤ y
  · have hy_mem : y ∈ Set.Icc (1 / 2) (quadraticOptRealThreshold p lam) :=
      ⟨by linarith, hy.2⟩
    have hy_not : ¬ y < 1 := not_lt.mpr hy1
    by_cases hx1 : (1 : ℝ) ≤ x
    · have hx_not : ¬ x < 1 := not_lt.mpr hx1
      simp only [quadraticRealCostExt, hx_not, hy_not, ↓reduceIte]
      exact quadraticRealCost_antitoneOn h0 h1 hp ⟨by linarith, hx.2⟩ hy_mem hxy
    · have hx_lt : x < 1 := not_le.mp hx1
      simp only [quadraticRealCostExt, hx_lt, hy_not, ↓reduceIte]
      exact quadraticRealCost_antitoneOn h0 h1 hp ⟨by norm_num, hy1.trans hy.2⟩ hy_mem hy1
  · have hy_lt : y < 1 := not_le.mp hy1
    have hx_lt : x < 1 := hxy.trans_lt hy_lt
    simp [quadraticRealCostExt, hx_lt, hy_lt]

private theorem quadraticRealCostExt_monotoneOn {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hp : 0 ≤ p) :
    MonotoneOn (quadraticRealCostExt p lam) (Set.Ici (quadraticOptRealThreshold p lam)) := by
  intro x hx y hy hxy
  by_cases hy1 : (1 : ℝ) ≤ y
  · have hy_not : ¬ y < 1 := not_lt.mpr hy1
    by_cases hx1 : (1 : ℝ) ≤ x
    · have hx_not : ¬ x < 1 := not_lt.mpr hx1
      simp only [quadraticRealCostExt, hx_not, hy_not, ↓reduceIte]
      exact quadraticRealCost_monotoneOn h0 h1 hp hx hy hxy
    · have hx_lt : x < 1 := not_le.mp hx1
      have htau1 : quadraticOptRealThreshold p lam ≤ 1 := le_trans hx hx_lt.le
      simp only [quadraticRealCostExt, hx_lt, hy_not, ↓reduceIte]
      exact quadraticRealCost_monotoneOn h0 h1 hp htau1 (htau1.trans hy1) hy1
  · have hy_lt : y < 1 := not_le.mp hy1
    have hx_lt : x < 1 := hxy.trans_lt hy_lt
    simp [quadraticRealCostExt, hx_lt, hy_lt]

/-- Clamped integer threshold optimality for `quadraticStalenessCost`: for `0 < lam ≤ 1` and
`0 ≤ p`, the minimizing threshold over `tau ≥ 1` belongs to `{max 1 ⌊τ'⌋₊, ⌈τ'⌉₊}`. -/
theorem quadratic_opt_threshold_floor_ceil {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hp : 0 ≤ p) :
    ∃ tauStar ∈ ({max 1 ⌊quadraticOptRealThreshold p lam⌋₊,
        ⌈quadraticOptRealThreshold p lam⌉₊} : Set ℕ), 1 ≤ tauStar ∧
      ∀ tau ≥ 1,
        thresholdAvgCostFormula quadraticStalenessCost p lam tauStar ≤
          thresholdAvgCostFormula quadraticStalenessCost p lam tau :=
  opt_threshold_of_unimodal_ext (quadraticRealCostExt_nat p lam)
    (quadraticOptRealThreshold_pos h0 h1 hp)
    (quadraticRealCostExt_antitoneOn h0 h1 hp)
    (quadraticRealCostExt_monotoneOn h0 h1 hp)

/-- Unclamped integer threshold optimality for `quadraticStalenessCost` when `1 / 6 ≤ p`:
`tauStar ∈ {⌊τ'⌋₊, ⌈τ'⌉₊}`. -/
theorem quadratic_opt_threshold_floor_ceil_of_sixth_le {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hp : 1 / 6 ≤ p) :
    ∃ tauStar ∈ ({⌊quadraticOptRealThreshold p lam⌋₊,
        ⌈quadraticOptRealThreshold p lam⌉₊} : Set ℕ), 1 ≤ tauStar ∧
      ∀ tau ≥ 1,
        thresholdAvgCostFormula quadraticStalenessCost p lam tauStar ≤
          thresholdAvgCostFormula quadraticStalenessCost p lam tau := by
  have hp0 : 0 ≤ p := by linarith
  have h1le := (one_le_quadraticOptRealThreshold_iff h0 h1 hp0).mpr hp
  have hmax : max 1 ⌊quadraticOptRealThreshold p lam⌋₊ = ⌊quadraticOptRealThreshold p lam⌋₊ :=
    max_eq_right (Nat.floor_pos.mpr h1le)
  simpa [hmax] using quadratic_opt_threshold_floor_ceil h0 h1 hp0

/-- End-to-end quadratic staleness cost threshold optimality over all online policies `Π` for
`0 < lam ≤ 1` and `0 ≤ p`, with clamped candidate set `{max 1 ⌊τ'⌋₊, ⌈τ'⌉₊}`. -/
theorem quadratic_opt_threshold_overall {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p) :
    ∃ tauStar ∈ ({max 1 ⌊quadraticOptRealThreshold p lam⌋₊,
        ⌈quadraticOptRealThreshold p lam⌉₊} : Set ℕ), 1 ≤ tauStar ∧
      IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsReactivePolicy (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 quadraticStalenessCost p
        (thresholdPolicy tauStar) (thresholdAvgCostFormula quadraticStalenessCost p lam tauStar) ∧
      ∀ (π : Policy) (c : ℝ),
        IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 quadraticStalenessCost p π c →
        thresholdAvgCostFormula quadraticStalenessCost p lam tauStar ≤ c := by
  have hreach : ∃ d : ℕ, p ≤ quadraticStalenessCost d := by
    obtain ⟨n, hn⟩ := exists_nat_ge p
    refine ⟨n + 1, ?_⟩
    rw [quadraticStalenessCost_apply]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨tauStar, hmem, htau1, hon, hthr, hcost, hopt⟩ :=
    cor_opt_threshold_overall_optimal h0 h1 quadraticStalenessCost_zero quadraticStalenessCost_mono
      hp hreach (quadraticRealCostExt_nat p lam) (quadraticOptRealThreshold_pos h0 h1 hp)
      (quadraticRealCostExt_antitoneOn h0 h1 hp) (quadraticRealCostExt_monotoneOn h0 h1 hp)
  exact ⟨tauStar, hmem, htau1, hon, isReactivePolicy_thresholdPolicy tauStar, hthr, hcost, hopt⟩

/-- Unclamped end-to-end quadratic staleness cost threshold optimality over all online policies `Π`
when `1 / 6 ≤ p`: `tauStar ∈ {⌊τ'⌋₊, ⌈τ'⌉₊}`. -/
theorem quadratic_opt_threshold_overall_of_sixth_le {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hp : 1 / 6 ≤ p) :
    ∃ tauStar ∈ ({⌊quadraticOptRealThreshold p lam⌋₊,
        ⌈quadraticOptRealThreshold p lam⌉₊} : Set ℕ), 1 ≤ tauStar ∧
      IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsReactivePolicy (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 quadraticStalenessCost p
        (thresholdPolicy tauStar) (thresholdAvgCostFormula quadraticStalenessCost p lam tauStar) ∧
      ∀ (π : Policy) (c : ℝ),
        IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 quadraticStalenessCost p π c →
        thresholdAvgCostFormula quadraticStalenessCost p lam tauStar ≤ c := by
  have hp0 : 0 ≤ p := by linarith
  have h1le := (one_le_quadraticOptRealThreshold_iff h0 h1 hp0).mpr hp
  have hmax : max 1 ⌊quadraticOptRealThreshold p lam⌋₊ = ⌊quadraticOptRealThreshold p lam⌋₊ :=
    max_eq_right (Nat.floor_pos.mpr h1le)
  simpa [hmax] using quadratic_opt_threshold_overall h0 h1 hp0

/-- Small-$p$ counterexamples for quadratic staleness cost: at `(p, λ) = (1/12, 1/2)`,
`τ' ∈ (1/2, 1)` has `⌊τ'⌋₊ = 0` while `max 1 ⌊τ'⌋₊ = ⌈τ'⌉₊ = 1` is uniquely optimal; at
`(p, λ) = (1/24, 1/2)`, `quadraticCubicPoly` also has a spurious root in `(0, 1/2)`. -/
theorem counterexample_quadratic_small_p :
    (1 / 2 < quadraticOptRealThreshold (1 / 12) (1 / 2) ∧
      quadraticOptRealThreshold (1 / 12) (1 / 2) < 1 ∧
      ⌊quadraticOptRealThreshold (1 / 12) (1 / 2)⌋₊ = 0 ∧
      max 1 ⌊quadraticOptRealThreshold (1 / 12) (1 / 2)⌋₊ = 1 ∧
      ⌈quadraticOptRealThreshold (1 / 12) (1 / 2)⌉₊ = 1 ∧
      ∀ tau ≥ 2,
        thresholdAvgCostFormula quadraticStalenessCost (1 / 12) (1 / 2) 1 <
          thresholdAvgCostFormula quadraticStalenessCost (1 / 12) (1 / 2) tau) ∧
    (∃ r ∈ Set.Ioo (0 : ℝ) (1 / 2), quadraticCubicPoly (1 / 24) (1 / 2) r = 0) := by
  refine ⟨?_, ?_⟩
  · have htau1 : 1 / 2 < quadraticOptRealThreshold (1 / 12) (1 / 2) :=
      (quadraticOptRealThreshold_spec (by norm_num) (by norm_num) (by norm_num)).1
    have htau_lt1 : quadraticOptRealThreshold (1 / 12) (1 / 2) < 1 := by
      by_contra hge1
      push Not at hge1
      have hp6 := (one_le_quadraticOptRealThreshold_iff (p := 1 / 12) (lam := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)).1 hge1
      norm_num at hp6
    have hfl0 : ⌊quadraticOptRealThreshold (1 / 12) (1 / 2)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr htau_lt1
    have hce1 : ⌈quadraticOptRealThreshold (1 / 12) (1 / 2)⌉₊ = 1 :=
      (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by linarith, by simpa using htau_lt1.le⟩
    refine ⟨htau1, htau_lt1, hfl0, by rw [hfl0]; simp, hce1, ?_⟩
    intro tau htau
    have hdiff : 0 < thresholdCostDiffNum quadraticStalenessCost (1 / 12) (1 / 2) 1 := by
      rw [thresholdCostDiffNum_def]
      norm_num
    exact thresholdAvgCostFormula_strictMonoOn_of_diff_pos (by norm_num)
      quadraticStalenessCost_mono le_rfl hdiff 1 tau le_rfl htau
  · have h0 : quadraticCubicPoly (1 / 24) (1 / 2) 0 = 1 / 4 := by
      rw [quadraticCubicPoly_def]; norm_num
    have hhalf : quadraticCubicPoly (1 / 24) (1 / 2) (1 / 2) = -5 / 8 := by
      rw [quadraticCubicPoly_def]; norm_num
    have hmem0 : (0 : ℝ) ∈ Set.Icc (quadraticCubicPoly (1 / 24) (1 / 2) (1 / 2))
        (quadraticCubicPoly (1 / 24) (1 / 2) 0) := by
      rw [h0, hhalf]
      norm_num
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (continuous_quadraticCubicPoly (1 / 24) (1 / 2)).continuousOn hmem0
    have hr_ne0 : r ≠ 0 := fun h ↦ by rw [h, h0] at hr0; norm_num at hr0
    have hr_ne_half : r ≠ 1 / 2 := fun h ↦ by rw [h, hhalf] at hr0; norm_num at hr0
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 hr_ne0.symm, lt_of_le_of_ne hr.2 hr_ne_half⟩, hr0⟩

end Papers.arxiv_2204_14123
