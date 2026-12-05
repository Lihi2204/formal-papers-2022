module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.BoundedOutputOscillatorConvergence

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounded Output Oscillator Counterexample & Global AOS (`arXiv:2204.07766v1`, Sec. 6 & App. C.3)

This module formalizes the counterexample to un-repaired Part 3 of Theorem 3
under the corrected Eq. (15) dynamics, full-state target-manifold global asymptotic orbital
stability, and global shape-space attractivity with matched-phase orbital stability under standard
Lean axioms.

## Main declarations

* `bmdvo_unrepaired_part3_counterexample`: explicit $\mathcal{C}^3$ periodic counterexample
  satisfying A3.1–A3.3 where $\gamma$-independent shape-space orbital stability fails.
* `bmdvo_targetManifold_aos`: global asymptotic orbital stability of the target graph manifold
  $\varphi \mapsto (\boldsymbol{x}^*(\varphi), \varphi)$ in $\mathbb{R}^{2n+1}$ for all
  $\gamma \ge 0$.
* `bmdvo_shape_attractivity_and_matched_os`: global shape-space attractivity and matched-phase
  shape-space orbital stability for all $\gamma \ge 0$.

## Source correspondence

* Section 6, Theorem 3
  ( Part 3) & Appendix C.3.

## Formalization Notes

See `README.md#formalization-notes` (Erratum 1 for BMDVO) for
`bmdvo_unrepaired_part3_counterexample`.
-/

public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

section BoundedOutputGlobalAOSHelpers

private lemma one_sub_tanh_sq_pos_gaos (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  nlinarith

private lemma stateShape_sub_gaos {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    stateShape (z₁ - z₂) = stateShape z₁ - stateShape z₂ :=
  stateShapeCLM.map_sub z₁ z₂

private lemma statePhase_sub_gaos {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    statePhase (z₁ - z₂) = statePhase z₁ - statePhase z₂ :=
  statePhaseCLM.map_sub z₁ z₂

private lemma diag_pos_of_posDef_gaos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (i : Fin n) : 0 < A i i := by
  let e : Fin n → ℝ := Pi.single i 1
  have he : e ≠ 0 := by
    intro h0
    have h1 : e i = 0 := congrFun h0 i
    simp [e] at h1
  have hpos := hA.dotProduct_mulVec_pos he
  have hval : star e ⬝ᵥ A.mulVec e = A i i := by
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  rwa [hval] at hpos

private lemma inv_eq_diagonal_of_isDiag_gaos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hB_diag : B.IsDiag) :
    B⁻¹ = Matrix.diagonal (fun i ↦ (B i i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hB_eq : B = Matrix.diagonal (fun i ↦ B i i) := hB_diag.diagonal_diag.symm
  conv_lhs => rw [hB_eq]
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(diag_pos_of_posDef_gaos hB i).ne']
  · simp [hij]

private lemma abs_tanh_le_abs_gaos (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have hb : ∀ r : ℝ, ‖1 - Real.tanh r ^ 2‖ ≤ 1 := fun r ↦ by
    rw [Real.norm_of_nonneg (one_sub_tanh_sq_pos_gaos r).le]
    linarith [sq_nonneg (Real.tanh r)]
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (x := (0 : ℝ)) (y := x)
    (fun r _ ↦ ((Real.hasDerivAt_tanh r).congr_deriv
      (Real.one_sub_tanh_sq r).symm).hasDerivWithinAt)
    (fun r _ ↦ hb r) (trivial : (0 : ℝ) ∈ Set.univ) (trivial : x ∈ Set.univ)
  simpa [Real.tanh_zero, Real.norm_eq_abs] using hmv

private lemma abs_le_of_hasDerivWithinAt_right_le_gaos {g g' : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hbd : ∀ s ∈ Ico a b, g' s ≤ C) :
    g b - g a ≤ C * (b - a) := by
  let h : ℝ → ℝ := fun s ↦ g s - C * s
  have hh_cont : ContinuousOn h (Icc a b) :=
    hcont.sub (continuousOn_const.mul continuousOn_id)
  have hh_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt h (g' s - C) (Ici s) s := fun s hs ↦
    ((hderiv s hs).sub (((hasDerivAt_id s).const_mul C).hasDerivWithinAt)).congr_deriv
      (by simp)
  have hh_le : ∀ s ∈ Ico a b, g' s - C ≤ -(0 : ℝ) * h s := fun s hs ↦ by
    rw [neg_zero, zero_mul]
    linarith [hbd s hs]
  have hres := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    hh_cont hh_deriv hh_le ⟨hab, le_rfl⟩
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, h] at hres
  linarith

private lemma abs_sub_le_of_abs_hasDerivWithinAt_right_le_gaos {g g' : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hbd : ∀ s ∈ Ico a b, |g' s| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have hup := abs_le_of_hasDerivWithinAt_right_le_gaos hab hcont hderiv
    fun s hs ↦ (abs_le.mp (hbd s hs)).2
  have hlo := abs_le_of_hasDerivWithinAt_right_le_gaos (g := fun s ↦ -g s)
    (g' := fun s ↦ -g' s) hab hcont.neg (fun s hs ↦ (hderiv s hs).neg)
    fun s hs ↦ by linarith [(abs_le.mp (hbd s hs)).1]
  exact abs_le.mpr ⟨by linarith, hup⟩

private def gPosQuartic0_gaos (u : ℝ) : ℝ := (max 0 u) ^ 4
private def gPosQuartic1_gaos (u : ℝ) : ℝ := 4 * (max 0 u) ^ 3
private def gPosQuartic2_gaos (u : ℝ) : ℝ := 12 * (max 0 u) ^ 2
private def gPosQuartic3_gaos (u : ℝ) : ℝ := 24 * max 0 u

private lemma hasDerivAt_gPosQuartic0_gaos (u : ℝ) :
    HasDerivAt gPosQuartic0_gaos (gPosQuartic1_gaos u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hzero : gPosQuartic1_gaos u = 0 := by simp [gPosQuartic1_gaos, max_eq_left hu.le]
    rw [hzero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x hx
    simp [gPosQuartic0_gaos, max_eq_left (le_of_lt hx)]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min c 1 by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh_c : |h| < c := lt_of_lt_of_le hh (min_le_left _ _)
    have hh_1 : |h| < 1 := lt_of_lt_of_le hh (min_le_right _ _)
    have hmax : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hmax_nn : 0 ≤ max 0 h := le_max_left 0 h
    rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [gPosQuartic0_gaos, gPosQuartic1_gaos, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, smul_zero, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    have hpow4 : max 0 h ^ 4 ≤ |h| ^ 4 := pow_le_pow_left₀ hmax_nn hmax 4
    have hpow3 : |h| ^ 3 ≤ |h| := by
      calc |h| ^ 3 = |h| * |h| * |h| := by ring
        _ ≤ 1 * 1 * |h| := by gcongr
        _ = |h| := by ring
    calc max 0 h ^ 4 ≤ |h| ^ 4 := hpow4
      _ = |h| ^ 3 * |h| := by ring
      _ ≤ |h| * |h| := mul_le_mul_of_nonneg_right hpow3 (abs_nonneg h)
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh_c.le (abs_nonneg h)
  · have heq_val : gPosQuartic1_gaos u = 4 * u ^ 3 := by
      simp [gPosQuartic1_gaos, max_eq_right hu.le]
    rw [heq_val]
    refine ((hasDerivAt_pow 4 u).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [gPosQuartic0_gaos, max_eq_right (le_of_lt hx)]

private lemma hasDerivAt_gPosQuartic1_gaos (u : ℝ) :
    HasDerivAt gPosQuartic1_gaos (gPosQuartic2_gaos u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hzero : gPosQuartic2_gaos u = 0 := by simp [gPosQuartic2_gaos, max_eq_left hu.le]
    rw [hzero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x hx
    simp [gPosQuartic1_gaos, max_eq_left (le_of_lt hx)]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min (c / 4) 1 by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh_c : |h| < c / 4 := lt_of_lt_of_le hh (min_le_left _ _)
    have hh_1 : |h| < 1 := lt_of_lt_of_le hh (min_le_right _ _)
    have hmax : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hmax_nn : 0 ≤ max 0 h := le_max_left 0 h
    rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [gPosQuartic1_gaos, gPosQuartic2_gaos, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, smul_zero, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    have hpow3 : max 0 h ^ 3 ≤ |h| ^ 3 := pow_le_pow_left₀ hmax_nn hmax 3
    have hpow2 : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
    calc 4 * max 0 h ^ 3 ≤ 4 * |h| ^ 3 := by gcongr
      _ = 4 * |h| ^ 2 * |h| := by ring
      _ ≤ 4 * |h| * |h| := mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg h)
      _ ≤ 4 * (c / 4) * |h| := mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg h)
      _ = c * |h| := by ring
  · have heq_val : gPosQuartic2_gaos u = 12 * u ^ 2 := by
      simp [gPosQuartic2_gaos, max_eq_right hu.le]
    rw [heq_val]
    refine (((hasDerivAt_pow 3 u).const_mul 4).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [gPosQuartic1_gaos, max_eq_right (le_of_lt hx)]

private lemma hasDerivAt_gPosQuartic2_gaos (u : ℝ) :
    HasDerivAt gPosQuartic2_gaos (gPosQuartic3_gaos u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hzero : gPosQuartic3_gaos u = 0 := by simp [gPosQuartic3_gaos, max_eq_left hu.le]
    rw [hzero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x hx
    simp [gPosQuartic2_gaos, max_eq_left (le_of_lt hx)]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < c / 12 by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmax : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hmax_nn : 0 ≤ max 0 h := le_max_left 0 h
    rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [gPosQuartic2_gaos, gPosQuartic3_gaos, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, smul_zero, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    have hpow2 : max 0 h ^ 2 ≤ |h| ^ 2 := pow_le_pow_left₀ hmax_nn hmax 2
    calc 12 * max 0 h ^ 2 ≤ 12 * |h| ^ 2 := by gcongr
      _ = 12 * |h| * |h| := by ring
      _ ≤ 12 * (c / 12) * |h| := mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg h)
      _ = c * |h| := by ring
  · have heq_val : gPosQuartic3_gaos u = 24 * u := by
      simp [gPosQuartic3_gaos, max_eq_right hu.le]
    rw [heq_val]
    refine (((hasDerivAt_pow 2 u).const_mul 12).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [gPosQuartic2_gaos, max_eq_right (le_of_lt hx)]

private lemma contDiff_gPosQuartic0_gaos : ContDiff ℝ 3 gPosQuartic0_gaos := by
  have hc3 : Continuous gPosQuartic3_gaos :=
    continuous_const.mul (continuous_const.max continuous_id)
  have hd2 : ContDiff ℝ 1 gPosQuartic2_gaos :=
    (contDiff_succ_iff_deriv (n := 0)).mpr
      ⟨fun u ↦ (hasDerivAt_gPosQuartic2_gaos u).differentiableAt,
        fun h0 ↦ absurd h0 (by decide),
        by convert contDiff_zero.mpr hc3; ext u; exact (hasDerivAt_gPosQuartic2_gaos u).deriv⟩
  have hd1 : ContDiff ℝ 2 gPosQuartic1_gaos :=
    (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun u ↦ (hasDerivAt_gPosQuartic1_gaos u).differentiableAt,
        fun h0 ↦ absurd h0 (by decide),
        by convert hd2; ext u; exact (hasDerivAt_gPosQuartic1_gaos u).deriv⟩
  exact (contDiff_succ_iff_deriv (n := 2)).mpr
    ⟨fun u ↦ (hasDerivAt_gPosQuartic0_gaos u).differentiableAt,
      fun h0 ↦ absurd h0 (by decide),
      by convert hd1; ext u; exact (hasDerivAt_gPosQuartic0_gaos u).deriv⟩

private lemma tanh_gt_of_exp_two_mul_gt_gaos {x r : ℝ} (hr1 : r < 1)
    (hexp : (1 + r) / (1 - r) < Real.exp (2 * x)) :
    r < Real.tanh x := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_neg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hexp_sq : Real.exp x ^ 2 = Real.exp (2 * x) := by
    rw [sq, ← Real.exp_add, two_mul]
  have hcosh_pos : 0 < (Real.exp x + (Real.exp x)⁻¹) / 2 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp_neg,
    lt_div_iff₀ hcosh_pos]
  have hnum : (1 - r) * Real.exp (2 * x) > 1 + r := by
    rwa [div_lt_iff₀ (sub_pos.mpr hr1), mul_comm] at hexp
  have hmul : (Real.exp x - (Real.exp x)⁻¹) / 2 - r * ((Real.exp x + (Real.exp x)⁻¹) / 2) =
      ((1 - r) * Real.exp (2 * x) - (1 + r)) / (2 * Real.exp x) := by
    rw [← hexp_sq]
    field_simp [hexp_pos.ne']
    ring
  linarith [show 0 < ((1 - r) * Real.exp (2 * x) - (1 + r)) / (2 * Real.exp x) from
    div_pos (sub_pos.mpr hnum) (by positivity)]

private lemma tanh_one_div_forty_gt_gaos : (1 / 50 : ℝ) < Real.tanh (1 / 40) := by
  refine tanh_gt_of_exp_two_mul_gt_gaos (by norm_num) ?_
  have hexp := Real.add_one_lt_exp (show (2 * (1 / 40 : ℝ)) ≠ 0 by norm_num)
  linarith

private lemma tanh_three_fifths_gt_gaos : (51 / 100 : ℝ) < Real.tanh (3 / 5) := by
  refine tanh_gt_of_exp_two_mul_gt_gaos (by norm_num) ?_
  have hsum := Real.sum_le_exp_of_nonneg (x := (6 / 5 : ℝ)) (by norm_num) 4
  have hval : (∑ i ∈ Finset.range 4, (6 / 5 : ℝ) ^ i / ↑i.factorial) = 401 / 125 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hval] at hsum
  have hexp_eq : (2 : ℝ) * (3 / 5) = 6 / 5 := by norm_num
  rw [hexp_eq]
  linarith

end BoundedOutputGlobalAOSHelpers

section Erratum1BMDVOCounterexample

/-- Counterexample to un-repaired Part 3 of Theorem 3:
for $n = 1$, $y_{\min} = -1$, $y_{\max} = 1$, $\delta_{\dot{y}} = 100$, $B = 100$, $K = 100$,
$D = 101$, and the $2\pi$-periodic non-constant $\mathcal{C}^3$ trajectory
$f(\varphi) = \frac{1}{2}(\max(0, \sin \varphi))^4 e_0$ satisfying Assumptions A3.1–A3.3
(including strict Eq. (17)), starting on the shape-space limit cycle
$\boldsymbol{x}(0) = \boldsymbol{x}^*(\pi/2)$ with phase $\varphi(0) = 3\pi/2$ yields
$\mathrm{dist}(\boldsymbol{x}(10^{-3}), \mathcal{P}_{\boldsymbol{f}}) \ge 3 \cdot 10^{-3} > 0$
for every $\gamma \ge 0$. -/
theorem bmdvo_unrepaired_part3_counterexample :
    ∃ (B K D : Matrix (Fin 1) (Fin 1) ℝ) (yMin yMax dyMax : EuclideanSpace ℝ (Fin 1))
      (f : ℝ → EuclideanSpace ℝ (Fin 1)) (T : ℝ)
      (z₀ : EuclideanSpace ℝ (Fin (2 * 1 + 1))) (tStar ε : ℝ),
      B.PosDef ∧ K.PosDef ∧ D.PosDef ∧ B.IsDiag ∧ K.IsDiag ∧ D.IsDiag ∧
      (K * B⁻¹ * D - B).PosDef ∧
      (∀ i, yMin i < yMax i) ∧ (∀ i, 0 < dyMax i) ∧
      ContDiff ℝ 3 f ∧ IsSmallestPeriod f T ∧
      (∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i) ∧
      (∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
        bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
          |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) ∧
      orbitDist (stateShape z₀) (bmdvoTarget yMin yMax dyMax f) = 0 ∧
      0 ≤ tStar ∧ 0 < ε ∧
      ∀ γ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * 1 + 1)),
        IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z 0 →
        z 0 = z₀ →
          ε ≤ orbitDist (stateShape (z tStar)) (bmdvoTarget yMin yMax dyMax f) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let B : Matrix (Fin 1) (Fin 1) ℝ := (100 : ℝ) • 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := (100 : ℝ) • 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := (101 : ℝ) • 1
  let yMin : EuclideanSpace ℝ (Fin 1) := -e₀
  let yMax : EuclideanSpace ℝ (Fin 1) := e₀
  let dyMax : EuclideanSpace ℝ (Fin 1) := (100 : ℝ) • e₀
  let f : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun φ ↦ ((1 / 2 : ℝ) * gPosQuartic0_gaos (Real.sin φ)) • e₀
  let T : ℝ := 2 * Real.pi
  let z₀ : EuclideanSpace ℝ (Fin (2 * 1 + 1)) :=
    mkState (bmdvoTarget yMin yMax dyMax f (Real.pi / 2)) (3 * Real.pi / 2)
  let tStar : ℝ := 1 / 1000
  let ε : ℝ := 3 / 1000
  have hB : B.PosDef := by
    rw [show B = diagVec ((100 : ℝ) • e₀) from by
      ext i j; fin_cases i; fin_cases j; simp [B, e₀]]
    exact diagVec_posDef fun _ ↦ by simp [e₀]
  have hK : K.PosDef := hB
  have hD : D.PosDef := by
    rw [show D = diagVec ((101 : ℝ) • e₀) from by
      ext i j; fin_cases i; fin_cases j; simp [D, e₀]]
    exact diagVec_posDef fun _ ↦ by simp [e₀]
  have hB_diag : B.IsDiag := fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij
  have hK_diag : K.IsDiag := hB_diag
  have hD_diag : D.IsDiag := fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij
  have hBinv : B⁻¹ = (1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [inv_eq_diagonal_of_isDiag_gaos hB hB_diag]
    ext i j; fin_cases i; fin_cases j; simp [B]
  have hSchur_eq : K * B⁻¹ * D - B = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hBinv]
    ext i j; fin_cases i; fin_cases j
    simp [K, D, B]; norm_num
  have hSchur : (K * B⁻¹ * D - B).PosDef := by
    rw [hSchur_eq, show (1 : Matrix (Fin 1) (Fin 1) ℝ) = diagVec e₀ from by
      ext i j; fin_cases i; fin_cases j; simp [e₀]]
    exact diagVec_posDef fun _ ↦ zero_lt_one
  have hy : ∀ i, yMin i < yMax i := fun i ↦ by fin_cases i; simp [yMin, yMax, e₀]
  have hdy : ∀ i, 0 < dyMax i := fun i ↦ by fin_cases i; simp [dyMax, e₀]
  have hf_smooth : ContDiff ℝ 3 f :=
    (contDiff_const.mul (contDiff_gPosQuartic0_gaos.comp Real.contDiff_sin)).smul contDiff_const
  have hf_per : Function.Periodic f T := fun φ ↦ by
    dsimp [f, T]; rw [Real.sin_add_two_pi]
  have hf_min : IsSmallestPeriod f T := by
    refine ⟨Real.two_pi_pos, hf_per, fun p hp hfp ↦ ?_⟩
    have hval : f (Real.pi / 2 + p) = f (Real.pi / 2) := hfp (Real.pi / 2)
    have hcoord :
        gPosQuartic0_gaos (Real.sin (Real.pi / 2 + p)) =
          gPosQuartic0_gaos (Real.sin (Real.pi / 2)) := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hval
      simp only [f, e₀, PiLp.smul_apply, smul_eq_mul, mul_one] at h0
      linarith
    rw [Real.sin_pi_div_two] at hcoord
    have h1 : gPosQuartic0_gaos (Real.sin (Real.pi / 2 + p)) = 1 := by
      simpa [gPosQuartic0_gaos] using hcoord
    have hsin_ge : 0 ≤ Real.sin (Real.pi / 2 + p) := by
      by_contra hneg
      rw [not_le] at hneg
      simp [gPosQuartic0_gaos, max_eq_left hneg.le] at h1
    have hpow : Real.sin (Real.pi / 2 + p) ^ 4 = 1 := by
      simpa [gPosQuartic0_gaos, max_eq_right hsin_ge] using h1
    have hsin_eq : Real.sin (Real.pi / 2 + p) = 1 := by
      have hprod : (Real.sin (Real.pi / 2 + p) - 1) *
          ((Real.sin (Real.pi / 2 + p) + 1) * (Real.sin (Real.pi / 2 + p) ^ 2 + 1)) = 0 := by
        linarith
      rcases mul_eq_zero.mp hprod with h0 | h0
      · linarith
      · rcases mul_eq_zero.mp h0 with h1' | h1'
        · linarith
        · nlinarith [sq_nonneg (Real.sin (Real.pi / 2 + p))]
    by_contra hlt
    rw [not_le] at hlt
    rw [add_comm (Real.pi / 2) p, Real.sin_add_pi_div_two] at hsin_eq
    rcases le_total p Real.pi with hp_le | hp_ge
    · have hlt1 := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hp.le, hp_le⟩ hp
      rw [Real.cos_zero, hsin_eq] at hlt1
      exact lt_irrefl 1 hlt1
    · have hlt1 := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
        ⟨by linarith, by linarith⟩ (by linarith : 0 < 2 * Real.pi - p)
      rw [Real.cos_zero, Real.cos_two_pi_sub, hsin_eq] at hlt1
      exact lt_irrefl 1 hlt1
  have hderiv_f : ∀ φ : ℝ,
      deriv f φ = ((1 / 2 : ℝ) * gPosQuartic1_gaos (Real.sin φ) * Real.cos φ) • e₀ := fun φ ↦ by
    have hd : HasDerivAt f
        (((1 / 2 : ℝ) * (gPosQuartic1_gaos (Real.sin φ) * Real.cos φ)) • e₀) φ :=
      ((((hasDerivAt_gPosQuartic0_gaos (Real.sin φ)).comp φ
        (Real.hasDerivAt_sin φ)).const_mul (1 / 2 : ℝ))).smul_const e₀
    simpa only [mul_assoc] using hd.deriv
  have hf_val_bd : ∀ φ : ℝ, 0 ≤ f φ 0 ∧ f φ 0 ≤ 1 / 2 := fun φ ↦ by
    have hs := (abs_le.mp (Real.abs_sin_le_one φ)).2
    have hmax_nn : 0 ≤ max 0 (Real.sin φ) := le_max_left 0 _
    have hmax_le : max 0 (Real.sin φ) ≤ 1 := max_le zero_le_one hs
    have hpow : max 0 (Real.sin φ) ^ 4 ≤ 1 := by
      simpa using pow_le_pow_left₀ hmax_nn hmax_le 4
    simp only [f, e₀, PiLp.smul_apply, smul_eq_mul, mul_one, gPosQuartic0_gaos]
    exact ⟨by positivity, by linarith⟩
  have hderiv_bd : ∀ φ : ℝ, |deriv f φ 0| ≤ 2 := fun φ ↦ by
    have hs := (abs_le.mp (Real.abs_sin_le_one φ)).2
    have hmax_nn : 0 ≤ max 0 (Real.sin φ) := le_max_left 0 _
    have hmax_le : max 0 (Real.sin φ) ≤ 1 := max_le zero_le_one hs
    have hpow : max 0 (Real.sin φ) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ hmax_nn hmax_le 3
    have hcos := Real.abs_cos_le_one φ
    rw [hderiv_f φ]
    simp only [e₀, PiLp.smul_apply, smul_eq_mul, mul_one, gPosQuartic1_gaos, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (by positivity)]
    have h1 : 1 / 2 * (4 * max 0 (Real.sin φ) ^ 3) * |Real.cos φ| ≤ 1 / 2 * (4 * 1) * 1 := by
      gcongr
    linarith
  have hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i := fun φ _ i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨h0, h1⟩ := hf_val_bd φ
    simp only [yMin, yMax, e₀, PiLp.neg_apply]
    exact ⟨by linarith, by linarith⟩
  have hδ0 : bmdvoDeltaY yMin yMax 0 = 1 := by
    simp [bmdvoDeltaY_apply, yMin, yMax, e₀]; norm_num
  have havg0 : bmdvoYAvg yMin yMax 0 = 0 := by simp [bmdvoYAvg_apply, yMin, yMax, e₀]
  have hdy0 : dyMax 0 = 100 := by simp [dyMax, e₀]
  have hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i := by
    intro φ _ i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨h0, h1⟩ := hf_val_bd φ
    have hd := hderiv_bd φ
    rw [hδ0, havg0, hdy0]
    have hpos : 0 < 1 ^ 2 - (f φ 0 - 0) ^ 2 := by nlinarith
    rw [abs_of_pos hpos]
    nlinarith
  have hf2 : ContDiff ℝ 2 f := hf_smooth.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 Real.two_pi_pos hf_per hf_pos_bd hstrict
  have horb0 : orbitDist (stateShape z₀) (bmdvoTarget yMin yMax dyMax f) = 0 := by
    refine le_antisymm ?_ (orbitDist_nonneg _ _)
    simpa [z₀] using orbitDist_le_dist
      (bmdvoTarget yMin yMax dyMax f (Real.pi / 2)) (bmdvoTarget yMin yMax dyMax f) (Real.pi / 2)
  have hgv_bd : ∀ τ : ℝ, |bmdvoDesiredVel dyMax f τ 0| < 1 / 40 := fun τ ↦ by
    have htanh := tanh_bmdvoDesiredVel hdy hfQ τ 0
    rw [hdy0] at htanh
    have habs : |Real.tanh (bmdvoDesiredVel dyMax f τ 0)| ≤ 1 / 50 := by
      rw [htanh, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      linarith [hderiv_bd τ]
    have hlt := tanh_one_div_forty_gt_gaos
    have hlt_lo : Real.tanh (-(1 / 40 : ℝ)) < Real.tanh (bmdvoDesiredVel dyMax f τ 0) := by
      rw [Real.tanh_neg]
      linarith [(abs_le.mp habs).1]
    have hlt_hi : Real.tanh (bmdvoDesiredVel dyMax f τ 0) < Real.tanh (1 / 40 : ℝ) := by
      linarith [(abs_le.mp habs).2]
    exact abs_lt.mpr
      ⟨Real.tanh_strictMono.lt_iff_lt.mp hlt_lo, Real.tanh_strictMono.lt_iff_lt.mp hlt_hi⟩
  have hf_zero_on : ∀ φ ∈ Ioo Real.pi (2 * Real.pi), f φ = 0 := fun φ hφ ↦ by
    have hsin_neg : Real.sin φ < 0 := by
      have h1 : 0 < Real.sin (φ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
      have h2 : Real.sin φ = -Real.sin (φ - Real.pi) := by
        rw [← Real.sin_neg, neg_sub, Real.sin_pi_sub]
      linarith
    simp [f, gPosQuartic0_gaos, max_eq_left hsin_neg.le]
  have hd1_zero_on : ∀ φ ∈ Ioo Real.pi (2 * Real.pi), deriv f φ = 0 := fun φ hφ ↦
    ((hasDerivAt_const φ (0 : EuclideanSpace ℝ (Fin 1))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hφ) hf_zero_on)).deriv
  have hd2_zero_on : ∀ φ ∈ Ioo Real.pi (2 * Real.pi), deriv (deriv f) φ = 0 := fun φ hφ ↦
    ((hasDerivAt_const φ (0 : EuclideanSpace ℝ (Fin 1))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hφ) hd1_zero_on)).deriv
  have hgp_zero_on : ∀ φ ∈ Ioo Real.pi (2 * Real.pi),
      bmdvoDesiredPos yMin yMax f φ = 0 := fun φ hφ ↦ by
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [bmdvoDesiredPos_apply, hf_zero_on φ hφ, PiLp.zero_apply, havg0, hδ0]
    norm_num
  have hgv_zero_on : ∀ φ ∈ Ioo Real.pi (2 * Real.pi),
      bmdvoDesiredVel dyMax f φ = 0 := fun φ hφ ↦ by
    ext i; fin_cases i
    simp [bmdvoDesiredVel_apply, hd1_zero_on φ hφ]
  have hga_zero_on : ∀ φ ∈ Ioo Real.pi (2 * Real.pi),
      bmdvoGa dyMax f φ = 0 := fun φ hφ ↦ by
    ext i; fin_cases i
    simp [bmdvoGa_apply, hd2_zero_on φ hφ]
  have hpsi_zero_on : ∀ (s₁ : EuclideanSpace ℝ (Fin 1)) (φ : ℝ),
      φ ∈ Ioo Real.pi (2 * Real.pi) → bmdvoPsi yMin yMax dyMax f s₁ φ = 0 := fun s₁ φ hφ ↦ by
    ext i; fin_cases i
    simp [bmdvoPsi_apply, bmdvoPsiArg_apply, hd1_zero_on φ hφ]
  have hpsiPhi_zero_on : ∀ (s₁ : EuclideanSpace ℝ (Fin 1)) (φ : ℝ),
      φ ∈ Ioo Real.pi (2 * Real.pi) → bmdvoPsiPhi yMin yMax dyMax f s₁ φ = 0 := fun s₁ φ hφ ↦ by
    ext i; fin_cases i
    simp [bmdvoPsiPhi_apply, hgv_zero_on φ hφ, hga_zero_on φ hφ]
  have hpsiT_zero_on : ∀ (s₁ s₂ : EuclideanSpace ℝ (Fin 1)) (φ : ℝ),
      φ ∈ Ioo Real.pi (2 * Real.pi) →
      bmdvoPsiT yMin yMax dyMax f s₁ s₂ φ = 0 := fun s₁ s₂ φ hφ ↦ by
    ext i; fin_cases i
    simp [bmdvoPsiT_apply, hgv_zero_on φ hφ]
  have hfb_zero_on : ∀ (x : EuclideanSpace ℝ (Fin (2 * 1))) (φ : ℝ),
      φ ∈ Ioo Real.pi (2 * Real.pi) →
      bmdvoPhaseFeedback B K D yMin yMax dyMax f (mkState x φ) = 0 := fun x φ hφ ↦ by
    rw [bmdvoPhaseFeedback_def]
    simp [stateShape_mkState, statePhase_mkState, hgv_zero_on φ hφ,
      hpsiPhi_zero_on (shapeFst x) φ hφ]
  refine ⟨B, K, D, yMin, yMax, dyMax, f, T, z₀, tStar, ε,
    hB, hK, hD, hB_diag, hK_diag, hD_diag, hSchur, hy, hdy, hf_smooth, hf_min,
    hf_pos_bd, hstrict, horb0, by norm_num, by norm_num, fun γ hγ z hz hz0 ↦ ?_⟩
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hph0 : statePhase (z 0) = 3 * Real.pi / 2 := by
    rw [hz0]; simp [z₀]
  let S_ph : Set ℝ :=
    {t ∈ Icc (0 : ℝ) tStar | Real.pi / 8 ≤ |statePhase (z t) - (3 * Real.pi / 2 + t)|}
  have hS_ph_empty : S_ph = ∅ := by
    by_contra hne
    have hS_ne : S_ph.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hS_closed : IsClosed S_ph := by
      have hcont : ContinuousOn (fun t ↦ statePhase (z t) - (3 * Real.pi / 2 + t))
          (Icc 0 tStar) :=
        ((statePhaseCLM.continuous.comp_continuousOn hz.1).sub
          (continuous_const.add continuous_id).continuousOn).mono Icc_subset_Ici_self
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici.preimage continuous_abs)
    let t_inf : ℝ := sInf S_ph
    have ht_mem : t_inf ∈ S_ph := hS_closed.csInf_mem hS_ne ⟨0, fun _ h ↦ h.1.1⟩
    have ht_pos : 0 < t_inf := by
      refine lt_of_le_of_ne ht_mem.1.1 (fun h0 ↦ ?_)
      have h0' := ht_mem.2
      rw [← h0, hph0] at h0'
      simp only [add_zero, sub_self, abs_zero] at h0'
      linarith [Real.pi_pos]
    have hIco_ph : ∀ r ∈ Ico 0 t_inf, statePhase (z r) ∈ Ioo Real.pi (2 * Real.pi) := fun r hr ↦ by
      have hr_not : r ∉ S_ph := fun hS ↦ (not_le_of_gt hr.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hS)
      have hr_icc : r ∈ Icc (0 : ℝ) tStar := ⟨hr.1, hr.2.le.trans ht_mem.1.2⟩
      have hlt_pi8 : |statePhase (z r) - (3 * Real.pi / 2 + r)| < Real.pi / 8 := by
        by_contra hnot
        exact hr_not ⟨hr_icc, not_lt.mp hnot⟩
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt_pi8
      have hr_hi : r ≤ 1 / 1000 := hr_icc.2
      exact ⟨by linarith [hr.1, Real.pi_pos], by linarith [hpi2, hr_hi]⟩
    have hg_cont : ContinuousOn (fun r ↦ statePhase (z r) - (3 * Real.pi / 2 + r))
        (Icc 0 t_inf) :=
      ((statePhaseCLM.continuous.comp_continuousOn hz.1).sub
        (continuous_const.add continuous_id).continuousOn).mono Icc_subset_Ici_self
    have hg_deriv : ∀ r ∈ Ico 0 t_inf,
        HasDerivWithinAt (fun u ↦ statePhase (z u) - (3 * Real.pi / 2 + u)) 0 (Ici r) r := by
      intro r hr
      have h1 : HasDerivWithinAt (fun u ↦ statePhase (z u))
          (1 + γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f (z r)) (Ici r) r := by
        have h := statePhaseCLM.hasFDerivAt.comp_hasDerivWithinAt r
          ((hz.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1))
        simpa only [Function.comp_def, statePhaseCLM_apply, statePhase_bmdvoVectorField] using h
      have hfb_r : bmdvoPhaseFeedback B K D yMin yMax dyMax f (z r) = 0 := by
        rw [← mkState_stateShape_statePhase (z r)]
        exact hfb_zero_on (stateShape (z r)) (statePhase (z r)) (hIco_ph r hr)
      rw [hfb_r, mul_zero, add_zero] at h1
      have h2 : HasDerivWithinAt (fun u : ℝ ↦ 3 * Real.pi / 2 + u) (1 : ℝ) (Ici r) r := by
        simpa using ((hasDerivAt_id r).const_add (3 * Real.pi / 2)).hasDerivWithinAt
      exact (h1.sub h2).congr_deriv (sub_self 1)
    have hconst := constant_of_has_deriv_right_zero hg_cont hg_deriv t_inf
      (right_mem_Icc.mpr ht_pos.le)
    rw [hph0, add_zero, sub_self] at hconst
    have hbad := ht_mem.2
    rw [hconst, abs_zero] at hbad
    linarith [Real.pi_pos]
  have hph_mem : ∀ r ∈ Icc (0 : ℝ) tStar,
      statePhase (z r) ∈ Ioo Real.pi (2 * Real.pi) := fun r hr ↦ by
    have hr_not : r ∉ S_ph := by rw [hS_ph_empty]; exact notMem_empty r
    have hlt_pi8 : |statePhase (z r) - (3 * Real.pi / 2 + r)| < Real.pi / 8 := by
      by_contra hnot; exact hr_not ⟨hr, not_lt.mp hnot⟩
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt_pi8
    have hr_hi : r ≤ 1 / 1000 := hr.2
    exact ⟨by linarith [hr.1, Real.pi_pos], by linarith [hpi2, hr_hi]⟩
  let s₁ : ℝ → ℝ := fun t ↦ shapeFst (stateShape (z t)) 0
  let s₂ : ℝ → ℝ := fun t ↦ shapeSnd (stateShape (z t)) 0
  let y : ℝ → ℝ := fun t ↦ Real.tanh (s₁ t)
  have hs₁0 : s₁ 0 = Real.artanh (1 / 2) := by
    have hf_pi2 : f (Real.pi / 2) 0 = 1 / 2 := by
      simp [f, gPosQuartic0_gaos, Real.sin_pi_div_two, e₀]
    dsimp [s₁]
    rw [hz0]
    simp only [z₀, stateShape_mkState, shapeFst_bmdvoTarget]
    rw [bmdvoDesiredPos_apply, hf_pi2, havg0, hδ0]
    norm_num
  have hy0 : y 0 = 1 / 2 := by
    dsimp [y]
    rw [hs₁0, Real.tanh_artanh (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1) 1)]
  have hs₂0 : s₂ 0 = 0 := by
    have hd_pi2 : deriv f (Real.pi / 2) 0 = 0 := by
      rw [hderiv_f (Real.pi / 2), Real.cos_pi_div_two]; simp
    dsimp [s₂]
    rw [hz0]
    simp [z₀, bmdvoDesiredVel_apply, hd_pi2]
  have hs₁_cont : ContinuousOn s₁ (Icc 0 tStar) :=
    ((coordCLM 0).continuous.comp
      (shapeFstCLM.continuous.comp stateShapeCLM.continuous)).comp_continuousOn
      (hz.1.mono Icc_subset_Ici_self)
  have hs₂_cont : ContinuousOn s₂ (Icc 0 tStar) :=
    ((coordCLM 0).continuous.comp
      (shapeSndCLM.continuous.comp stateShapeCLM.continuous)).comp_continuousOn
      (hz.1.mono Icc_subset_Ici_self)
  have hy_cont : ContinuousOn y (Icc 0 tStar) :=
    Real.continuous_tanh.comp_continuousOn hs₁_cont
  have hy_deriv : ∀ r ∈ Icc (0 : ℝ) tStar,
      HasDerivWithinAt y (100 * Real.tanh (s₂ r)) (Ici r) r := fun r hr ↦ by
    have hs1_d : HasDerivWithinAt s₁
        ((1 - Real.tanh (s₁ r) ^ 2)⁻¹ * (100 * Real.tanh (s₂ r))) (Ici r) r := by
      have h := (coordCLM 0).hasFDerivAt.comp_hasDerivWithinAt r
        ((shapeFstCLM.comp stateShapeCLM).hasFDerivAt.comp_hasDerivWithinAt r
          ((hz.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1)))
      refine h.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, stateShapeCLM_apply, shapeFstCLM_apply,
        coordCLM_apply, stateShape_bmdvoVectorField, shapeFst_mkShape]
      simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.mulVec_diagonal,
        vecTanh_apply, hδ0, hdy0, one_mul]
      rfl
    refine ((Real.hasDerivAt_tanh (s₁ r)).comp_hasDerivWithinAt r hs1_d).congr_deriv ?_
    have hne : 1 - Real.tanh (s₁ r) ^ 2 ≠ 0 := (one_sub_tanh_sq_pos_gaos (s₁ r)).ne'
    rw [← Real.one_sub_tanh_sq]
    field_simp [hne]
  have hs₂_deriv : ∀ r ∈ Icc (0 : ℝ) tStar,
      HasDerivWithinAt s₂
        (-100 * s₁ r - 100 * s₂ r - 101 * Real.tanh (s₂ r) / (1 - y r ^ 2)) (Ici r) r := by
    intro r hr
    have h := (coordCLM 0).hasFDerivAt.comp_hasDerivWithinAt r
      ((shapeSndCLM.comp stateShapeCLM).hasFDerivAt.comp_hasDerivWithinAt r
        ((hz.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1)))
    refine h.congr_deriv ?_
    have hphr := hph_mem r hr
    have hgp_r := hgp_zero_on (statePhase (z r)) hphr
    have hpsi_r := hpsi_zero_on (shapeFst (stateShape (z r))) (statePhase (z r)) hphr
    have hpsiPhi_r := hpsiPhi_zero_on (shapeFst (stateShape (z r))) (statePhase (z r)) hphr
    have hpsiT_r := hpsiT_zero_on (shapeFst (stateShape (z r))) (shapeSnd (stateShape (z r)))
      (statePhase (z r)) hphr
    simp only [ContinuousLinearMap.comp_apply, stateShapeCLM_apply, shapeSndCLM_apply,
      coordCLM_apply, stateShape_bmdvoVectorField, shapeSnd_mkShape,
      hpsiPhi_r, hpsiT_r, hpsi_r, zero_add, vecTanh_zero, sub_zero]
    rw [bmdvoErr1_def, bmdvoErr2_def, hgp_r, hpsi_r, sub_zero, sub_zero]
    have he1_val : matMulVec B (shapeFst (stateShape (z r))) 0 = 100 * s₁ r := by
      simp [B, s₁, matMulVec_apply, Matrix.mulVec, dotProduct]
    have he2_val : matMulVec K (shapeSnd (stateShape (z r))) 0 = 100 * s₂ r := by
      simp [K, s₂, matMulVec_apply, Matrix.mulVec, dotProduct]
    have hflux_val : matMulVec (B⁻¹ * D *
        bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape (z r))) * diagVec dyMax)
        (vecTanh (shapeSnd (stateShape (z r)))) 0 =
        101 * Real.tanh (s₂ r) / (1 - y r ^ 2) := by
      simp only [matMulVec_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, bmdvoJacInvDiag_def, diagVec_def,
        Matrix.mul_apply, Matrix.diagonal_apply_eq, hBinv, D, hδ0, hdy0, vecTanh_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, one_mul, mul_one,
        div_eq_mul_inv, y, s₁, s₂]
      ring
    simp only [PiLp.sub_apply, PiLp.neg_apply, zero_sub]
    rw [he1_val, he2_val, hflux_val]
    ring
  let S₂ : Set ℝ := {t ∈ Icc (0 : ℝ) tStar | (1 / 10 : ℝ) ≤ |s₂ t|}
  have hS₂_empty : S₂ = ∅ := by
    by_contra hne
    have hS_ne : S₂.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hS_closed : IsClosed S₂ :=
      hs₂_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici.preimage continuous_abs)
    let t_bad : ℝ := sInf S₂
    have ht_mem : t_bad ∈ S₂ := hS_closed.csInf_mem hS_ne ⟨0, fun _ h ↦ h.1.1⟩
    have ht_pos : 0 < t_bad := by
      refine lt_of_le_of_ne ht_mem.1.1 (fun h0 ↦ ?_)
      have h0' := ht_mem.2
      rw [← h0, hs₂0, abs_zero] at h0'
      norm_num at h0'
    have hIco_s₂ : ∀ r ∈ Ico 0 t_bad, |s₂ r| < 1 / 10 := fun r hr ↦ by
      have hr_not : r ∉ S₂ := fun hS ↦ (not_le_of_gt hr.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hS)
      by_contra hnot
      exact hr_not ⟨⟨hr.1, hr.2.le.trans ht_mem.1.2⟩, not_lt.mp hnot⟩
    have hIcc_s₂ : ∀ r ∈ Icc 0 t_bad, |s₂ r| ≤ 1 / 10 := fun r hr ↦ by
      rcases hr.2.eq_or_lt with rfl | hlt
      · have hne_lt : (𝓝[<] t_bad).NeBot := inferInstance
        have hev : ∀ᶠ u in 𝓝[<] t_bad, |s₂ u| ≤ 1 / 10 := by
          filter_upwards [Ioo_mem_nhdsLT ht_pos] with u hu
          exact (hIco_s₂ u ⟨hu.1.le, hu.2⟩).le
        have htend : Tendsto (fun u ↦ |s₂ u|) (𝓝[<] t_bad) (𝓝 |s₂ t_bad|) := by
          have hc := (hs₂_cont t_bad ht_mem.1).abs.tendsto
          exact hc.mono_left (nhdsWithin_le_iff.mpr
            (mem_of_superset (Ioo_mem_nhdsLT ht_pos)
              fun u hu ↦ ⟨hu.1.le, hu.2.le.trans ht_mem.1.2⟩))
        exact isClosed_Iic.mem_of_tendsto htend hev
      · exact (hIco_s₂ r ⟨hr.1, hlt⟩).le
    have hy_band : ∀ r ∈ Icc 0 t_bad, 49 / 100 ≤ y r ∧ y r ≤ 51 / 100 := fun r hr ↦ by
      have hy_r := abs_sub_le_of_abs_hasDerivWithinAt_right_le_gaos (C := 10)
        hr.1 (hy_cont.mono fun _ hu ↦ ⟨hu.1, hu.2.trans (hr.2.trans ht_mem.1.2)⟩)
        (fun s hs ↦ hy_deriv s ⟨hs.1, hs.2.le.trans (hr.2.trans ht_mem.1.2)⟩)
        fun s hs ↦ by
          have hs_s2 : |s₂ s| ≤ 1 / 10 := hIcc_s₂ s ⟨hs.1, hs.2.le.trans hr.2⟩
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
          linarith [abs_tanh_le_abs_gaos (s₂ s)]
      have hdiff_le : |y r - 1 / 2| ≤ 1 / 100 := by
        rw [← hy0]
        calc |y r - y 0| ≤ 10 * (r - 0) := hy_r
          _ ≤ 10 * tStar := by gcongr; linarith [hr.2.trans ht_mem.1.2]
          _ = 1 / 100 := by norm_num [tStar]
      obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff_le
      exact ⟨by linarith, by linarith⟩
    have hs₂_bad := abs_sub_le_of_abs_hasDerivWithinAt_right_le_gaos (C := 85)
      ht_pos.le (hs₂_cont.mono fun _ hu ↦ ⟨hu.1, hu.2.trans ht_mem.1.2⟩)
      (fun s hs ↦ hs₂_deriv s ⟨hs.1, hs.2.le.trans ht_mem.1.2⟩)
      fun s hs ↦ by
        have hs_icc : s ∈ Icc 0 t_bad := ⟨hs.1, hs.2.le.trans le_rfl⟩
        obtain ⟨hylo, hyhi⟩ := hy_band s hs_icc
        have hs1_abs : |s₁ s| < 3 / 5 := by
          have hth_lo : Real.tanh (-(3 / 5 : ℝ)) < Real.tanh (s₁ s) := by
            rw [Real.tanh_neg]
            change -Real.tanh (3 / 5 : ℝ) < y s
            linarith [tanh_three_fifths_gt_gaos, hylo]
          have hth_hi : Real.tanh (s₁ s) < Real.tanh (3 / 5 : ℝ) := by
            change y s < Real.tanh (3 / 5 : ℝ)
            linarith [tanh_three_fifths_gt_gaos, hyhi]
          exact abs_lt.mpr
            ⟨Real.tanh_strictMono.lt_iff_lt.mp hth_lo, Real.tanh_strictMono.lt_iff_lt.mp hth_hi⟩
        have hs2_abs : |s₂ s| ≤ 1 / 10 := hIcc_s₂ s hs_icc
        have hth_abs : |Real.tanh (s₂ s)| ≤ 1 / 10 := (abs_tanh_le_abs_gaos _).trans hs2_abs
        have hden : (7 / 10 : ℝ) < 1 - y s ^ 2 := by nlinarith
        have hdiv : 101 * |Real.tanh (s₂ s)| / (1 - y s ^ 2) ≤ 101 * (1 / 10) / (7 / 10) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hden.le
        have htri : |-100 * s₁ s - 100 * s₂ s - 101 * Real.tanh (s₂ s) / (1 - y s ^ 2)| ≤
            100 * |s₁ s| + 100 * |s₂ s| + 101 * |Real.tanh (s₂ s)| / (1 - y s ^ 2) := by
          calc |-100 * s₁ s - 100 * s₂ s - 101 * Real.tanh (s₂ s) / (1 - y s ^ 2)|
              ≤ |-100 * s₁ s - 100 * s₂ s| + |101 * Real.tanh (s₂ s) / (1 - y s ^ 2)| :=
                abs_sub _ _
            _ ≤ |-100 * s₁ s| + |100 * s₂ s| + |101 * Real.tanh (s₂ s)| / |1 - y s ^ 2| := by
                rw [abs_div]; gcongr; exact abs_sub _ _
            _ = 100 * |s₁ s| + 100 * |s₂ s| + 101 * |Real.tanh (s₂ s)| / (1 - y s ^ 2) := by
                have h1 : |-100 * s₁ s| = 100 * |s₁ s| := by
                  rw [abs_mul, abs_of_neg (by norm_num)]; ring
                have h2 : |100 * s₂ s| = 100 * |s₂ s| := by
                  rw [abs_mul, abs_of_pos (by norm_num)]
                have h3 : |101 * Real.tanh (s₂ s)| = 101 * |Real.tanh (s₂ s)| := by
                  rw [abs_mul, abs_of_pos (by norm_num)]
                have h4 : |1 - y s ^ 2| = 1 - y s ^ 2 := abs_of_pos (by linarith)
                rw [h1, h2, h3, h4]
        linarith [hs1_abs, hs2_abs, hdiv]
    rw [hs₂0, sub_zero] at hs₂_bad
    have hlt_bad : |s₂ t_bad| ≤ 17 / 200 := by
      calc |s₂ t_bad| ≤ 85 * (t_bad - 0) := hs₂_bad
        _ ≤ 85 * tStar := by gcongr; linarith [ht_mem.1.2]
        _ = 17 / 200 := by norm_num [tStar]
    linarith [ht_mem.2]
  have hs₂_lt : ∀ r ∈ Icc 0 tStar, |s₂ r| ≤ 1 / 10 := fun r hr ↦ by
    have hr_not : r ∉ S₂ := by rw [hS₂_empty]; exact notMem_empty r
    by_contra hnot
    exact hr_not ⟨hr, (lt_of_not_ge hnot).le⟩
  have hy_band_all : ∀ r ∈ Icc 0 tStar, 49 / 100 ≤ y r ∧ y r ≤ 51 / 100 := fun r hr ↦ by
    have hy_r := abs_sub_le_of_abs_hasDerivWithinAt_right_le_gaos (C := 10)
      hr.1 (hy_cont.mono fun _ hu ↦ ⟨hu.1, hu.2.trans hr.2⟩)
      (fun s hs ↦ hy_deriv s ⟨hs.1, hs.2.le.trans hr.2⟩)
      fun s hs ↦ by
        have hs_s2 : |s₂ s| ≤ 1 / 10 := hs₂_lt s ⟨hs.1, hs.2.le.trans hr.2⟩
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
        linarith [abs_tanh_le_abs_gaos (s₂ s)]
    have hdiff_le : |y r - 1 / 2| ≤ 1 / 100 := by
      rw [← hy0]
      calc |y r - y 0| ≤ 10 * (r - 0) := hy_r
        _ ≤ 10 * tStar := by gcongr; linarith [hr.2]
        _ = 1 / 100 := by norm_num [tStar]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff_le
    exact ⟨by linarith, by linarith⟩
  have hs₂_tight : ∀ r ∈ Icc 0 tStar, |s₂ r| ≤ 17 / 200 := fun r hr ↦ by
    have hs₂_r := abs_sub_le_of_abs_hasDerivWithinAt_right_le_gaos (C := 85)
      hr.1 (hs₂_cont.mono fun _ hu ↦ ⟨hu.1, hu.2.trans hr.2⟩)
      (fun s hs ↦ hs₂_deriv s ⟨hs.1, hs.2.le.trans hr.2⟩)
      fun s hs ↦ by
        have hs_icc : s ∈ Icc 0 tStar := ⟨hs.1, hs.2.le.trans hr.2⟩
        obtain ⟨hylo, hyhi⟩ := hy_band_all s hs_icc
        have hs1_abs : |s₁ s| < 3 / 5 := by
          have hth_lo : Real.tanh (-(3 / 5 : ℝ)) < Real.tanh (s₁ s) := by
            rw [Real.tanh_neg]
            change -Real.tanh (3 / 5 : ℝ) < y s
            linarith [tanh_three_fifths_gt_gaos, hylo]
          have hth_hi : Real.tanh (s₁ s) < Real.tanh (3 / 5 : ℝ) := by
            change y s < Real.tanh (3 / 5 : ℝ)
            linarith [tanh_three_fifths_gt_gaos, hyhi]
          exact abs_lt.mpr
            ⟨Real.tanh_strictMono.lt_iff_lt.mp hth_lo, Real.tanh_strictMono.lt_iff_lt.mp hth_hi⟩
        have hs2_abs : |s₂ s| ≤ 1 / 10 := hs₂_lt s hs_icc
        have hth_abs : |Real.tanh (s₂ s)| ≤ 1 / 10 := (abs_tanh_le_abs_gaos _).trans hs2_abs
        have hden : (7 / 10 : ℝ) < 1 - y s ^ 2 := by nlinarith
        have hdiv : 101 * |Real.tanh (s₂ s)| / (1 - y s ^ 2) ≤ 101 * (1 / 10) / (7 / 10) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hden.le
        have htri : |-100 * s₁ s - 100 * s₂ s - 101 * Real.tanh (s₂ s) / (1 - y s ^ 2)| ≤
            100 * |s₁ s| + 100 * |s₂ s| + 101 * |Real.tanh (s₂ s)| / (1 - y s ^ 2) := by
          calc |-100 * s₁ s - 100 * s₂ s - 101 * Real.tanh (s₂ s) / (1 - y s ^ 2)|
              ≤ |-100 * s₁ s - 100 * s₂ s| + |101 * Real.tanh (s₂ s) / (1 - y s ^ 2)| :=
                abs_sub _ _
            _ ≤ |-100 * s₁ s| + |100 * s₂ s| + |101 * Real.tanh (s₂ s)| / |1 - y s ^ 2| := by
                rw [abs_div]; gcongr; exact abs_sub _ _
            _ = 100 * |s₁ s| + 100 * |s₂ s| + 101 * |Real.tanh (s₂ s)| / (1 - y s ^ 2) := by
                have h1 : |-100 * s₁ s| = 100 * |s₁ s| := by
                  rw [abs_mul, abs_of_neg (by norm_num)]; ring
                have h2 : |100 * s₂ s| = 100 * |s₂ s| := by
                  rw [abs_mul, abs_of_pos (by norm_num)]
                have h3 : |101 * Real.tanh (s₂ s)| = 101 * |Real.tanh (s₂ s)| := by
                  rw [abs_mul, abs_of_pos (by norm_num)]
                have h4 : |1 - y s ^ 2| = 1 - y s ^ 2 := abs_of_pos (by linarith)
                rw [h1, h2, h3, h4]
        linarith [hs1_abs, hs2_abs, hdiv]
    rw [hs₂0, sub_zero] at hs₂_r
    calc |s₂ r| ≤ 85 * (r - 0) := hs₂_r
      _ ≤ 85 * tStar := by gcongr; linarith [hr.2]
      _ = 17 / 200 := by norm_num [tStar]
  have hs₂_upper : s₂ tStar ≤ -(28 / 1000 : ℝ) := by
    have hdec := abs_le_of_hasDerivWithinAt_right_le_gaos (C := -28)
      (by norm_num [tStar] : (0 : ℝ) ≤ tStar) hs₂_cont
      (fun r hr ↦ hs₂_deriv r (Ico_subset_Icc_self hr))
      fun r hr ↦ by
        have hr_icc := Ico_subset_Icc_self hr
        obtain ⟨hylo, hyhi⟩ := hy_band_all r hr_icc
        have hs1_ge : 49 / 100 ≤ s₁ r := by
          have hs1_nn : 0 ≤ s₁ r := by
            have hth : Real.tanh 0 ≤ Real.tanh (s₁ r) := by
              rw [Real.tanh_zero]
              change 0 ≤ y r
              linarith
            exact Real.tanh_strictMono.le_iff_le.mp hth
          have hy_le : y r ≤ s₁ r := by
            dsimp [y]
            have h1 := (abs_tanh_le_abs_gaos (s₁ r)).trans_eq (abs_of_nonneg hs1_nn)
            exact (le_abs_self _).trans h1
          linarith
        have hs2_bd := abs_le.mp (hs₂_tight r hr_icc)
        have hth_bd := abs_le.mp ((abs_tanh_le_abs_gaos (s₂ r)).trans (hs₂_tight r hr_icc))
        have hden : (7 / 10 : ℝ) < 1 - y r ^ 2 := by nlinarith
        have hdiv : -(101 * (Real.tanh (s₂ r)) / (1 - y r ^ 2)) ≤ 101 * (17 / 200) / (7 / 10) := by
          rw [← neg_div, div_le_iff₀ (by linarith)]
          nlinarith
        linarith
    rw [hs₂0, sub_zero, sub_zero] at hdec
    calc s₂ tStar ≤ -28 * tStar := hdec
      _ = -(28 / 1000 : ℝ) := by norm_num [tStar]
  rw [orbitDist_def]
  refine (Metric.le_infDist (Set.range_nonempty (bmdvoTarget yMin yMax dyMax f))).mpr ?_
  rintro d ⟨τ, rfl⟩
  have h1 : (stateShape (z tStar) - bmdvoTarget yMin yMax dyMax f τ) ⟨1, by decide⟩ =
      s₂ tStar - bmdvoDesiredVel dyMax f τ 0 := by
    rw [PiLp.sub_apply]
    have ha : stateShape (z tStar) ⟨1, by decide⟩ = s₂ tStar := by
      dsimp [s₂]; simp [shapeSnd_def]
    have hb : bmdvoTarget yMin yMax dyMax f τ ⟨1, by decide⟩ =
        bmdvoDesiredVel dyMax f τ 0 := by
      simp [bmdvoTarget_def, mkShape_def]
    rw [ha, hb]
  have hcomp :=
    PiLp.norm_apply_le (stateShape (z tStar) - bmdvoTarget yMin yMax dyMax f τ) ⟨1, by decide⟩
  rw [h1, Real.norm_eq_abs] at hcomp
  have hgv_τ := (abs_lt.mp (hgv_bd τ)).1
  have hle_neg : s₂ tStar - bmdvoDesiredVel dyMax f τ 0 ≤ -(3 / 1000 : ℝ) := by linarith
  have hnorm_ge : ε ≤ ‖stateShape (z tStar) - bmdvoTarget yMin yMax dyMax f τ‖ := by
    have h_abs : (3 / 1000 : ℝ) ≤ |s₂ tStar - bmdvoDesiredVel dyMax f τ 0| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    dsimp [ε]
    exact h_abs.trans hcomp
  simpa [dist_eq_norm] using hnorm_ge

end Erratum1BMDVOCounterexample

section GlobalAOSAndShapeOS

/-- Repair 1 for Part 3 of Theorem 3:
for every $\gamma \ge 0$, under Assumptions A3.1–A3.3 (strict Eq. (17)), the target graph manifold
$\varphi \mapsto (\boldsymbol{x}^*(\varphi), \varphi)$ in $\mathbb{R}^{2n+1}$ is globally
asymptotically orbitally stable (`IsGloballyAOS`). -/
theorem bmdvo_targetManifold_aos {n : ℕ}
    (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    IsGloballyAOS (bmdvoVectorField B K D γ yMin yMax dyMax f) id
      (fun φ ↦ mkState (bmdvoTarget yMin yMax dyMax f φ) φ) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  obtain ⟨L_q, hL_q_nn, hq_lip⟩ := norm_bmdvoTarget_sub_le hy hdy hf hT hf_per hfQ
  obtain ⟨m₁, m₂, hm₁, hm₂, hbdV⟩ := lyapunovV3_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag
    hSchur hy hdy hf2 hT hf_per hf_pos_bd hstrict
  constructor
  · intro ε hε t₀ _
    let C : ℝ := Real.sqrt (m₂ / m₁) * (1 + L_q) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun z hz horb t ht ↦ ?_⟩
    have horb_lt :
        Metric.infDist (z t₀)
          (Set.range (fun φ ↦ mkState (bmdvoTarget yMin yMax dyMax f φ) φ)) < ε / C := horb
    have hne :
        (Set.range (fun φ ↦ mkState (bmdvoTarget yMin yMax dyMax f φ) φ)).Nonempty :=
      Set.range_nonempty _
    obtain ⟨w₀, hw₀_mem, hw₀_dist⟩ := (Metric.infDist_lt_iff hne).mp horb_lt
    obtain ⟨τ, rfl⟩ := hw₀_mem
    have hph_lt : |statePhase (z t₀) - τ| < ε / C := by
      have hcoord :
          |statePhase (z t₀) - τ| ≤ ‖z t₀ - mkState (bmdvoTarget yMin yMax dyMax f τ) τ‖ := by
        rw [← Real.norm_eq_abs]
        have hsub : statePhase (z t₀) - τ =
            (z t₀ - mkState (bmdvoTarget yMin yMax dyMax f τ) τ) ⟨2 * n, by omega⟩ := by
          simp [statePhase_def, mkState_def]
        rw [hsub]
        exact PiLp.norm_apply_le _ _
      exact hcoord.trans_lt (by simpa [dist_eq_norm] using hw₀_dist)
    have hsh_lt : ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τ‖ < ε / C := by
      have hsub : ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τ‖ ≤
          ‖z t₀ - mkState (bmdvoTarget yMin yMax dyMax f τ) τ‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        have hdecomp : z t₀ - mkState (bmdvoTarget yMin yMax dyMax f τ) τ =
            mkState (stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τ)
              (statePhase (z t₀) - τ) := by
          apply state_ext <;> simp [stateShape_sub_gaos, statePhase_sub_gaos]
        rw [hdecomp, norm_sq_mkState]
        nlinarith [sq_nonneg (statePhase (z t₀) - τ)]
      exact hsub.trans_lt (by simpa [dist_eq_norm] using hw₀_dist)
    have hmatch0 : ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖ ≤
        (1 + L_q) * (ε / C) := by
      calc ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖
          = ‖(stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τ) +
              (bmdvoTarget yMin yMax dyMax f τ -
                bmdvoTarget yMin yMax dyMax f (statePhase (z t₀)))‖ := by abel_nf
        _ ≤ ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τ‖ +
              ‖bmdvoTarget yMin yMax dyMax f τ -
                bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖ := norm_add_le _ _
        _ ≤ ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τ‖ +
              L_q * |τ - statePhase (z t₀)| := add_le_add le_rfl (hq_lip _ _)
        _ ≤ ε / C + L_q * (ε / C) := by rw [abs_sub_comm]; gcongr
        _ = (1 + L_q) * (ε / C) := by ring
    have hanti := lyapunovV3_antitone_of_forward hB hB_diag hK_diag hD_diag hSchur hy hdy hγ
      hf2 hT hf_per hf_pos_bd hstrict hz
    have hVt : lyapunovV3 B K D yMin yMax dyMax f (z t) ≤
        lyapunovV3 B K D yMin yMax dyMax f (z t₀) := hanti le_rfl ht ht
    have hmatch_t : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ≤
        Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1 := (hbdV (z t)).1
      have h2 := (hbdV (z t₀)).2
      have hsq : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ^ 2 ≤
          (m₂ / m₁) *
            ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]
        linarith
      have hsq0 :
          ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖ ^ 2 ≤
            ((1 + L_q) * (ε / C)) ^ 2 := by
        have hnn :=
          norm_nonneg (stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀)))
        nlinarith [hnn, show 0 ≤ (1 + L_q) * (ε / C) by positivity]
      calc ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ^ 2
          ≤ (m₂ / m₁) * ((1 + L_q) * (ε / C)) ^ 2 :=
            hsq.trans (mul_le_mul_of_nonneg_left hsq0 (div_pos hm₂ hm₁).le)
        _ = (Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_pos hm₂ hm₁).le, mul_assoc]
    have horb_t : orbitDist (id (z t)) (fun φ ↦ mkState (bmdvoTarget yMin yMax dyMax f φ) φ) ≤
        ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ := by
      have h1 := orbitDist_le_dist (z t) (fun φ ↦ mkState (bmdvoTarget yMin yMax dyMax f φ) φ)
        (statePhase (z t))
      have hdecomp :
          z t - mkState (bmdvoTarget yMin yMax dyMax f (statePhase (z t))) (statePhase (z t)) =
            mkState (stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))) 0 := by
        apply state_ext <;> simp [stateShape_sub_gaos, statePhase_sub_gaos]
      have hnorm_eq :
          dist (z t)
            (mkState (bmdvoTarget yMin yMax dyMax f (statePhase (z t))) (statePhase (z t))) =
            ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ := by
        rw [dist_eq_norm, hdecomp]
        refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _))
          (le_of_sq_le_sq ?_ (norm_nonneg _))
        · rw [norm_sq_mkState]; simp
        · rw [norm_sq_mkState]; simp
      simpa [id_eq, hnorm_eq] using h1
    have hlt_eps : Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C) < ε := by
      have hC_lt : Real.sqrt (m₂ / m₁) * (1 + L_q) < C := by dsimp [C]; linarith
      calc Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C)
          < C * (ε / C) := mul_lt_mul_of_pos_right hC_lt (div_pos hε hC_pos)
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    exact horb_t.trans_lt (hmatch_t.trans_lt hlt_eps)
  · intro t₀ _ z hz
    have hconv := (bmdvo_bounded_and_converges B K D hB hK hD hB_diag hK_diag hD_diag hSchur
      γ hγ hy hdy hf hT hf_per hf_pos_bd hstrict hz).2
    refine squeeze_zero (fun t ↦ orbitDist_nonneg _ _) (fun t ↦ ?_) hconv
    have h1 := orbitDist_le_dist (z t) (fun φ ↦ mkState (bmdvoTarget yMin yMax dyMax f φ) φ)
      (statePhase (z t))
    have hdecomp :
        z t - mkState (bmdvoTarget yMin yMax dyMax f (statePhase (z t))) (statePhase (z t)) =
          mkState (stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))) 0 := by
      apply state_ext <;> simp [stateShape_sub_gaos, statePhase_sub_gaos]
    have hnorm_eq :
        dist (z t)
          (mkState (bmdvoTarget yMin yMax dyMax f (statePhase (z t))) (statePhase (z t))) =
          ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ := by
      rw [dist_eq_norm, hdecomp]
      refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _))
        (le_of_sq_le_sq ?_ (norm_nonneg _))
      · rw [norm_sq_mkState]; simp
      · rw [norm_sq_mkState]; simp
    simpa [id_eq, hnorm_eq] using h1

/-- Repair 2 for Part 3 of Theorem 3:
for every $\gamma \ge 0$, under Assumptions A3.1–A3.3 (strict Eq. (17)), every trajectory converges
globally to $\mathcal{P}_{\boldsymbol{f}}$ in shape space
($\mathrm{orbitDist}(\boldsymbol{x}(t), \boldsymbol{x}^*) \to 0$), and
$\mathcal{P}_{\boldsymbol{f}}$ is orbitally stable in shape space for phase-matched
initializations
$\mathrm{dist}(\boldsymbol{x}(t_0), \boldsymbol{x}^*(\varphi(t_0))) =
\mathrm{orbitDist}(\boldsymbol{x}(t_0), \boldsymbol{x}^*)$. -/
theorem bmdvo_shape_attractivity_and_matched_os {n : ℕ}
    (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    (∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
      IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀ →
        Tendsto (fun t ↦ orbitDist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f))
          atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ t₀ ≥ (0 : ℝ), ∃ δ > 0, ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
      IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀ →
        dist (stateShape (z t₀)) (bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))) =
          orbitDist (stateShape (z t₀)) (bmdvoTarget yMin yMax dyMax f) →
        orbitDist (stateShape (z t₀)) (bmdvoTarget yMin yMax dyMax f) < δ →
          ∀ t ≥ t₀, orbitDist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f) < ε) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨m₁, m₂, hm₁, hm₂, hbdV⟩ := lyapunovV3_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag
    hSchur hy hdy hf2 hT hf_per hf_pos_bd hstrict
  constructor
  · intro t₀ _ z hz
    have hconv := (bmdvo_bounded_and_converges B K D hB hK hD hB_diag hK_diag hD_diag hSchur
      γ hγ hy hdy hf hT hf_per hf_pos_bd hstrict hz).2
    refine squeeze_zero (fun t ↦ orbitDist_nonneg _ _) (fun t ↦ ?_) hconv
    simpa [dist_eq_norm] using
      orbitDist_le_dist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f) (statePhase (z t))
  · intro ε hε t₀ _
    let C : ℝ := Real.sqrt (m₂ / m₁) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun z hz hmatch horb t ht ↦ ?_⟩
    have hanti := lyapunovV3_antitone_of_forward hB hB_diag hK_diag hD_diag hSchur hy hdy hγ
      hf2 hT hf_per hf_pos_bd hstrict hz
    have hVt : lyapunovV3 B K D yMin yMax dyMax f (z t) ≤
        lyapunovV3 B K D yMin yMax dyMax f (z t₀) := hanti le_rfl ht ht
    have h1 := (hbdV (z t)).1
    have h2 := (hbdV (z t₀)).2
    have h0_lt : ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖ <
        ε / C := by
      rw [← dist_eq_norm, hmatch]
      exact horb
    have ht_le : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ≤
        Real.sqrt (m₂ / m₁) * (ε / C) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have hsq : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ^ 2 ≤
          (m₂ / m₁) *
            ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]
        linarith
      have hsq0 :
          ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖ ^ 2 ≤
            (ε / C) ^ 2 := by
        have hnn :=
          norm_nonneg (stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀)))
        nlinarith [hnn, div_pos hε hC_pos]
      calc ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ^ 2
          ≤ (m₂ / m₁) * (ε / C) ^ 2 :=
            hsq.trans (mul_le_mul_of_nonneg_left hsq0 (div_pos hm₂ hm₁).le)
        _ = (Real.sqrt (m₂ / m₁) * (ε / C)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_pos hm₂ hm₁).le]
    have horb_t : orbitDist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f) ≤
        ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ := by
      simpa [dist_eq_norm] using
        orbitDist_le_dist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f) (statePhase (z t))
    have hlt_eps : Real.sqrt (m₂ / m₁) * (ε / C) < ε := by
      have hC_lt : Real.sqrt (m₂ / m₁) < C := by dsimp [C]; linarith
      calc Real.sqrt (m₂ / m₁) * (ε / C) < C * (ε / C) :=
            mul_lt_mul_of_pos_right hC_lt (div_pos hε hC_pos)
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    exact horb_t.trans_lt (ht_le.trans_lt hlt_eps)

end GlobalAOSAndShapeOS

end Papers.arxiv_2204_07766

end
