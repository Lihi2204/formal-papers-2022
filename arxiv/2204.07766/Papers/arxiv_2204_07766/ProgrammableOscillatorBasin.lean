module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.ProgrammableOscillator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Programmable Oscillator Basin & Counterexample (`arXiv:2204.07766v1`, Section 5 & Appendix A.3)

This module formalizes the counterexample to un-repaired Part 3 of
`thm:stabilityOfProgrammableOscillator`, full-state target-manifold asymptotic orbital stability,
global shape-space attractivity with matched-phase orbital stability, and the regular projection
basin estimates used for high-gain limit-cycle phase locking.

## Main declarations

* `programmableOscillator_unrepaired_part3_counterexample`: explicit $\mathcal{C}^3$ periodic
  counterexample disproving un-repaired $\gamma \to \infty$ shape-space orbital stability.
* `programmableOscillator_targetManifold_aos`: global asymptotic orbital stability of the target
  graph manifold in $\mathbb{R}^{2n+1}$ for every $\gamma \ge 0$.
* `programmableOscillator_shape_attractivity_and_matched_os`: global shape-space attractivity and
  matched-phase orbital stability for every $\gamma \ge 0$.
* `hasDerivWithinAt_mdvoDistPhi`, `exists_regular_basin_constants`: phase-gradient ODE identity and
  uniform strong convexity on a tubular sublevel neighborhood of a regular curve.

## Source correspondence

* Section 5 ( Part 3) & Appendix A.3:
  `programmableOscillator_unrepaired_part3_counterexample`,
  `programmableOscillator_targetManifold_aos`,
  `programmableOscillator_shape_attractivity_and_matched_os`,
  `hasDerivWithinAt_mdvoDistPhi`, `exists_regular_basin_constants`.

## Formalization Notes

See `README.md#formalization-notes` (Erratum 1).
-/

@[expose] public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

private lemma shapeFst_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeFst (x - y) = shapeFst x - shapeFst y :=
  shapeFstCLM.map_sub x y

private lemma shapeSnd_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeSnd (x - y) = shapeSnd x - shapeSnd y :=
  shapeSndCLM.map_sub x y

private lemma stateShape_sub {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    stateShape (z₁ - z₂) = stateShape z₁ - stateShape z₂ :=
  stateShapeCLM.map_sub z₁ z₂

private lemma statePhase_sub {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    statePhase (z₁ - z₂) = statePhase z₁ - statePhase z₂ :=
  statePhaseCLM.map_sub z₁ z₂

private lemma norm_matMulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matMulVec A x‖ ≤ ‖matMulVecCLM A‖ * ‖x‖ :=
  (matMulVecCLM A).le_opNorm x

section ProgrammableOscillatorBasin

private lemma contDiff_deriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 1 f :=
  hf.of_le (by decide)

private lemma contDiff_deriv1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2

private lemma contDiff_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 1 (deriv (deriv f)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_deriv1 hf)).2.2

private lemma continuous_deriv3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : Continuous (deriv (deriv (deriv f))) :=
  contDiff_zero.mp ((contDiff_succ_iff_deriv (n := 0)).mp (contDiff_deriv2 hf)).2.2

private lemma hasDerivAt_f {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) (φ : ℝ) : HasDerivAt f (deriv f φ) φ :=
  ((hf.differentiable (by decide)) φ).hasDerivAt

private lemma hasDerivAt_deriv1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) (φ : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) φ) φ :=
  (((contDiff_deriv1 hf).differentiable (by decide)) φ).hasDerivAt

private lemma hasDerivAt_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) (φ : ℝ) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) φ) φ :=
  (((contDiff_deriv2 hf).differentiable (by decide)) φ).hasDerivAt

private def gPosQuartic0 (u : ℝ) : ℝ := (max 0 u) ^ 4
private def gPosQuartic1 (u : ℝ) : ℝ := 4 * (max 0 u) ^ 3
private def gPosQuartic2 (u : ℝ) : ℝ := 12 * (max 0 u) ^ 2
private def gPosQuartic3 (u : ℝ) : ℝ := 24 * max 0 u

private lemma hasDerivAt_gPosQuartic0 (u : ℝ) :
    HasDerivAt gPosQuartic0 (gPosQuartic1 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hzero : gPosQuartic1 u = 0 := by simp [gPosQuartic1, max_eq_left hu.le]
    rw [hzero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x hx
    simp [gPosQuartic0, max_eq_left (le_of_lt hx)]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min c 1 by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh_c : |h| < c := lt_of_lt_of_le hh (min_le_left _ _)
    have hh_1 : |h| < 1 := lt_of_lt_of_le hh (min_le_right _ _)
    have hmax : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hmax_nn : 0 ≤ max 0 h := le_max_left 0 h
    rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [gPosQuartic0, gPosQuartic1, max_self, ne_eq, OfNat.ofNat_ne_zero,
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
  · have heq_val : gPosQuartic1 u = 4 * u ^ 3 := by
      simp [gPosQuartic1, max_eq_right hu.le]
    rw [heq_val]
    refine ((hasDerivAt_pow 4 u).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [gPosQuartic0, max_eq_right (le_of_lt hx)]

private lemma hasDerivAt_gPosQuartic1 (u : ℝ) :
    HasDerivAt gPosQuartic1 (gPosQuartic2 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hzero : gPosQuartic2 u = 0 := by simp [gPosQuartic2, max_eq_left hu.le]
    rw [hzero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x hx
    simp [gPosQuartic1, max_eq_left (le_of_lt hx)]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min (c / 4) 1 by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh_c : |h| < c / 4 := lt_of_lt_of_le hh (min_le_left _ _)
    have hh_1 : |h| < 1 := lt_of_lt_of_le hh (min_le_right _ _)
    have hmax : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hmax_nn : 0 ≤ max 0 h := le_max_left 0 h
    rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [gPosQuartic1, gPosQuartic2, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, smul_zero, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    have hpow3 : max 0 h ^ 3 ≤ |h| ^ 3 := pow_le_pow_left₀ hmax_nn hmax 3
    have hpow2 : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
    calc 4 * max 0 h ^ 3 ≤ 4 * |h| ^ 3 := by gcongr
      _ = 4 * |h| ^ 2 * |h| := by ring
      _ ≤ 4 * |h| * |h| := mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg h)
      _ ≤ 4 * (c / 4) * |h| := mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg h)
      _ = c * |h| := by ring
  · have heq_val : gPosQuartic2 u = 12 * u ^ 2 := by
      simp [gPosQuartic2, max_eq_right hu.le]
    rw [heq_val]
    refine (((hasDerivAt_pow 3 u).const_mul 4).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [gPosQuartic1, max_eq_right (le_of_lt hx)]

private lemma hasDerivAt_gPosQuartic2 (u : ℝ) :
    HasDerivAt gPosQuartic2 (gPosQuartic3 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hzero : gPosQuartic3 u = 0 := by simp [gPosQuartic3, max_eq_left hu.le]
    rw [hzero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x hx
    simp [gPosQuartic2, max_eq_left (le_of_lt hx)]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < c / 12 by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmax : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hmax_nn : 0 ≤ max 0 h := le_max_left 0 h
    rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [gPosQuartic2, gPosQuartic3, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, smul_zero, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    have hpow2 : max 0 h ^ 2 ≤ |h| ^ 2 := pow_le_pow_left₀ hmax_nn hmax 2
    calc 12 * max 0 h ^ 2 ≤ 12 * |h| ^ 2 := by gcongr
      _ = 12 * |h| * |h| := by ring
      _ ≤ 12 * (c / 12) * |h| := mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg h)
      _ = c * |h| := by ring
  · have heq_val : gPosQuartic3 u = 24 * u := by
      simp [gPosQuartic3, max_eq_right hu.le]
    rw [heq_val]
    refine (((hasDerivAt_pow 2 u).const_mul 12).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [gPosQuartic2, max_eq_right (le_of_lt hx)]

private lemma contDiff_gPosQuartic0 : ContDiff ℝ 3 gPosQuartic0 := by
  have hc3 : Continuous gPosQuartic3 :=
    continuous_const.mul (continuous_const.max continuous_id)
  have hd2 : ContDiff ℝ 1 gPosQuartic2 :=
    (contDiff_succ_iff_deriv (n := 0)).mpr
      ⟨fun u ↦ (hasDerivAt_gPosQuartic2 u).differentiableAt,
        fun h0 ↦ absurd h0 (by decide),
        by convert contDiff_zero.mpr hc3; ext u; exact (hasDerivAt_gPosQuartic2 u).deriv⟩
  have hd1 : ContDiff ℝ 2 gPosQuartic1 :=
    (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun u ↦ (hasDerivAt_gPosQuartic1 u).differentiableAt,
        fun h0 ↦ absurd h0 (by decide),
        by convert hd2; ext u; exact (hasDerivAt_gPosQuartic1 u).deriv⟩
  exact (contDiff_succ_iff_deriv (n := 2)).mpr
    ⟨fun u ↦ (hasDerivAt_gPosQuartic0 u).differentiableAt,
      fun h0 ↦ absurd h0 (by decide),
      by convert hd1; ext u; exact (hasDerivAt_gPosQuartic0 u).deriv⟩

/-- Counterexample to un-repaired Part 3 of Theorem 1:
for $n = 1$, $B = 2 I_1 \succ 0$, $K = 5 I_1 \succ 0$, and the $2\pi$-periodic non-constant
$\mathcal{C}^3$ trajectory $f(\varphi) = (\max(0, \sin \varphi))^4 e_0$, starting on the
shape-space limit cycle $\boldsymbol{x}(0) = \boldsymbol{q}_d(\pi/2)$ with phase
$\varphi(0) = 3\pi/2$ yields
$\mathrm{dist}(\boldsymbol{x}(\pi/2), \mathcal{P}_{\boldsymbol{f}}) \ge e^{-\pi/2} > 0$ for
every $\gamma \ge 0$. -/
theorem programmableOscillator_unrepaired_part3_counterexample :
    ∃ (B K : Matrix (Fin 1) (Fin 1) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 1))
      (z₀ : EuclideanSpace ℝ (Fin (2 * 1 + 1))) (ε : ℝ),
      B.PosDef ∧ K.PosDef ∧ ContDiff ℝ 3 f ∧ IsSmallestPeriod f (2 * Real.pi) ∧
      orbitDist (stateShape z₀) (mdvoTarget f) = 0 ∧ 0 < ε ∧
      ∀ γ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * 1 + 1)),
        IsForwardSolutionOn (mdvoVectorField B K γ f) z 0 → z 0 = z₀ →
          ε ≤ orbitDist (stateShape (z (Real.pi / 2))) (mdvoTarget f) := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := (5 : ℝ) • 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun φ ↦ gPosQuartic0 (Real.sin φ) • e₀
  let z₀ : EuclideanSpace ℝ (Fin (2 * 1 + 1)) :=
    mkState (mdvoTarget f (Real.pi / 2)) (3 * Real.pi / 2)
  let ε : ℝ := Real.exp (-(Real.pi / 2))
  have hB : B.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.IsSymm.ext (fun i j ↦ by fin_cases i; fin_cases j; rfl), fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 :=
      fun h ↦ hx (funext fun i ↦ by rw [Subsingleton.elim i (0 : Fin 1)]; exact h)
    have hval : star x ⬝ᵥ B *ᵥ x = 2 * (x 0 * x 0) := by
      simp [B, dotProduct, Matrix.mulVec]; ring
    rw [hval]
    exact mul_pos zero_lt_two (mul_self_pos.mpr hx0)
  have hK : K.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.IsSymm.ext (fun i j ↦ by fin_cases i; fin_cases j; rfl), fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 :=
      fun h ↦ hx (funext fun i ↦ by rw [Subsingleton.elim i (0 : Fin 1)]; exact h)
    have hval : star x ⬝ᵥ K *ᵥ x = 5 * (x 0 * x 0) := by
      simp [K, dotProduct, Matrix.mulVec]; ring
    rw [hval]
    exact mul_pos (by norm_num) (mul_self_pos.mpr hx0)
  have hf_smooth : ContDiff ℝ 3 f :=
    (contDiff_gPosQuartic0.comp Real.contDiff_sin).smul contDiff_const
  have hf_per : Function.Periodic f (2 * Real.pi) := fun φ ↦ by
    dsimp [f]; rw [Real.sin_add_two_pi]
  have hf_min : IsSmallestPeriod f (2 * Real.pi) := by
    refine ⟨by positivity, hf_per, fun p hp hfp ↦ ?_⟩
    have hval : f (Real.pi / 2 + p) = f (Real.pi / 2) := hfp (Real.pi / 2)
    have hcoord :
        gPosQuartic0 (Real.sin (Real.pi / 2 + p)) = gPosQuartic0 (Real.sin (Real.pi / 2)) := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hval
      simpa [f, e₀] using h0
    rw [Real.sin_pi_div_two] at hcoord
    have h1 : gPosQuartic0 (Real.sin (Real.pi / 2 + p)) = 1 := by
      simpa [gPosQuartic0] using hcoord
    have hsin_ge : 0 ≤ Real.sin (Real.pi / 2 + p) := by
      by_contra hneg
      rw [not_le] at hneg
      simp [gPosQuartic0, max_eq_left hneg.le] at h1
    have hpow : Real.sin (Real.pi / 2 + p) ^ 4 = 1 := by
      simpa [gPosQuartic0, max_eq_right hsin_ge] using h1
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
  have horb0 : orbitDist (stateShape z₀) (mdvoTarget f) = 0 := by
    refine le_antisymm ?_ (orbitDist_nonneg _ _)
    simpa [z₀] using orbitDist_le_dist (mdvoTarget f (Real.pi / 2)) (mdvoTarget f) (Real.pi / 2)
  have hε_pos : 0 < ε := Real.exp_pos _
  have hf_zero_on : ∀ φ ∈ Ioo Real.pi (2 * Real.pi), f φ = 0 := fun φ hφ ↦ by
    have hsin_neg : Real.sin φ < 0 := by
      have h1 : 0 < Real.sin (φ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
      have h2 : Real.sin φ = -Real.sin (φ - Real.pi) := by
        rw [← Real.sin_neg, neg_sub, Real.sin_pi_sub]
      linarith
    simp [f, gPosQuartic0, max_eq_left hsin_neg.le]
  have hd1_zero_Ioo : ∀ φ ∈ Ioo Real.pi (2 * Real.pi), deriv f φ = 0 := fun φ hφ ↦ by
    have h1 : HasDerivAt f (0 : EuclideanSpace ℝ (Fin 1)) φ :=
      (hasDerivAt_const φ (0 : EuclideanSpace ℝ (Fin 1))).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hφ) hf_zero_on)
    exact h1.deriv
  have hd2_zero_Ioo : ∀ φ ∈ Ioo Real.pi (2 * Real.pi), deriv (deriv f) φ = 0 := fun φ hφ ↦ by
    have h1 : HasDerivAt (deriv f) (0 : EuclideanSpace ℝ (Fin 1)) φ :=
      (hasDerivAt_const φ (0 : EuclideanSpace ℝ (Fin 1))).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hφ) hd1_zero_Ioo)
    exact h1.deriv
  have hf_zero_Ioc : ∀ φ ∈ Ioc Real.pi (2 * Real.pi),
      f φ = 0 ∧ deriv f φ = 0 ∧ deriv (deriv f) φ = 0 := fun φ hφ ↦ by
    rcases hφ.2.eq_or_lt with rfl | hlt
    · have hev : ∀ᶠ x in 𝓝[<] (2 * Real.pi), x ∈ Ioo Real.pi (2 * Real.pi) :=
        eventually_nhdsWithin_iff.mpr
          (eventually_of_mem (Ioi_mem_nhds (by linarith [Real.pi_pos])) fun x hx1 hx2 ↦ ⟨hx1, hx2⟩)
      have hf2 : f (2 * Real.pi) = 0 :=
        tendsto_nhds_unique hf_smooth.continuous.continuousAt.continuousWithinAt
          (tendsto_const_nhds.congr' (hev.mono fun x hx ↦ (hf_zero_on x hx).symm))
      have hd1_2 : deriv f (2 * Real.pi) = 0 :=
        tendsto_nhds_unique (contDiff_deriv1 hf_smooth).continuous.continuousAt.continuousWithinAt
          (tendsto_const_nhds.congr' (hev.mono fun x hx ↦ (hd1_zero_Ioo x hx).symm))
      have hd2_2 : deriv (deriv f) (2 * Real.pi) = 0 :=
        tendsto_nhds_unique (contDiff_deriv2 hf_smooth).continuous.continuousAt.continuousWithinAt
          (tendsto_const_nhds.congr' (hev.mono fun x hx ↦ (hd2_zero_Ioo x hx).symm))
      exact ⟨hf2, hd1_2, hd2_2⟩
    · exact ⟨hf_zero_on φ ⟨hφ.1, hlt⟩, hd1_zero_Ioo φ ⟨hφ.1, hlt⟩, hd2_zero_Ioo φ ⟨hφ.1, hlt⟩⟩
  have hf_pi2 : f (Real.pi / 2) = e₀ := by
    ext i
    fin_cases i
    simp [f, gPosQuartic0, Real.sin_pi_div_two, e₀]
  have hdf_pi2 : deriv f (Real.pi / 2) = 0 := by
    have hmem : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hpow : HasDerivAt (fun φ ↦ Real.sin φ ^ 4)
        (4 * Real.sin (Real.pi / 2) ^ (4 - 1) * Real.cos (Real.pi / 2)) (Real.pi / 2) :=
      (Real.hasDerivAt_sin (Real.pi / 2)).pow 4
    have hsin4 : HasDerivAt (fun φ ↦ Real.sin φ ^ 4 • e₀)
        ((4 * Real.sin (Real.pi / 2) ^ (4 - 1) * Real.cos (Real.pi / 2)) • e₀) (Real.pi / 2) :=
      hpow.smul_const e₀
    have hev : (fun φ ↦ Real.sin φ ^ 4 • e₀) =ᶠ[𝓝 (Real.pi / 2)] f := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with φ hφ
      have hsp := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
      simp [f, gPosQuartic0, max_eq_right hsp.le]
    have hf_d := hsin4.congr_of_eventuallyEq hev.symm
    rw [Real.cos_pi_div_two, mul_zero, zero_smul] at hf_d
    exact hf_d.deriv
  refine ⟨B, K, f, z₀, ε, hB, hK, hf_smooth, hf_min, horb0, hε_pos, fun γ hγ z hz hz0 ↦ ?_⟩
  let s : ℝ → ℝ := fun t ↦ Real.exp (-t) * (Real.cos (2 * t) + (1 / 2 : ℝ) * Real.sin (2 * t))
  let ds : ℝ → ℝ := fun t ↦ -(5 / 2 : ℝ) * Real.exp (-t) * Real.sin (2 * t)
  let sVec : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ s t)
  let dsVec : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ ds t)
  let φ : ℝ → ℝ := fun t ↦ 3 * Real.pi / 2 + t
  let zCand : ℝ → EuclideanSpace ℝ (Fin (2 * 1 + 1)) :=
    fun t ↦ mkState (mkShape (sVec t) (dsVec t)) (φ t)
  have hs_deriv : ∀ t : ℝ, HasDerivAt s (ds t) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.cos (2 * r) + (1 / 2 : ℝ) * Real.sin (2 * r))
        (-2 * Real.sin (2 * t) + Real.cos (2 * t)) t := by
      have hc := (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
      have hs :=
        ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul (1 / 2 : ℝ)
      exact (hc.add hs).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by dsimp [s, ds]; ring)
  have hds_deriv : ∀ t : ℝ, HasDerivAt ds (-2 * ds t - 5 * s t) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(5 / 2 : ℝ) * Real.exp (-r))
        ((5 / 2 : ℝ) * Real.exp (-t)) t := by
      simpa [mul_comm] using (hasDerivAt_id t).neg.exp.const_mul (-(5 / 2 : ℝ))
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.sin (2 * r)) (2 * Real.cos (2 * t)) t := by
      exact ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv
        (by ring)
    exact (h1.mul h2).congr_deriv (by dsimp [s, ds]; ring)
  have hzCand_init : zCand 0 = z₀ := by
    dsimp [zCand, z₀, φ]
    rw [mdvoTarget_def, hf_pi2, hdf_pi2]
    congr 2
    · apply WithLp.ofLp_injective 2; ext i; simp [sVec, s, e₀]
    · apply WithLp.ofLp_injective 2; ext i; simp [dsVec, ds]
    · ring
  have hzCand_cont : ContinuousOn zCand (Icc 0 (Real.pi / 2)) := by
    have hs_c : Continuous s := Real.continuous_exp.comp continuous_neg |>.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
    have hds_c : Continuous ds :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    have hsv_c : Continuous sVec := e.continuous.comp (continuous_pi fun _ ↦ hs_c)
    have hdsv_c : Continuous dsVec := e.continuous.comp (continuous_pi fun _ ↦ hds_c)
    exact (mkStateCLM.continuous.comp
      ((mkShapeCLM.continuous.comp (hsv_c.prodMk hdsv_c)).prodMk
        (continuous_const.add continuous_id))).continuousOn
  have hzCand_deriv : ∀ t ∈ Icc 0 (Real.pi / 2),
      HasDerivWithinAt zCand (mdvoVectorField B K γ f (zCand t)) (Icc 0 (Real.pi / 2)) t := by
    intro t ht
    have hφ_mem : φ t ∈ Ioc Real.pi (2 * Real.pi) :=
      ⟨by dsimp [φ]; linarith [ht.1, Real.pi_pos], by dsimp [φ]; linarith [ht.2]⟩
    obtain ⟨hf_t, hdf_t, hd2f_t⟩ := hf_zero_Ioc (φ t) hφ_mem
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    have hsVec_d : HasDerivAt sVec (dsVec t) t := by
      have hpi : HasDerivAt (fun r (_ : Fin 1) ↦ s r) (fun _ ↦ ds t) t := by
        rw [hasDerivAt_iff_tendsto_slope]
        exact tendsto_pi_nhds.mpr fun _ ↦ hasDerivAt_iff_tendsto_slope.mp (hs_deriv t)
      exact e.hasFDerivAt.comp_hasDerivAt t hpi
    have hdsVec_d : HasDerivAt dsVec (WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * ds t - 5 * s t)) t := by
      have hpi : HasDerivAt (fun r (_ : Fin 1) ↦ ds r) (fun _ ↦ -2 * ds t - 5 * s t) t := by
        rw [hasDerivAt_iff_tendsto_slope]
        exact tendsto_pi_nhds.mpr fun _ ↦ hasDerivAt_iff_tendsto_slope.mp (hds_deriv t)
      exact e.hasFDerivAt.comp_hasDerivAt t hpi
    have hφ_d : HasDerivAt φ ((fun _ : ℝ ↦ (1 : ℝ)) t) t := by
      simpa using (hasDerivAt_id t).const_add (3 * Real.pi / 2)
    have hshape_d := hasDerivAt_mkShape (s₁' := dsVec)
      (s₂' := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * ds t - 5 * s t)) hsVec_d hdsVec_d
    have hfull := hasDerivAt_mkState
      (x' := fun _ ↦ mkShape (dsVec t)
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * ds t - 5 * s t)))
      (φ' := fun _ ↦ (1 : ℝ)) hshape_d hφ_d
    refine hfull.hasDerivWithinAt.congr_deriv ?_
    have hacc_eq : WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * ds t - 5 * s t) =
        deriv (deriv f) (statePhase (zCand t)) - matMulVec B (mdvoVelErr f (zCand t)) -
          matMulVec K (mdvoShapeErr f (zCand t)) := by
      have hsp : statePhase (zCand t) = φ t := by simp [zCand]
      rw [hsp, hd2f_t]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i
      simp [mdvoVelErr_def, mdvoShapeErr_def, zCand, hf_t, hdf_t, B, K, matMulVec_def,
        sVec, dsVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hfb_eq : mdvoPhaseFeedback K f (zCand t) = 0 := by
      have hsp : statePhase (zCand t) = φ t := by simp [zCand]
      simp [mdvoPhaseFeedback_def, hsp, hdf_t, hd2f_t]
    rw [mdvoVectorField_def, ← hacc_eq, hfb_eq, mul_zero, add_zero]
    simp [zCand]
  have heq_on := eqOn_Icc_of_isForwardSolution (contDiff_mdvoVectorField B K γ hf_smooth)
    hz hzCand_cont hzCand_deriv (hz0.trans hzCand_init.symm)
  have hz_pi2 : z (Real.pi / 2) = zCand (Real.pi / 2) :=
    heq_on ⟨by positivity, le_rfl⟩
  rw [hz_pi2, orbitDist_def]
  refine (Metric.le_infDist (Set.range_nonempty (mdvoTarget f))).mpr ?_
  rintro d ⟨τ, rfl⟩
  have hτ_nn : 0 ≤ f τ 0 := by simp [f, gPosQuartic0, e₀]
  have hs_pi2 : s (Real.pi / 2) = -ε := by
    dsimp [s, ε]
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    ring
  have hcoord_le : ε ≤ dist (stateShape (zCand (Real.pi / 2))) (mdvoTarget f τ) := by
    have h0 : (stateShape (zCand (Real.pi / 2)) - mdvoTarget f τ) ⟨0, by decide⟩ = -ε - f τ 0 := by
      have h1 : stateShape (zCand (Real.pi / 2)) ⟨0, by decide⟩ = s (Real.pi / 2) := by
        simp [zCand, stateShape_mkState, mkShape_def, sVec]
      have h2 : mdvoTarget f τ ⟨0, by decide⟩ = f τ 0 := by
        simp [mdvoTarget_def, mkShape_def]
      rw [PiLp.sub_apply, h1, h2, hs_pi2]
    have hcomp :=
      PiLp.norm_apply_le (stateShape (zCand (Real.pi / 2)) - mdvoTarget f τ) ⟨0, by decide⟩
    rw [h0, Real.norm_eq_abs, abs_of_nonpos (by linarith [hε_pos])] at hcomp
    rw [dist_eq_norm]
    linarith
  exact hcoord_le


/-- Repair 1 for Part 3 of Theorem 1:
for every $\gamma \ge 0$, the target graph manifold
$\varphi \mapsto (\boldsymbol{q}_d(\varphi), \varphi)$
in $\mathbb{R}^{2n+1}$ is globally asymptotically orbitally stable (`IsGloballyAOS`). -/
theorem programmableOscillator_targetManifold_aos {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (hK : K.PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T) :
    IsGloballyAOS (mdvoVectorField B K γ f) id (fun φ ↦ mkState (mdvoTarget f φ) φ) := by
  obtain ⟨L_q, hL_q_nn, hL_q_der, hq_lip⟩ := norm_mdvoTarget_sub_le hf hT hf_per
  have hMdf : ∀ φ : ℝ, ‖deriv f φ‖ ≤ L_q := fun φ ↦ (hL_q_der φ).1
  have hMd2f : ∀ φ : ℝ, ‖deriv (deriv f) φ‖ ≤ L_q := fun φ ↦ (hL_q_der φ).2
  let Mdf : ℝ := L_q
  let Md2f : ℝ := L_q
  obtain ⟨m₁, m₂, hm₁, hm₂, hbdV⟩ := lyapunovV1_quadratic_bounds hK f
  constructor
  · intro ε hε t₀ _
    let C : ℝ := Real.sqrt (m₂ / m₁) * (1 + L_q) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun z hz horb t ht ↦ ?_⟩
    have horb_lt : Metric.infDist (z t₀) (Set.range (fun φ ↦ mkState (mdvoTarget f φ) φ)) < ε / C :=
      horb
    have hne : (Set.range (fun φ ↦ mkState (mdvoTarget f φ) φ)).Nonempty := Set.range_nonempty _
    obtain ⟨w₀, hw₀_mem, hw₀_dist⟩ := (Metric.infDist_lt_iff hne).mp horb_lt
    obtain ⟨τ, rfl⟩ := hw₀_mem
    have hph_lt : |statePhase (z t₀) - τ| < ε / C := by
      have hcoord : |statePhase (z t₀) - τ| ≤ ‖z t₀ - mkState (mdvoTarget f τ) τ‖ := by
        rw [← Real.norm_eq_abs]
        have hsub : statePhase (z t₀) - τ =
            (z t₀ - mkState (mdvoTarget f τ) τ) ⟨2 * n, by omega⟩ := by
          simp [statePhase_def, mkState_def]
        rw [hsub]
        exact PiLp.norm_apply_le _ _
      exact hcoord.trans_lt (by simpa [dist_eq_norm] using hw₀_dist)
    have hsh_lt : ‖stateShape (z t₀) - mdvoTarget f τ‖ < ε / C := by
      have hsub : ‖stateShape (z t₀) - mdvoTarget f τ‖ ≤ ‖z t₀ - mkState (mdvoTarget f τ) τ‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        have hdecomp : z t₀ - mkState (mdvoTarget f τ) τ =
            mkState (stateShape (z t₀) - mdvoTarget f τ) (statePhase (z t₀) - τ) := by
          apply state_ext <;> simp [stateShape_sub, statePhase_sub]
        rw [hdecomp, norm_sq_mkState]
        nlinarith [sq_nonneg (statePhase (z t₀) - τ)]
      exact hsub.trans_lt (by simpa [dist_eq_norm] using hw₀_dist)
    have hmatch0 : ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖ ≤
        (1 + L_q) * (ε / C) := by
      calc ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖
          = ‖(stateShape (z t₀) - mdvoTarget f τ) +
              (mdvoTarget f τ - mdvoTarget f (statePhase (z t₀)))‖ := by abel_nf
        _ ≤ ‖stateShape (z t₀) - mdvoTarget f τ‖ +
              ‖mdvoTarget f τ - mdvoTarget f (statePhase (z t₀))‖ := norm_add_le _ _
        _ ≤ ‖stateShape (z t₀) - mdvoTarget f τ‖ + L_q * |τ - statePhase (z t₀)| :=
            add_le_add le_rfl (hq_lip _ _)
        _ ≤ ε / C + L_q * (ε / C) := by rw [abs_sub_comm]; gcongr
        _ = (1 + L_q) * (ε / C) := by ring
    have hanti := lyapunovV1_antitone_of_forward hB hK hγ hf hz
    have hVt : lyapunovV1 K f (z t) ≤ lyapunovV1 K f (z t₀) := hanti le_rfl ht ht
    have hmatch_t : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ≤
        Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1 := (hbdV (z t)).1
      have h2 := (hbdV (z t₀)).2
      have hsq : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2 ≤
          (m₂ / m₁) * ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]
        linarith
      have hsq0 : ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖ ^ 2 ≤
          ((1 + L_q) * (ε / C)) ^ 2 := by
        nlinarith [norm_nonneg (stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))),
          show 0 ≤ (1 + L_q) * (ε / C) by positivity]
      calc ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2
          ≤ (m₂ / m₁) * ((1 + L_q) * (ε / C)) ^ 2 :=
            hsq.trans (mul_le_mul_of_nonneg_left hsq0 (div_pos hm₂ hm₁).le)
        _ = (Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_pos hm₂ hm₁).le, mul_assoc]
    have horb_t : orbitDist (id (z t)) (fun φ ↦ mkState (mdvoTarget f φ) φ) ≤
        ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ := by
      have h1 := orbitDist_le_dist (z t) (fun φ ↦ mkState (mdvoTarget f φ) φ) (statePhase (z t))
      have hdecomp : z t - mkState (mdvoTarget f (statePhase (z t))) (statePhase (z t)) =
          mkState (stateShape (z t) - mdvoTarget f (statePhase (z t))) 0 := by
        apply state_ext <;> simp [stateShape_sub, statePhase_sub]
      have hnorm_eq : dist (z t) (mkState (mdvoTarget f (statePhase (z t))) (statePhase (z t))) =
          ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ := by
        rw [dist_eq_norm, hdecomp]
        refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _)) (le_of_sq_le_sq ?_ (norm_nonneg _))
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
    have hconv := (programmableOscillator_bounded_and_converges B K hB hK γ hγ hf hT hf_per hz).2
    refine squeeze_zero (fun t ↦ orbitDist_nonneg _ _) (fun t ↦ ?_) hconv
    have h1 := orbitDist_le_dist (z t) (fun φ ↦ mkState (mdvoTarget f φ) φ) (statePhase (z t))
    have hdecomp : z t - mkState (mdvoTarget f (statePhase (z t))) (statePhase (z t)) =
        mkState (stateShape (z t) - mdvoTarget f (statePhase (z t))) 0 := by
      apply state_ext <;> simp [stateShape_sub, statePhase_sub]
    have hnorm_eq : dist (z t) (mkState (mdvoTarget f (statePhase (z t))) (statePhase (z t))) =
        ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ := by
      rw [dist_eq_norm, hdecomp]
      refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _)) (le_of_sq_le_sq ?_ (norm_nonneg _))
      · rw [norm_sq_mkState]; simp
      · rw [norm_sq_mkState]; simp
    simpa [id_eq, hnorm_eq] using h1

/-- Repair 2 for Part 3 of Theorem 1:
for every $\gamma \ge 0$, every trajectory converges globally to $\mathcal{P}_{\boldsymbol{f}}$
in shape space ($\mathrm{orbitDist}(\boldsymbol{x}(t), \boldsymbol{q}_d) \to 0$), and
$\mathcal{P}_{\boldsymbol{f}}$ is
orbitally stable in shape space for phase-matched initializations
$\mathrm{dist}(\boldsymbol{x}(t_0), \boldsymbol{q}_d(\varphi(t_0))) =
\mathrm{orbitDist}(\boldsymbol{x}(t_0), \boldsymbol{q}_d)$. -/
theorem programmableOscillator_shape_attractivity_and_matched_os {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (hK : K.PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T) :
    (∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
      IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀ →
        Tendsto (fun t ↦ orbitDist (stateShape (z t)) (mdvoTarget f)) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ t₀ ≥ (0 : ℝ), ∃ δ > 0, ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
      IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀ →
        dist (stateShape (z t₀)) (mdvoTarget f (statePhase (z t₀))) =
          orbitDist (stateShape (z t₀)) (mdvoTarget f) →
        orbitDist (stateShape (z t₀)) (mdvoTarget f) < δ →
          ∀ t ≥ t₀, orbitDist (stateShape (z t)) (mdvoTarget f) < ε) := by
  obtain ⟨m₁, m₂, hm₁, hm₂, hbdV⟩ := lyapunovV1_quadratic_bounds hK f
  constructor
  · intro t₀ _ z hz
    have hconv := (programmableOscillator_bounded_and_converges B K hB hK γ hγ hf hT hf_per hz).2
    refine squeeze_zero (fun t ↦ orbitDist_nonneg _ _) (fun t ↦ ?_) hconv
    simpa [dist_eq_norm] using
      orbitDist_le_dist (stateShape (z t)) (mdvoTarget f) (statePhase (z t))
  · intro ε hε t₀ _
    let C : ℝ := Real.sqrt (m₂ / m₁) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun z hz hmatch horb t ht ↦ ?_⟩
    have hanti := lyapunovV1_antitone_of_forward hB hK hγ hf hz
    have hVt : lyapunovV1 K f (z t) ≤ lyapunovV1 K f (z t₀) := hanti le_rfl ht ht
    have h1 := (hbdV (z t)).1
    have h2 := (hbdV (z t₀)).2
    have h0_lt : ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖ < ε / C := by
      rw [← dist_eq_norm, hmatch]
      exact horb
    have ht_le : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ≤
        Real.sqrt (m₂ / m₁) * (ε / C) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have hsq : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2 ≤
          (m₂ / m₁) * ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]
        linarith
      have hsq0 : ‖stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))‖ ^ 2 ≤ (ε / C) ^ 2 := by
        nlinarith [norm_nonneg (stateShape (z t₀) - mdvoTarget f (statePhase (z t₀))),
          div_pos hε hC_pos]
      calc ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2
          ≤ (m₂ / m₁) * (ε / C) ^ 2 :=
            hsq.trans (mul_le_mul_of_nonneg_left hsq0 (div_pos hm₂ hm₁).le)
        _ = (Real.sqrt (m₂ / m₁) * (ε / C)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_pos hm₂ hm₁).le]
    have horb_t : orbitDist (stateShape (z t)) (mdvoTarget f) ≤
        ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ := by
      simpa [dist_eq_norm] using
        orbitDist_le_dist (stateShape (z t)) (mdvoTarget f) (statePhase (z t))
    have hlt_eps : Real.sqrt (m₂ / m₁) * (ε / C) < ε := by
      have hC_lt : Real.sqrt (m₂ / m₁) < C := by dsimp [C]; linarith
      calc Real.sqrt (m₂ / m₁) * (ε / C) < C * (ε / C) :=
            mul_lt_mul_of_pos_right hC_lt (div_pos hε hC_pos)
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    exact horb_t.trans_lt (ht_le.trans_lt hlt_eps)



/-- Time derivative of `mdvoDistPhi K f (z t)` along forward solutions of `mdvoVectorField`. -/
theorem hasDerivWithinAt_mdvoDistPhi {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.PosDef) (γ : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (mdvoVectorField B K γ f (z t)) s t) :
    HasDerivWithinAt (fun u ↦ mdvoDistPhi K f (z u))
      (-(γ * mdvoDistPhiPhi K f (z t)) * mdvoDistPhi K f (z t) -
        ⟪mdvoVelErr f (z t), matMulVec K (deriv f (statePhase (z t))) -
          matMulVec Bᵀ (deriv (deriv f) (statePhase (z t))) +
          deriv (deriv (deriv f)) (statePhase (z t))⟫) s t := by
  obtain ⟨hes, heds⟩ := hasDerivWithinAt_mdvo_errors B K γ hf hz
  have hph : HasDerivWithinAt (fun u ↦ statePhase (z u))
      (1 + γ * mdvoPhaseFeedback K f (z t)) s t := by
    have h := statePhaseCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
    simpa only [Function.comp_def, statePhaseCLM_apply, statePhase_mdvoVectorField] using h
  have hdf_comp : HasDerivWithinAt (fun u ↦ deriv f (statePhase (z u)))
      ((1 + γ * mdvoPhaseFeedback K f (z t)) • deriv (deriv f) (statePhase (z t))) s t := by
    have h := (hasDerivAt_deriv1 hf (statePhase (z t))).hasFDerivAt.comp_hasDerivWithinAt t hph
    exact h.congr_deriv (by simp)
  have hKdf_comp : HasDerivWithinAt (fun u ↦ matMulVec K (deriv f (statePhase (z u))))
      (matMulVec K ((1 + γ * mdvoPhaseFeedback K f (z t)) •
        deriv (deriv f) (statePhase (z t)))) s t := by
    have h := (matMulVecCLM K).hasFDerivAt.comp_hasDerivWithinAt t hdf_comp
    simpa only [Function.comp_def, matMulVecCLM_apply] using h
  have hd2f_comp : HasDerivWithinAt (fun u ↦ deriv (deriv f) (statePhase (z u)))
      ((1 + γ * mdvoPhaseFeedback K f (z t)) • deriv (deriv (deriv f)) (statePhase (z t))) s t := by
    have h := (hasDerivAt_deriv2 hf (statePhase (z t))).hasFDerivAt.comp_hasDerivWithinAt t hph
    exact h.congr_deriv (by simp)
  have hterm1 := hes.inner ℝ hKdf_comp
  have hterm2 := heds.inner ℝ hd2f_comp
  have hfb : (fun u ↦ mdvoDistPhi K f (z u)) = fun u ↦
      -(⟪mdvoShapeErr f (z u), matMulVec K (deriv f (statePhase (z u)))⟫ +
        ⟪mdvoVelErr f (z u), deriv (deriv f) (statePhase (z u))⟫) := by
    ext u; rw [mdvoDistPhi_def, mdvoPhaseFeedback_def]
  rw [hfb]
  refine (hterm1.add hterm2).neg.congr_deriv ?_
  rw [matMulVec_smul, inner_sub_left, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_left, inner_neg_left, inner_smul_left, inner_smul_right]
  have hsymm : ⟪mdvoVelErr f (z t), matMulVec K (deriv f (statePhase (z t)))⟫ =
      ⟪matMulVec K (mdvoShapeErr f (z t)), deriv (deriv f) (statePhase (z t))⟫ -
      ⟪matMulVec K (mdvoShapeErr f (z t)), deriv (deriv f) (statePhase (z t))⟫ +
      ⟪mdvoVelErr f (z t), matMulVec K (deriv f (statePhase (z t)))⟫ := by ring
  have hK_symm : ⟪matMulVec K (mdvoShapeErr f (z t)), deriv (deriv f) (statePhase (z t))⟫ =
      ⟪mdvoShapeErr f (z t), matMulVec K (deriv (deriv f) (statePhase (z t)))⟫ :=
    inner_matMulVec_symm hK.1.isSymm _ _
  have hB_tr : ⟪matMulVec B (mdvoVelErr f (z t)), deriv (deriv f) (statePhase (z t))⟫ =
      ⟪mdvoVelErr f (z t), matMulVec Bᵀ (deriv (deriv f) (statePhase (z t)))⟫ := by
    rw [real_inner_comm, inner_matMulVec_eq_dotProduct,
      inner_matMulVec_eq_dotProduct, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, dotProduct_comm]
  rw [inner_add_right, inner_sub_right, hB_tr, hK_symm]
  rw [mdvoDistPhi_def, mdvoDistPhiPhi_def, mdvoPhaseFeedback_def]
  simp only [starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
  ring

/-- Uniform strong phase-convexity and residual bounds on a neighborhood of a regular curve. -/
theorem exists_regular_basin_constants {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosDef)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hreg : ∀ φ : ℝ, deriv f φ ≠ 0 ∨ deriv (deriv f) φ ≠ 0) :
    ∃ (d₀ μ C_err : ℝ), 0 < d₀ ∧ 0 < μ ∧ 0 ≤ C_err ∧
      ∀ z : EuclideanSpace ℝ (Fin (2 * n + 1)), lyapunovV1 K f z ≤ d₀ →
        μ ≤ mdvoDistPhiPhi K f z ∧
          |⟪mdvoVelErr f z, matMulVec K (deriv f (statePhase z)) -
            matMulVec Bᵀ (deriv (deriv f) (statePhase z)) +
            deriv (deriv (deriv f)) (statePhase z)⟫| ≤ C_err := by
  have hd1_per := periodic_deriv_of_periodic hf_per
  have hd2_per := periodic_deriv_of_periodic hd1_per
  have hd3_per := periodic_deriv_of_periodic hd2_per
  obtain ⟨Md2f, _, hMd2f⟩ := periodic_bounded_norm (contDiff_deriv2 hf).continuous hT hd2_per
  obtain ⟨Md3f, _, hMd3f⟩ := periodic_bounded_norm (continuous_deriv3 hf) hT hd3_per
  obtain ⟨M_eta, hM_eta_nn, hM_eta⟩ := periodic_bounded_norm (g := fun φ ↦
      matMulVec K (deriv f φ) - matMulVec Bᵀ (deriv (deriv f) φ) + deriv (deriv (deriv f)) φ)
    ((((matMulVecCLM K).continuous.comp (contDiff_deriv1 hf).continuous).sub
      ((matMulVecCLM Bᵀ).continuous.comp (contDiff_deriv2 hf).continuous)).add
      (continuous_deriv3 hf))
    hT (fun φ ↦ by simp [hd1_per φ, hd2_per φ, hd3_per φ])
  let α : ℝ → ℝ := fun φ ↦
    ⟪deriv f φ, matMulVec K (deriv f φ)⟫ + ‖deriv (deriv f) φ‖ ^ 2
  have hα_cont : Continuous α :=
    ((contDiff_deriv1 hf).continuous.inner
      ((matMulVecCLM K).continuous.comp (contDiff_deriv1 hf).continuous)).add
      ((contDiff_deriv2 hf).continuous.norm.pow 2)
  have hα_pos : ∀ φ : ℝ, 0 < α φ := fun φ ↦ by
    rcases hreg φ with h1 | h2
    · have hp := inner_matMulVec_pos hK h1
      have hn := sq_nonneg ‖deriv (deriv f) φ‖
      dsimp [α]; linarith
    · have hn := inner_matMulVec_nonneg hK (deriv f φ)
      have hp : 0 < ‖deriv (deriv f) φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
      dsimp [α]; linarith
  obtain ⟨φ_min, _, hφ_min⟩ := (isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr hT.le⟩ hα_cont.continuousOn :
    ∃ x ∈ Icc (0 : ℝ) T, IsMinOn α (Icc (0 : ℝ) T) x)
  let α_min : ℝ := α φ_min
  have hα_min_pos : 0 < α_min := hα_pos φ_min
  have hα_all : ∀ φ : ℝ, α_min ≤ α φ := fun φ ↦ by
    obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT φ
    have hper_α : Function.Periodic α T := fun r ↦ by
      dsimp [α]; rw [hd1_per r, hd2_per r]
    have hshift : α (φ + (k : ℝ) * T) = α φ := periodic_add_int_mul hper_α φ k
    rw [← hshift, hk_eq]
    exact hφ_min (Ico_subset_Icc_self hτ)
  obtain ⟨cK₁, _, hcK₁, _, hbdK⟩ := exists_pos_quadratic_bounds hK
  let K_err : ℝ := (‖matMulVecCLM K‖ * Md2f) * Real.sqrt (2 / cK₁) + Md3f * Real.sqrt 2
  let d₀ : ℝ := (α_min / (2 * (K_err + 1))) ^ 2
  have hd₀_pos : 0 < d₀ := by positivity
  let μ : ℝ := α_min / 2
  have hμ_pos : 0 < μ := by positivity
  let C_err : ℝ := Real.sqrt (2 * d₀) * M_eta
  refine ⟨d₀, μ, C_err, hd₀_pos, hμ_pos, by positivity, fun z hz ↦ ?_⟩
  have hes_sq : ‖mdvoShapeErr f z‖ ^ 2 ≤ (2 / cK₁) * d₀ := by
    have h1 := (hbdK (mdvoShapeErr f z)).1
    have h2 : (1 / 2 : ℝ) * ⟪mdvoShapeErr f z, matMulVec K (mdvoShapeErr f z)⟫ ≤ d₀ := by
      rw [lyapunovV1_def] at hz
      linarith [sq_nonneg ‖mdvoVelErr f z‖]
    rw [div_mul_eq_mul_div, le_div_iff₀ hcK₁]
    linarith
  have heds_sq : ‖mdvoVelErr f z‖ ^ 2 ≤ 2 * d₀ := by
    rw [lyapunovV1_def] at hz
    have h1 := inner_matMulVec_nonneg hK (mdvoShapeErr f z)
    linarith
  have hes_bd : ‖mdvoShapeErr f z‖ ≤ Real.sqrt (2 / cK₁) * Real.sqrt d₀ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (div_pos zero_lt_two hcK₁).le, Real.sq_sqrt hd₀_pos.le]
    exact hes_sq
  have heds_bd : ‖mdvoVelErr f z‖ ≤ Real.sqrt 2 * Real.sqrt d₀ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd₀_pos.le]
    exact heds_sq
  have hsqrt_d₀ : Real.sqrt d₀ = α_min / (2 * (K_err + 1)) := by
    dsimp [d₀]
    exact Real.sqrt_sq (by positivity)
  constructor
  · rw [mdvoDistPhiPhi_def]
    have h1 : |⟪mdvoShapeErr f z, matMulVec K (deriv (deriv f) (statePhase z))⟫| ≤
        (‖matMulVecCLM K‖ * Md2f) * Real.sqrt (2 / cK₁) * Real.sqrt d₀ := by
      calc |⟪mdvoShapeErr f z, matMulVec K (deriv (deriv f) (statePhase z))⟫|
          ≤ ‖mdvoShapeErr f z‖ * ‖matMulVec K (deriv (deriv f) (statePhase z))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (Real.sqrt (2 / cK₁) * Real.sqrt d₀) * (‖matMulVecCLM K‖ * Md2f) := by
            gcongr
            exact (norm_matMulVec_le K _).trans
              (mul_le_mul_of_nonneg_left (hMd2f _) (norm_nonneg _))
        _ = (‖matMulVecCLM K‖ * Md2f) * Real.sqrt (2 / cK₁) * Real.sqrt d₀ := by ring
    have h2 : |⟪mdvoVelErr f z, deriv (deriv (deriv f)) (statePhase z)⟫| ≤
        Md3f * Real.sqrt 2 * Real.sqrt d₀ := by
      calc |⟪mdvoVelErr f z, deriv (deriv (deriv f)) (statePhase z)⟫|
          ≤ ‖mdvoVelErr f z‖ * ‖deriv (deriv (deriv f)) (statePhase z)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (Real.sqrt 2 * Real.sqrt d₀) * Md3f := by gcongr; exact hMd3f _
        _ = Md3f * Real.sqrt 2 * Real.sqrt d₀ := by ring
    have hsum : |⟪mdvoShapeErr f z, matMulVec K (deriv (deriv f) (statePhase z))⟫| +
        |⟪mdvoVelErr f z, deriv (deriv (deriv f)) (statePhase z)⟫| ≤ α_min / 2 := by
      calc |⟪mdvoShapeErr f z, matMulVec K (deriv (deriv f) (statePhase z))⟫| +
            |⟪mdvoVelErr f z, deriv (deriv (deriv f)) (statePhase (z))⟫|
          ≤ K_err * Real.sqrt d₀ := by dsimp [K_err]; linarith
        _ = K_err * (α_min / (2 * (K_err + 1))) := by rw [hsqrt_d₀]
        _ ≤ (K_err + 1) * (α_min / (2 * (K_err + 1))) := by
            have hKerr_nn : 0 ≤ K_err := by dsimp [K_err]; positivity
            gcongr
            linarith
        _ = α_min / 2 := by
            have hne : K_err + 1 ≠ 0 := by positivity
            field_simp [hne]
    have ha_phi := hα_all (statePhase z)
    dsimp [α, μ] at ha_phi ⊢
    linarith
      [le_abs_self ⟪mdvoShapeErr f z, matMulVec K (deriv (deriv f) (statePhase z))⟫,
       le_abs_self ⟪mdvoVelErr f z, deriv (deriv (deriv f)) (statePhase z)⟫]
  · calc |⟪mdvoVelErr f z, matMulVec K (deriv f (statePhase z)) -
          matMulVec Bᵀ (deriv (deriv f) (statePhase z)) +
          deriv (deriv (deriv f)) (statePhase z)⟫|
        ≤ ‖mdvoVelErr f z‖ * ‖matMulVec K (deriv f (statePhase z)) -
            matMulVec Bᵀ (deriv (deriv f) (statePhase z)) +
            deriv (deriv (deriv f)) (statePhase z)‖ := abs_real_inner_le_norm _ _
      _ ≤ (Real.sqrt 2 * Real.sqrt d₀) * M_eta := by gcongr; exact hM_eta _
      _ = C_err := by
          dsimp [C_err]
          rw [Real.sqrt_mul zero_le_two]


end ProgrammableOscillatorBasin

end Papers.arxiv_2204_07766

end
