module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.EmpiricalLpCovering
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2210_01443.InteractionDefs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Local Gradient Descent Trajectory Bounds and Truncated Neural Network Estimators

Finite-dimensional gradient-descent trajectories, segment-level smooth descent, local-ball
trajectory drift and descent bounds, and the truncated parallel and interaction
deep neural network regression estimators under standard Lean
axioms for Kohler and Krzyżak (`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `gdStep`, `gdIter`, `gdIter_add`, `gdIter_le_of_step_le`
* `apply_le_add_inner_gradient_of_segment_lipschitz`, `gdStep_le_sub_of_segment_lipschitz`
* `gdIter_local_ball_bounds`, `gdIter_succ_le_sub_norm_gradient_sq_of_local_ball`,
  `sum_norm_gdIter_sub_sq_le_of_local_ball`, `gdIter_local_ball_le1`
* `dnnEstimator`, `abs_dnnEstimator_le`, `measurable_dnnEstimator_x`,
  `interactionEstimator`, `abs_interactionEstimator_le`, `measurable_interactionEstimator_x`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{se2eq6}`, `\label{se2eq7}` (lines 544–561): `gdStep`, `gdIter`, `dnnEstimator`.
  - `\label{se3sub3}` (lines 850–866): `interactionEstimator`.
  - `\label{le1}` (lines 945–1025): `gdIter_local_ball_bounds`,
    `gdIter_succ_le_sub_norm_gradient_sq_of_local_ball`,
    `sum_norm_gdIter_sub_sq_le_of_local_ball`, `gdIter_local_ball_le1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter Metric ProbabilityTheory Set Topology

/-! ### 1. Gradient Descent Step and Trajectory on `EuclideanSpace ℝ ι` -/

section GradientDescentIter

variable {ι : Type*} [Fintype ι]

/-- One gradient descent step `a - lam • gradient F a` on `EuclideanSpace ℝ ι` with step size
`lam`. -/
def gdStep (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ) (a : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := a - lam • gradient F a

/-- Definitional expansion of `gdStep`. -/
theorem gdStep_def (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ) (a : EuclideanSpace ℝ ι) :
    gdStep F lam a = a - lam • gradient F a := rfl

@[simp, grind =] theorem gdStep_apply (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ)
    (a : EuclideanSpace ℝ ι) (i : ι) : gdStep F lam a i = a i - lam * gradient F a i := rfl

@[simp, grind =] theorem gdStep_sub_self (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ)
    (a : EuclideanSpace ℝ ι) : gdStep F lam a - a = -(lam • gradient F a) :=
  sub_sub_cancel_left a (lam • gradient F a)

/-- The Euclidean step length `‖gdStep F lam a - a‖` equals `|lam| * ‖gradient F a‖`. -/
theorem norm_gdStep_sub_self (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ) (a : EuclideanSpace ℝ ι) :
    ‖gdStep F lam a - a‖ = |lam| * ‖gradient F a‖ := by
  rw [gdStep_sub_self, norm_neg, norm_smul, Real.norm_eq_abs]

/-- For nonnegative step size `0 ≤ lam`, `‖gdStep F lam a - a‖ = lam * ‖gradient F a‖`. -/
theorem norm_gdStep_sub_self_of_nonneg (F : EuclideanSpace ℝ ι → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (a : EuclideanSpace ℝ ι) : ‖gdStep F lam a - a‖ = lam * ‖gradient F a‖ := by
  rw [norm_gdStep_sub_self, abs_of_nonneg hlam]

/-- Gradient descent trajectory starting at `a0` with step size `lam`. -/
def gdIter (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ) (a0 : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => a0
  | t + 1 => gdStep F lam (gdIter F lam a0 t)

@[simp, grind =] theorem gdIter_zero (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ)
    (a0 : EuclideanSpace ℝ ι) : gdIter F lam a0 0 = a0 := rfl

@[simp, grind =] theorem gdIter_succ (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ)
    (a0 : EuclideanSpace ℝ ι) (t : ℕ) :
    gdIter F lam a0 (t + 1) = gdStep F lam (gdIter F lam a0 t) := rfl

/-- Function-iterate characterization of `gdIter`. -/
theorem gdIter_def (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ) (a0 : EuclideanSpace ℝ ι) (t : ℕ) :
    gdIter F lam a0 t = (gdStep F lam)^[t] a0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gdIter_succ, ih, Function.iterate_succ_apply']

/-- Semigroup property of `gdIter` under addition of step counts. -/
theorem gdIter_add (F : EuclideanSpace ℝ ι → ℝ) (lam : ℝ) (a0 : EuclideanSpace ℝ ι) (s k : ℕ) :
    gdIter F lam a0 (s + k) = gdIter F lam (gdIter F lam a0 s) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, gdIter_succ, ih, gdIter_succ]

/-- Monotonicity of objective values along a finite prefix of `gdIter` whenever each step is
nonincreasing. -/
theorem gdIter_le_of_step_le {F : EuclideanSpace ℝ ι → ℝ} {lam : ℝ} {a0 : EuclideanSpace ℝ ι}
    {t s₁ s₂ : ℕ} (hstep : ∀ s < t, F (gdIter F lam a0 (s + 1)) ≤ F (gdIter F lam a0 s))
    (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t) : F (gdIter F lam a0 s₂) ≤ F (gdIter F lam a0 s₁) := by
  induction hs₁₂ with
  | refl => exact le_rfl
  | @step m _ ih => exact (hstep m (Nat.lt_of_succ_le hs₂)).trans (ih (Nat.le_of_succ_le hs₂))

end GradientDescentIter

/-! ### 2. Smooth Segment Descent and Local-Ball Gradient Descent Bounds -/

section LocalBallBounds

variable {ι : Type*} [Fintype ι]

/-- Quadratic upper bound along the segment `[a, b]` for a differentiable function
`F : EuclideanSpace ℝ ι → ℝ` whose gradient is radially `L`-Lipschitz relative to `a` on `[a, b]`.
Continuity of `gradient F` is not required. -/
theorem apply_le_add_inner_gradient_of_segment_lipschitz {F : EuclideanSpace ℝ ι → ℝ}
    (hF_diff : Differentiable ℝ F) {L : ℝ} {a b : EuclideanSpace ℝ ι}
    (hlip_seg : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖gradient F (a + u • (b - a)) - gradient F a‖ ≤ L * (u * ‖b - a‖)) :
    F b ≤ F a + inner ℝ (gradient F a) (b - a) + (L / 2) * ‖b - a‖ ^ 2 := by
  let h : ℝ → ℝ := fun u ↦
    F (a + u • (b - a)) - u * inner ℝ (gradient F a) (b - a) - (L / 2) * u ^ 2 * ‖b - a‖ ^ 2
  have hderiv : ∀ u : ℝ, HasDerivAt h
      (inner ℝ (gradient F (a + u • (b - a)) - gradient F a) (b - a) - L * u * ‖b - a‖ ^ 2) u := by
    intro u
    have hpath : HasDerivAt (fun v : ℝ ↦ a + v • (b - a)) (b - a) u := by
      simpa [one_smul] using ((hasDerivAt_id u).smul_const (b - a)).const_add a
    have hF_comp : HasDerivAt (fun v : ℝ ↦ F (a + v • (b - a)))
        (inner ℝ (gradient F (a + u • (b - a))) (b - a)) u := by
      rw [inner_gradient_left]
      exact HasFDerivAt.comp_hasDerivAt u (hF_diff (a + u • (b - a))).hasFDerivAt hpath
    have hlin : HasDerivAt (fun v : ℝ ↦ v * inner ℝ (gradient F a) (b - a))
        (inner ℝ (gradient F a) (b - a)) u := by
      simpa [one_mul] using (hasDerivAt_id u).mul_const (inner ℝ (gradient F a) (b - a))
    have hquad : HasDerivAt (fun v : ℝ ↦ (L / 2) * v ^ 2 * ‖b - a‖ ^ 2)
        (L * u * ‖b - a‖ ^ 2) u := by
      have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
        simpa [pow_one] using (hasDerivAt_pow 2 u)
      convert (hsq.const_mul (L / 2)).mul_const (‖b - a‖ ^ 2) using 1; ring
    convert (hF_comp.sub hlin).sub hquad using 1; rw [inner_sub_left]
  have hcont : ContinuousOn h (Icc 0 1) :=
    (show Differentiable ℝ h from fun u ↦ (hderiv u).differentiableAt).continuous.continuousOn
  have hdiff : DifferentiableOn ℝ h (interior (Icc 0 1)) :=
    fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ u ∈ interior (Icc (0 : ℝ) 1), deriv h u ≤ 0 := fun u hu ↦ by
    rw [(hderiv u).deriv, sub_nonpos]
    calc inner ℝ (gradient F (a + u • (b - a)) - gradient F a) (b - a)
        ≤ ‖gradient F (a + u • (b - a)) - gradient F a‖ * ‖b - a‖ := real_inner_le_norm _ _
      _ ≤ (L * (u * ‖b - a‖)) * ‖b - a‖ :=
        mul_le_mul_of_nonneg_right (hlip_seg u (interior_subset hu)) (norm_nonneg _)
      _ = L * u * ‖b - a‖ ^ 2 := by ring
  have h10 : h 1 ≤ h 0 := antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff hnonpos
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [h, zero_smul, add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, one_smul, add_sub_cancel, one_mul, one_pow] at h10
  linarith

/-- One-step descent for `gdStep F (1 / L) a` when `0 < L` and `gradient F` is radially
`L`-Lipschitz relative to `a` along the step segment `[a, gdStep F (1 / L) a]`. -/
theorem gdStep_le_sub_of_segment_lipschitz {F : EuclideanSpace ℝ ι → ℝ}
    (hF_diff : Differentiable ℝ F) {L : ℝ} (hL : 0 < L) {a : EuclideanSpace ℝ ι}
    (hlip_seg : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖gradient F (a + u • (gdStep F (1 / L) a - a)) - gradient F a‖ ≤
        L * (u * ‖gdStep F (1 / L) a - a‖)) :
    F (gdStep F (1 / L) a) ≤ F a - (1 / (2 * L)) * ‖gradient F a‖ ^ 2 ∧
      F (gdStep F (1 / L) a) ≤ F a - (L / 2) * ‖gdStep F (1 / L) a - a‖ ^ 2 := by
  have hseg := apply_le_add_inner_gradient_of_segment_lipschitz hF_diff hlip_seg
  have hL_ne : L ≠ 0 := hL.ne'
  have hnorm : ‖gdStep F (1 / L) a - a‖ = (1 / L) * ‖gradient F a‖ :=
    norm_gdStep_sub_self_of_nonneg F (by positivity) a
  have hinner : inner ℝ (gradient F a) (gdStep F (1 / L) a - a) =
      -(1 / L) * ‖gradient F a‖ ^ 2 := by
    rw [gdStep_sub_self, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hgrad_form : F (gdStep F (1 / L) a) ≤ F a - (1 / (2 * L)) * ‖gradient F a‖ ^ 2 := by
    rw [hinner, hnorm] at hseg
    have hident : -(1 / L) * ‖gradient F a‖ ^ 2 + (L / 2) * ((1 / L) * ‖gradient F a‖) ^ 2 =
        -((1 / (2 * L)) * ‖gradient F a‖ ^ 2) := by field_simp [hL_ne]; ring
    linarith
  refine ⟨hgrad_form, hgrad_form.trans_eq ?_⟩
  rw [hnorm]; field_simp [hL_ne]

private lemma norm_segment_sub_le_of_mem_Icc {a b a0 : EuclideanSpace ℝ ι} {M : ℝ}
    (ha : ‖a - a0‖ ≤ M) (hb : ‖b - a0‖ ≤ M) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖a + u • (b - a) - a0‖ ≤ M := by
  have hsplit : a + u • (b - a) - a0 = (1 - u) • (a - a0) + u • (b - a0) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsplit]
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  calc ‖(1 - u) • (a - a0) + u • (b - a0)‖
      ≤ ‖(1 - u) • (a - a0)‖ + ‖u • (b - a0)‖ := norm_add_le _ _
    _ = (1 - u) * ‖a - a0‖ + u * ‖b - a0‖ := by
      rw [norm_smul_of_nonneg hu1, norm_smul_of_nonneg hu.1]
    _ ≤ (1 - u) * M + u * M :=
      add_le_add (mul_le_mul_of_nonneg_left ha hu1) (mul_le_mul_of_nonneg_left hb hu.1)
    _ = M := by ring

private lemma norm_gdStep_sub_le_two_mul_radius_of_pos {F : EuclideanSpace ℝ ι → ℝ}
    (hF_nonneg : ∀ a, 0 ≤ F a) (hF_diff : Differentiable ℝ F) {t : ℕ} (ht : 1 ≤ t) {L : ℝ}
    (hL : 0 < L) {a0 as : EuclideanSpace ℝ ι}
    (hlip : ∀ a b : EuclideanSpace ℝ ι,
      ‖a - a0‖ ≤ Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖b - a0‖ ≤ 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L * ‖a - b‖)
    (has_ball : ‖as - a0‖ ≤ Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1))
    (has_val : F as ≤ F a0) :
    ‖gdStep F (1 / L) as - a0‖ ≤ 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) := by
  let R : ℝ := Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hmax_ge_one : (1 : ℝ) ≤ max (F a0) 1 := le_max_right _ _
  have harg_pos : 0 < 2 * (t : ℝ) / L * max (F a0) 1 := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr harg_pos
  let b : ℝ → EuclideanSpace ℝ ι := fun θ ↦ as - (θ / L) • gradient F as
  have hb1 : b 1 = gdStep F (1 / L) as := by simp [b, gdStep_def]
  rw [← hb1]
  by_contra! hgt
  let φ : ℝ → ℝ := fun θ ↦ ‖b θ - a0‖
  have hφ_cont : Continuous φ := by unfold φ b; fun_prop
  have hφ0 : φ 0 ≤ 2 * R := by
    have hb0 : b 0 = as := by simp [b]
    change ‖b 0 - a0‖ ≤ 2 * R; rw [hb0]; linarith [has_ball]
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ :=
    intermediate_value_Icc (zero_le_one' ℝ) hφ_cont.continuousOn ⟨hφ0, hgt.le⟩
  have hθ₀_ne_zero : θ₀ ≠ 0 := fun h0 ↦ by
    subst h0; simp only [φ, b, zero_div, zero_smul, sub_zero] at hθ₀_eq; linarith [has_ball]
  have hθ₀_ne_one : θ₀ ≠ 1 := fun h1 ↦ by subst h1; linarith [hθ₀_eq, hgt]
  have hθ₀_pos : 0 < θ₀ := lt_of_le_of_ne hθ₀_mem.1 hθ₀_ne_zero.symm
  have hθ₀_lt_one : θ₀ < 1 := lt_of_le_of_ne hθ₀_mem.2 hθ₀_ne_one
  have hseg_lip : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖gradient F (as + u • (b θ₀ - as)) - gradient F as‖ ≤ L * (u * ‖b θ₀ - as‖) := fun u hu ↦ by
    have hseg_ball : ‖as + u • (b θ₀ - as) - a0‖ ≤ 2 * R :=
      norm_segment_sub_le_of_mem_Icc (by linarith [has_ball]) hθ₀_eq.le hu
    rw [norm_sub_rev]
    calc ‖gradient F as - gradient F (as + u • (b θ₀ - as))‖
        ≤ L * ‖as - (as + u • (b θ₀ - as))‖ := hlip as _ has_ball hseg_ball
      _ = L * (u * ‖b θ₀ - as‖) := by rw [sub_add_cancel_left, norm_neg, norm_smul_of_nonneg hu.1]
  have hdesc := apply_le_add_inner_gradient_of_segment_lipschitz hF_diff hseg_lip
  have hgrad_eq : gradient F as = (-(L / θ₀)) • (b θ₀ - as) := by
    have hdiff_b : b θ₀ - as = (-(θ₀ / L)) • gradient F as := by simp [b, sub_eq_add_neg, neg_smul]
    rw [hdiff_b, smul_smul]
    have hmul : -(L / θ₀) * -(θ₀ / L) = 1 := by field_simp [hθ₀_pos.ne', hL.ne']
    rw [hmul, one_smul]
  have hinner : inner ℝ (gradient F as) (b θ₀ - as) = -(L / θ₀) * ‖b θ₀ - as‖ ^ 2 := by
    rw [hgrad_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hstep_ge_R : R ≤ ‖b θ₀ - as‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (b θ₀) as a0, hθ₀_eq, has_ball]
  have hsq_ge : R ^ 2 ≤ ‖b θ₀ - as‖ ^ 2 := sq_le_sq₀ hR_pos.le (norm_nonneg _) |>.mpr hstep_ge_R
  have hcoeff_gt : L / 2 < L / θ₀ - L / 2 := by
    linarith [(lt_div_iff₀ hθ₀_pos).mpr (show L * θ₀ < L by nlinarith)]
  have hdrop_gt : (L / 2) * R ^ 2 < (L / θ₀ - L / 2) * ‖b θ₀ - as‖ ^ 2 :=
    (mul_lt_mul_of_pos_right hcoeff_gt (sq_pos_of_pos hR_pos)).trans_le
      (mul_le_mul_of_nonneg_left hsq_ge (by linarith))
  have hR_sq : (L / 2) * R ^ 2 = (t : ℝ) * max (F a0) 1 := by
    rw [Real.sq_sqrt harg_pos.le]; field_simp [hL.ne']
  have hFa0_le : F a0 ≤ (t : ℝ) * max (F a0) 1 := by
    simpa only [one_mul] using
      mul_le_mul (Nat.one_le_cast.mpr ht) (le_max_left _ _) (hF_nonneg a0) (by positivity)
  have hFb_lt : F (b θ₀) < 0 := by
    rw [hinner] at hdesc; linarith [has_val, hFa0_le, hR_sq, hdrop_gt]
  exact (hFb_lt.not_ge (hF_nonneg (b θ₀))).elim

private lemma gdIter_telescope_aux {F : EuclideanSpace ℝ ι → ℝ} {L : ℝ} (hL : 0 < L)
    {a0 : EuclideanSpace ℝ ι} {s : ℕ}
    (hstep : ∀ k < s, F (gdIter F (1 / L) a0 (k + 1)) ≤ F (gdIter F (1 / L) a0 k) -
      (L / 2) * ‖gdIter F (1 / L) a0 (k + 1) - gdIter F (1 / L) a0 k‖ ^ 2) :
    ∑ k ∈ Finset.range s, ‖gdIter F (1 / L) a0 (k + 1) - gdIter F (1 / L) a0 k‖ ^ 2 ≤
        (2 / L) * (F a0 - F (gdIter F (1 / L) a0 s)) ∧
      ‖gdIter F (1 / L) a0 s - a0‖ ≤
        Real.sqrt (2 * (s : ℝ) / L * (F a0 - F (gdIter F (1 / L) a0 s))) ∧
      F (gdIter F (1 / L) a0 s) ≤ F a0 := by
  let a : ℕ → EuclideanSpace ℝ ι := gdIter F (1 / L) a0
  have hsum_drop : (L / 2) * ∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖ ^ 2 ≤ F a0 - F (a s) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range s, (L / 2) * ‖a (k + 1) - a k‖ ^ 2
        ≤ ∑ k ∈ Finset.range s, (F (a k) - F (a (k + 1))) :=
          Finset.sum_le_sum fun k hk ↦ by linarith [hstep k (Finset.mem_range.mp hk)]
      _ = F a0 - F (a s) := Finset.sum_range_sub' (fun k ↦ F (a k)) s
  have hsum_sq : ∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖ ^ 2 ≤ (2 / L) * (F a0 - F (a s)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_drop (show 0 ≤ 2 / L by positivity)
    have hcancel : (2 / L) * ((L / 2) * ∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖ ^ 2) =
        ∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖ ^ 2 := by field_simp [hL.ne']
    linarith
  have hF_le : F (a s) ≤ F a0 := by
    have hprod : 0 ≤ (L / 2) * ∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hvec_tel : a s - a0 = ∑ k ∈ Finset.range s, (a (k + 1) - a k) :=
    (Finset.sum_range_sub (fun k ↦ a k) s).symm
  have hnorm_le_sum : ‖a s - a0‖ ≤ ∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖ := by
    rw [hvec_tel]; exact norm_sum_le (Finset.range s) (fun k ↦ a (k + 1) - a k)
  have hcs : (∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖) ^ 2 ≤
      (s : ℝ) * ∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖ ^ 2 := by
    simpa [one_mul, one_pow] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range s)
      (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖a (k + 1) - a k‖)
  have hnorm_sq : ‖a s - a0‖ ^ 2 ≤ 2 * (s : ℝ) / L * (F a0 - F (a s)) := by
    calc ‖a s - a0‖ ^ 2 ≤ (∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) |>.mpr hnorm_le_sum
      _ ≤ (s : ℝ) * ∑ k ∈ Finset.range s, ‖a (k + 1) - a k‖ ^ 2 := hcs
      _ ≤ (s : ℝ) * ((2 / L) * (F a0 - F (a s))) :=
        mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg s)
      _ = 2 * (s : ℝ) / L * (F a0 - F (a s)) := by ring
  exact ⟨hsum_sq, Real.le_sqrt_of_sq_le hnorm_sq, hF_le⟩

private lemma gdIter_step_descent_of_local_ball {F : EuclideanSpace ℝ ι → ℝ} {t : ℕ} {L : ℝ}
    {a0 : EuclideanSpace ℝ ι} (hF_nonneg : ∀ a, 0 ≤ F a) (hF_diff : Differentiable ℝ F)
    (hL : 0 < L) (hgrad0 : ‖gradient F a0‖ ≤ Real.sqrt (2 * (t : ℝ) * L * max (F a0) 1))
    (hlip : ∀ a b : EuclideanSpace ℝ ι,
      ‖a - a0‖ ≤ Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖b - a0‖ ≤ 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L * ‖a - b‖) :
    ∀ s ≤ t, ∀ k < s,
      F (gdIter F (1 / L) a0 (k + 1)) ≤
        F (gdIter F (1 / L) a0 k) - (1 / (2 * L)) * ‖gradient F (gdIter F (1 / L) a0 k)‖ ^ 2 ∧
      F (gdIter F (1 / L) a0 (k + 1)) ≤
        F (gdIter F (1 / L) a0 k) -
          (L / 2) * ‖gdIter F (1 / L) a0 (k + 1) - gdIter F (1 / L) a0 k‖ ^ 2 := by
  let R : ℝ := Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  intro s hs
  induction s with
  | zero => intro k hk; exact (Nat.not_lt_zero k hk).elim
  | succ s ih =>
    have hs_le_t : s ≤ t := (Nat.lt_of_succ_le hs).le
    have hprev := ih hs_le_t
    obtain ⟨_, hnorm_s, hF_s⟩ := gdIter_telescope_aux hL (fun k hk ↦ (hprev k hk).2)
    have has_ball : ‖gdIter F (1 / L) a0 s - a0‖ ≤ R := by
      refine hnorm_s.trans (Real.sqrt_le_sqrt ?_)
      have hsub_le : F a0 - F (gdIter F (1 / L) a0 s) ≤ max (F a0) 1 :=
        (sub_le_self (F a0) (hF_nonneg _)).trans (le_max_left _ _)
      have hcoef_le : 2 * (s : ℝ) / L ≤ 2 * (t : ℝ) / L :=
        div_le_div_of_nonneg_right
          (by linarith [show (s : ℝ) ≤ (t : ℝ) from Nat.cast_le.mpr hs_le_t]) hL.le
      exact mul_le_mul hcoef_le hsub_le (sub_nonneg.mpr hF_s) (by positivity)
    have hnext_ball : ‖gdStep F (1 / L) (gdIter F (1 / L) a0 s) - a0‖ ≤ 2 * R := by
      rcases s with _ | m
      · rw [gdIter_zero, norm_gdStep_sub_self_of_nonneg F (by positivity)]
        have hsqrt_eq : Real.sqrt (2 * (t : ℝ) * L * max (F a0) 1) = L * R := by
          have harg_eq : 2 * (t : ℝ) * L * max (F a0) 1 =
              L ^ 2 * (2 * (t : ℝ) / L * max (F a0) 1) := by field_simp [hL.ne']
          rw [harg_eq, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
        have h1 : (1 / L) * ‖gradient F a0‖ ≤ R := by
          calc (1 / L) * ‖gradient F a0‖
              ≤ (1 / L) * (L * R) := hsqrt_eq ▸ mul_le_mul_of_nonneg_left hgrad0 (by positivity)
            _ = R := by field_simp [hL.ne']
        linarith
      · exact norm_gdStep_sub_le_two_mul_radius_of_pos hF_nonneg hF_diff (by omega) hL hlip
          has_ball hF_s
    have hstep_s := gdStep_le_sub_of_segment_lipschitz hF_diff hL (a := gdIter F (1 / L) a0 s)
      fun u hu ↦ by
        have hseg_ball : ‖gdIter F (1 / L) a0 s +
            u • (gdStep F (1 / L) (gdIter F (1 / L) a0 s) - gdIter F (1 / L) a0 s) - a0‖ ≤ 2 * R :=
          norm_segment_sub_le_of_mem_Icc (by linarith) hnext_ball hu
        rw [norm_sub_rev]
        calc ‖gradient F (gdIter F (1 / L) a0 s) - gradient F (gdIter F (1 / L) a0 s +
              u • (gdStep F (1 / L) (gdIter F (1 / L) a0 s) - gdIter F (1 / L) a0 s))‖
            ≤ L * ‖gdIter F (1 / L) a0 s - (gdIter F (1 / L) a0 s +
                u • (gdStep F (1 / L) (gdIter F (1 / L) a0 s) - gdIter F (1 / L) a0 s))‖ :=
              hlip _ _ has_ball hseg_ball
          _ = L * (u * ‖gdStep F (1 / L) (gdIter F (1 / L) a0 s) - gdIter F (1 / L) a0 s‖) := by
            rw [sub_add_cancel_left, norm_neg, norm_smul_of_nonneg hu.1]
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
    · exact hprev k hk_lt
    · simpa only [gdIter_succ] using hstep_s

/-- Local-ball gradient descent trajectory drift, single-step squared-displacement descent, and
objective monotonicity bounds, requiring the initial gradient bound solely at the
initialization `a0` and local gradient `L`-Lipschitzness between the `1`-radius and `2`-radius
balls around `a0`. -/
theorem gdIter_local_ball_bounds {F : EuclideanSpace ℝ ι → ℝ} {t : ℕ} {L : ℝ}
    {a0 : EuclideanSpace ℝ ι} (hF_nonneg : ∀ a, 0 ≤ F a) (hF_diff : Differentiable ℝ F)
    (hL : 0 < L) (hgrad0 : ‖gradient F a0‖ ≤ Real.sqrt (2 * (t : ℝ) * L * max (F a0) 1))
    (hlip : ∀ a b : EuclideanSpace ℝ ι,
      ‖a - a0‖ ≤ Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖b - a0‖ ≤ 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L * ‖a - b‖) :
    (∀ s ≤ t, ‖gdIter F (1 / L) a0 s - a0‖ ≤ Real.sqrt (2 * (s : ℝ) / L * F a0)) ∧
      (∀ s < t, F (gdIter F (1 / L) a0 (s + 1)) ≤
        F (gdIter F (1 / L) a0 s) -
          (L / 2) * ‖gdIter F (1 / L) a0 (s + 1) - gdIter F (1 / L) a0 s‖ ^ 2) ∧
      (∀ s ≤ t, F (gdIter F (1 / L) a0 s) ≤ F a0) := by
  have hall := gdIter_step_descent_of_local_ball hF_nonneg hF_diff hL hgrad0 hlip t le_rfl
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ (hall s hs).2, fun s hs ↦ ?_⟩
  · obtain ⟨_, hnorm_s, _⟩ :=
      gdIter_telescope_aux hL (s := s) (fun k hk ↦ (hall k (lt_of_lt_of_le hk hs)).2)
    exact hnorm_s.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (sub_le_self (F a0) (hF_nonneg _)) (by positivity)))
  · exact (gdIter_telescope_aux hL (s := s) (fun k hk ↦ (hall k (lt_of_lt_of_le hk hs)).2)).2.2

/-- Gradient-norm one-step descent form of `gdIter_local_ball_bounds`: for every
`s < t`, `F (a_{s+1}) ≤ F (a_s) - (1 / (2 * L)) * ‖gradient F (a_s)‖ ^ 2`. -/
theorem gdIter_succ_le_sub_norm_gradient_sq_of_local_ball {F : EuclideanSpace ℝ ι → ℝ} {t : ℕ}
    {L : ℝ} {a0 : EuclideanSpace ℝ ι} (hF_nonneg : ∀ a, 0 ≤ F a) (hF_diff : Differentiable ℝ F)
    (hL : 0 < L) (hgrad0 : ‖gradient F a0‖ ≤ Real.sqrt (2 * (t : ℝ) * L * max (F a0) 1))
    (hlip : ∀ a b : EuclideanSpace ℝ ι,
      ‖a - a0‖ ≤ Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖b - a0‖ ≤ 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L * ‖a - b‖) {s : ℕ} (hs : s < t) :
    F (gdIter F (1 / L) a0 (s + 1)) ≤
      F (gdIter F (1 / L) a0 s) - (1 / (2 * L)) * ‖gradient F (gdIter F (1 / L) a0 s)‖ ^ 2 :=
  (gdIter_step_descent_of_local_ball hF_nonneg hF_diff hL hgrad0 hlip t le_rfl s hs).1

/-- Cumulative squared step-displacement bound and horizon-uniform trajectory radius bound under
the hypotheses of `gdIter_local_ball_bounds`. -/
theorem sum_norm_gdIter_sub_sq_le_of_local_ball {F : EuclideanSpace ℝ ι → ℝ} {t : ℕ} {L : ℝ}
    {a0 : EuclideanSpace ℝ ι} (hF_nonneg : ∀ a, 0 ≤ F a) (hF_diff : Differentiable ℝ F)
    (hL : 0 < L) (hgrad0 : ‖gradient F a0‖ ≤ Real.sqrt (2 * (t : ℝ) * L * max (F a0) 1))
    (hlip : ∀ a b : EuclideanSpace ℝ ι,
      ‖a - a0‖ ≤ Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖b - a0‖ ≤ 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L * ‖a - b‖) {s : ℕ} (hs : s ≤ t) :
    ∑ k ∈ Finset.range s, ‖gdIter F (1 / L) a0 (k + 1) - gdIter F (1 / L) a0 k‖ ^ 2 ≤
        (2 / L) * (F a0 - F (gdIter F (1 / L) a0 s)) ∧
      ‖gdIter F (1 / L) a0 s - a0‖ ≤
        Real.sqrt (2 * (s : ℝ) / L * (F a0 - F (gdIter F (1 / L) a0 s))) ∧
      ‖gdIter F (1 / L) a0 s - a0‖ ≤ Real.sqrt (2 * (t : ℝ) / L * F a0) := by
  have hall := gdIter_step_descent_of_local_ball hF_nonneg hF_diff hL hgrad0 hlip s hs
  obtain ⟨hsum, hnorm_diff, hF_le⟩ := gdIter_telescope_aux hL (fun k hk ↦ (hall k hk).2)
  refine ⟨hsum, hnorm_diff, hnorm_diff.trans (Real.sqrt_le_sqrt ?_)⟩
  have hst : 2 * (s : ℝ) / L ≤ 2 * (t : ℝ) / L :=
    div_le_div_of_nonneg_right (by linarith [show (s : ℝ) ≤ (t : ℝ) from Nat.cast_le.mpr hs]) hL.le
  exact mul_le_mul hst (sub_le_self (F a0) (hF_nonneg _)) (sub_nonneg.mpr hF_le) (by positivity)

/-- Literal uniform-ball formulation of `\label{le1}`: if `gradient F` is bounded by
`√(2 * t * L * max (F a0) 1)` on the ball of radius `√(2 * (t / L) * max (F a0) 1)` around `a0`
and `L`-Lipschitz on the ball of radius `√(8 * (t / L) * max (F a0) 1)` around `a0`, then all
three trajectory drift, cumulative squared-step, and one-step gradient descent inequalities hold
along `0, ..., t`. -/
theorem gdIter_local_ball_le1 {F : EuclideanSpace ℝ ι → ℝ} {t : ℕ} {L : ℝ}
    {a0 : EuclideanSpace ℝ ι} (hF_nonneg : ∀ a, 0 ≤ F a) (hF_diff : Differentiable ℝ F)
    (hL : 0 < L)
    (hgrad : ∀ a : EuclideanSpace ℝ ι,
      ‖a - a0‖ ≤ Real.sqrt (2 * (t : ℝ) * max (F a0) 1 / L) →
      ‖gradient F a‖ ≤ Real.sqrt (2 * (t : ℝ) * L * max (F a0) 1))
    (hlip : ∀ a b : EuclideanSpace ℝ ι,
      ‖a - a0‖ ≤ Real.sqrt (8 * ((t : ℝ) / L) * max (F a0) 1) →
      ‖b - a0‖ ≤ Real.sqrt (8 * ((t : ℝ) / L) * max (F a0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L * ‖a - b‖) :
    (∀ k ≤ t, ‖gdIter F (1 / L) a0 k - a0‖ ≤
      Real.sqrt (2 * (k : ℝ) / L * (F a0 - F (gdIter F (1 / L) a0 k)))) ∧
    (∀ s ≤ t, ∑ k ∈ Finset.range s, ‖gdIter F (1 / L) a0 (k + 1) - gdIter F (1 / L) a0 k‖ ^ 2 ≤
      (2 / L) * (F a0 - F (gdIter F (1 / L) a0 s))) ∧
    (∀ s < t, F (gdIter F (1 / L) a0 (s + 1)) ≤
      F (gdIter F (1 / L) a0 s) - (1 / (2 * L)) * ‖gradient F (gdIter F (1 / L) a0 s)‖ ^ 2) := by
  have hgrad0 : ‖gradient F a0‖ ≤ Real.sqrt (2 * (t : ℝ) * L * max (F a0) 1) := by
    refine hgrad a0 ?_; rw [sub_self, norm_zero]; exact Real.sqrt_nonneg _
  have hrad_eq : 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) =
      Real.sqrt (8 * ((t : ℝ) / L) * max (F a0) 1) := by
    calc 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1)
        = Real.sqrt (2 ^ 2) * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) := by
          rw [Real.sqrt_sq zero_le_two]
      _ = Real.sqrt (2 ^ 2 * (2 * (t : ℝ) / L * max (F a0) 1)) :=
          (Real.sqrt_mul (sq_nonneg 2) _).symm
      _ = Real.sqrt (8 * ((t : ℝ) / L) * max (F a0) 1) := by congr 1; ring
  have hlip' : ∀ a b : EuclideanSpace ℝ ι,
      ‖a - a0‖ ≤ Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖b - a0‖ ≤ 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) →
      ‖gradient F a - gradient F b‖ ≤ L * ‖a - b‖ := fun a b ha hb ↦ by
    have ha2 : ‖a - a0‖ ≤ 2 * Real.sqrt (2 * (t : ℝ) / L * max (F a0) 1) :=
      ha.trans (by linarith [Real.sqrt_nonneg (2 * (t : ℝ) / L * max (F a0) 1)])
    rw [hrad_eq] at ha2 hb; exact hlip a b ha2 hb
  refine ⟨fun k hk ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact (sum_norm_gdIter_sub_sq_le_of_local_ball hF_nonneg hF_diff hL hgrad0 hlip' hk).2.1
  · exact (sum_norm_gdIter_sub_sq_le_of_local_ball hF_nonneg hF_diff hL hgrad0 hlip' hs).1
  · exact gdIter_succ_le_sub_norm_gradient_sq_of_local_ball hF_nonneg hF_diff hL hgrad0 hlip' hs

end LocalBallBounds

/-! ### 3. Truncated Parallel and Interaction DNN Regression Estimators -/

section Estimators

/-- Truncated gradient-descent parallel deep neural network regression estimator
`m_n(x) = T_{c_4 log n}(f_{w^{(t)}} (x))`. -/
def dnnEstimator (σ : ℝ → ℝ) {K d r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : ParallelDNNWeights K d r L) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  truncBeta (c4 * Real.log n) (parallelDNN σ (gdIter (regEmpRisk σ c3 X Y) lam w0 t) x)

/-- Definitional expansion of `dnnEstimator`. -/
theorem dnnEstimator_def (σ : ℝ → ℝ) {K d r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : ParallelDNNWeights K d r L) (x : EuclideanSpace ℝ (Fin d)) :
    dnnEstimator σ c3 c4 t lam X Y w0 x =
      truncBeta (c4 * Real.log n) (parallelDNN σ (gdIter (regEmpRisk σ c3 X Y) lam w0 t) x) := rfl

@[simp, grind =]
theorem dnnEstimator_eq_truncBetaFun (σ : ℝ → ℝ) {K d r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : ParallelDNNWeights K d r L) :
    dnnEstimator σ c3 c4 t lam X Y w0 =
      truncBetaFun (c4 * Real.log n) (parallelDNN σ (gdIter (regEmpRisk σ c3 X Y) lam w0 t)) := rfl

/-- Pointwise bound `|dnnEstimator ... x| ≤ c4 * log n` whenever `0 ≤ c4` and `1 ≤ n`. -/
theorem abs_dnnEstimator_le (σ : ℝ → ℝ) {K d r L n : ℕ} {c3 c4 : ℝ} (hc4 : 0 ≤ c4) (hn : 1 ≤ n)
    (t : ℕ) (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : ParallelDNNWeights K d r L) (x : EuclideanSpace ℝ (Fin d)) :
    |dnnEstimator σ c3 c4 t lam X Y w0 x| ≤ c4 * Real.log n :=
  abs_truncBeta_le (mul_nonneg hc4 (Real.log_nonneg (Nat.one_le_cast.mpr hn))) _

/-- Measurability of `x ↦ dnnEstimator σ c3 c4 t lam X Y w0 x` for continuous `σ`. -/
theorem measurable_dnnEstimator_x {σ : ℝ → ℝ} (hσ : Continuous σ) {K d r L n : ℕ} (c3 c4 : ℝ)
    (t : ℕ) (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : ParallelDNNWeights K d r L) :
    Measurable (dnnEstimator σ c3 c4 t lam X Y w0) :=
  (continuous_truncBeta _).measurable.comp
    ((contDiff_parallelDNN_x (contDiff_zero.mpr hσ) _).continuous.measurable)

/-- Truncated gradient-descent interaction-model deep neural network regression estimator
`m_n(x) = T_{c_4 log n}(f_{w^{(t)}} (x))` (Section 3.3). -/
def interactionEstimator (σ : ℝ → ℝ) {K d dStar r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : InteractionDNNWeights K d dStar r L) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  truncBeta (c4 * Real.log n)
    (interactionDNN σ (gdIter (interactionRegEmpRisk σ c3 X Y) lam w0 t) x)

/-- Definitional expansion of `interactionEstimator`. -/
theorem interactionEstimator_def (σ : ℝ → ℝ) {K d dStar r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : InteractionDNNWeights K d dStar r L) (x : EuclideanSpace ℝ (Fin d)) :
    interactionEstimator σ c3 c4 t lam X Y w0 x =
      truncBeta (c4 * Real.log n)
        (interactionDNN σ (gdIter (interactionRegEmpRisk σ c3 X Y) lam w0 t) x) := rfl

@[simp, grind =]
theorem interactionEstimator_eq_truncBetaFun (σ : ℝ → ℝ) {K d dStar r L n : ℕ} (c3 c4 : ℝ)
    (t : ℕ) (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : InteractionDNNWeights K d dStar r L) :
    interactionEstimator σ c3 c4 t lam X Y w0 =
      truncBetaFun (c4 * Real.log n)
        (interactionDNN σ (gdIter (interactionRegEmpRisk σ c3 X Y) lam w0 t)) := rfl

/-- Pointwise bound `|interactionEstimator ... x| ≤ c4 * log n` whenever `0 ≤ c4` and `1 ≤ n`. -/
theorem abs_interactionEstimator_le (σ : ℝ → ℝ) {K d dStar r L n : ℕ} {c3 c4 : ℝ} (hc4 : 0 ≤ c4)
    (hn : 1 ≤ n) (t : ℕ) (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : InteractionDNNWeights K d dStar r L) (x : EuclideanSpace ℝ (Fin d)) :
    |interactionEstimator σ c3 c4 t lam X Y w0 x| ≤ c4 * Real.log n :=
  abs_truncBeta_le (mul_nonneg hc4 (Real.log_nonneg (Nat.one_le_cast.mpr hn))) _

/-- Measurability of `x ↦ interactionEstimator σ c3 c4 t lam X Y w0 x` for continuous `σ`. -/
theorem measurable_interactionEstimator_x {σ : ℝ → ℝ} (hσ : Continuous σ) {K d dStar r L n : ℕ}
    (c3 c4 : ℝ) (t : ℕ) (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : InteractionDNNWeights K d dStar r L) :
    Measurable (interactionEstimator σ c3 c4 t lam X Y w0) :=
  (continuous_truncBeta _).measurable.comp
    ((contDiff_interactionDNN_x (contDiff_zero.mpr hσ) _).continuous.measurable)

end Estimators

end Papers.arxiv_2210_01443

end
