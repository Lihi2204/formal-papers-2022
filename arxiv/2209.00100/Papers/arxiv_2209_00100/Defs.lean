module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.LocalWeakProkhorov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Foundational Definitions for Nutrient-Driven Collective Motion

Entropy potentials, conjugate branches, auxiliary cubic-coercive antiderivatives, canonical
singular front measures, and PDE/ODE solution predicates for the one-dimensional nutrient
consumption collective motion model of Jabin and Perthame (`arXiv:2209.00100`).

## Main declarations

- `Papers.arxiv_2209_00100.entropyQ`, `Papers.arxiv_2209_00100.entropyQTilde`: the nutrient
  entropy function
  $Q_\mu(v) = v - \mu \ln v$ and its logarithmic-variable counterpart
  $\widetilde{Q}_\mu(w) = e^w - \mu w$.
- `Papers.arxiv_2209_00100.branchNeg`, `Papers.arxiv_2209_00100.branchPos`,
  `Papers.arxiv_2209_00100.branchNegOf`,
  `Papers.arxiv_2209_00100.branchPosOf`, `Papers.arxiv_2209_00100.vBranchNegOf`,
  `Papers.arxiv_2209_00100.vBranchPosOf`:
  conjugate branches solving $\widetilde{Q}_\mu(w_\pm) = A$ and $Q_\mu(v_\pm) = Q_\mu(v_0)$.
- `Papers.arxiv_2209_00100.phiAux`: the auxiliary cubic-coercive antiderivative
  $\Phi(x, w) = \int_0^w |\widetilde{Q}_\mu(w_0(x)) - \widetilde{Q}_\mu(t)|\,dt$.
- `Papers.arxiv_2209_00100.densityMeasure`, `Papers.arxiv_2209_00100.jumpDirac1D`,
  `Papers.arxiv_2209_00100.jumpFrontMeasure`: canonical Lebesgue-density and singular Dirac
  measures for the
  concentrated cell density limit.
- `Papers.arxiv_2209_00100.IsNoDiffSol`, `Papers.arxiv_2209_00100.IsDiffSol`: classical
  solution predicates for the
  diffusionless ODE system and the coupled parabolic-ODE reaction-diffusion system.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`).

- `eq:full` — `Papers.arxiv_2209_00100.IsDiffSol`.
- `eq:1D`, `sec:nodiff` — `Papers.arxiv_2209_00100.IsNoDiffSol`,
  `Papers.arxiv_2209_00100.entropyQ`,
  `Papers.arxiv_2209_00100.jumpDirac1D`.
- `sec:full`, `full:Q0` — `Papers.arxiv_2209_00100.entropyQTilde`,
  `Papers.arxiv_2209_00100.branchNeg`,
  `Papers.arxiv_2209_00100.branchPos`, `Papers.arxiv_2209_00100.branchNegOf`,
  `Papers.arxiv_2209_00100.branchPosOf`,
  `Papers.arxiv_2209_00100.vBranchNegOf`, `Papers.arxiv_2209_00100.vBranchPosOf`,
  `Papers.arxiv_2209_00100.densityMeasure`,
  `Papers.arxiv_2209_00100.jumpFrontMeasure`.
- `sec:full`, `ap:sobolev` — `Papers.arxiv_2209_00100.phiAux`.

## Formalization notes

None.
-/

public section


namespace Papers.arxiv_2209_00100

open Bornology (IsBounded)
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### Entropy functions `entropyQ` and `entropyQTilde` -/

/-- The nutrient entropy potential $Q_\mu(v) = v - \mu \ln v$. -/
def entropyQ (μ v : ℝ) : ℝ := v - μ * Real.log v

/-- Definitional unfolding of `Papers.arxiv_2209_00100.entropyQ`. -/
lemma entropyQ_def (μ v : ℝ) : entropyQ μ v = v - μ * Real.log v := by rfl

/-- The logarithmic nutrient entropy potential $\widetilde{Q}_\mu(w) = e^w - \mu w$. -/
def entropyQTilde (μ w : ℝ) : ℝ := Real.exp w - μ * w

/-- Definitional unfolding of `Papers.arxiv_2209_00100.entropyQTilde`. -/
lemma entropyQTilde_def (μ w : ℝ) : entropyQTilde μ w = Real.exp w - μ * w := by rfl

/-- Change of variables $Q_\mu(v) = \widetilde{Q}_\mu(\ln v)$ for $v > 0$. -/
lemma entropyQ_eq_entropyQTilde_log (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    entropyQ μ v = entropyQTilde μ (Real.log v) := by
  simp [entropyQ, entropyQTilde, Real.exp_log hv]

/-- Change of variables $\widetilde{Q}_\mu(w) = Q_\mu(e^w)$ for all $w \in \mathbb{R}$. -/
lemma entropyQTilde_eq_entropyQ_exp (μ w : ℝ) :
    entropyQTilde μ w = entropyQ μ (Real.exp w) := by
  simp [entropyQ, entropyQTilde, Real.log_exp]

/-- Continuity of $\widetilde{Q}_\mu$. -/
lemma continuous_entropyQTilde (μ : ℝ) : Continuous (entropyQTilde μ) := by
  unfold entropyQTilde; fun_prop

/-- Smoothness ($C^n$) of $\widetilde{Q}_\mu$ for any regularity order $n$. -/
lemma contDiff_entropyQTilde (μ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (entropyQTilde μ) := by
  unfold entropyQTilde; fun_prop

/-- First derivative of $\widetilde{Q}_\mu$: $\widetilde{Q}_\mu'(w) = e^w - \mu$. -/
lemma hasDerivAt_entropyQTilde (μ w : ℝ) :
    HasDerivAt (entropyQTilde μ) (Real.exp w - μ) w := by
  unfold entropyQTilde
  simpa using (Real.hasDerivAt_exp w).fun_sub ((hasDerivAt_id w).const_mul μ)

@[simp]
lemma deriv_entropyQTilde (μ w : ℝ) : deriv (entropyQTilde μ) w = Real.exp w - μ :=
  (hasDerivAt_entropyQTilde μ w).deriv

/-- Second derivative of $\widetilde{Q}_\mu$: $(\widetilde{Q}_\mu')'(w) = e^w$. -/
lemma hasDerivAt_deriv_entropyQTilde (μ w : ℝ) :
    HasDerivAt (deriv (entropyQTilde μ)) (Real.exp w) w := by
  have hfun : deriv (entropyQTilde μ) = fun x ↦ Real.exp x - μ := by
    ext x; exact deriv_entropyQTilde μ x
  rw [hfun]
  simpa using (Real.hasDerivAt_exp w).sub_const μ

/-- First derivative of $Q_\mu$ away from zero: $Q_\mu'(v) = 1 - \mu / v$. -/
lemma hasDerivAt_entropyQ (μ : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (entropyQ μ) (1 - μ / v) v := by
  unfold entropyQ
  simpa [div_eq_mul_inv] using
    (hasDerivAt_id v).fun_sub ((Real.hasDerivAt_log hv).const_mul μ)

/-- For $\mu > 0$, $\widetilde{Q}_\mu$ is strictly decreasing on $(-\infty, \ln \mu]$. -/
lemma strictAntiOn_entropyQTilde {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (entropyQTilde μ) (Iic (Real.log μ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (continuous_entropyQTilde μ).continuousOn ?_
  intro w hw
  rw [interior_Iic, mem_Iio] at hw
  rw [deriv_entropyQTilde, sub_neg, ← Real.exp_log hμ]
  exact Real.exp_lt_exp.mpr hw

/-- For $\mu > 0$, $\widetilde{Q}_\mu$ is strictly increasing on $[\ln \mu, \infty)$. -/
lemma strictMonoOn_entropyQTilde {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (entropyQTilde μ) (Ici (Real.log μ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_entropyQTilde μ).continuousOn ?_
  intro w hw
  rw [interior_Ici, mem_Ioi] at hw
  rw [deriv_entropyQTilde, sub_pos, ← Real.exp_log hμ]
  exact Real.exp_lt_exp.mpr hw

/-- For $\mu > 0$, $\widetilde{Q}_\mu$ attains its global minimum at $\ln \mu$. -/
lemma entropyQTilde_min_le {μ : ℝ} (hμ : 0 < μ) (w : ℝ) :
    entropyQTilde μ (Real.log μ) ≤ entropyQTilde μ w := by
  rcases le_total w (Real.log μ) with hw | hw
  · exact (strictAntiOn_entropyQTilde hμ).antitoneOn hw le_rfl hw
  · exact (strictMonoOn_entropyQTilde hμ).monotoneOn le_rfl hw hw

/-- $Q_\mu$ is strictly decreasing on $(0, \mu]$. -/
lemma strictAntiOn_entropyQ (μ : ℝ) : StrictAntiOn (entropyQ μ) (Ioc 0 μ) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Ioc_eq_empty (not_lt.mpr hμ)]
    exact fun _ hx ↦ False.elim (Set.notMem_empty _ hx)
  · intro v₁ hv₁ v₂ hv₂ hlt
    rw [entropyQ_eq_entropyQTilde_log μ hv₁.1, entropyQ_eq_entropyQTilde_log μ hv₂.1]
    exact strictAntiOn_entropyQTilde hμ
      (Real.log_le_log hv₁.1 hv₁.2) (Real.log_le_log hv₂.1 hv₂.2)
      (Real.log_lt_log hv₁.1 hlt)

/-- For $\mu > 0$, $Q_\mu$ is strictly increasing on $[\mu, \infty)$. -/
lemma strictMonoOn_entropyQ {μ : ℝ} (hμ : 0 < μ) : StrictMonoOn (entropyQ μ) (Ici μ) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hv₁_pos : 0 < v₁ := hμ.trans_le hv₁
  have hv₂_pos : 0 < v₂ := hv₁_pos.trans hlt
  rw [entropyQ_eq_entropyQTilde_log μ hv₁_pos, entropyQ_eq_entropyQTilde_log μ hv₂_pos]
  exact strictMonoOn_entropyQTilde hμ
    (Real.log_le_log hμ hv₁) (Real.log_le_log hμ hv₂) (Real.log_lt_log hv₁_pos hlt)

/-- For $\mu > 0$ and $v > 0$, $Q_\mu(\mu) \le Q_\mu(v)$. -/
lemma entropyQ_min_le {μ v : ℝ} (hμ : 0 < μ) (hv : 0 < v) :
    entropyQ μ μ ≤ entropyQ μ v := by
  rw [entropyQ_eq_entropyQTilde_log μ hμ, entropyQ_eq_entropyQTilde_log μ hv]
  exact entropyQTilde_min_le hμ (Real.log v)

/-- $\widetilde{Q}_\mu$ is strictly convex on $\mathbb{R}$. -/
lemma entropyQTilde_strictConvexOn (μ : ℝ) : StrictConvexOn ℝ univ (entropyQTilde μ) := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ (continuous_entropyQTilde μ).continuousOn
    fun x _ y _ hxy ↦ ?_
  rw [interior_univ] at *
  simp only [deriv_entropyQTilde, sub_lt_sub_iff_right]
  exact Real.exp_lt_exp.mpr hxy

/-- Quantitative strong convexity of $\widetilde{Q}_\mu$ at midpoints on $[-M, M]$. -/
lemma entropyQTilde_midpoint_le (μ : ℝ) {M w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Icc (-M) M)
    (hw₂ : w₂ ∈ Icc (-M) M) :
    entropyQTilde μ ((w₁ + w₂) / 2) ≤
      (entropyQTilde μ w₁ + entropyQTilde μ w₂) / 2 - Real.exp (-M) * (w₁ - w₂) ^ 2 / 8 := by
  let g : ℝ → ℝ := fun w ↦ entropyQTilde μ w - Real.exp (-M) * w ^ 2 / 2
  have hg_cont : Continuous g := by
    dsimp [g]; exact (continuous_entropyQTilde μ).sub (by fun_prop)
  have hg_deriv : ∀ w, HasDerivAt g (Real.exp w - μ - Real.exp (-M) * w) w := fun w ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ Real.exp (-M) * x ^ 2 / 2) (Real.exp (-M) * w) w := by
      convert (((hasDerivAt_pow 2 w).const_mul (Real.exp (-M))).div_const 2) using 1
      ring
    exact (hasDerivAt_entropyQTilde μ w).fun_sub hsq
  have hg_conv : ConvexOn ℝ (Icc (-M) M) g := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc (-M) M) hg_cont.continuousOn
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
    have hfun : deriv g = fun w ↦ Real.exp w - μ - Real.exp (-M) * w := by
      ext w; exact (hg_deriv w).deriv
    rw [hfun, interior_Icc]
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-M) M) (by fun_prop) (by fun_prop) ?_
    intro w hw
    rw [interior_Ioo] at hw
    have hd : HasDerivAt (fun x ↦ Real.exp x - μ - Real.exp (-M) * x)
        (Real.exp w - Real.exp (-M)) w := by
      simpa using ((Real.hasDerivAt_exp w).sub_const μ).fun_sub ((hasDerivAt_id w).const_mul _)
    rw [hd.deriv, sub_nonneg]
    exact Real.exp_le_exp.mpr hw.1.le
  have hmid := hg_conv.2 hw₁ hw₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul, g] at hmid
  have hmid_eq : (1 / 2 : ℝ) * w₁ + (1 / 2 : ℝ) * w₂ = (w₁ + w₂) / 2 := by ring
  rw [hmid_eq] at hmid
  linarith [show (1 / 2 : ℝ) * (entropyQTilde μ w₁ - Real.exp (-M) * w₁ ^ 2 / 2) +
      (1 / 2 : ℝ) * (entropyQTilde μ w₂ - Real.exp (-M) * w₂ ^ 2 / 2) +
      Real.exp (-M) * ((w₁ + w₂) / 2) ^ 2 / 2 =
    (entropyQTilde μ w₁ + entropyQTilde μ w₂) / 2 - Real.exp (-M) * (w₁ - w₂) ^ 2 / 8 by ring]

private lemma half_sq_le_exp_sub_one_sub {d : ℝ} (hd : 0 ≤ d) :
    d ^ 2 / 2 ≤ Real.exp d - 1 - d := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x - 1 - x - x ^ 2 / 2
  have hf_deriv : ∀ x, HasDerivAt f (Real.exp x - 1 - x) x := fun x ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    exact (((Real.hasDerivAt_exp x).sub_const 1).fun_sub (hasDerivAt_id x)).fun_sub hsq
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hf_deriv x).deriv]
    linarith [Real.add_one_le_exp x]
  have h0 : f 0 ≤ f d := hmono le_rfl hd hd
  simp only [f, Real.exp_zero] at h0
  linarith

private lemma half_sq_le_exp_mul_sub_one_add_one {d : ℝ} (hd : 0 ≤ d) :
    d ^ 2 / 2 ≤ Real.exp d * (d - 1) + 1 := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x * (x - 1) + 1 - x ^ 2 / 2
  have hf_deriv : ∀ x, HasDerivAt f (x * (Real.exp x - 1)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t * (t - 1)) (Real.exp x * x) x := by
      convert (Real.hasDerivAt_exp x).fun_mul ((hasDerivAt_id' x).sub_const 1) using 1
      ring
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    convert (h1.add_const 1).fun_sub hsq using 1; ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hf_deriv x).deriv]
    exact mul_nonneg hx.le (sub_nonneg.mpr (Real.one_le_exp hx.le))
  have h0 : f 0 ≤ f d := hmono le_rfl hd hd
  simp only [f, Real.exp_zero] at h0
  linarith

/-- Global quadratic lower bound for $\widetilde{Q}_\mu(w) - \widetilde{Q}_\mu(\ln \mu)$ around the
minimum $\ln \mu$. -/
lemma entropyQTilde_sub_min_ge_exp_min_mul_sq {μ : ℝ} (hμ : 0 < μ) (w : ℝ) :
    Real.exp (min w (Real.log μ)) / 2 * (w - Real.log μ) ^ 2 ≤
      entropyQTilde μ w - entropyQTilde μ (Real.log μ) := by
  rcases le_total (Real.log μ) w with hlw | hwl
  · rw [min_eq_right hlw, Real.exp_log hμ]
    have hd : 0 ≤ w - Real.log μ := sub_nonneg.mpr hlw
    have hexp : Real.exp w = μ * Real.exp (w - Real.log μ) := by
      rw [Real.exp_sub, Real.exp_log hμ, mul_div_cancel₀ _ hμ.ne']
    have hdiff : entropyQTilde μ w - entropyQTilde μ (Real.log μ) =
        μ * (Real.exp (w - Real.log μ) - 1 - (w - Real.log μ)) := by
      simp only [entropyQTilde, Real.exp_log hμ]
      rw [hexp]; ring
    rw [hdiff, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (half_sq_le_exp_sub_one_sub hd) hμ.le
  · rw [min_eq_left hwl]
    have hd : 0 ≤ Real.log μ - w := sub_nonneg.mpr hwl
    have hexp : μ = Real.exp w * Real.exp (Real.log μ - w) := by
      rw [← Real.exp_add, add_sub_cancel, Real.exp_log hμ]
    have hdiff : entropyQTilde μ w - entropyQTilde μ (Real.log μ) =
        Real.exp w * (Real.exp (Real.log μ - w) * (Real.log μ - w - 1) + 1) := by
      rw [show entropyQTilde μ w - entropyQTilde μ (Real.log μ) =
        Real.exp w - μ * w - (μ - μ * Real.log μ) by simp [entropyQTilde, Real.exp_log hμ]]
      rw [show Real.exp w - μ * w - (μ - μ * Real.log μ) =
        Real.exp w + μ * (Real.log μ - w - 1) by ring]
      nth_rw 1 [hexp]
      ring
    rw [hdiff, show (w - Real.log μ) ^ 2 = (Real.log μ - w) ^ 2 by ring,
      div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (half_sq_le_exp_mul_sub_one_add_one hd) (Real.exp_pos w).le

/-- Quadratic lower bound for $\widetilde{Q}_\mu(w) - \widetilde{Q}_\mu(\ln \mu)$ when both $w$
and $\ln \mu$ are bounded below by $-M$ (in particular when $w, \ln \mu \in [-M, M]$). -/
lemma entropyQTilde_sub_min_ge_sq_on {μ M w : ℝ} (hμ : 0 < μ) (hlog : -M ≤ Real.log μ)
    (hw : -M ≤ w) :
    Real.exp (-M) / 2 * (w - Real.log μ) ^ 2 ≤
      entropyQTilde μ w - entropyQTilde μ (Real.log μ) := by
  refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
    (entropyQTilde_sub_min_ge_exp_min_mul_sq hμ w)
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (le_min hw hlog)) (by norm_num)

/-- For $\mu > 0$, $\widetilde{Q}_\mu(w) \to +\infty$ as $w \to -\infty$. -/
lemma tendsto_entropyQTilde_atBot {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (entropyQTilde μ) atBot atTop := by
  have hlin : Tendsto (fun w ↦ -μ * w) atBot atTop := by
    have heq : (fun w ↦ -μ * w) = fun w ↦ μ * (-w) := by ext w; ring
    rw [heq]
    exact Tendsto.const_mul_atTop hμ tendsto_neg_atBot_atTop
  have hsum : Tendsto (fun w ↦ Real.exp w + (-μ * w)) atBot atTop :=
    Tendsto.add_atTop Real.tendsto_exp_atBot hlin
  exact hsum.congr fun w ↦ by simp [entropyQTilde, sub_eq_add_neg]

/-- $\widetilde{Q}_\mu(w) \to +\infty$ as $w \to +\infty$. -/
lemma tendsto_entropyQTilde_atTop (μ : ℝ) : Tendsto (entropyQTilde μ) atTop atTop := by
  have hlim0 : Tendsto (fun w : ℝ ↦ w ^ 1 * Real.exp (-w)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hfac : Tendsto (fun w : ℝ ↦ 1 - μ * (w * Real.exp (-w))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hlim0.const_mul μ)
  have hprod : Tendsto (fun w : ℝ ↦ Real.exp w * (1 - μ * (w * Real.exp (-w)))) atTop atTop :=
    Tendsto.atTop_mul_pos zero_lt_one Real.tendsto_exp_atTop hfac
  refine hprod.congr fun w ↦ ?_
  rw [mul_sub, mul_one, Real.exp_neg]
  have hexp : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
  simp only [entropyQTilde]
  field_simp

/-- Coercivity of $\widetilde{Q}_\mu$ for $\mu > 0$: every sublevel set is bounded. -/
lemma exists_bound_of_entropyQTilde_le {μ : ℝ} (hμ : 0 < μ) (A : ℝ) :
    ∃ B ≥ 0, ∀ w, entropyQTilde μ w ≤ A → |w| ≤ B := by
  obtain ⟨b₁, hb₁⟩ := eventually_atBot.mp
    ((tendsto_entropyQTilde_atBot hμ).eventually_gt_atTop A)
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.mp
    ((tendsto_entropyQTilde_atTop μ).eventually_gt_atTop A)
  refine ⟨max 0 (max |b₁| |b₂|), le_max_left _ _, fun w hw ↦ ?_⟩
  have hgt₁ : b₁ < w := by_contra fun hle ↦ (hb₁ w (not_lt.mp hle)).not_ge hw
  have hgt₂ : w < b₂ := by_contra fun hge ↦ (hb₂ w (not_lt.mp hge)).not_ge hw
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le b₁, le_max_left |b₁| |b₂|, le_max_right 0 (max |b₁| |b₂|)]
  · linarith [le_abs_self b₂, le_max_right |b₁| |b₂|, le_max_right 0 (max |b₁| |b₂|)]

/-! ### Canonical measures for density profiles and singular concentration fronts -/

/-- Lebesgue measure weighted by the nonnegative part of a real-valued density `f`. -/
def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `Papers.arxiv_2209_00100.densityMeasure`. -/
lemma densityMeasure_def (f : ℝ → ℝ) :
    densityMeasure f = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- One-dimensional weighted Dirac mass `ENNReal.ofReal amp • Measure.dirac τ` in time. -/
def jumpDirac1D (amp τ : ℝ) : Measure ℝ :=
  ENNReal.ofReal amp • Measure.dirac τ

/-- Definitional unfolding of `Papers.arxiv_2209_00100.jumpDirac1D`. -/
lemma jumpDirac1D_def (amp τ : ℝ) :
    jumpDirac1D amp τ = ENNReal.ofReal amp • Measure.dirac τ := by rfl

/-- Space-time singular front measure supported on the graph `x ↦ (τ x, x)` over `S` with
amplitude density `amp`. -/
def jumpFrontMeasure (amp τ : ℝ → ℝ) (S : Set ℝ) : Measure (ℝ × ℝ) :=
  ((densityMeasure amp).restrict S).map (fun x ↦ (τ x, x))

/-- Definitional unfolding of `Papers.arxiv_2209_00100.jumpFrontMeasure`. -/
lemma jumpFrontMeasure_def (amp τ : ℝ → ℝ) (S : Set ℝ) :
    jumpFrontMeasure amp τ S = ((densityMeasure amp).restrict S).map (fun x ↦ (τ x, x)) := by rfl

/-- If `f` is locally integrable on $\mathbb{R}$, `densityMeasure f` is boundedly finite. -/
lemma isBoundedlyFinite_densityMeasure_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) : IsBoundedlyFinite (densityMeasure f) := by
  rw [isBoundedlyFinite_iff]
  intro s hs
  obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hs
  refine (measure_mono hR).trans_lt ?_
  rw [densityMeasure, withDensity_apply _ isClosed_closedBall.measurableSet]
  have hint := hf.integrableOn_isCompact (isCompact_closedBall (0 : ℝ) R)
  refine (setLIntegral_mono_ae hint.1.eNorm
    (ae_of_all _ fun x _ ↦ Real.ofReal_le_eNorm (f x))).trans_lt hint.2

/-- If `f` is uniformly bounded above, `densityMeasure f` is boundedly finite. -/
lemma isBoundedlyFinite_densityMeasure_of_bdd {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, f x ≤ C) :
    IsBoundedlyFinite (densityMeasure f) := by
  rw [isBoundedlyFinite_iff]
  intro s hs
  obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hs
  refine (measure_mono hR).trans_lt ?_
  rw [densityMeasure, withDensity_apply _ isClosed_closedBall.measurableSet]
  refine ((setLIntegral_mono (measurable_const.ennreal_ofReal) fun x _ ↦
    ENNReal.ofReal_le_ofReal (hC x)).trans_eq (setLIntegral_const _ _)).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (0 : ℝ) R).measure_lt_top

/-- Every one-dimensional jump Dirac measure is boundedly finite. -/
lemma isBoundedlyFinite_jumpDirac1D (amp τ : ℝ) :
    IsBoundedlyFinite (jumpDirac1D amp τ) :=
  (IsBoundedlyFinite.dirac τ).smul ENNReal.ofReal_ne_top

/-- If `amp` is bounded above and `τ` is measurable, `jumpFrontMeasure amp τ S` is boundedly
finite on $\mathbb{R} \times \mathbb{R}$ for any `S`. -/
lemma isBoundedlyFinite_jumpFrontMeasure_of_bdd {amp : ℝ → ℝ} {C : ℝ} (hC : ∀ x, amp x ≤ C)
    {τ : ℝ → ℝ} (hτ : Measurable τ) (S : Set ℝ) :
    IsBoundedlyFinite (jumpFrontMeasure amp τ S) := by
  rw [isBoundedlyFinite_iff]
  intro s hs
  obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall ((0 : ℝ), (0 : ℝ)) |>.mp hs
  refine (measure_mono hR).trans_lt ?_
  have hgraph : Measurable fun x ↦ (τ x, x) := hτ.prodMk measurable_id
  rw [jumpFrontMeasure, Measure.map_apply hgraph isClosed_closedBall.measurableSet]
  have hsub :
      (fun x ↦ (τ x, x)) ⁻¹' closedBall ((0 : ℝ), (0 : ℝ)) R ⊆ closedBall (0 : ℝ) R := by
    intro x hx
    rw [mem_preimage, mem_closedBall, Prod.dist_eq] at hx
    rw [mem_closedBall]
    exact (le_max_right _ _).trans hx
  exact (measure_mono hsub).trans_lt
    (((isBoundedlyFinite_densityMeasure_of_bdd hC).restrict S).measure_closedBall_lt_top 0 R)

/-- Integration against `densityMeasure f` for a nonnegative measurable density `f`. -/
lemma integral_densityMeasure_eq {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (g : ℝ → ℝ) : ∫ x, g x ∂(densityMeasure f) = ∫ x, f x * g x := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul]

/-- Integration against `jumpDirac1D amp τ` for `0 ≤ amp`. -/
lemma integral_jumpDirac1D {amp : ℝ} (hamp : 0 ≤ amp) (τ : ℝ) (g : ℝ → ℝ) :
    ∫ t, g t ∂(jumpDirac1D amp τ) = amp * g τ := by
  rw [jumpDirac1D, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hamp, smul_eq_mul]

/-- Integration against `jumpFrontMeasure amp τ S` for measurable `amp ≥ 0`, measurable `τ`,
measurable `S`, and continuous `g : ℝ × ℝ → ℝ`. -/
lemma integral_jumpFrontMeasure {amp τ : ℝ → ℝ} {S : Set ℝ} (hamp_meas : Measurable amp)
    (hamp_nonneg : ∀ x, 0 ≤ amp x) (hτ_meas : Measurable τ) (hS : MeasurableSet S)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ p, g p ∂(jumpFrontMeasure amp τ S) = ∫ x in S, amp x * g (τ x, x) := by
  have hgraph : Measurable fun x ↦ (τ x, x) := hτ_meas.prodMk measurable_id
  rw [jumpFrontMeasure, integral_map hgraph.aemeasurable hg.aestronglyMeasurable,
    densityMeasure, restrict_withDensity hS,
    integral_withDensity_eq_integral_toReal_smul hamp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hS fun x _ ↦ ?_
  simp [ENNReal.toReal_ofReal (hamp_nonneg x), smul_eq_mul]

/-! ### Classical solution predicates for the ODE and reaction-diffusion systems -/

/-- Classical solution predicate for the diffusionless system
$\partial_t u = \varepsilon^{-1} u (v - \mu)$, $\partial_t v = - u v$ on $[0, \infty) \times
\mathbb{R}$. -/
@[expose]
def IsNoDiffSol (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x ∧
    ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u s x) (ε⁻¹ * u t x * (v t x - μ)) (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ v s x) (-(u t x * v t x)) (Ici 0) t

/-- Definitional unfolding of `Papers.arxiv_2209_00100.IsNoDiffSol`. -/
lemma isNoDiffSol_def (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsNoDiffSol ε μ u₀ v₀ u v =
      (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x ∧
        ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u s x) (ε⁻¹ * u t x * (v t x - μ)) (Ici 0) t ∧
          HasDerivWithinAt (fun s ↦ v s x) (-(u t x * v t x)) (Ici 0) t) := rfl

lemma isNoDiffSol_iff {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} :
    IsNoDiffSol ε μ u₀ v₀ u v ↔
      ∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x ∧
        ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u s x) (ε⁻¹ * u t x * (v t x - μ)) (Ici 0) t ∧
          HasDerivWithinAt (fun s ↦ v s x) (-(u t x * v t x)) (Ici 0) t := Iff.rfl

lemma IsNoDiffSol.u_zero {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) (x : ℝ) : u 0 x = u₀ x := (h x).1

lemma IsNoDiffSol.v_zero {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) (x : ℝ) : v 0 x = v₀ x := (h x).2.1

lemma IsNoDiffSol.hasDerivWithinAt_u {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ u s x) (ε⁻¹ * u t x * (v t x - μ)) (Ici 0) t :=
  ((h x).2.2 t ht).1

lemma IsNoDiffSol.hasDerivWithinAt_v {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsNoDiffSol ε μ u₀ v₀ u v) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ v s x) (-(u t x * v t x)) (Ici 0) t :=
  ((h x).2.2 t ht).2

/-- Classical solution predicate for the coupled parabolic-ODE system
$\partial_t u - \varepsilon \partial_{xx}^2 u = \varepsilon^{-1} u (v - \mu)$,
$\partial_t v = - u v$ on $[0, \infty) \times \mathbb{R}$ with spatial $L^\infty$ bounds on finite
time horizons. -/
@[expose]
def IsDiffSol (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
  ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ) ∧
  (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
  (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M) ∧
  ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
    DifferentiableAt ℝ (fun s ↦ v s x) t ∧ ContDiffAt ℝ 2 (v t) x ∧
    deriv (fun s ↦ u s x) t - ε * deriv (deriv (u t)) x = ε⁻¹ * u t x * (v t x - μ) ∧
    deriv (fun s ↦ v s x) t = -(u t x * v t x)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.IsDiffSol`. -/
lemma isDiffSol_def (ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsDiffSol ε μ u₀ v₀ u v =
      (ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
      ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ) ∧
      (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
      (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M) ∧
      ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
        DifferentiableAt ℝ (fun s ↦ v s x) t ∧ ContDiffAt ℝ 2 (v t) x ∧
        deriv (fun s ↦ u s x) t - ε * deriv (deriv (u t)) x = ε⁻¹ * u t x * (v t x - μ) ∧
        deriv (fun s ↦ v s x) t = -(u t x * v t x)) := rfl

lemma isDiffSol_iff {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} :
    IsDiffSol ε μ u₀ v₀ u v ↔
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
      ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ) ∧
      (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
      (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M) ∧
      ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
        DifferentiableAt ℝ (fun s ↦ v s x) t ∧ ContDiffAt ℝ 2 (v t) x ∧
        deriv (fun s ↦ u s x) t - ε * deriv (deriv (u t)) x = ε⁻¹ * u t x * (v t x - μ) ∧
        deriv (fun s ↦ v s x) t = -(u t x * v t x) := Iff.rfl

lemma IsDiffSol.continuousOn_u {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) := h.1

lemma IsDiffSol.continuousOn_v {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ) := h.2.1

lemma IsDiffSol.u_zero {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (x : ℝ) : u 0 x = u₀ x := (h.2.2.1 x).1

lemma IsDiffSol.v_zero {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (x : ℝ) : v 0 x = v₀ x := (h.2.2.1 x).2

lemma IsDiffSol.exists_bound {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) {T : ℝ} (hT : 0 < T) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M := h.2.2.2.1 T hT

lemma IsDiffSol.differentiableAt_u_t {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ u s x) t := (h.2.2.2.2 t ht x).1

lemma IsDiffSol.contDiffAt_u_x {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContDiffAt ℝ 2 (u t) x := (h.2.2.2.2 t ht x).2.1

lemma IsDiffSol.differentiableAt_v_t {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ v s x) t := (h.2.2.2.2 t ht x).2.2.1

lemma IsDiffSol.contDiffAt_v_x {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContDiffAt ℝ 2 (v t) x := (h.2.2.2.2 t ht x).2.2.2.1

lemma IsDiffSol.u_pde {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ u s x) t - ε * deriv (deriv (u t)) x = ε⁻¹ * u t x * (v t x - μ) :=
  (h.2.2.2.2 t ht x).2.2.2.2.1

lemma IsDiffSol.v_ode {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ v s x) t = -(u t x * v t x) :=
  (h.2.2.2.2 t ht x).2.2.2.2.2

/-! ### Conjugate branch functions -/

/-- Existence of a left-branch root $w \le \ln \mu$ of $\widetilde{Q}_\mu(w) = A$ for
$\mu > 0$ and $A \ge \widetilde{Q}_\mu(\ln \mu)$. -/
lemma exists_branchNeg {μ A : ℝ} (hμ : 0 < μ) (hA : entropyQTilde μ (Real.log μ) ≤ A) :
    ∃ w ≤ Real.log μ, entropyQTilde μ w = A := by
  obtain ⟨B₀, hB₀, hbd⟩ := exists_bound_of_entropyQTilde_le hμ A
  let B : ℝ := B₀ + |Real.log μ| + 1
  have hB : 0 < B := by positivity
  have hle : Real.log μ - B ≤ Real.log μ := by linarith
  have hgt : A ≤ entropyQTilde μ (Real.log μ - B) := by
    by_contra hltA
    have h1 := hbd (Real.log μ - B) (not_le.mp hltA).le
    have hneg : Real.log μ - B ≤ -(B₀ + 1) := by
      dsimp [B]; linarith [le_abs_self (Real.log μ)]
    have h2 : B₀ + 1 ≤ |Real.log μ - B| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  obtain ⟨w, hw, heq⟩ :=
    intermediate_value_Icc' hle (continuous_entropyQTilde μ).continuousOn ⟨hA, hgt⟩
  exact ⟨w, hw.2, heq⟩

/-- Existence of a right-branch root $w \ge \ln \mu$ of $\widetilde{Q}_\mu(w) = A$ for
$\mu > 0$ and $A \ge \widetilde{Q}_\mu(\ln \mu)$. -/
lemma exists_branchPos {μ A : ℝ} (hμ : 0 < μ) (hA : entropyQTilde μ (Real.log μ) ≤ A) :
    ∃ w ≥ Real.log μ, entropyQTilde μ w = A := by
  obtain ⟨B₀, hB₀, hbd⟩ := exists_bound_of_entropyQTilde_le hμ A
  let B : ℝ := B₀ + |Real.log μ| + 1
  have hB : 0 < B := by positivity
  have hle : Real.log μ ≤ Real.log μ + B := by linarith
  have hgt : A ≤ entropyQTilde μ (Real.log μ + B) := by
    by_contra hltA
    have h1 := hbd (Real.log μ + B) (not_le.mp hltA).le
    have hpos : B₀ + 1 ≤ Real.log μ + B := by
      dsimp [B]; linarith [neg_abs_le (Real.log μ)]
    have h2 : B₀ + 1 ≤ |Real.log μ + B| := by
      rw [abs_of_nonneg (by linarith)]; exact hpos
    linarith
  obtain ⟨w, hw, heq⟩ :=
    intermediate_value_Icc hle (continuous_entropyQTilde μ).continuousOn ⟨hA, hgt⟩
  exact ⟨w, hw.1, heq⟩

/-- Left (decreasing) conjugate branch $w \le \ln \mu$ solving $\widetilde{Q}_\mu(w) = A$ when
$\mu > 0$ and $A \ge \widetilde{Q}_\mu(\ln \mu)$, defaulting to $\ln \mu$ otherwise. -/
def branchNeg (μ A : ℝ) : ℝ :=
  @dite ℝ (0 < μ ∧ entropyQTilde μ (Real.log μ) ≤ A) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_branchNeg h.1 h.2))
    (fun _ ↦ Real.log μ)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.branchNeg`. -/
lemma branchNeg_def (μ A : ℝ) :
    branchNeg μ A =
      @dite ℝ (0 < μ ∧ entropyQTilde μ (Real.log μ) ≤ A) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_branchNeg h.1 h.2))
        (fun _ ↦ Real.log μ) := by rfl

/-- Right (increasing) conjugate branch $w \ge \ln \mu$ solving $\widetilde{Q}_\mu(w) = A$ when
$\mu > 0$ and $A \ge \widetilde{Q}_\mu(\ln \mu)$, defaulting to $\ln \mu$ otherwise. -/
def branchPos (μ A : ℝ) : ℝ :=
  @dite ℝ (0 < μ ∧ entropyQTilde μ (Real.log μ) ≤ A) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_branchPos h.1 h.2))
    (fun _ ↦ Real.log μ)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.branchPos`. -/
lemma branchPos_def (μ A : ℝ) :
    branchPos μ A =
      @dite ℝ (0 < μ ∧ entropyQTilde μ (Real.log μ) ≤ A) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_branchPos h.1 h.2))
        (fun _ ↦ Real.log μ) := by rfl

/-- The left branch always satisfies `branchNeg μ A ≤ Real.log μ`. -/
lemma branchNeg_le_log (μ A : ℝ) : branchNeg μ A ≤ Real.log μ := by
  classical
  rw [branchNeg_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_branchNeg h.1 h.2)).1
  · exact le_rfl

/-- The right branch always satisfies `Real.log μ ≤ branchPos μ A`. -/
lemma log_le_branchPos (μ A : ℝ) : Real.log μ ≤ branchPos μ A := by
  classical
  rw [branchPos_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_branchPos h.1 h.2)).1
  · exact le_rfl

/-- For $\mu > 0$ and $A \ge \widetilde{Q}_\mu(\ln \mu)$,
$\widetilde{Q}_\mu(\mathrm{branchNeg}\,\mu\,A) = A$. -/
lemma entropyQTilde_branchNeg {μ A : ℝ} (hμ : 0 < μ)
    (hA : entropyQTilde μ (Real.log μ) ≤ A) :
    entropyQTilde μ (branchNeg μ A) = A := by
  rw [branchNeg_def, dite_eq_left (⟨hμ, hA⟩ : _)]
  exact (Classical.choose_spec (exists_branchNeg hμ hA)).2

/-- For $\mu > 0$ and $A \ge \widetilde{Q}_\mu(\ln \mu)$,
$\widetilde{Q}_\mu(\mathrm{branchPos}\,\mu\,A) = A$. -/
lemma entropyQTilde_branchPos {μ A : ℝ} (hμ : 0 < μ)
    (hA : entropyQTilde μ (Real.log μ) ≤ A) :
    entropyQTilde μ (branchPos μ A) = A := by
  rw [branchPos_def, dite_eq_left (⟨hμ, hA⟩ : _)]
  exact (Classical.choose_spec (exists_branchPos hμ hA)).2

/-- Uniqueness of the left branch root for $\mu > 0$. -/
lemma branchNeg_eq_of_entropyQTilde_eq {μ A w : ℝ} (hμ : 0 < μ) (hw : w ≤ Real.log μ)
    (heq : entropyQTilde μ w = A) : branchNeg μ A = w := by
  have hA : entropyQTilde μ (Real.log μ) ≤ A := heq ▸ entropyQTilde_min_le hμ w
  exact (strictAntiOn_entropyQTilde hμ).injOn (branchNeg_le_log μ A) hw
    ((entropyQTilde_branchNeg hμ hA).trans heq.symm)

/-- Uniqueness of the right branch root for $\mu > 0$. -/
lemma branchPos_eq_of_entropyQTilde_eq {μ A w : ℝ} (hμ : 0 < μ) (hw : Real.log μ ≤ w)
    (heq : entropyQTilde μ w = A) : branchPos μ A = w := by
  have hA : entropyQTilde μ (Real.log μ) ≤ A := heq ▸ entropyQTilde_min_le hμ w
  exact (strictMonoOn_entropyQTilde hμ).injOn (log_le_branchPos μ A) hw
    ((entropyQTilde_branchPos hμ hA).trans heq.symm)

/-- Left conjugate branch evaluated at $\widetilde{Q}_\mu(w_0)$. -/
def branchNegOf (μ w₀ : ℝ) : ℝ := branchNeg μ (entropyQTilde μ w₀)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.branchNegOf`. -/
lemma branchNegOf_def (μ w₀ : ℝ) :
    branchNegOf μ w₀ = branchNeg μ (entropyQTilde μ w₀) := by rfl

/-- Right conjugate branch evaluated at $\widetilde{Q}_\mu(w_0)$. -/
def branchPosOf (μ w₀ : ℝ) : ℝ := branchPos μ (entropyQTilde μ w₀)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.branchPosOf`. -/
lemma branchPosOf_def (μ w₀ : ℝ) :
    branchPosOf μ w₀ = branchPos μ (entropyQTilde μ w₀) := by rfl

/-- `branchNegOf μ w₀ ≤ Real.log μ` for all `μ, w₀`. -/
lemma branchNegOf_le_log (μ w₀ : ℝ) : branchNegOf μ w₀ ≤ Real.log μ :=
  branchNeg_le_log μ (entropyQTilde μ w₀)

/-- `Real.log μ ≤ branchPosOf μ w₀` for all `μ, w₀`. -/
lemma log_le_branchPosOf (μ w₀ : ℝ) : Real.log μ ≤ branchPosOf μ w₀ :=
  log_le_branchPos μ (entropyQTilde μ w₀)

/-- Conservation of $\widetilde{Q}_\mu$ along the left branch for $\mu > 0$. -/
lemma entropyQTilde_branchNegOf {μ : ℝ} (hμ : 0 < μ) (w₀ : ℝ) :
    entropyQTilde μ (branchNegOf μ w₀) = entropyQTilde μ w₀ :=
  entropyQTilde_branchNeg hμ (entropyQTilde_min_le hμ w₀)

/-- Conservation of $\widetilde{Q}_\mu$ along the right branch for $\mu > 0$. -/
lemma entropyQTilde_branchPosOf {μ : ℝ} (hμ : 0 < μ) (w₀ : ℝ) :
    entropyQTilde μ (branchPosOf μ w₀) = entropyQTilde μ w₀ :=
  entropyQTilde_branchPos hμ (entropyQTilde_min_le hμ w₀)

/-- On $(-\infty, \ln \mu]$, `branchNegOf μ` fixes $w_0$. -/
lemma branchNegOf_eq_self {μ w₀ : ℝ} (hμ : 0 < μ) (hw : w₀ ≤ Real.log μ) :
    branchNegOf μ w₀ = w₀ :=
  branchNeg_eq_of_entropyQTilde_eq hμ hw rfl

/-- On $[\ln \mu, \infty)$, `branchPosOf μ` fixes $w_0$. -/
lemma branchPosOf_eq_self {μ w₀ : ℝ} (hμ : 0 < μ) (hw : Real.log μ ≤ w₀) :
    branchPosOf μ w₀ = w₀ :=
  branchPos_eq_of_entropyQTilde_eq hμ hw rfl

/-- Any root of $\widetilde{Q}_\mu(w) = \widetilde{Q}_\mu(w_0)$ for $\mu > 0$ equals either
`branchNegOf μ w₀` or `branchPosOf μ w₀`. -/
lemma eq_branchNegOf_or_branchPosOf_of_entropyQTilde_eq {μ w w₀ : ℝ} (hμ : 0 < μ)
    (heq : entropyQTilde μ w = entropyQTilde μ w₀) :
    w = branchNegOf μ w₀ ∨ w = branchPosOf μ w₀ := by
  rcases le_total w (Real.log μ) with hw | hw
  · exact Or.inl (branchNeg_eq_of_entropyQTilde_eq hμ hw heq).symm
  · exact Or.inr (branchPos_eq_of_entropyQTilde_eq hμ hw heq).symm

/-- Sublevel characterization for $\mu > 0$: $\widetilde{Q}_\mu(w) \le \widetilde{Q}_\mu(w_0)$
if and only if $w \in [\mathrm{branchNegOf}\,\mu\,w_0, \mathrm{branchPosOf}\,\mu\,w_0]$. -/
lemma entropyQTilde_le_iff_mem_Icc_branch {μ w w₀ : ℝ} (hμ : 0 < μ) :
    entropyQTilde μ w ≤ entropyQTilde μ w₀ ↔
      w ∈ Icc (branchNegOf μ w₀) (branchPosOf μ w₀) := by
  constructor
  · intro hw
    rcases le_total w (Real.log μ) with hle | hle
    · refine ⟨?_, hle.trans (log_le_branchPosOf μ w₀)⟩
      rw [← entropyQTilde_branchNegOf hμ w₀] at hw
      exact ((strictAntiOn_entropyQTilde hμ).le_iff_ge hle (branchNegOf_le_log μ w₀)).mp hw
    · refine ⟨(branchNegOf_le_log μ w₀).trans hle, ?_⟩
      rw [← entropyQTilde_branchPosOf hμ w₀] at hw
      exact ((strictMonoOn_entropyQTilde hμ).le_iff_le hle (log_le_branchPosOf μ w₀)).mp hw
  · rintro ⟨hlo, hhi⟩
    rcases le_total w (Real.log μ) with hle | hle
    · rw [← entropyQTilde_branchNegOf hμ w₀]
      exact (strictAntiOn_entropyQTilde hμ).antitoneOn (branchNegOf_le_log μ w₀) hle hlo
    · rw [← entropyQTilde_branchPosOf hμ w₀]
      exact (strictMonoOn_entropyQTilde hμ).monotoneOn hle (log_le_branchPosOf μ w₀) hhi

/-- When $\mu > 0$ and $w_0 \ne \ln \mu$, the left branch lies strictly below $\ln \mu$. -/
lemma branchNegOf_lt_log_of_ne {μ w₀ : ℝ} (hμ : 0 < μ) (hne : w₀ ≠ Real.log μ) :
    branchNegOf μ w₀ < Real.log μ := by
  refine lt_of_le_of_ne (branchNegOf_le_log μ w₀) fun heq ↦ hne ?_
  have hQ : entropyQTilde μ w₀ = entropyQTilde μ (Real.log μ) := by
    rw [← entropyQTilde_branchNegOf hμ w₀, heq]
  rcases le_total w₀ (Real.log μ) with hw | hw
  · exact (strictAntiOn_entropyQTilde hμ).injOn hw le_rfl hQ
  · exact (strictMonoOn_entropyQTilde hμ).injOn hw le_rfl hQ

/-- When $\mu > 0$ and $w_0 \ne \ln \mu$, the right branch lies strictly above $\ln \mu$. -/
lemma log_lt_branchPosOf_of_ne {μ w₀ : ℝ} (hμ : 0 < μ) (hne : w₀ ≠ Real.log μ) :
    Real.log μ < branchPosOf μ w₀ := by
  refine lt_of_le_of_ne (log_le_branchPosOf μ w₀) fun heq ↦ hne ?_
  have hQ : entropyQTilde μ w₀ = entropyQTilde μ (Real.log μ) := by
    rw [← entropyQTilde_branchPosOf hμ w₀, ← heq]
  rcases le_total w₀ (Real.log μ) with hw | hw
  · exact (strictAntiOn_entropyQTilde hμ).injOn hw le_rfl hQ
  · exact (strictMonoOn_entropyQTilde hμ).injOn hw le_rfl hQ

/-- Strict separation `branchNegOf μ w₀ < branchPosOf μ w₀` whenever $\mu > 0$ and
$w_0 \ne \ln \mu$. -/
lemma branchNegOf_lt_branchPosOf_of_ne {μ w₀ : ℝ} (hμ : 0 < μ) (hne : w₀ ≠ Real.log μ) :
    branchNegOf μ w₀ < branchPosOf μ w₀ :=
  (branchNegOf_lt_log_of_ne hμ hne).trans (log_lt_branchPosOf_of_ne hμ hne)

private lemma entropyQTilde_log_sub_le_add {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) :
    entropyQTilde μ (Real.log μ - d) ≤ entropyQTilde μ (Real.log μ + d) := by
  let k : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hk_deriv : ∀ x, HasDerivAt k (Real.exp x + Real.exp (-x) - 2) x := fun x ↦ by
    have hneg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id' x).neg.exp
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul 2
    convert ((Real.hasDerivAt_exp x).fun_sub hneg).fun_sub hlin using 1
    ring
  have hk_mono : Monotone k := by
    refine monotone_of_deriv_nonneg (fun x ↦ (hk_deriv x).differentiableAt) fun x ↦ ?_
    rw [(hk_deriv x).deriv]
    linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]
  have hk0 : 0 ≤ k d := by simpa [k] using hk_mono hd
  have hdiff : entropyQTilde μ (Real.log μ + d) - entropyQTilde μ (Real.log μ - d) =
      μ * k d := by
    simp only [entropyQTilde, k, Real.exp_add, Real.exp_sub, Real.exp_log hμ, Real.exp_neg]
    ring
  linarith [mul_nonneg hμ.le hk0]

private lemma exp_sub_one_sub_le {D x : ℝ} (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    Real.exp x - 1 - x ≤ Real.exp D * x ^ 2 / 2 := by
  let g1 : ℝ → ℝ := fun t ↦ Real.exp D * t - (Real.exp t - 1)
  have hg1_deriv : ∀ t, HasDerivAt g1 (Real.exp D - Real.exp t) t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).const_mul (Real.exp D)).fun_sub
      ((Real.hasDerivAt_exp t).sub_const 1)
  have hg1_mono : MonotoneOn g1 (Icc 0 D) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 D)
      (fun t _ ↦ (hg1_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg1_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc, mem_Ioo] at ht
    rw [(hg1_deriv t).deriv, sub_nonneg]
    exact Real.exp_le_exp.mpr ht.2.le
  have hg1_nonneg : ∀ t ∈ Icc 0 D, 0 ≤ g1 t := fun t ht ↦ by
    have h0 := hg1_mono ⟨le_rfl, hx0.trans hxD⟩ ht ht.1
    simpa [g1] using h0
  let g2 : ℝ → ℝ := fun t ↦ Real.exp D * t ^ 2 / 2 - (Real.exp t - 1 - t)
  have hg2_deriv : ∀ t, HasDerivAt g2 (g1 t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ Real.exp D * s ^ 2 / 2) (Real.exp D * t) t := by
      convert (((hasDerivAt_pow 2 t).const_mul (Real.exp D)).div_const 2) using 1
      ring
    exact hsq.fun_sub (((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id' t))
  have hg2_mono : MonotoneOn g2 (Icc 0 D) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 D)
      (fun t _ ↦ (hg2_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg2_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg2_deriv t).deriv]
    exact hg1_nonneg t (Ioo_subset_Icc_self ht)
  have h0 := hg2_mono ⟨le_rfl, hx0.trans hxD⟩ ⟨hx0, hxD⟩ hx0
  simp only [g2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, sub_self] at h0
  linarith

private lemma branchNegOf_lipschitz_right {μ M w₁ w₂ : ℝ} (hμ : 0 < μ) (hlog : -M ≤ Real.log μ)
    (hw₁ : Real.log μ ≤ w₁) (hw₁₂ : w₁ ≤ w₂) (hw₂ : w₂ ≤ M) :
    |branchNegOf μ w₁ - branchNegOf μ w₂| ≤ Real.exp (2 * M) * |w₁ - w₂| := by
  have hM0 : 0 ≤ M := by linarith
  let K : ℝ := Real.exp (2 * M)
  have hK1 : 1 ≤ K := Real.one_le_exp (by linarith)
  let δ₁ : ℝ := w₁ - Real.log μ
  let δ₂ : ℝ := w₂ - Real.log μ
  let ε₁ : ℝ := Real.log μ - branchNegOf μ w₁
  have hδ₁ : 0 ≤ δ₁ := sub_nonneg.mpr hw₁
  have hδ₁₂ : δ₁ ≤ δ₂ := sub_le_sub_right hw₁₂ _
  have hε₁_ge : δ₁ ≤ ε₁ := by
    have hQ : entropyQTilde μ (Real.log μ - δ₁) ≤ entropyQTilde μ (branchNegOf μ w₁) := by
      rw [entropyQTilde_branchNegOf hμ w₁, show w₁ = Real.log μ + δ₁ by dsimp [δ₁]; ring]
      exact entropyQTilde_log_sub_le_add hμ hδ₁
    have hle : branchNegOf μ w₁ ≤ Real.log μ - δ₁ :=
      ((strictAntiOn_entropyQTilde hμ).le_iff_ge
        (sub_le_self _ hδ₁) (branchNegOf_le_log μ w₁)).mp hQ
    dsimp [ε₁]; linarith
  let g : ℝ → ℝ := fun s ↦
    entropyQTilde μ (Real.log μ - (ε₁ + K * (s - δ₁))) - entropyQTilde μ (Real.log μ + s)
  have hg_deriv : ∀ s, HasDerivAt g
      ((Real.exp (Real.log μ - (ε₁ + K * (s - δ₁))) - μ) * (-K) -
        (Real.exp (Real.log μ + s) - μ) * 1) s := fun s ↦ by
    have hu : HasDerivAt (fun t : ℝ ↦ Real.log μ - (ε₁ + K * (t - δ₁))) (-K) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ε₁ + K * (t - δ₁)) K s := by
        simpa using (((hasDerivAt_id' s).sub_const δ₁).const_mul K).const_add ε₁
      simpa using h1.const_sub (Real.log μ)
    have hv : HasDerivAt (fun t : ℝ ↦ Real.log μ + t) 1 s :=
      (hasDerivAt_id' s).const_add (Real.log μ)
    exact ((hasDerivAt_entropyQTilde μ _).comp s hu).fun_sub
      ((hasDerivAt_entropyQTilde μ _).comp s hv)
  have hg_mono : MonotoneOn g (Icc δ₁ δ₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc δ₁ δ₂)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc, mem_Ioo] at hs
    rw [(hg_deriv s).deriv]
    have hs0 : 0 ≤ s := hδ₁.trans hs.1.le
    have harg : s ≤ ε₁ + K * (s - δ₁) := by
      nlinarith [hs.1.le]
    have hexp_u : Real.exp (Real.log μ - (ε₁ + K * (s - δ₁))) ≤ μ * Real.exp (-s) := by
      rw [Real.exp_sub, Real.exp_log hμ, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hμ.le (Real.exp_pos _) (Real.exp_le_exp.mpr harg)
    have hsK : Real.exp s ≤ K := Real.exp_le_exp.mpr (by dsimp [δ₂] at hs; linarith [hs.2])
    have hexp_v : Real.exp (Real.log μ + s) - μ = μ * Real.exp s * (1 - Real.exp (-s)) := by
      rw [Real.exp_add, Real.exp_log hμ, Real.exp_neg]
      have hsne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
      field_simp
    have h1s : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hstep1 : μ * (1 - Real.exp (-s)) ≤
        μ - Real.exp (Real.log μ - (ε₁ + K * (s - δ₁))) := by linarith
    have hstep2 : Real.exp s * (μ * (1 - Real.exp (-s))) ≤
        K * (μ - Real.exp (Real.log μ - (ε₁ + K * (s - δ₁)))) := by
      refine (mul_le_mul_of_nonneg_right hsK (mul_nonneg hμ.le h1s)).trans ?_
      exact mul_le_mul_of_nonneg_left hstep1 (by positivity)
    linarith
  have hg0 : g δ₁ ≤ g δ₂ := hg_mono ⟨le_rfl, hδ₁₂⟩ ⟨hδ₁₂, le_rfl⟩ hδ₁₂
  have hg_at : g δ₁ = 0 := by
    simp only [g, sub_self, mul_zero, add_zero]
    rw [show Real.log μ - ε₁ = branchNegOf μ w₁ by dsimp [ε₁]; ring,
      show Real.log μ + δ₁ = w₁ by dsimp [δ₁]; ring, entropyQTilde_branchNegOf hμ w₁, sub_self]
  have hQ2 : entropyQTilde μ (branchNegOf μ w₂) ≤
      entropyQTilde μ (Real.log μ - (ε₁ + K * (δ₂ - δ₁))) := by
    rw [entropyQTilde_branchNegOf hμ w₂, show w₂ = Real.log μ + δ₂ by dsimp [δ₂]; ring]
    linarith
  have hle_b : Real.log μ - (ε₁ + K * (δ₂ - δ₁)) ≤ branchNegOf μ w₂ := by
    have hnonneg : 0 ≤ ε₁ + K * (δ₂ - δ₁) := add_nonneg (hδ₁.trans hε₁_ge)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hδ₁₂))
    exact ((strictAntiOn_entropyQTilde hμ).le_iff_ge (branchNegOf_le_log μ w₂)
      (sub_le_self _ hnonneg)).mp hQ2
  have hanti : branchNegOf μ w₂ ≤ branchNegOf μ w₁ := by
    have hQw : entropyQTilde μ w₁ ≤ entropyQTilde μ w₂ :=
      (strictMonoOn_entropyQTilde hμ).monotoneOn hw₁ (hw₁.trans hw₁₂) hw₁₂
    rw [← entropyQTilde_branchNegOf hμ w₁, ← entropyQTilde_branchNegOf hμ w₂] at hQw
    exact ((strictAntiOn_entropyQTilde hμ).le_iff_ge
      (branchNegOf_le_log μ w₁) (branchNegOf_le_log μ w₂)).mp hQw
  rw [abs_of_nonneg (sub_nonneg.mpr hanti), abs_sub_comm w₁ w₂,
    abs_of_nonneg (sub_nonneg.mpr hw₁₂)]
  dsimp [ε₁, δ₁, δ₂] at hle_b
  linarith

private lemma branchPosOf_lipschitz_left {μ M w₁ w₂ : ℝ} (hμ : 0 < μ) (hlog : -M ≤ Real.log μ)
    (hw₁ : -M ≤ w₁) (hw₁₂ : w₁ ≤ w₂) (hw₂ : w₂ ≤ Real.log μ) :
    |branchPosOf μ w₁ - branchPosOf μ w₂| ≤ Real.exp (Real.log μ + M) * |w₁ - w₂| := by
  let D : ℝ := Real.log μ + M
  have hD : 0 ≤ D := by dsimp [D]; linarith
  let K : ℝ := Real.exp D
  have hK1 : 1 ≤ K := Real.one_le_exp hD
  let δ₁ : ℝ := Real.log μ - w₁
  let δ₂ : ℝ := Real.log μ - w₂
  let ε₂ : ℝ := branchPosOf μ w₂ - Real.log μ
  have hδ₂ : 0 ≤ δ₂ := sub_nonneg.mpr hw₂
  have hδ₂₁ : δ₂ ≤ δ₁ := sub_le_sub_left hw₁₂ _
  have hε₂ : 0 ≤ ε₂ := sub_nonneg.mpr (log_le_branchPosOf μ w₂)
  have hε₂_le_D : ε₂ ≤ D := by
    have hQ : entropyQTilde μ (Real.log μ + ε₂) ≤ entropyQTilde μ (Real.log μ + δ₂) := by
      rw [show Real.log μ + ε₂ = branchPosOf μ w₂ by dsimp [ε₂]; ring,
        entropyQTilde_branchPosOf hμ w₂, show w₂ = Real.log μ - δ₂ by dsimp [δ₂]; ring]
      exact entropyQTilde_log_sub_le_add hμ hδ₂
    have hle : Real.log μ + ε₂ ≤ Real.log μ + δ₂ :=
      ((strictMonoOn_entropyQTilde hμ).le_iff_le
        (le_add_of_nonneg_right hε₂) (le_add_of_nonneg_right hδ₂)).mp hQ
    dsimp [D, δ₂] at *; linarith
  have hδ₂_le_Kε₂ : δ₂ ≤ K * ε₂ := by
    have hlow := entropyQTilde_sub_min_ge_sq_on hμ hlog (hw₁.trans hw₁₂)
    have hhigh : entropyQTilde μ (branchPosOf μ w₂) - entropyQTilde μ (Real.log μ) ≤
        μ * Real.exp D * ε₂ ^ 2 / 2 := by
      have hdiff : entropyQTilde μ (branchPosOf μ w₂) - entropyQTilde μ (Real.log μ) =
          μ * (Real.exp ε₂ - 1 - ε₂) := by
        have hb : branchPosOf μ w₂ = Real.log μ + ε₂ := by dsimp [ε₂]; ring
        simp only [hb, entropyQTilde, Real.exp_add, Real.exp_log hμ]
        ring
      rw [hdiff, mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (exp_sub_one_sub_le hε₂ hε₂_le_D) hμ.le
    rw [entropyQTilde_branchPosOf hμ w₂] at hhigh
    have hsq0 : Real.exp (-M) / 2 * δ₂ ^ 2 ≤ μ * Real.exp D * ε₂ ^ 2 / 2 := by
      dsimp [δ₂]; linarith
    have hsq : δ₂ ^ 2 ≤ (K * ε₂) ^ 2 := by
      have hfac : (K * ε₂) ^ 2 = (μ * Real.exp D * ε₂ ^ 2 / 2) / (Real.exp (-M) / 2) := by
        dsimp [K, D]
        have hμe : μ = Real.exp (Real.log μ) := (Real.exp_log hμ).symm
        nth_rw 2 [hμe]
        have hene : Real.exp (-M) ≠ 0 := (Real.exp_pos (-M)).ne'
        rw [mul_pow, ← Real.exp_nat_mul]
        rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [eq_div_iff hene, mul_right_comm _ (ε₂ ^ 2), ← Real.exp_add, ← Real.exp_add]
        push_cast
        congr 2; ring
      rw [hfac]
      exact (le_div_iff₀ (div_pos (Real.exp_pos (-M)) (by norm_num))).mpr (by linarith)
    nlinarith [mul_nonneg (by positivity : 0 ≤ K) hε₂]
  let g : ℝ → ℝ := fun s ↦
    entropyQTilde μ (Real.log μ + (ε₂ + K * (s - δ₂))) - entropyQTilde μ (Real.log μ - s)
  have hg_deriv : ∀ s, HasDerivAt g
      ((Real.exp (Real.log μ + (ε₂ + K * (s - δ₂))) - μ) * K -
        (Real.exp (Real.log μ - s) - μ) * (-1)) s := fun s ↦ by
    have hu : HasDerivAt (fun t : ℝ ↦ Real.log μ + (ε₂ + K * (t - δ₂))) K s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ε₂ + K * (t - δ₂)) K s := by
        simpa using (((hasDerivAt_id' s).sub_const δ₂).const_mul K).const_add ε₂
      simpa using h1.const_add (Real.log μ)
    have hv : HasDerivAt (fun t : ℝ ↦ Real.log μ - t) (-1) s :=
      (hasDerivAt_id' s).const_sub (Real.log μ)
    exact ((hasDerivAt_entropyQTilde μ _).comp s hu).fun_sub
      ((hasDerivAt_entropyQTilde μ _).comp s hv)
  have hg_mono : MonotoneOn g (Icc δ₂ δ₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc δ₂ δ₁)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc, mem_Ioo] at hs
    rw [(hg_deriv s).deriv]
    have hs_ge : δ₂ ≤ s := hs.1.le
    have harg_nonneg : 0 ≤ ε₂ + K * (s - δ₂) :=
      add_nonneg hε₂ (mul_nonneg (by positivity) (by linarith))
    have hexp_ge : ε₂ + K * (s - δ₂) ≤ Real.exp (ε₂ + K * (s - δ₂)) - 1 := by
      linarith [Real.add_one_le_exp (ε₂ + K * (s - δ₂))]
    have hK_sq : s ≤ K * (ε₂ + K * (s - δ₂)) := by
      have hKK : 1 ≤ K * K := by nlinarith
      nlinarith
    have h1 : Real.exp (Real.log μ + (ε₂ + K * (s - δ₂))) - μ =
        μ * (Real.exp (ε₂ + K * (s - δ₂)) - 1) := by
      rw [Real.exp_add, Real.exp_log hμ]; ring
    have h2 : μ - Real.exp (Real.log μ - s) = μ * (1 - Real.exp (-s)) := by
      rw [Real.exp_sub, Real.exp_log hμ, Real.exp_neg]; ring
    have h3 : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
    have hmul : μ * (1 - Real.exp (-s)) ≤ μ * (K * (Real.exp (ε₂ + K * (s - δ₂)) - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hμ.le
      exact h3.trans (hK_sq.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity)))
    rw [h1]
    linarith [h2, hmul]
  have hg0 : g δ₂ ≤ g δ₁ := hg_mono ⟨le_rfl, hδ₂₁⟩ ⟨hδ₂₁, le_rfl⟩ hδ₂₁
  have hg_at : g δ₂ = 0 := by
    simp only [g, sub_self, mul_zero, add_zero]
    rw [show Real.log μ + ε₂ = branchPosOf μ w₂ by dsimp [ε₂]; ring,
      show Real.log μ - δ₂ = w₂ by dsimp [δ₂]; ring, entropyQTilde_branchPosOf hμ w₂, sub_self]
  have hQ1 : entropyQTilde μ (branchPosOf μ w₁) ≤
      entropyQTilde μ (Real.log μ + (ε₂ + K * (δ₁ - δ₂))) := by
    rw [entropyQTilde_branchPosOf hμ w₁, show w₁ = Real.log μ - δ₁ by dsimp [δ₁]; ring]
    linarith
  have hle_b : branchPosOf μ w₁ ≤ Real.log μ + (ε₂ + K * (δ₁ - δ₂)) := by
    have hnonneg : 0 ≤ ε₂ + K * (δ₁ - δ₂) := add_nonneg hε₂
      (mul_nonneg (by positivity) (sub_nonneg.mpr hδ₂₁))
    exact ((strictMonoOn_entropyQTilde hμ).le_iff_le (log_le_branchPosOf μ w₁)
      (le_add_of_nonneg_right hnonneg)).mp hQ1
  have hanti : branchPosOf μ w₂ ≤ branchPosOf μ w₁ := by
    have hQw : entropyQTilde μ w₂ ≤ entropyQTilde μ w₁ :=
      (strictAntiOn_entropyQTilde hμ).antitoneOn (hw₁₂.trans hw₂) hw₂ hw₁₂
    rw [← entropyQTilde_branchPosOf hμ w₁, ← entropyQTilde_branchPosOf hμ w₂] at hQw
    exact ((strictMonoOn_entropyQTilde hμ).le_iff_le
      (log_le_branchPosOf μ w₂) (log_le_branchPosOf μ w₁)).mp hQw
  rw [abs_of_nonneg (sub_nonneg.mpr hanti), abs_sub_comm w₁ w₂,
    abs_of_nonneg (sub_nonneg.mpr hw₁₂)]
  dsimp [ε₂, δ₁, δ₂] at hle_b
  linarith

/-- On any compact interval $[-M, M]$ with $-M \le \ln \mu$, `branchNegOf μ` is Lipschitz. -/
lemma exists_lipschitzOn_branchNegOf_Icc {μ M : ℝ} (hμ : 0 < μ) (hlog : -M ≤ Real.log μ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (branchNegOf μ) (Icc (-M) M) := by
  by_cases hM : M < 0
  · refine ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx _ _ ↦ ?_⟩
    exfalso; linarith [hx.1, hx.2]
  have hM0 : 0 ≤ M := not_lt.mp hM
  let K : ℝ≥0 := ⟨Real.exp (2 * M), (Real.exp_pos _).le⟩
  have hK1 : (1 : ℝ) ≤ K := Real.one_le_exp (by linarith)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm x y, dist_comm (branchNegOf μ x)]
    exact this y hy x hx (not_le.mp hxy).le
  simp only [Real.dist_eq]
  rcases le_total y (Real.log μ) with hyL | hyL
  · rw [branchNegOf_eq_self hμ (hxy.trans hyL), branchNegOf_eq_self hμ hyL]
    exact le_mul_of_one_le_left (abs_nonneg _) hK1
  · rcases le_total (Real.log μ) x with hxL | hxL
    · exact branchNegOf_lipschitz_right hμ hlog hxL hxy hy.2
    · have h1 : |branchNegOf μ x - Real.log μ| = Real.log μ - x := by
        rw [branchNegOf_eq_self hμ hxL, abs_of_nonpos (sub_nonpos.mpr hxL), neg_sub]
      have h2 := branchNegOf_lipschitz_right hμ hlog le_rfl hyL hy.2
      rw [branchNegOf_eq_self hμ le_rfl, abs_of_nonpos (sub_nonpos.mpr hyL), neg_sub] at h2
      calc
        |branchNegOf μ x - branchNegOf μ y|
          ≤ |branchNegOf μ x - Real.log μ| + |Real.log μ - branchNegOf μ y| := abs_sub_le _ _ _
        _ ≤ K * (Real.log μ - x) + K * (y - Real.log μ) := by
            rw [h1]
            exact add_le_add (le_mul_of_one_le_left (sub_nonneg.mpr hxL) hK1) h2
        _ = K * |x - y| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; ring

/-- On any compact interval $[-M, M]$ with $-M \le \ln \mu$, `branchPosOf μ` is Lipschitz. -/
lemma exists_lipschitzOn_branchPosOf_Icc {μ M : ℝ} (hμ : 0 < μ) (hlog : -M ≤ Real.log μ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (branchPosOf μ) (Icc (-M) M) := by
  let K : ℝ≥0 := ⟨Real.exp (Real.log μ + M), (Real.exp_pos _).le⟩
  have hK1 : (1 : ℝ) ≤ K := Real.one_le_exp (by linarith)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm x y, dist_comm (branchPosOf μ x)]
    exact this y hy x hx (not_le.mp hxy).le
  simp only [Real.dist_eq]
  rcases le_total (Real.log μ) x with hxL | hxL
  · rw [branchPosOf_eq_self hμ hxL, branchPosOf_eq_self hμ (hxL.trans hxy)]
    exact le_mul_of_one_le_left (abs_nonneg _) hK1
  · rcases le_total y (Real.log μ) with hyL | hyL
    · exact branchPosOf_lipschitz_left hμ hlog hx.1 hxy hyL
    · have h1 := branchPosOf_lipschitz_left hμ hlog hx.1 hxL le_rfl
      rw [branchPosOf_eq_self hμ le_rfl, abs_of_nonpos (sub_nonpos.mpr hxL), neg_sub] at h1
      have h2 : |Real.log μ - branchPosOf μ y| = y - Real.log μ := by
        rw [branchPosOf_eq_self hμ hyL, abs_of_nonpos (sub_nonpos.mpr hyL), neg_sub]
      calc
        |branchPosOf μ x - branchPosOf μ y|
          ≤ |branchPosOf μ x - Real.log μ| + |Real.log μ - branchPosOf μ y| := abs_sub_le _ _ _
        _ ≤ K * (Real.log μ - x) + K * (y - Real.log μ) := by
            rw [h2]
            exact add_le_add h1 (le_mul_of_one_le_left (sub_nonneg.mpr hyL) hK1)
        _ = K * |x - y| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; ring

/-- Continuity of `branchNegOf μ` on $\mathbb{R}$. -/
lemma continuous_branchNegOf (μ : ℝ) : Continuous (branchNegOf μ) := by
  by_cases hμ : 0 < μ
  · refine continuous_iff_continuousAt.mpr fun w ↦ ?_
    let M : ℝ := max |w| |Real.log μ| + 1
    have hlog : -M ≤ Real.log μ := by
      dsimp [M]; linarith [neg_abs_le (Real.log μ), le_max_right |w| |Real.log μ|]
    obtain ⟨K, hK⟩ := exists_lipschitzOn_branchNegOf_Icc hμ hlog
    have hnhds : Icc (-M) M ∈ 𝓝 w := Icc_mem_nhds
      (by dsimp [M]; linarith [neg_abs_le w, le_max_left |w| |Real.log μ|])
      (by dsimp [M]; linarith [le_abs_self w, le_max_left |w| |Real.log μ|])
    exact hK.continuousOn.continuousAt hnhds
  · have hconst : branchNegOf μ = fun _ ↦ Real.log μ := by
      ext w
      rw [branchNegOf_def, branchNeg_def, dite_eq_right (fun h ↦ hμ h.1)]
    rw [hconst]
    exact continuous_const

/-- Continuity of `branchPosOf μ` on $\mathbb{R}$. -/
lemma continuous_branchPosOf (μ : ℝ) : Continuous (branchPosOf μ) := by
  by_cases hμ : 0 < μ
  · refine continuous_iff_continuousAt.mpr fun w ↦ ?_
    let M : ℝ := max |w| |Real.log μ| + 1
    have hlog : -M ≤ Real.log μ := by
      dsimp [M]; linarith [neg_abs_le (Real.log μ), le_max_right |w| |Real.log μ|]
    obtain ⟨K, hK⟩ := exists_lipschitzOn_branchPosOf_Icc hμ hlog
    have hnhds : Icc (-M) M ∈ 𝓝 w := Icc_mem_nhds
      (by dsimp [M]; linarith [neg_abs_le w, le_max_left |w| |Real.log μ|])
      (by dsimp [M]; linarith [le_abs_self w, le_max_left |w| |Real.log μ|])
    exact hK.continuousOn.continuousAt hnhds
  · have hconst : branchPosOf μ = fun _ ↦ Real.log μ := by
      ext w
      rw [branchPosOf_def, branchPos_def, dite_eq_right (fun h ↦ hμ h.1)]
    rw [hconst]
    exact continuous_const

/-- Measurability of `branchNegOf μ`. -/
lemma measurable_branchNegOf (μ : ℝ) : Measurable (branchNegOf μ) :=
  (continuous_branchNegOf μ).measurable

/-- Measurability of `branchPosOf μ`. -/
lemma measurable_branchPosOf (μ : ℝ) : Measurable (branchPosOf μ) :=
  (continuous_branchPosOf μ).measurable

/-- Left nutrient branch $v_- \le \mu$ solving $Q_\mu(v_-) = Q_\mu(v_0)$ for $v_0 > 0$. -/
def vBranchNegOf (μ v₀ : ℝ) : ℝ := Real.exp (branchNegOf μ (Real.log v₀))

/-- Definitional unfolding of `Papers.arxiv_2209_00100.vBranchNegOf`. -/
lemma vBranchNegOf_def (μ v₀ : ℝ) :
    vBranchNegOf μ v₀ = Real.exp (branchNegOf μ (Real.log v₀)) := by rfl

/-- Right nutrient branch $v_+ \ge \mu$ solving $Q_\mu(v_+) = Q_\mu(v_0)$ for $v_0 > 0$. -/
def vBranchPosOf (μ v₀ : ℝ) : ℝ := Real.exp (branchPosOf μ (Real.log v₀))

/-- Definitional unfolding of `Papers.arxiv_2209_00100.vBranchPosOf`. -/
lemma vBranchPosOf_def (μ v₀ : ℝ) :
    vBranchPosOf μ v₀ = Real.exp (branchPosOf μ (Real.log v₀)) := by rfl

/-- Strict positivity of `vBranchNegOf μ v₀`. -/
lemma vBranchNegOf_pos (μ v₀ : ℝ) : 0 < vBranchNegOf μ v₀ := Real.exp_pos _

/-- Strict positivity of `vBranchPosOf μ v₀`. -/
lemma vBranchPosOf_pos (μ v₀ : ℝ) : 0 < vBranchPosOf μ v₀ := Real.exp_pos _

/-- For $\mu > 0$, `vBranchNegOf μ v₀ ≤ μ`. -/
lemma vBranchNegOf_le_mu {μ : ℝ} (hμ : 0 < μ) (v₀ : ℝ) : vBranchNegOf μ v₀ ≤ μ := by
  rw [vBranchNegOf_def]
  conv_rhs => rw [← Real.exp_log hμ]
  exact Real.exp_le_exp.mpr (branchNegOf_le_log μ (Real.log v₀))

/-- For $\mu > 0$, `μ ≤ vBranchPosOf μ v₀`. -/
lemma mu_le_vBranchPosOf {μ : ℝ} (hμ : 0 < μ) (v₀ : ℝ) : μ ≤ vBranchPosOf μ v₀ := by
  rw [vBranchPosOf_def]
  conv_lhs => rw [← Real.exp_log hμ]
  exact Real.exp_le_exp.mpr (log_le_branchPosOf μ (Real.log v₀))

/-- For $\mu > 0$, $v_0 > 0$, and $v_0 \ne \mu$, `vBranchNegOf μ v₀ < μ`. -/
lemma vBranchNegOf_lt_mu {μ v₀ : ℝ} (hμ : 0 < μ) (hv₀ : 0 < v₀) (hne : v₀ ≠ μ) :
    vBranchNegOf μ v₀ < μ := by
  rw [vBranchNegOf_def]
  conv_rhs => rw [← Real.exp_log hμ]
  refine Real.exp_lt_exp.mpr (branchNegOf_lt_log_of_ne hμ fun hlog ↦ hne ?_)
  exact Real.log_injOn_pos hv₀ hμ hlog

/-- For $\mu > 0$, $v_0 > 0$, and $v_0 \ne \mu$, `μ < vBranchPosOf μ v₀`. -/
lemma mu_lt_vBranchPosOf {μ v₀ : ℝ} (hμ : 0 < μ) (hv₀ : 0 < v₀) (hne : v₀ ≠ μ) :
    μ < vBranchPosOf μ v₀ := by
  rw [vBranchPosOf_def]
  conv_lhs => rw [← Real.exp_log hμ]
  refine Real.exp_lt_exp.mpr (log_lt_branchPosOf_of_ne hμ fun hlog ↦ hne ?_)
  exact Real.log_injOn_pos hv₀ hμ hlog

/-- For $0 < v_0 \le \mu$, `vBranchNegOf μ v₀ = v₀`. -/
lemma vBranchNegOf_eq_self {μ v₀ : ℝ} (hμ : 0 < μ) (hv₀ : 0 < v₀) (hle : v₀ ≤ μ) :
    vBranchNegOf μ v₀ = v₀ := by
  rw [vBranchNegOf_def, branchNegOf_eq_self hμ (Real.log_le_log hv₀ hle), Real.exp_log hv₀]

/-- For $0 < \mu \le v_0$, `vBranchPosOf μ v₀ = v₀`. -/
lemma vBranchPosOf_eq_self {μ v₀ : ℝ} (hμ : 0 < μ) (hle : μ ≤ v₀) :
    vBranchPosOf μ v₀ = v₀ := by
  have hv₀ : 0 < v₀ := hμ.trans_le hle
  rw [vBranchPosOf_def, branchPosOf_eq_self hμ (Real.log_le_log hμ hle), Real.exp_log hv₀]

/-- Conservation of $Q_\mu$ along `vBranchNegOf` for $\mu > 0$ and $v_0 > 0$. -/
lemma entropyQ_vBranchNegOf {μ v₀ : ℝ} (hμ : 0 < μ) (hv₀ : 0 < v₀) :
    entropyQ μ (vBranchNegOf μ v₀) = entropyQ μ v₀ := by
  rw [vBranchNegOf_def, entropyQ_eq_entropyQTilde_log μ (Real.exp_pos _), Real.log_exp,
    entropyQTilde_branchNegOf hμ, ← entropyQ_eq_entropyQTilde_log μ hv₀]

/-- Conservation of $Q_\mu$ along `vBranchPosOf` for $\mu > 0$ and $v_0 > 0$. -/
lemma entropyQ_vBranchPosOf {μ v₀ : ℝ} (hμ : 0 < μ) (hv₀ : 0 < v₀) :
    entropyQ μ (vBranchPosOf μ v₀) = entropyQ μ v₀ := by
  rw [vBranchPosOf_def, entropyQ_eq_entropyQTilde_log μ (Real.exp_pos _), Real.log_exp,
    entropyQTilde_branchPosOf hμ, ← entropyQ_eq_entropyQTilde_log μ hv₀]

/-- Measurability of `vBranchNegOf μ`. -/
lemma measurable_vBranchNegOf (μ : ℝ) : Measurable (vBranchNegOf μ) :=
  ((measurable_branchNegOf μ).comp Real.measurable_log).exp

/-- Measurability of `vBranchPosOf μ`. -/
lemma measurable_vBranchPosOf (μ : ℝ) : Measurable (vBranchPosOf μ) :=
  ((measurable_branchPosOf μ).comp Real.measurable_log).exp

/-! ### Auxiliary cubic-coercive antiderivative `phiAux` -/

/-- Auxiliary monotone antiderivative
$\Phi(x, w) = \int_0^w |\widetilde{Q}_\mu(w_0(x)) - \widetilde{Q}_\mu(t)|\,dt$. -/
def phiAux (μ : ℝ) (w₀ : ℝ → ℝ) (x w : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..w, |entropyQTilde μ (w₀ x) - entropyQTilde μ t|

/-- Definitional unfolding of `Papers.arxiv_2209_00100.phiAux`. -/
lemma phiAux_def (μ : ℝ) (w₀ : ℝ → ℝ) (x w : ℝ) :
    phiAux μ w₀ x w = ∫ t in (0 : ℝ)..w, |entropyQTilde μ (w₀ x) - entropyQTilde μ t| := by rfl

/-- Fundamental theorem of calculus derivative of `phiAux μ w₀ x` with respect to `w`. -/
lemma hasDerivAt_phiAux (μ : ℝ) (w₀ : ℝ → ℝ) (x w : ℝ) :
    HasDerivAt (phiAux μ w₀ x) |entropyQTilde μ (w₀ x) - entropyQTilde μ w| w := by
  have hc : Continuous (fun t ↦ |entropyQTilde μ (w₀ x) - entropyQTilde μ t|) :=
    (continuous_const.sub (continuous_entropyQTilde μ)).abs
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 w) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Continuity of `w ↦ phiAux μ w₀ x w`. -/
lemma continuous_phiAux_w (μ : ℝ) (w₀ : ℝ → ℝ) (x : ℝ) : Continuous (phiAux μ w₀ x) :=
  continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_phiAux μ w₀ x w).continuousAt

private lemma phiAux_sub_eq (μ : ℝ) (w₀ : ℝ → ℝ) (x w₁ w₂ : ℝ) :
    phiAux μ w₀ x w₂ - phiAux μ w₀ x w₁ =
      ∫ t in w₁..w₂, |entropyQTilde μ (w₀ x) - entropyQTilde μ t| := by
  have hc : Continuous (fun t ↦ |entropyQTilde μ (w₀ x) - entropyQTilde μ t|) :=
    (continuous_const.sub (continuous_entropyQTilde μ)).abs
  exact intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable 0 w₂) (hc.intervalIntegrable 0 w₁)

/-- Monotonicity of `w ↦ phiAux μ w₀ x w`. -/
lemma monotone_phiAux (μ : ℝ) (w₀ : ℝ → ℝ) (x : ℝ) : Monotone (phiAux μ w₀ x) := by
  intro w₁ w₂ hle
  rw [← sub_nonneg, phiAux_sub_eq]
  exact intervalIntegral.integral_nonneg hle fun t _ ↦ abs_nonneg _

/-- Lipschitz estimate for `phiAux` with respect to `x` via $|\widetilde{Q}_\mu(w_0(x)) -
\widetilde{Q}_\mu(w_0(y))|$. -/
lemma abs_phiAux_sub_x_le (μ : ℝ) (w₀ : ℝ → ℝ) (x y w : ℝ) :
    |phiAux μ w₀ x w - phiAux μ w₀ y w| ≤
      |w| * |entropyQTilde μ (w₀ x) - entropyQTilde μ (w₀ y)| := by
  have hx_cont : Continuous (fun t ↦ |entropyQTilde μ (w₀ x) - entropyQTilde μ t|) :=
    (continuous_const.sub (continuous_entropyQTilde μ)).abs
  have hy_cont : Continuous (fun t ↦ |entropyQTilde μ (w₀ y) - entropyQTilde μ t|) :=
    (continuous_const.sub (continuous_entropyQTilde μ)).abs
  rw [phiAux_def, phiAux_def, ← intervalIntegral.integral_sub
    (hx_cont.intervalIntegrable 0 w) (hy_cont.intervalIntegrable 0 w)]
  have hle :
      ‖∫ t in (0 : ℝ)..w, (|entropyQTilde μ (w₀ x) - entropyQTilde μ t| -
        |entropyQTilde μ (w₀ y) - entropyQTilde μ t|)‖ ≤
        |entropyQTilde μ (w₀ x) - entropyQTilde μ (w₀ y)| * |w - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
    rw [Real.norm_eq_abs]
    calc
      |(|entropyQTilde μ (w₀ x) - entropyQTilde μ t| -
          |entropyQTilde μ (w₀ y) - entropyQTilde μ t|)|
        ≤ |(entropyQTilde μ (w₀ x) - entropyQTilde μ t) -
            (entropyQTilde μ (w₀ y) - entropyQTilde μ t)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |entropyQTilde μ (w₀ x) - entropyQTilde μ (w₀ y)| := by ring_nf
  simpa [Real.norm_eq_abs, sub_zero, mul_comm] using hle

/-- Cubic coercivity of `phiAux` on $[-M, M]$:
$|w_1 - w_2|^3 \le 128 e^M |\Phi(x, w_1) - \Phi(x, w_2)|$. -/
lemma abs_sub_cube_le_abs_phiAux_sub (μ : ℝ) (w₀ : ℝ → ℝ) (x : ℝ) {M w₁ w₂ : ℝ}
    (hw₁ : w₁ ∈ Icc (-M) M) (hw₂ : w₂ ∈ Icc (-M) M) :
    |w₁ - w₂| ^ 3 ≤ 128 * Real.exp M * |phiAux μ w₀ x w₁ - phiAux μ w₀ x w₂| := by
  wlog hle : w₁ ≤ w₂ generalizing w₁ w₂
  · rw [abs_sub_comm w₁ w₂, abs_sub_comm (phiAux μ w₀ x w₁)]
    exact this hw₂ hw₁ (not_le.mp hle).le
  set L : ℝ := w₂ - w₁
  have hL : 0 ≤ L := sub_nonneg.mpr hle
  set f : ℝ → ℝ := fun t ↦ |entropyQTilde μ (w₀ x) - entropyQTilde μ t|
  have hf_cont : Continuous f := (continuous_const.sub (continuous_entropyQTilde μ)).abs
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t ↦ abs_nonneg _
  have hpt : ∀ t ∈ Icc w₁ (w₁ + L / 2),
      Real.exp (-M) * L ^ 2 / 16 ≤ f t + f (t + L / 2) + 2 * f (t + L / 4) := by
    intro t ht
    have htM : t ∈ Icc (-M) M :=
      ⟨hw₁.1.trans ht.1, ht.2.trans (by dsimp [L]; linarith [hw₂.2])⟩
    have ht2M : t + L / 2 ∈ Icc (-M) M :=
      ⟨hw₁.1.trans (by linarith [ht.1]), by dsimp [L]; linarith [ht.2, hw₂.2]⟩
    have hmid := entropyQTilde_midpoint_le μ htM ht2M
    rw [show (t + (t + L / 2)) / 2 = t + L / 4 by ring,
      show (t - (t + L / 2)) ^ 2 = L ^ 2 / 4 by ring] at hmid
    have hQ : Real.exp (-M) * L ^ 2 / 16 ≤
        (entropyQTilde μ t - entropyQTilde μ (w₀ x)) +
        (entropyQTilde μ (t + L / 2) - entropyQTilde μ (w₀ x)) -
        2 * (entropyQTilde μ (t + L / 4) - entropyQTilde μ (w₀ x)) := by linarith
    refine hQ.trans ?_
    have h1 : entropyQTilde μ t - entropyQTilde μ (w₀ x) ≤ f t := by
      dsimp [f]; rw [abs_sub_comm]; exact le_abs_self _
    have h2 : entropyQTilde μ (t + L / 2) - entropyQTilde μ (w₀ x) ≤ f (t + L / 2) := by
      dsimp [f]; rw [abs_sub_comm]; exact le_abs_self _
    have h3 : -(entropyQTilde μ (t + L / 4) - entropyQTilde μ (w₀ x)) ≤ f (t + L / 4) := by
      dsimp [f]; rw [neg_sub]; exact le_abs_self _
    linarith
  have hint :
      ∫ t in w₁..(w₁ + L / 2), (Real.exp (-M) * L ^ 2 / 16) ≤
        ∫ t in w₁..(w₁ + L / 2), (f t + f (t + L / 2) + 2 * f (t + L / 4)) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ hpt
    exact ((hf_cont.add (hf_cont.comp (continuous_id.add continuous_const))).add
      (continuous_const.mul (hf_cont.comp (continuous_id.add continuous_const)))).intervalIntegrable
      _ _
  have hlhs : ∫ _ in w₁..(w₁ + L / 2), (Real.exp (-M) * L ^ 2 / 16) =
      Real.exp (-M) * L ^ 3 / 32 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hrhs_split :
      ∫ t in w₁..(w₁ + L / 2), (f t + f (t + L / 2) + 2 * f (t + L / 4)) =
        (∫ t in w₁..(w₁ + L / 2), f t) + (∫ t in w₁..(w₁ + L / 2), f (t + L / 2)) +
          2 * (∫ t in w₁..(w₁ + L / 2), f (t + L / 4)) := by
    have hA : IntervalIntegrable f volume w₁ (w₁ + L / 2) := hf_cont.intervalIntegrable _ _
    have hB : IntervalIntegrable (fun t ↦ f (t + L / 2)) volume w₁ (w₁ + L / 2) :=
      (hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    have hC : IntervalIntegrable (fun t ↦ f (t + L / 4)) volume w₁ (w₁ + L / 2) :=
      (hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hA.add hB) (hC.const_mul 2),
      intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul]
  have hI1 : (∫ t in w₁..(w₁ + L / 2), f t) ≤ ∫ t in w₁..w₂, f t :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by dsimp [L]; linarith)
      (ae_of_all _ hf_nonneg) (hf_cont.intervalIntegrable _ _)
  have hI2 : (∫ t in w₁..(w₁ + L / 2), f (t + L / 2)) ≤ ∫ t in w₁..w₂, f t := by
    rw [intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by dsimp [L]; linarith) (ae_of_all _ hf_nonneg) (hf_cont.intervalIntegrable _ _)
  have hI3 : (∫ t in w₁..(w₁ + L / 2), f (t + L / 4)) ≤ ∫ t in w₁..w₂, f t := by
    rw [intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by dsimp [L]; linarith) (ae_of_all _ hf_nonneg) (hf_cont.intervalIntegrable _ _)
  have hmain : Real.exp (-M) * L ^ 3 / 32 ≤ 4 * (∫ t in w₁..w₂, f t) := by linarith
  have hphi : ∫ t in w₁..w₂, f t = |phiAux μ w₀ x w₁ - phiAux μ w₀ x w₂| := by
    rw [← phiAux_sub_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_phiAux μ w₀ x hle))]
  rw [hphi] at hmain
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  change L ^ 3 ≤ _
  calc
    L ^ 3 = 32 * Real.exp M * (Real.exp (-M) * L ^ 3 / 32) := by
      rw [Real.exp_neg]
      field_simp
    _ ≤ 32 * Real.exp M * (4 * |phiAux μ w₀ x w₁ - phiAux μ w₀ x w₂|) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 128 * Real.exp M * |phiAux μ w₀ x w₁ - phiAux μ w₀ x w₂| := by ring

/-- Strict monotonicity of `w ↦ phiAux μ w₀ x w`. -/
lemma strictMono_phiAux (μ : ℝ) (w₀ : ℝ → ℝ) (x : ℝ) : StrictMono (phiAux μ w₀ x) := by
  intro w₁ w₂ hlt
  refine lt_of_le_of_ne (monotone_phiAux μ w₀ x hlt.le) fun heq ↦ ?_
  let M : ℝ := max |w₁| |w₂|
  have hw₁ : w₁ ∈ Icc (-M) M :=
    ⟨by dsimp [M]; linarith [neg_abs_le w₁, le_max_left |w₁| |w₂|],
     by dsimp [M]; linarith [le_abs_self w₁, le_max_left |w₁| |w₂|]⟩
  have hw₂ : w₂ ∈ Icc (-M) M :=
    ⟨by dsimp [M]; linarith [neg_abs_le w₂, le_max_right |w₁| |w₂|],
     by dsimp [M]; linarith [le_abs_self w₂, le_max_right |w₁| |w₂|]⟩
  have hcube := abs_sub_cube_le_abs_phiAux_sub μ w₀ x hw₁ hw₂
  rw [heq, sub_self, abs_zero, mul_zero] at hcube
  have hpos : 0 < |w₁ - w₂| ^ 3 := pow_pos (abs_sub_pos.mpr hlt.ne) 3
  linarith

end

end Papers.arxiv_2209_00100
