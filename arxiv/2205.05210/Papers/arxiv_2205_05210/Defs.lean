module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Core Taylor Coefficients and Weighted Fock Spaces $\mathcal{F}^2_{\theta, \alpha}$

Foundational definitions and APIs for Jianjun Jin, Shuan Tang, and Xiaogao Feng, *Hilbert-type
operators acting between weighted Fock spaces* (`arXiv:2205.05210v1`, *Complex Anal. Oper. Theory*
**16**, 103 (2022)): origin Taylor coefficients and weighted Fock spaces $\mathcal{F}^2_{\theta,
\alpha}$.

## Main declarations

* `Papers.«arxiv-2205.05210».entireTaylorCoeff`
* `Papers.«arxiv-2205.05210».WeightedFockSpace`,
  `Papers.«arxiv-2205.05210».weightedFockPaperInner`

## Source correspondence

From `main.tex`: Section 1 (pp. 1--4: `WeightedFockSpace`,
`differentiable_tsum_of_summable_weightedFock`, `weightedFockPaperInner`).

## Formalization notes

None in this module (see `## Formalization Notes` in `Papers/arxiv-2205.05210/README.md` for minor
statement discrepancies in Sections 1, 2, and 6).
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology InnerProductSpace
open scoped ENNReal NNReal Real ComplexConjugate

private lemma completeSpace_of_linearIsometryEquiv {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (e : E ≃ₗᵢ[𝕜] F) :
    CompleteSpace E :=
  Metric.complete_of_cauchySeq_tendsto fun _ hu ↦ by
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    exact ⟨e.symm v, by
      simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
        (e.symm.continuous.tendsto v).comp hv⟩

theorem summable_add_sq_weight {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {a b : ℕ → ℂ}
    (ha : Summable (fun n ↦ w n * ‖a n‖ ^ 2)) (hb : Summable (fun n ↦ w n * ‖b n‖ ^ 2)) :
    Summable (fun n ↦ w n * ‖a n + b n‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw n) (sq_nonneg _))
    (fun n ↦ by
      have htri := norm_add_le (a n) (b n)
      have hsq : ‖a n + b n‖ ^ 2 ≤ 2 * (‖a n‖ ^ 2 + ‖b n‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a n‖ - ‖b n‖), norm_nonneg (a n + b n)]
      nlinarith [hw n]) ((ha.add hb).mul_left 2)

/-! ### 1. Origin Taylor Coefficients -/

/-- The `n`-th Taylor coefficient `(n!)⁻¹ * f^{(n)}(0)` of `f : ℂ → ℂ` at the origin. -/
def entireTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

theorem entireTaylorCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    entireTaylorCoeff f n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by rfl

@[simp, grind =] theorem entireTaylorCoeff_zero_apply (f : ℂ → ℂ) :
    entireTaylorCoeff f 0 = f 0 := by simp [entireTaylorCoeff_def]

@[simp, grind =] theorem entireTaylorCoeff_zero (n : ℕ) :
    entireTaylorCoeff (0 : ℂ → ℂ) n = 0 := by
  rw [entireTaylorCoeff_def, Pi.zero_def, iteratedDeriv_const]; split_ifs <;> simp

@[simp] theorem entireTaylorCoeff_const (c : ℂ) (n : ℕ) :
    entireTaylorCoeff (fun _ ↦ c) n = if n = 0 then c else 0 := by
  rw [entireTaylorCoeff_def, iteratedDeriv_const]; split_ifs with hn; · subst hn; simp
  · simp

@[simp] theorem entireTaylorCoeff_pow (m n : ℕ) :
    entireTaylorCoeff (fun z ↦ z ^ m) n = if n = m then 1 else 0 := by
  rw [entireTaylorCoeff_def, iteratedDeriv_fun_pow_zero]
  split_ifs with h; · subst h; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp

theorem entireTaylorCoeff_congr_nhds {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    entireTaylorCoeff f n = entireTaylorCoeff g n := by
  rw [entireTaylorCoeff_def, entireTaylorCoeff_def, h.iteratedDeriv_eq n]

private lemma entireTaylorCoeff_add_of_analyticAt {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    entireTaylorCoeff (f + g) n = entireTaylorCoeff f n + entireTaylorCoeff g n := by
  rw [entireTaylorCoeff_def, entireTaylorCoeff_def, entireTaylorCoeff_def, iteratedDeriv_add
    (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), mul_add]

theorem entireTaylorCoeff_add {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (n : ℕ) : entireTaylorCoeff (f + g) n = entireTaylorCoeff f n + entireTaylorCoeff g n :=
  entireTaylorCoeff_add_of_analyticAt (hf.analyticAt 0) (hg.analyticAt 0) n

theorem entireTaylorCoeff_add_on_ball {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    entireTaylorCoeff (f + g) n = entireTaylorCoeff f n + entireTaylorCoeff g n :=
  entireTaylorCoeff_add_of_analyticAt
    (hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
    (hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))) n

@[simp, grind =] theorem entireTaylorCoeff_neg (f : ℂ → ℂ) (n : ℕ) :
    entireTaylorCoeff (-f) n = -entireTaylorCoeff f n := by
  rw [entireTaylorCoeff_def, entireTaylorCoeff_def, iteratedDeriv_neg, mul_neg]

theorem entireTaylorCoeff_sub {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (n : ℕ) : entireTaylorCoeff (f - g) n = entireTaylorCoeff f n - entireTaylorCoeff g n := by
  rw [sub_eq_add_neg, entireTaylorCoeff_add hf hg.neg, entireTaylorCoeff_neg, sub_eq_add_neg]

theorem entireTaylorCoeff_sub_on_ball {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    entireTaylorCoeff (f - g) n = entireTaylorCoeff f n - entireTaylorCoeff g n := by
  rw [sub_eq_add_neg, entireTaylorCoeff_add_on_ball hf hg.neg, entireTaylorCoeff_neg,
    sub_eq_add_neg]

@[simp] theorem entireTaylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    entireTaylorCoeff (fun z ↦ c * f z) n = c * entireTaylorCoeff f n := by
  rw [entireTaylorCoeff_def, entireTaylorCoeff_def, iteratedDeriv_const_mul_field]; ring

@[simp, grind =] theorem entireTaylorCoeff_smul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    entireTaylorCoeff (c • f) n = c * entireTaylorCoeff f n :=
  entireTaylorCoeff_const_mul c f n

theorem hasSum_entireTaylorCoeff_mul_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n : ℕ ↦ entireTaylorCoeff f n * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun fun n ↦ by
    rw [entireTaylorCoeff_def, sub_zero, smul_eq_mul, smul_eq_mul]; ring

theorem hasSum_entireTaylorCoeff_mul_pow_on_ball {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ entireTaylorCoeff f n * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ by
    rw [entireTaylorCoeff_def, sub_zero, smul_eq_mul, smul_eq_mul]; ring

theorem hasSum_entireTaylorCoeff_mul_pow_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ entireTaylorCoeff f n * z ^ n) (f z) :=
  hasSum_entireTaylorCoeff_mul_pow_on_ball hf hz

@[simp, grind =] theorem diskHardy_taylorCoeffCLM_eq_entireTaylorCoeff (p : ℝ) [Fact (1 ≤ p)]
    (n : ℕ) (f : DiskHardySpace p) :
    DiskHardySpace.taylorCoeffCLM p n f = entireTaylorCoeff f n :=
  DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv p n f

theorem eq_of_entireTaylorCoeff_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ n : ℕ, entireTaylorCoeff f n = entireTaylorCoeff g n) : f = g :=
  funext fun z ↦ (hasSum_entireTaylorCoeff_mul_pow hf z).unique <| by
    simpa [h] using hasSum_entireTaylorCoeff_mul_pow hg z

theorem eqOn_ball_of_entireTaylorCoeff_eq {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (h : ∀ n : ℕ, entireTaylorCoeff f n = entireTaylorCoeff g n) :
    Set.EqOn f g (Metric.ball (0 : ℂ) 1) := fun _ hz ↦
  (hasSum_entireTaylorCoeff_mul_pow_ball hf hz).unique <| by
    simpa [h] using hasSum_entireTaylorCoeff_mul_pow_ball hg hz

/-- If `∑ a_n z^n` converges to `f z` on `Metric.ball (0 : ℂ) R` (`0 < R`), then `f` is holomorphic
on `Metric.ball (0 : ℂ) R` and `entireTaylorCoeff f n = a n`. -/
theorem entireTaylorCoeff_of_hasSum_ball {a : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) ∧ ∀ n : ℕ, entireTaylorCoeff f n = a n := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hrR ↦ ?_
    have hr_lt : (r : ℝ) < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp <| by
      rwa [ENNReal.ofReal_coe_nnreal]
    have hmem : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg r.coe_nonneg]; exact hr_lt
    have hzero : Tendsto (fun n : ℕ ↦ ‖a n * ((r : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa using (h _ hmem).summable.tendsto_atTop_zero.norm
    refine p.le_radius_of_eventually_le 1 ?_
    filter_upwards [(tendsto_order.mp hzero).2 1 zero_lt_one] with n hn
    rw [FormalMultilinearSeries.ofScalars_norm]
    simpa [norm_mul, norm_pow, Complex.norm_of_nonneg r.coe_nonneg] using hn.le
  have hfp : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal R) :=
    { r_le := hrad, r_pos := ENNReal.ofReal_pos.mpr hR
      hasSum := fun {y} hy ↦ by
        rw [Metric.eball_ofReal] at hy; rw [zero_add]
        exact (h y hy).congr_fun fun n ↦ by simp [p, mul_comm] }
  refine ⟨by simpa [Metric.eball_ofReal] using hfp.differentiableOn, fun n ↦ ?_⟩
  have hfac := hfp.factorial_smul (1 : ℂ) n
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, mul_one, smul_eq_mul,
    nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  rw [entireTaylorCoeff_def, ← hfac, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero n))]

theorem entireTaylorCoeff_of_hasSum_entire {a : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z : ℂ, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    Differentiable ℂ f ∧ ∀ n : ℕ, entireTaylorCoeff f n = a n :=
  ⟨fun z ↦ ((entireTaylorCoeff_of_hasSum_ball (by positivity : 0 < ‖z‖ + 1) fun w _ ↦ h w
    ).1).differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)),
    (entireTaylorCoeff_of_hasSum_ball zero_lt_one fun w _ ↦ h w).2⟩

/-! ### 2. Weighted Fock Spaces $\mathcal{F}^2_{\theta, \alpha}$ -/

theorem summable_rpow_neg_mul_pow_div_factorial {θ : ℝ} (hθ : 0 < θ) (α R : ℝ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ (-α) * (R ^ 2) ^ n / (n.factorial : ℝ)) := by
  obtain ⟨C, B, _, _, hCB⟩ :
      ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ n : ℕ, ((n : ℝ) + θ) ^ (-α) ≤ C * B ^ n := by
    rcases le_or_gt 0 (-α) with hα | hα
    · refine ⟨(1 + θ) ^ (-α), (2 : ℝ) ^ (-α), by positivity, by positivity, fun n ↦ ?_⟩
      have h2n : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      calc ((n : ℝ) + θ) ^ (-α)
          ≤ ((1 + θ) * (2 : ℝ) ^ n) ^ (-α) := Real.rpow_le_rpow (by positivity) (by nlinarith) hα
        _ = (1 + θ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ n := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
              zero_le_two, mul_comm (n : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    · refine ⟨θ ^ (-α), 1, by positivity, zero_lt_one, fun n ↦ ?_⟩
      rw [one_pow, mul_one]
      exact Real.rpow_le_rpow_of_nonpos hθ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hα.le
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial (B * R ^ 2)).mul_left C)
  calc ((n : ℝ) + θ) ^ (-α) * (R ^ 2) ^ n / (n.factorial : ℝ)
      ≤ (C * B ^ n) * (R ^ 2) ^ n / (n.factorial : ℝ) := by gcongr; exact hCB n
    _ = C * ((B * R ^ 2) ^ n / (n.factorial : ℝ)) := by rw [mul_assoc C, ← mul_pow, mul_div_assoc]

theorem summable_pow_of_summable_weightedFock {θ α : ℝ} (hθ : 0 < θ) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ α * ‖a n‖ ^ 2 * (n.factorial : ℝ))) (z : ℂ) :
    Summable (fun n : ℕ ↦ a n * z ^ n) := by
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((ha.add (summable_rpow_neg_mul_pow_div_factorial hθ α ‖z‖)).mul_left (1 / 2 : ℝ)))
  have hnθ : 0 < (n : ℝ) + θ := by positivity
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  set w : ℝ := ((n : ℝ) + θ) ^ α * (n.factorial : ℝ); have hw : 0 < w := by positivity
  set x : ℝ := Real.sqrt w * ‖a n‖; set y : ℝ := ‖z‖ ^ n / Real.sqrt w
  have hxy : ‖a n * z ^ n‖ = x * y := by
    rw [norm_mul, norm_pow]; dsimp only [x, y]; field_simp [(Real.sqrt_pos.mpr hw).ne']
  have hx2 : x ^ 2 = ((n : ℝ) + θ) ^ α * ‖a n‖ ^ 2 * (n.factorial : ℝ) := by
    dsimp only [x, w]; rw [mul_pow, Real.sq_sqrt hw.le]; ring
  have hy2 : y ^ 2 = ((n : ℝ) + θ) ^ (-α) * (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) := by
    rw [show y ^ 2 = (‖z‖ ^ 2) ^ n / (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)) by
      dsimp only [y, w]; rw [div_pow, Real.sq_sqrt hw.le, pow_right_comm ‖z‖ 2 n]]
    rw [Real.rpow_neg hnθ.le]; field_simp [hfac.ne', (Real.rpow_pos_of_pos hnθ α).ne']
  rw [hxy, ← hx2, ← hy2]; nlinarith [sq_nonneg (x - y)]

/-- **Remark 1.2**: if `∑ (n + θ)^α ‖a_n‖^2 n! < ∞` with `θ > 0`, then `z ↦ ∑' n, a n * z ^ n` is an
entire function on `ℂ`. -/
theorem differentiable_tsum_of_summable_weightedFock {θ α : ℝ} (hθ : 0 < θ) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ α * ‖a n‖ ^ 2 * (n.factorial : ℝ))) :
    Differentiable ℂ (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n) :=
  (entireTaylorCoeff_of_hasSum_entire fun z ↦
    (summable_pow_of_summable_weightedFock hθ ha z).hasSum).1

theorem entireTaylorCoeff_tsum_of_summable_weightedFock {θ α : ℝ} (hθ : 0 < θ) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ α * ‖a n‖ ^ 2 * (n.factorial : ℝ))) (n : ℕ) :
    entireTaylorCoeff (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) n = a n :=
  (entireTaylorCoeff_of_hasSum_entire fun z ↦
    (summable_pow_of_summable_weightedFock hθ ha z).hasSum).2 n

/-- The weighted Fock space $\mathcal{F}^2_{\theta, \alpha}$ of entire functions `f : ℂ → ℂ`
satisfying $\sum_{n=0}^\infty (n + \theta)^\alpha |a_n(f)|^2 n! < \infty$ when $\theta > 0$
(normalizing `(n + θ)^α` to `1` for `θ ≤ 0`). -/
structure WeightedFockSpace (θ α : ℝ) where
  /-- The underlying entire function `ℂ → ℂ`. -/
  toFun : ℂ → ℂ
  /-- Entirety on `ℂ`. -/
  differentiable' : Differentiable ℂ toFun
  /-- Weighted square-summability of the origin Taylor coefficients. -/
  summable_taylor_sq' : Summable (fun n : ℕ ↦ (if 0 < θ then ((n : ℝ) + θ) ^ α else 1) *
    ‖entireTaylorCoeff toFun n‖ ^ 2 * (n.factorial : ℝ))

namespace WeightedFockSpace

/-- The `n`-th Fock weight `(if 0 < θ then (n + θ)^α else 1) * n!`. -/
def fockWeight (θ α : ℝ) (n : ℕ) : ℝ :=
  (if 0 < θ then ((n : ℝ) + θ) ^ α else 1) * (n.factorial : ℝ)

theorem fockWeight_def (θ α : ℝ) (n : ℕ) :
    fockWeight θ α n = (if 0 < θ then ((n : ℝ) + θ) ^ α else 1) * (n.factorial : ℝ) := by rfl

theorem fockWeight_pos (θ α : ℝ) (n : ℕ) : 0 < fockWeight θ α n := by
  rw [fockWeight_def]; refine mul_pos ?_ (Nat.cast_pos.mpr n.factorial_pos)
  split_ifs with hθ; exacts [Real.rpow_pos_of_pos (by positivity) α, zero_lt_one]

instance instFunLike (θ α : ℝ) : FunLike (WeightedFockSpace θ α) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =] theorem coe_mk {θ α : ℝ} (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hs : Summable (fun n : ℕ ↦ (if 0 < θ then ((n : ℝ) + θ) ^ α else 1) *
      ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ))) (z : ℂ) :
    (⟨f, hf, hs⟩ : WeightedFockSpace θ α) z = f z := by rfl

@[ext] theorem ext {θ α : ℝ} {f g : WeightedFockSpace θ α} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

@[fun_prop] theorem differentiable {θ α : ℝ} (f : WeightedFockSpace θ α) :
    Differentiable ℂ (f : ℂ → ℂ) := f.differentiable'

@[fun_prop] theorem continuous {θ α : ℝ} (f : WeightedFockSpace θ α) :
    Continuous (f : ℂ → ℂ) := f.differentiable.continuous

theorem eq_of_entireTaylorCoeff_eq {θ α : ℝ} {f g : WeightedFockSpace θ α}
    (h : ∀ n : ℕ, entireTaylorCoeff f n = entireTaylorCoeff g n) : f = g :=
  DFunLike.coe_injective
    (Papers.arxiv_2205_05210.eq_of_entireTaylorCoeff_eq f.differentiable g.differentiable h)

theorem summable_fockWeight_mul {θ α : ℝ} (f : WeightedFockSpace θ α) :
    Summable (fun n : ℕ ↦ fockWeight θ α n * ‖entireTaylorCoeff (f : ℂ → ℂ) n‖ ^ 2) :=
  f.summable_taylor_sq'.congr fun n ↦ by
    change _ * ‖entireTaylorCoeff (f : ℂ → ℂ) n‖ ^ 2 * _ = _; rw [fockWeight_def]; ring

instance instZero (θ α : ℝ) : Zero (WeightedFockSpace θ α) := ⟨⟨0, differentiable_const 0, by simp⟩⟩

instance instAdd (θ α : ℝ) : Add (WeightedFockSpace θ α) where
  add f g := ⟨(f : ℂ → ℂ) + (g : ℂ → ℂ), f.differentiable.add g.differentiable,
    (summable_add_sq_weight (fun n ↦ (fockWeight_pos θ α n).le) (summable_fockWeight_mul f)
      (summable_fockWeight_mul g)).congr fun n ↦ by
      rw [entireTaylorCoeff_add f.differentiable g.differentiable n, fockWeight_def]; ring⟩

instance instNeg (θ α : ℝ) : Neg (WeightedFockSpace θ α) where
  neg f := ⟨-(f : ℂ → ℂ), f.differentiable.neg, f.summable_taylor_sq'.congr fun n ↦ by
    change _ * ‖entireTaylorCoeff (f : ℂ → ℂ) n‖ ^ 2 * _ =
      _ * ‖entireTaylorCoeff (-(f : ℂ → ℂ)) n‖ ^ 2 * _
    rw [entireTaylorCoeff_neg, norm_neg]⟩

instance instSub (θ α : ℝ) : Sub (WeightedFockSpace θ α) where
  sub f g := ⟨(f : ℂ → ℂ) - (g : ℂ → ℂ), f.differentiable.sub g.differentiable,
    (f + -g).summable_taylor_sq'.congr fun n ↦ by
      change _ * ‖entireTaylorCoeff ((f : ℂ → ℂ) + -(g : ℂ → ℂ)) n‖ ^ 2 * _ =
        _ * ‖entireTaylorCoeff ((f : ℂ → ℂ) - (g : ℂ → ℂ)) n‖ ^ 2 * _; rw [sub_eq_add_neg]⟩

instance instSMulComplex (θ α : ℝ) : SMul ℂ (WeightedFockSpace θ α) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiable.const_smul c,
    (f.summable_taylor_sq'.mul_left (‖c‖ ^ 2)).congr fun n ↦ by
      change ‖c‖ ^ 2 * (_ * ‖entireTaylorCoeff (f : ℂ → ℂ) n‖ ^ 2 * _) =
        _ * ‖entireTaylorCoeff (c • (f : ℂ → ℂ)) n‖ ^ 2 * _
      rw [entireTaylorCoeff_smul, norm_mul, mul_pow]; ring⟩

@[simp, grind =] theorem zero_apply {θ α : ℝ} (z : ℂ) : (0 : WeightedFockSpace θ α) z = 0 := by rfl

@[simp, grind =] theorem add_apply {θ α : ℝ} (f g : WeightedFockSpace θ α) (z : ℂ) :
    (f + g) z = f z + g z := by rfl

@[simp, grind =] theorem neg_apply {θ α : ℝ} (f : WeightedFockSpace θ α) (z : ℂ) :
    (-f) z = -f z := by rfl

@[simp, grind =] theorem sub_apply {θ α : ℝ} (f g : WeightedFockSpace θ α) (z : ℂ) :
    (f - g) z = f z - g z := by rfl

@[simp, grind =] theorem smul_apply {θ α : ℝ} (c : ℂ) (f : WeightedFockSpace θ α) (z : ℂ) :
    (c • f) z = c * f z := by rfl

instance instAddCommGroup (θ α : ℝ) : AddCommGroup (WeightedFockSpace θ α) where
  add_assoc a b c := ext fun z ↦ add_assoc (a z) (b z) (c z)
  zero_add a := ext fun z ↦ zero_add (a z)
  add_zero a := ext fun z ↦ add_zero (a z)
  add_comm a b := ext fun z ↦ add_comm (a z) (b z)
  neg_add_cancel a := ext fun z ↦ neg_add_cancel (a z)
  sub_eq_add_neg a b := ext fun z ↦ sub_eq_add_neg (a z) (b z)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex (θ α : ℝ) : Module ℂ (WeightedFockSpace θ α) :=
  Function.Injective.module ℂ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ DFunLike.coe_injective
    fun _ _ ↦ rfl

@[simp, grind =] theorem entireTaylorCoeff_coe_add {θ α : ℝ} (f g : WeightedFockSpace θ α) (n : ℕ) :
    entireTaylorCoeff (f + g : WeightedFockSpace θ α) n =
      entireTaylorCoeff f n + entireTaylorCoeff g n :=
  entireTaylorCoeff_add f.differentiable g.differentiable n

@[simp, grind =] theorem entireTaylorCoeff_coe_sub {θ α : ℝ} (f g : WeightedFockSpace θ α) (n : ℕ) :
    entireTaylorCoeff (f - g : WeightedFockSpace θ α) n =
      entireTaylorCoeff f n - entireTaylorCoeff g n :=
  entireTaylorCoeff_sub f.differentiable g.differentiable n

@[simp, grind =] theorem entireTaylorCoeff_coe_smul {θ α : ℝ} (c : ℂ) (f : WeightedFockSpace θ α)
    (n : ℕ) : entireTaylorCoeff (c • f : WeightedFockSpace θ α) n = c * entireTaylorCoeff f n :=
  entireTaylorCoeff_smul c f n

/-- Canonical `ℂ`-linear map sending `f : WeightedFockSpace θ α` to its weighted Taylor sequence in
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
def toLpLinearMap (θ α : ℝ) : WeightedFockSpace θ α →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun n ↦ ((Real.sqrt (fockWeight θ α n) : ℝ) : ℂ) * entireTaylorCoeff f n,
    memℓp_gen <| by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_of_nonneg
        (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (fockWeight_pos θ α _).le] using
        summable_fockWeight_mul f⟩
  map_add' f g := by
    ext n; rw [lp.coeFn_add, Pi.add_apply]; dsimp only; rw [entireTaylorCoeff_coe_add, mul_add]
  map_smul' c f := by
    ext n; rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only; rw [entireTaylorCoeff_coe_smul, mul_left_comm]

theorem toLpLinearMap_def (θ α : ℝ) (f : WeightedFockSpace θ α) (n : ℕ) :
    toLpLinearMap θ α f n = ((Real.sqrt (fockWeight θ α n) : ℝ) : ℂ) * entireTaylorCoeff f n := by
  rfl

theorem toLpLinearMap_injective (θ α : ℝ) : Function.Injective (toLpLinearMap θ α) := fun _ _ h ↦
  eq_of_entireTaylorCoeff_eq fun n ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (fockWeight_pos θ α n)).ne') (congrFun (congrArg Subtype.val h) n)

instance instNormedAddCommGroup (θ α : ℝ) : NormedAddCommGroup (WeightedFockSpace θ α) :=
  NormedAddCommGroup.induced (WeightedFockSpace θ α) (lp (fun _ : ℕ ↦ ℂ) 2)
    (toLpLinearMap θ α).toAddMonoidHom (toLpLinearMap_injective θ α)

instance instInnerProductSpace (θ α : ℝ) : InnerProductSpace ℂ (WeightedFockSpace θ α) :=
  { NormedSpace.induced ℂ (WeightedFockSpace θ α) (lp (fun _ : ℕ ↦ ℂ) 2) (toLpLinearMap θ α) with
    inner := fun f g ↦ ⟪toLpLinearMap θ α f, toLpLinearMap θ α g⟫_ℂ
    norm_sq_eq_re_inner := fun f ↦ norm_sq_eq_re_inner (toLpLinearMap θ α f)
    conj_inner_symm := fun f g ↦ conj_inner_symm (toLpLinearMap θ α f) (toLpLinearMap θ α g)
    add_left := fun f g h ↦ by
      change ⟪toLpLinearMap θ α (f + g), toLpLinearMap θ α h⟫_ℂ = _; rw [map_add, inner_add_left]
    smul_left := fun f g c ↦ by
      change ⟪toLpLinearMap θ α (c • f), _⟫_ℂ = _; rw [map_smul, inner_smul_left] }

private lemma entire_and_taylor_of_lp (θ α : ℝ) (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    let a : ℕ → ℂ := fun n ↦ (((Real.sqrt (fockWeight θ α n))⁻¹ : ℝ) : ℂ) * u n
    Differentiable ℂ (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) ∧
      (∀ n : ℕ, entireTaylorCoeff (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) n = a n) ∧
      Summable (fun n : ℕ ↦
        (if 0 < θ then ((n : ℝ) + θ) ^ α else 1) * ‖a n‖ ^ 2 * (n.factorial : ℝ)) := by
  intro a
  have hu : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp u).summable (by norm_num)
  have ha_w : Summable (fun n : ℕ ↦ (if 0 < θ then ((n : ℝ) + θ) ^ α else 1) * ‖a n‖ ^ 2 *
      (n.factorial : ℝ)) := hu.congr fun n ↦ by
    have hw : 0 < fockWeight θ α n := fockWeight_pos θ α n; dsimp only [a]
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt hw.le]; field_simp [hw.ne']; rw [fockWeight_def]; ring
  let θ' : ℝ := if 0 < θ then θ else 1; let α' : ℝ := if 0 < θ then α else 0
  have hθ' : 0 < θ' := by dsimp [θ']; split_ifs with h <;> linarith
  have ha' : Summable (fun n : ℕ ↦ ((n : ℝ) + θ') ^ α' * ‖a n‖ ^ 2 * (n.factorial : ℝ)) := by
    dsimp [θ', α']; by_cases hθ : 0 < θ <;> simpa [hθ] using ha_w
  exact ⟨differentiable_tsum_of_summable_weightedFock hθ' ha',
    entireTaylorCoeff_tsum_of_summable_weightedFock hθ' ha', ha_w⟩

/-- Isometric linear equivalence between `WeightedFockSpace θ α` and `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def equivLp (θ α : ℝ) : WeightedFockSpace θ α ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toLinearMap := toLpLinearMap θ α
  invFun u := ⟨fun z ↦ ∑' k : ℕ, (((Real.sqrt (fockWeight θ α k))⁻¹ : ℝ) : ℂ) * u k * z ^ k,
    (entire_and_taylor_of_lp θ α u).1,
    (entire_and_taylor_of_lp θ α u).2.2.congr fun n ↦ by rw [(entire_and_taylor_of_lp θ α u).2.1 n]⟩
  left_inv f := eq_of_entireTaylorCoeff_eq fun n ↦ by
    have hc := (entire_and_taylor_of_lp θ α (toLpLinearMap θ α f)).2.1 n; dsimp only at hc
    change entireTaylorCoeff (fun z : ℂ ↦ ∑' k : ℕ, (((Real.sqrt (fockWeight θ α k))⁻¹ : ℝ) : ℂ) *
      toLpLinearMap θ α f k * z ^ k) n = entireTaylorCoeff f n
    rw [hc, toLpLinearMap_def, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr
      (fockWeight_pos θ α n)).ne', Complex.ofReal_one, one_mul]
  right_inv u := by
    ext n; have hc := (entire_and_taylor_of_lp θ α u).2.1 n; dsimp only at hc
    change ((Real.sqrt (fockWeight θ α n) : ℝ) : ℂ) * entireTaylorCoeff (fun z : ℂ ↦ ∑' k : ℕ,
      (((Real.sqrt (fockWeight θ α k))⁻¹ : ℝ) : ℂ) * u k * z ^ k) n = u n
    rw [hc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (fockWeight_pos θ
      α n)).ne', Complex.ofReal_one, one_mul]
  norm_map' _ := rfl

theorem equivLp_apply (θ α : ℝ) (f : WeightedFockSpace θ α) (n : ℕ) :
    equivLp θ α f n = ((Real.sqrt (fockWeight θ α n) : ℝ) : ℂ) * entireTaylorCoeff f n := by rfl

@[simp, grind =] theorem equivLp_apply_of_pos {θ α : ℝ} (hθ : 0 < θ) (f : WeightedFockSpace θ α)
    (n : ℕ) :
    equivLp θ α f n =
      ((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)) : ℝ) : ℂ) * entireTaylorCoeff f n := by
  rw [equivLp_apply, fockWeight_def, ite_eq_left hθ]

instance instCompleteSpace (θ α : ℝ) : CompleteSpace (WeightedFockSpace θ α) :=
  completeSpace_of_linearIsometryEquiv (equivLp θ α)

section OfEntire
variable {θ α : ℝ} (hθ : 0 < θ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
  (hs : Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ α * ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ)))

/-- Construct an element of `WeightedFockSpace θ α` (`0 < θ`) from an entire function. -/
def ofEntire : WeightedFockSpace θ α := ⟨f, hf, by simpa [hθ] using hs⟩

@[simp, grind =] theorem ofEntire_apply (z : ℂ) : ofEntire hθ f hf hs z = f z := by rfl

@[simp] theorem coe_ofEntire : ((ofEntire hθ f hf hs : WeightedFockSpace θ α) : ℂ → ℂ) = f := by rfl
end OfEntire

theorem summable_norm_sq {θ α : ℝ} (hθ : 0 < θ) (f : WeightedFockSpace θ α) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ α * ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ)) := by
  simpa [ite_eq_left hθ] using (show Summable (fun n : ℕ ↦
    (if 0 < θ then ((n : ℝ) + θ) ^ α else 1) * ‖entireTaylorCoeff (f : ℂ → ℂ) n‖ ^ 2 *
      (n.factorial : ℝ)) from f.summable_taylor_sq')

theorem norm_sq_eq_tsum {θ α : ℝ} (hθ : 0 < θ) (f : WeightedFockSpace θ α) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ((n : ℝ) + θ) ^ α * ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ) := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (equivLp θ α f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  rw [h]; refine tsum_congr fun n ↦ ?_
  rw [equivLp_apply_of_pos hθ, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]; ring

theorem hasSum_norm_sq {θ α : ℝ} (hθ : 0 < θ) (f : WeightedFockSpace θ α) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + θ) ^ α * ‖entireTaylorCoeff f n‖ ^ 2 * (n.factorial : ℝ))
      (‖f‖ ^ 2) :=
  f.norm_sq_eq_tsum hθ ▸ (f.summable_norm_sq hθ).hasSum

section OfCoeff
variable {θ α : ℝ} (hθ : 0 < θ) (a : ℕ → ℂ)
  (ha : Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ α * ‖a n‖ ^ 2 * (n.factorial : ℝ)))

/-- Construct an element of `WeightedFockSpace θ α` (`0 < θ`) from a coefficient sequence `a`. -/
def ofCoeff : WeightedFockSpace θ α := ofEntire hθ (fun z ↦ ∑' n : ℕ, a n * z ^ n)
  (differentiable_tsum_of_summable_weightedFock hθ ha)
  (by simpa [entireTaylorCoeff_tsum_of_summable_weightedFock hθ ha] using ha)

@[simp, grind =] theorem ofCoeff_apply (z : ℂ) : ofCoeff hθ a ha z = ∑' n : ℕ, a n * z ^ n := by rfl

@[simp, grind =] theorem entireTaylorCoeff_ofCoeff (n : ℕ) :
    entireTaylorCoeff (ofCoeff hθ a ha) n = a n :=
  entireTaylorCoeff_tsum_of_summable_weightedFock hθ ha n

theorem hasSum_ofCoeff_apply (z : ℂ) : HasSum (fun n : ℕ ↦ a n * z ^ n) (ofCoeff hθ a ha z) :=
  (summable_pow_of_summable_weightedFock hθ ha z).hasSum

@[simp] theorem norm_ofCoeff_sq :
    ‖ofCoeff hθ a ha‖ ^ 2 = ∑' n : ℕ, ((n : ℝ) + θ) ^ α * ‖a n‖ ^ 2 * (n.factorial : ℝ) := by
  simp [norm_sq_eq_tsum hθ]
end OfCoeff

theorem hasSum_inner {θ α : ℝ} (hθ : 0 < θ) (f g : WeightedFockSpace θ α) :
    HasSum (fun n : ℕ ↦ ((((n : ℝ) + θ) ^ α : ℝ) : ℂ) * conj (entireTaylorCoeff f n) *
      entireTaylorCoeff g n * (n.factorial : ℂ)) ⟪f, g⟫_ℂ :=
  (lp.hasSum_inner (equivLp θ α f) (equivLp θ α g)).congr_fun fun n ↦ by
    have hw : 0 ≤ ((n : ℝ) + θ) ^ α * (n.factorial : ℝ) := by positivity
    rw [RCLike.inner_apply, equivLp_apply_of_pos hθ, equivLp_apply_of_pos hθ, map_mul,
      Complex.conj_ofReal]
    have hsq : ((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)) : ℝ) : ℂ) =
        ((((n : ℝ) + θ) ^ α : ℝ) : ℂ) * (n.factorial : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw, Complex.ofReal_mul, Complex.ofReal_natCast]
    linear_combination -conj (entireTaylorCoeff f n) * entireTaylorCoeff g n * hsq

/-- The monomial `z ↦ z ^ n` in `WeightedFockSpace θ α`. -/
def monomial (θ α : ℝ) (n : ℕ) : WeightedFockSpace θ α where
  toFun z := z ^ n
  differentiable' := differentiable_pow n
  summable_taylor_sq' := summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
    rw [Finset.mem_singleton] at hk; simp [hk]

@[simp, grind =] theorem monomial_apply (θ α : ℝ) (n : ℕ) (z : ℂ) : monomial θ α n z = z ^ n := by
  rfl

@[simp, grind =] theorem entireTaylorCoeff_monomial (θ α : ℝ) (n k : ℕ) :
    entireTaylorCoeff (monomial θ α n) k = if k = n then 1 else 0 := entireTaylorCoeff_pow n k

@[simp] theorem norm_monomial_sq_of_pos {θ α : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ‖monomial θ α n‖ ^ 2 = ((n : ℝ) + θ) ^ α * (n.factorial : ℝ) := by
  rw [norm_sq_eq_tsum hθ, tsum_eq_single n fun k hk ↦ by simp [hk]]; simp

instance instNontrivial (θ α : ℝ) : Nontrivial (WeightedFockSpace θ α) :=
  ⟨⟨monomial θ α 0, 0, fun h ↦ by simpa using congrArg (fun f : WeightedFockSpace θ α ↦ f 0) h⟩⟩

/-- Normalized monomial $e_n(z) = (n!\,(n + \theta)^\alpha)^{-1/2} z^n$ in `WeightedFockSpace θ α`.
-/
def orthonormalMonomial (θ α : ℝ) (n : ℕ) : WeightedFockSpace θ α :=
  (((Real.sqrt (fockWeight θ α n))⁻¹ : ℝ) : ℂ) • monomial θ α n

theorem orthonormalMonomial_def (θ α : ℝ) (n : ℕ) :
    orthonormalMonomial θ α n = (((Real.sqrt (fockWeight θ α n))⁻¹ : ℝ) : ℂ) • monomial θ α n := by
  rfl

@[simp, grind =] theorem orthonormalMonomial_apply_of_pos {θ α : ℝ} (hθ : 0 < θ) (n : ℕ) (z : ℂ) :
    orthonormalMonomial θ α n z =
      (((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)))⁻¹ : ℝ) : ℂ) * z ^ n := by
  rw [orthonormalMonomial_def, smul_apply, monomial_apply, fockWeight_def, ite_eq_left hθ]

@[simp, grind =] theorem entireTaylorCoeff_orthonormalMonomial_of_pos {θ α : ℝ} (hθ : 0 < θ)
    (n k : ℕ) :
    entireTaylorCoeff (orthonormalMonomial θ α n) k =
      if k = n then (((Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [orthonormalMonomial_def, entireTaylorCoeff_coe_smul, entireTaylorCoeff_monomial,
    fockWeight_def, ite_eq_left hθ, mul_ite, mul_one, mul_zero]

@[simp] theorem equivLp_orthonormalMonomial (θ α : ℝ) (n : ℕ) :
    equivLp θ α (orthonormalMonomial θ α n) = lp.single 2 n 1 := by
  ext k
  rw [orthonormalMonomial_def, map_smul, lp.coeFn_smul, Pi.smul_apply, equivLp_apply,
    entireTaylorCoeff_monomial, lp.coeFn_single]
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte, Pi.single_eq_same, mul_one, smul_eq_mul, ← Complex.ofReal_mul]
    rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (fockWeight_pos θ α k)).ne', Complex.ofReal_one]
  · simp [hkn]

theorem orthonormal_orthonormalMonomial (θ α : ℝ) : Orthonormal ℂ (orthonormalMonomial θ α) := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [← (equivLp θ α).inner_map_map, equivLp_orthonormalMonomial, equivLp_orthonormalMonomial,
    lp.inner_single_left, lp.coeFn_single]
  by_cases hmn : m = n; · subst hmn; simp
  · simp [hmn]

/-- Orthonormal monomial `HilbertBasis` of `WeightedFockSpace θ α`. -/
def hilbertBasis (θ α : ℝ) : HilbertBasis ℕ ℂ (WeightedFockSpace θ α) :=
  HilbertBasis.ofRepr (equivLp θ α)

@[simp] theorem coe_hilbertBasis (θ α : ℝ) : ⇑(hilbertBasis θ α) = orthonormalMonomial θ α := by
  ext n : 1; apply (equivLp θ α).injective
  rw [equivLp_orthonormalMonomial]; exact HilbertBasis.repr_self (hilbertBasis θ α) n

/-- Bounded `n`-th origin Taylor coefficient functional on `WeightedFockSpace θ α`. -/
def taylorCoeffCLM (θ α : ℝ) (n : ℕ) : WeightedFockSpace θ α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ entireTaylorCoeff f n, map_add' := fun f g ↦ entireTaylorCoeff_coe_add f g n
      map_smul' := fun c f ↦ entireTaylorCoeff_coe_smul c f n }
    ((Real.sqrt (fockWeight θ α n))⁻¹) fun f ↦ by
      have hw : 0 < Real.sqrt (fockWeight θ α n) := Real.sqrt_pos.mpr (fockWeight_pos θ α n)
      have hcoord : ‖equivLp θ α f n‖ ≤ ‖equivLp θ α f‖ := lp.norm_apply_le_norm two_ne_zero _ n
      rw [LinearIsometryEquiv.norm_map, equivLp_apply, norm_mul,
        Complex.norm_of_nonneg hw.le] at hcoord
      exact (le_inv_mul_iff₀ hw).mpr hcoord

@[simp, grind =] theorem taylorCoeffCLM_apply (θ α : ℝ) (n : ℕ) (f : WeightedFockSpace θ α) :
    taylorCoeffCLM θ α n f = entireTaylorCoeff f n := by rfl

private lemma memℓp_evalKernel (θ α : ℝ) (z : ℂ) :
    Memℓp (fun n : ℕ ↦ (((Real.sqrt (fockWeight θ α n))⁻¹ : ℝ) : ℂ) * conj z ^ n) 2 := by
  refine memℓp_gen ?_
  have hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / fockWeight θ α n) := by
    by_cases hθ : 0 < θ
    · refine (summable_rpow_neg_mul_pow_div_factorial hθ α ‖z‖).congr fun n ↦ ?_
      rw [fockWeight_def, ite_eq_left hθ, Real.rpow_neg (by positivity)]; ring
    · refine (Real.summable_pow_div_factorial (‖z‖ ^ 2)).congr fun n ↦ ?_
      rw [fockWeight_def, ite_eq_right hθ, one_mul]
  refine hsum.congr fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr
    (Real.sqrt_nonneg _)), norm_pow, Complex.norm_conj, mul_pow, inv_pow, Real.sq_sqrt
    (fockWeight_pos θ α n).le, ← pow_right_comm ‖z‖ 2 n]; ring

/-- Bounded point-evaluation functional `f ↦ f z` on `WeightedFockSpace θ α`. -/
def evalCLM (θ α : ℝ) (z : ℂ) : WeightedFockSpace θ α →L[ℂ] ℂ :=
  let kz : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ (((Real.sqrt (fockWeight θ α n))⁻¹ : ℝ) : ℂ) * conj z ^
    n, memℓp_evalKernel θ α z⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z, map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z } ‖kz‖ fun f ↦ by
      have hinner : ⟪kz, equivLp θ α f⟫_ℂ = f z := (lp.hasSum_inner kz (equivLp θ α f)).unique <|
        (hasSum_entireTaylorCoeff_mul_pow f.differentiable z).congr_fun fun n ↦ by
            have hw : 0 < Real.sqrt (fockWeight θ α n) := Real.sqrt_pos.mpr (fockWeight_pos θ α n)
            dsimp only [kz]; rw [RCLike.inner_apply, equivLp_apply]
            simp only [map_mul, Complex.conj_ofReal, map_pow, RCLike.conj_conj]
            have hmul : ((Real.sqrt (fockWeight θ α n) : ℝ) : ℂ) * (((Real.sqrt (fockWeight θ α
              n))⁻¹ : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, mul_inv_cancel₀ hw.ne', Complex.ofReal_one]
            linear_combination entireTaylorCoeff f n * z ^ n * hmul
      calc ‖f z‖ = ‖⟪kz, equivLp θ α f⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖kz‖ * ‖equivLp θ α f‖ := norm_inner_le_norm _ _
        _ = ‖kz‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]

@[simp, grind =] theorem evalCLM_apply (θ α : ℝ) (z : ℂ) (f : WeightedFockSpace θ α) :
    evalCLM θ α z f = f z := by rfl

end WeightedFockSpace

/-- The paper's inner product $\langle f, g \rangle = \sum_{n=0}^\infty (n + \theta)^\alpha a_n
\overline{b_n} n!$ on `WeightedFockSpace θ α` (`⟪g, f⟫_ℂ`). -/
def weightedFockPaperInner (θ α : ℝ) (f g : WeightedFockSpace θ α) : ℂ := ⟪g, f⟫_ℂ

theorem weightedFockPaperInner_def (θ α : ℝ) (f g : WeightedFockSpace θ α) :
    weightedFockPaperInner θ α f g = ⟪g, f⟫_ℂ := by rfl

theorem hasSum_weightedFockPaperInner {θ α : ℝ} (hθ : 0 < θ) (f g : WeightedFockSpace θ α) :
    HasSum (fun n : ℕ ↦ ((((n : ℝ) + θ) ^ α : ℝ) : ℂ) * entireTaylorCoeff f n *
      conj (entireTaylorCoeff g n) * (n.factorial : ℂ)) (weightedFockPaperInner θ α f g) := by
  rw [weightedFockPaperInner_def]
  exact (WeightedFockSpace.hasSum_inner hθ g f).congr_fun fun n ↦ by ring


end Papers.arxiv_2205_05210
