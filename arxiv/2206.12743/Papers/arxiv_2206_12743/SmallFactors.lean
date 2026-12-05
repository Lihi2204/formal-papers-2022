module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12743.EulerCofactor

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Papers.arxiv_2206_12743.ContourLemmas
import Papers.arxiv_2206_12743.SelbergDelange

/-!
# Distribution of Monic Polynomials with Few Irreducible Factors (`arxiv-2206.12743`)

Uniform Sathe–Selberg–Warlimont asymptotic formula, proved under standard Lean axioms, for the
count `monicOmegaCount F n k` ($N(n, k)$) of monic degree-$n$ polynomials over a finite field
$F = \mathbb{F}_q$ having $k$ irreducible factors counted with multiplicity in the small-factor
regime $1 \le k \le (q - \varepsilon) \log n$, from Arghya Datta's
*On the distribution of polynomials having a given number of irreducible factors over finite fields*
(`arXiv:2206.12743`, `main-6.tex`, Section 3).

Recovering $N(n, k)$ from the Selberg–Delange moment $M_z(n)$ via Cauchy's integral formula on the
saddle-point circle $|z| = r = k / \log n \le q - \varepsilon$, expanding $f(z) = z H(z)$ to second
order around $z = r$ (where the linear term $(z - r) n^{z - 1} z^{-(k + 1)}$ integrates to $0$), and
combining the circular chord/Gaussian saddle-point bounds with Stirling's Gamma upper bound yields a
uniform $O_{q, \varepsilon}(1 / \log n)$ relative error and hence the asymptotic formula as
$n \to \infty$.

## Main declarations

* `two_pi_I_inv_mul_circleIntegral_sub_mul_cpow_div_pow`: exact vanishing of the linear
  saddle-point Cauchy integral
  $(2 \pi i)^{-1} \oint_{|z| = r} (z - r) n^{z - 1} z^{-(k + 1)}\,dz = 0$ at $r = k / \log n$ for
  $n \ge 2$ and $k \ge 1$.
* `exists_abs_monicOmegaCount_div_sub_one_le`: uniform quantitative
  $O_{q, \varepsilon}(1 / \log n)$ relative-error bound for `monicOmegaCount F n k` across
  $1 \le k \le (q - \varepsilon) \log n$.
* `monicOmegaCount_asymptotic_small`: uniform asymptotic formula
  $N(n, k) \sim \frac{q^n}{n} H(k / \log n) \frac{(\log n)^{k - 1}}{(k - 1)!}$ for
  $1 \le k \le (q - \varepsilon) \log n$.
* `monicOmegaCount_asymptotic_small_zmod_three`: intended-domain joint non-vacuity witness over
  `ZMod 3` with $\varepsilon = 1 / 2$, certifying simultaneous satisfiability of the domain
  hypotheses, growing multi-factor witnesses $k \ge 2$ with strictly positive main term and count,
  and the uniform asymptotic.

## Source correspondence

* `main-6.tex` (`arXiv:2206.12743`):
  * `\label{l26}`, and Equation (3.3) (Section 3, lines 376–386):
    `two_pi_I_inv_mul_circleIntegral_sub_mul_cpow_div_pow`.
  * `\label{l6}` (Section 1.1, lines 157–162 & Section 3, lines 375–403):
    `exists_abs_monicOmegaCount_div_sub_one_le`, `monicOmegaCount_asymptotic_small`,
    `monicOmegaCount_asymptotic_small_zmod_three`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2206_12743

open Polynomial

/-! ### 1. Second-Order Taylor Remainder and Elementary Analytic Helpers -/

private lemma exists_norm_mul_monicEulerH_sub_taylor_le (F : Type*) [Field F] [Finite F]
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ M₂ ≥ 0, ∀ r ∈ Metric.closedBall (0 : ℂ) ((Nat.card F : ℝ) - ε),
      ∀ z ∈ Metric.closedBall (0 : ℂ) ((Nat.card F : ℝ) - ε),
        ‖z * monicEulerH F z -
            (r * monicEulerH F r +
              deriv (fun w : ℂ ↦ w * monicEulerH F w) r * (z - r))‖ ≤
          M₂ * ‖z - r‖ ^ 2 := by
  let f : ℂ → ℂ := fun w ↦ w * monicEulerH F w
  let U : Set ℂ := Metric.ball 0 (Nat.card F)
  let K : Set ℂ := Metric.closedBall 0 ((Nat.card F : ℝ) - ε)
  have hKU : K ⊆ U := Metric.closedBall_subset_ball (by linarith)
  have hf_diff : DifferentiableOn ℂ f U :=
    differentiableOn_id.mul (differentiableOn_monicEulerH F)
  have hf'_diff : DifferentiableOn ℂ (deriv f) U := hf_diff.deriv Metric.isOpen_ball
  have hf''_diff : DifferentiableOn ℂ (deriv (deriv f)) U := hf'_diff.deriv Metric.isOpen_ball
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : ℂ) ((Nat.card F : ℝ) - ε)).exists_bound_of_continuousOn
      (hf''_diff.continuousOn.mono hKU)
  set M₂ : ℝ := max M₀ 0
  have hM₂ : 0 ≤ M₂ := le_max_right M₀ 0
  have hf_at : ∀ u ∈ K, DifferentiableAt ℂ f u := fun u hu ↦
    (hf_diff u (hKU hu)).differentiableAt (Metric.isOpen_ball.mem_nhds (hKU hu))
  have hf'_at : ∀ u ∈ K, DifferentiableAt ℂ (deriv f) u := fun u hu ↦
    (hf'_diff u (hKU hu)).differentiableAt (Metric.isOpen_ball.mem_nhds (hKU hu))
  have hf'_lip : ∀ r ∈ K, ∀ w ∈ K, ‖deriv f w - deriv f r‖ ≤ M₂ * ‖w - r‖ :=
    fun r hr w hw ↦
      (convex_closedBall (0 : ℂ) _).norm_image_sub_le_of_norm_deriv_le hf'_at
        (fun u hu ↦ (hM₀ u hu).trans (le_max_left M₀ 0)) hr hw
  refine ⟨M₂, hM₂, fun r hr z hz ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ f w - (f r + deriv f r * (w - r))
  let S : Set ℂ := K ∩ Metric.closedBall r ‖z - r‖
  have hS_conv : Convex ℝ S :=
    (convex_closedBall (0 : ℂ) _).inter (convex_closedBall r ‖z - r‖)
  have hrS : r ∈ S := ⟨hr, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hzS : z ∈ S := ⟨hz, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have hg_has : ∀ w ∈ S, HasDerivAt g (deriv f w - deriv f r) w := fun w hw ↦ by
    have hlin : HasDerivAt (fun u : ℂ ↦ f r + deriv f r * (u - r)) (deriv f r) w := by
      simpa using (((hasDerivAt_id w).sub_const r).const_mul (deriv f r)).const_add (f r)
    exact (hf_at w hw.1).hasDerivAt.sub hlin
  have hstep := hS_conv.norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ (hg_has w hw).differentiableAt)
    (fun w hw ↦ by
      rw [(hg_has w hw).deriv]
      have hwr : ‖w - r‖ ≤ ‖z - r‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
      exact (hf'_lip r hr w hw.1).trans (mul_le_mul_of_nonneg_left hwr hM₂))
    hrS hzS
  have hgr : g r = 0 := by simp [g]
  rw [hgr, sub_zero] at hstep
  exact hstep.trans_eq (by ring)

private lemma exists_pos_lower_bound_realMonicEulerH (F : Type*) [Field F] [Finite F]
    {ε : ℝ} (hε0 : 0 < ε) (hεq : ε < (Nat.card F : ℝ)) :
    ∃ c₀ > 0, ∀ r ∈ Set.Icc (0 : ℝ) ((Nat.card F : ℝ) - ε), c₀ ≤ realMonicEulerH F r := by
  set R₀ : ℝ := (Nat.card F : ℝ) - ε
  have hR₀_pos : 0 < R₀ := sub_pos.mpr hεq
  have hmem_ball : ∀ r ∈ Set.Icc (0 : ℝ) R₀, (r : ℂ) ∈ Metric.ball (0 : ℂ) (Nat.card F) := by
    intro r hr
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2.trans_lt (sub_lt_self _ hε0)
  have hcont_c : ContinuousOn (fun r : ℝ ↦ (monicEulerH F (r : ℂ)).re) (Set.Icc 0 R₀) :=
    Complex.continuous_re.comp_continuousOn
      ((differentiableOn_monicEulerH F).continuousOn.comp Complex.continuous_ofReal.continuousOn
        hmem_ball)
  have hcont : ContinuousOn (realMonicEulerH F) (Set.Icc 0 R₀) :=
    hcont_c.congr fun r hr ↦ by
      have habs : |r| < (Nat.card F : ℝ) := by
        rw [abs_of_nonneg hr.1]
        exact hr.2.trans_lt (sub_lt_self _ hε0)
      dsimp only
      rw [← ofReal_monicEulerH habs, Complex.ofReal_re]
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hR₀_pos.le) hcont
  have hr₀_abs : |r₀| < (Nat.card F : ℝ) := by
    rw [abs_of_nonneg hr₀.1]
    exact hr₀.2.trans_lt (sub_lt_self _ hε0)
  exact ⟨realMonicEulerH F r₀, realMonicEulerH_pos (by linarith [hr₀.1]) hr₀_abs,
    fun r hr ↦ hmin hr⟩

private lemma exp_mul_sqrt_div_pow_le_factorial {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (k : ℝ) * Real.sqrt (k : ℝ) / (k : ℝ) ^ k ≤
      Real.sqrt (2 * Real.pi) * Real.exp 1 / ((k - 1).factorial : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgam_eq : Real.Gamma (k : ℝ) = ((k - 1).factorial : ℝ) := by
    have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hk).symm
    rw [hk_cast, Real.Gamma_nat_eq_factorial]
  have hexp12 : Real.exp (1 / (12 * (k : ℝ))) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_one (by positivity)]
    linarith
  have hgam_le : ((k - 1).factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi) * (k : ℝ) ^ ((k : ℝ) - 1 / 2) * Real.exp (-(k : ℝ)) * Real.exp 1 := by
    rw [← hgam_eq]
    exact (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hk_pos).le.trans
      (mul_le_mul_of_nonneg_left hexp12 (by positivity))
  have hrpow_sqrt : (k : ℝ) ^ ((k : ℝ) - 1 / 2) * Real.sqrt (k : ℝ) = (k : ℝ) ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk_pos, show (k : ℝ) - 1 / 2 + 1 / 2 = (k : ℝ) by ring,
      Real.rpow_natCast]
  have hexp_cancel : Real.exp (-(k : ℝ)) * Real.exp (k : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hprod_le : (Real.exp (k : ℝ) * Real.sqrt (k : ℝ)) * ((k - 1).factorial : ℝ) ≤
      (Real.sqrt (2 * Real.pi) * Real.exp 1) * (k : ℝ) ^ k := by
    have hm := mul_le_mul_of_nonneg_right hgam_le
      (by positivity : 0 ≤ Real.exp (k : ℝ) * Real.sqrt (k : ℝ))
    calc (Real.exp (k : ℝ) * Real.sqrt (k : ℝ)) * ((k - 1).factorial : ℝ)
        = ((k - 1).factorial : ℝ) * (Real.exp (k : ℝ) * Real.sqrt (k : ℝ)) := mul_comm _ _
      _ ≤ (Real.sqrt (2 * Real.pi) * (k : ℝ) ^ ((k : ℝ) - 1 / 2) *
            Real.exp (-(k : ℝ)) * Real.exp 1) * (Real.exp (k : ℝ) * Real.sqrt (k : ℝ)) := hm
      _ = Real.sqrt (2 * Real.pi) * Real.exp 1 *
            ((k : ℝ) ^ ((k : ℝ) - 1 / 2) * Real.sqrt (k : ℝ)) *
            (Real.exp (-(k : ℝ)) * Real.exp (k : ℝ)) := by ring
      _ = (Real.sqrt (2 * Real.pi) * Real.exp 1) * (k : ℝ) ^ k := by
            rw [hrpow_sqrt, hexp_cancel, mul_one]
  exact (div_le_div_iff₀ (pow_pos hk_pos k)
    (Nat.cast_pos.mpr (Nat.factorial_pos (k - 1)))).mpr hprod_le

private lemma log_div_self_le_four_div_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) / (n : ℝ) ≤ 4 / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt hn_pos.le] at h1
    linarith
  have hsq : Real.log (n : ℝ) * Real.log (n : ℝ) ≤ 4 * (n : ℝ) := by
    calc Real.log (n : ℝ) * Real.log (n : ℝ)
        ≤ (2 * Real.sqrt (n : ℝ)) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul hlog_sqrt hlog_sqrt hL_pos.le (by positivity)
      _ = 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 4 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  exact (div_le_div_iff₀ hn_pos hL_pos).mpr hsq

private lemma continuous_natCast_cpow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (n : ℂ) * (z - 1)) := by
    ext z
    exact Complex.cpow_def_of_ne_zero hn_ne (z - 1)
  rw [heq]
  fun_prop

private lemma natCast_cpow_sub_one_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (n : ℂ) ^ (z - 1) = (n : ℂ)⁻¹ * (n : ℂ) ^ z := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_sub _ _ hn_ne, Complex.cpow_one, div_eq_inv_mul]

private lemma ofReal_mul_exp_I_mem_sphere {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.sphere (0 : ℂ) r := by
  rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_of_nonneg hr,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_two_pi_I_inv :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le]

/-! ### 2. Vanishing of the Linear Saddle-Point Cauchy Integral -/

/-- Exact vanishing of the linear saddle-point Cauchy integral: for every integer $n \ge 2$ and
$k \ge 1$, setting $r = k / \log n$ yields
$\frac{1}{2\pi i} \oint_{|z| = r} (z - r) n^{z - 1} z^{-(k + 1)}\,dz = 0$. -/
theorem two_pi_I_inv_mul_circleIntegral_sub_mul_cpow_div_pow {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    let r : ℝ := (k : ℝ) / Real.log (n : ℝ)
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, r), ((z - (r : ℂ)) * (n : ℂ) ^ (z - 1)) / z ^ (k + 1)) = 0 := by
  intro r
  have hn1 : 1 ≤ n := by omega
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_pos : 0 < r := div_pos hk_pos hL_pos
  have hcont_cpow : Continuous (fun z : ℂ ↦ (n : ℂ) ^ z) := by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (fun z : ℂ ↦ (n : ℂ) ^ z) =
        fun z : ℂ ↦ Complex.exp (Complex.log (n : ℂ) * z) := by
      ext z
      exact Complex.cpow_def_of_ne_zero hn_ne z
    rw [heq]
    fun_prop
  have hsphere_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 ↦
    hr_pos.ne (by simpa [h0] using hz)
  have hint_k1 : CircleIntegrable (fun z : ℂ ↦ (n : ℂ) ^ z / z ^ ((k - 1) + 1)) 0 r :=
    ContinuousOn.circleIntegrable hr_pos.le <|
      ContinuousOn.div hcont_cpow.continuousOn (by fun_prop) fun z hz ↦
        pow_ne_zero _ (hsphere_ne z hz)
  have hint_k : CircleIntegrable (fun z : ℂ ↦ (r : ℂ) * ((n : ℂ) ^ z / z ^ (k + 1))) 0 r :=
    ContinuousOn.circleIntegrable hr_pos.le <|
      continuousOn_const.mul <| ContinuousOn.div hcont_cpow.continuousOn (by fun_prop) fun z hz ↦
        pow_ne_zero _ (hsphere_ne z hz)
  have hcongr : (∮ z in C(0, r), ((z - (r : ℂ)) * (n : ℂ) ^ (z - 1)) / z ^ (k + 1)) =
      ∮ z in C(0, r), (n : ℂ)⁻¹ *
        ((n : ℂ) ^ z / z ^ ((k - 1) + 1) - (r : ℂ) * ((n : ℂ) ^ z / z ^ (k + 1))) :=
    circleIntegral.integral_congr hr_pos.le fun z hz ↦ by
      have hz0 : z ≠ 0 := hsphere_ne z hz
      have hpow_k : z ^ (k + 1) = z * z ^ ((k - 1) + 1) := by
        rw [Nat.sub_add_cancel hk, pow_succ']
      rw [natCast_cpow_sub_one_eq hn1 z]
      calc ((z - (r : ℂ)) * ((n : ℂ)⁻¹ * (n : ℂ) ^ z)) / z ^ (k + 1)
          = (n : ℂ)⁻¹ * ((z * (n : ℂ) ^ z) / z ^ (k + 1) -
              (r : ℂ) * ((n : ℂ) ^ z / z ^ (k + 1))) := by ring
        _ = (n : ℂ)⁻¹ * ((n : ℂ) ^ z / z ^ ((k - 1) + 1) -
              (r : ℂ) * ((n : ℂ) ^ z / z ^ (k + 1))) := by
              congr 2
              rw [hpow_k, mul_div_mul_left _ _ hz0]
  rw [hcongr, circleIntegral.integral_const_mul, circleIntegral.integral_sub hint_k1 hint_k,
    circleIntegral.integral_const_mul]
  have heval1 := two_pi_I_inv_mul_circleIntegral_cpow_div_pow hn1 (k - 1) hr_pos
  have heval2 := two_pi_I_inv_mul_circleIntegral_cpow_div_pow hn1 k hr_pos
  have hlin : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((n : ℂ)⁻¹ * ((∮ z in C(0, r), (n : ℂ) ^ z / z ^ ((k - 1) + 1)) -
        (r : ℂ) * (∮ z in C(0, r), (n : ℂ) ^ z / z ^ (k + 1)))) =
      (n : ℂ)⁻¹ * ((((Real.log (n : ℝ) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) -
        (r : ℂ) * ((Real.log (n : ℝ) : ℂ) ^ k / (k.factorial : ℂ)))) := by
    linear_combination (n : ℂ)⁻¹ * heval1 - (n : ℂ)⁻¹ * (r : ℂ) * heval2
  rw [hlin]
  have hfac_nat : k.factorial = k * (k - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.factorial_succ, Nat.sub_add_cancel hk]
  have hfac_succ : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
    exact_mod_cast hfac_nat
  have hlog_pow : (Real.log (n : ℝ) : ℂ) ^ k =
      (Real.log (n : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hL_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr_cast : (r : ℂ) = (k : ℂ) / (Real.log (n : ℝ) : ℂ) := by
    dsimp only [r]
    push_cast
    rfl
  rw [hr_cast, hfac_succ, hlog_pow]
  field_simp [hL_ne, hk_ne, hfac_ne]
  ring

/-! ### 3. Circle Integral Bounds for Quadratic Remainder and Moment Error -/

private lemma norm_quad_taylor_circleIntegral_le {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    {C_gauss : ℝ} (hC_gauss_nn : 0 ≤ C_gauss)
    (hgauss : ∀ k : ℕ, 1 ≤ k →
      (∫ θ : ℝ, θ ^ 2 * Real.exp (-(k : ℝ) * θ ^ 2 / 5)) ≤ C_gauss * (k : ℝ) ^ (-(3 / 2 : ℝ)))
    {q : ℝ} (hq0 : 0 ≤ q) {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {R₂ : ℂ → ℂ}
    (hR₂_cont : ContinuousOn R₂ (Metric.sphere (0 : ℂ) ((k : ℝ) / Real.log (n : ℝ))))
    (hR₂_bd : ∀ z ∈ Metric.sphere (0 : ℂ) ((k : ℝ) / Real.log (n : ℝ)),
      ‖R₂ z‖ ≤ M₂ * ‖z - (((k : ℝ) / Real.log (n : ℝ) : ℝ) : ℂ)‖ ^ 2) :
    let L : ℝ := Real.log (n : ℝ)
    let r : ℝ := (k : ℝ) / L
    ‖(2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, r),
          (q : ℂ) ^ n * R₂ z * (n : ℂ) ^ (z - 1) / z ^ (k + 1))‖ ≤
      (M₂ * C_gauss * Real.sqrt (2 * Real.pi) * Real.exp 1 / (2 * Real.pi)) *
        (q ^ n / (n : ℝ) * (L ^ (k - 1) / ((k - 1).factorial : ℝ))) / L := by
  intro L r
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL_pos : 0 < L := Real.log_pos hn_gt1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_pos : 0 < r := div_pos hk_pos hL_pos
  have hrL : r * L = (k : ℝ) := div_mul_cancel₀ (k : ℝ) hL_pos.ne'
  set g : ℂ → ℂ := fun z ↦ (q : ℂ) ^ n * R₂ z * (n : ℂ) ^ (z - 1) / z ^ (k + 1)
  have hg_cont : ContinuousOn g (Metric.sphere (0 : ℂ) r) :=
    ContinuousOn.div
      ((continuousOn_const.mul hR₂_cont).mul (continuous_natCast_cpow_sub_one hn1).continuousOn)
      (by fun_prop) fun z hz ↦ pow_ne_zero _ fun h0 ↦ hr_pos.ne (by simpa [h0] using hz)
  have harc := norm_circleIntegral_zero_le_arcIntegral hr_pos hg_cont
  set K_pref : ℝ := q ^ n * M₂ * r ^ 2 * Real.exp (k : ℝ) / ((n : ℝ) * r ^ (k + 1))
  have hK_pref_nn : 0 ≤ K_pref := by dsimp only [K_pref]; positivity
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖g ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        K_pref * (θ ^ 2 * Real.exp (-(k : ℝ) * θ ^ 2 / 5)) := by
    intro θ hθ
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
    have hz_norm : ‖z‖ = r := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_sphere : z ∈ Metric.sphere (0 : ℂ) r := by simpa using hz_norm
    have hsub_sq : ‖z - (r : ℂ)‖ ^ 2 ≤ r ^ 2 * θ ^ 2 := by
      have hfac : z - (r : ℂ) = -(r : ℂ) * (1 - Complex.exp (Complex.I * θ)) := by
        dsimp only [z]; ring
      rw [hfac, norm_mul, norm_neg, Complex.norm_of_nonneg hr_pos.le, mul_pow]
      exact mul_le_mul_of_nonneg_left (norm_one_sub_exp_I_mul_sq_le θ) (sq_nonneg r)
    have hR₂_z : ‖R₂ z‖ ≤ M₂ * r ^ 2 * θ ^ 2 :=
      (hR₂_bd z hz_sphere).trans ((mul_le_mul_of_nonneg_left hsub_sq hM₂).trans_eq (by ring))
    have hz_re : z.re = r * Real.cos θ := by
      dsimp only [z]
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have hcpow_le : ‖(n : ℂ) ^ (z - 1)‖ ≤
        Real.exp (k : ℝ) * Real.exp (-(k : ℝ) * θ ^ 2 / 5) / (n : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.sub_re, Complex.one_re, Real.rpow_sub hn_pos, Real.rpow_one,
        Real.rpow_def_of_pos hn_pos, hz_re]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcos := cos_sub_one_le_neg_sq_div_five hθ
      have hmul := mul_le_mul_of_nonneg_left hcos hk_pos.le
      have hLr : L * (r * Real.cos θ) = (k : ℝ) * Real.cos θ := by
        calc L * (r * Real.cos θ) = (r * L) * Real.cos θ := by ring
          _ = (k : ℝ) * Real.cos θ := by rw [hrL]
      linarith [show (k : ℝ) * (Real.cos θ - 1) = (k : ℝ) * Real.cos θ - (k : ℝ) by ring,
        show (k : ℝ) * (-θ ^ 2 / 5) = -(k : ℝ) * θ ^ 2 / 5 by ring]
    dsimp only [g]
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hq0,
      norm_pow, hz_norm]
    have hnum : q ^ n * ‖R₂ z‖ * ‖(n : ℂ) ^ (z - 1)‖ ≤
        q ^ n * (M₂ * r ^ 2 * θ ^ 2) *
          (Real.exp (k : ℝ) * Real.exp (-(k : ℝ) * θ ^ 2 / 5) / (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR₂_z (pow_nonneg hq0 n)) hcpow_le
        (norm_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right hnum (pow_nonneg hr_pos.le _)).trans_eq
      (by dsimp only [K_pref]; ring)
  have hint_lhs : IntervalIntegrable
      (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * θ))‖) volume (-Real.pi) Real.pi := by
    have hmap : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * θ)) := by fun_prop
    exact (hg_cont.comp hmap.continuousOn fun θ _ ↦
      ofReal_mul_exp_I_mem_sphere hr_pos.le θ).norm.intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun θ : ℝ ↦ K_pref * (θ ^ 2 * Real.exp (-(k : ℝ) * θ ^ 2 / 5)))
      volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi)
  have hint_mono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have hgauss_int : Integrable (fun θ : ℝ ↦ θ ^ 2 * Real.exp (-(k : ℝ) * θ ^ 2 / 5)) := by
    have hb : 0 < (k : ℝ) / 5 := by positivity
    have heq : (fun θ : ℝ ↦ θ ^ 2 * Real.exp (-(k : ℝ) * θ ^ 2 / 5)) =
        fun θ : ℝ ↦ (θ : ℝ) ^ (2 : ℝ) * Real.exp (-((k : ℝ) / 5) * θ ^ 2) := by
      ext θ
      rw [Real.rpow_two]
      congr 2
      ring
    rw [heq]
    exact integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num)
  have hint_full : (∫ θ in -Real.pi..Real.pi, θ ^ 2 * Real.exp (-(k : ℝ) * θ ^ 2 / 5)) ≤
      C_gauss * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact (setIntegral_le_integral hgauss_int
      (Eventually.of_forall fun θ ↦ by positivity)).trans (hgauss k hk)
  have hnorm_2pi : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := norm_two_pi_I_inv
  have hr_alg : r * K_pref =
      q ^ n * M₂ * (r ^ 2 / r ^ k) * Real.exp (k : ℝ) / (n : ℝ) := by
    dsimp only [K_pref]
    rw [pow_succ r k]
    field_simp [hr_pos.ne', hn_pos.ne']
  have hr_pow_L : r ^ 2 / r ^ k = ((k : ℝ) ^ 2 / (k : ℝ) ^ k) * (L ^ (k - 1) / L) := by
    dsimp only [r]
    have hLk : L ^ k = L ^ (k - 1) * L := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [div_pow, div_pow]
    field_simp [hL_pos.ne', hk_pos.ne']
    rw [hLk]
    ring
  have hk_rpow : (k : ℝ) ^ 2 * (k : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt (k : ℝ) := by
    rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hk_pos,
      show (2 : ℕ) + -(3 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
  have hstirl := exp_mul_sqrt_div_pow_le_factorial hk
  rw [norm_mul, hnorm_2pi]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), g z‖
      ≤ (2 * Real.pi)⁻¹ *
          (r * (K_pref * (C_gauss * (k : ℝ) ^ (-(3 / 2 : ℝ))))) := by
        refine mul_le_mul_of_nonneg_left (harc.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (hint_mono.trans (mul_le_mul_of_nonneg_left hint_full hK_pref_nn)) hr_pos.le
    _ = (M₂ * C_gauss / (2 * Real.pi)) * (q ^ n / (n : ℝ)) * (L ^ (k - 1) / L) *
          (Real.exp (k : ℝ) * ((k : ℝ) ^ 2 * (k : ℝ) ^ (-(3 / 2 : ℝ))) / (k : ℝ) ^ k) := by
        rw [← mul_assoc r K_pref, hr_alg, hr_pow_L]
        field_simp [Real.pi_ne_zero, hn_pos.ne', hL_pos.ne', (pow_pos hk_pos k).ne']
    _ = (M₂ * C_gauss / (2 * Real.pi)) * (q ^ n / (n : ℝ)) * (L ^ (k - 1) / L) *
          (Real.exp (k : ℝ) * Real.sqrt (k : ℝ) / (k : ℝ) ^ k) := by rw [hk_rpow]
    _ ≤ (M₂ * C_gauss / (2 * Real.pi)) * (q ^ n / (n : ℝ)) * (L ^ (k - 1) / L) *
          (Real.sqrt (2 * Real.pi) * Real.exp 1 / ((k - 1).factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_left hstirl ?_
        positivity
    _ = (M₂ * C_gauss * Real.sqrt (2 * Real.pi) * Real.exp 1 / (2 * Real.pi)) *
          (q ^ n / (n : ℝ) * (L ^ (k - 1) / ((k - 1).factorial : ℝ))) / L := by ring

private lemma norm_moment_rem_circleIntegral_le {C_M C_arc : ℝ}
    (hC_M : 0 ≤ C_M) (hC_arc : 0 ≤ C_arc)
    (harc_bd : ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 0 < r →
      r * (∫ θ in -Real.pi..Real.pi,
        ‖(n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ))‖) ≤
        C_arc * (r / Real.sqrt (r * Real.log (n : ℝ))))
    {q : ℝ} (hq0 : 0 ≤ q) {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {Δ_M : ℂ → ℂ}
    (hΔ_cont : ContinuousOn Δ_M (Metric.sphere (0 : ℂ) ((k : ℝ) / Real.log (n : ℝ))))
    (hΔ_bd : ∀ z ∈ Metric.sphere (0 : ℂ) ((k : ℝ) / Real.log (n : ℝ)),
      ‖Δ_M z‖ ≤ C_M * q ^ n * (n : ℝ) ^ (z.re - 2)) :
    let L : ℝ := Real.log (n : ℝ)
    let r : ℝ := (k : ℝ) / L
    ‖(2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), Δ_M z / z ^ (k + 1))‖ ≤
      (4 * C_M * C_arc * Real.sqrt (2 * Real.pi) * Real.exp 1 / (2 * Real.pi)) *
        (q ^ n / (n : ℝ) * (L ^ (k - 1) / ((k - 1).factorial : ℝ))) / L := by
  intro L r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL_pos : 0 < L := Real.log_pos hn_gt1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_pos : 0 < r := div_pos hk_pos hL_pos
  have hrL : r * L = (k : ℝ) := div_mul_cancel₀ (k : ℝ) hL_pos.ne'
  set g : ℂ → ℂ := fun z ↦ Δ_M z / z ^ (k + 1)
  have hg_cont : ContinuousOn g (Metric.sphere (0 : ℂ) r) :=
    ContinuousOn.div hΔ_cont (by fun_prop) fun z hz ↦
      pow_ne_zero _ fun h0 ↦ hr_pos.ne (by simpa [h0] using hz)
  have harc := norm_circleIntegral_zero_le_arcIntegral hr_pos hg_cont
  set K_pref : ℝ := C_M * q ^ n * Real.exp (k : ℝ) / ((n : ℝ) ^ 2 * r ^ (k + 1))
  have hK_pref_nn : 0 ≤ K_pref := by dsimp only [K_pref]; positivity
  have hnr_exp : (n : ℝ) ^ r = Real.exp (k : ℝ) := by
    rw [Real.rpow_def_of_pos hn_pos, show Real.log (n : ℝ) * r = r * L by ring, hrL]
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖g ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        K_pref * ‖(n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ))‖ := by
    intro θ _
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
    have hz_norm : ‖z‖ = r := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_sphere : z ∈ Metric.sphere (0 : ℂ) r := by simpa using hz_norm
    have hrpow_split : (n : ℝ) ^ (z.re - 2) =
        (Real.exp (k : ℝ) / (n : ℝ) ^ 2) * ‖(n : ℂ) ^ (z - (r : ℂ))‖ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.sub_re, Complex.ofReal_re, ← hnr_exp, ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_sub hn_pos, ← Real.rpow_add hn_pos]
      congr 1
      ring
    dsimp only [g]
    rw [norm_div, norm_pow, hz_norm]
    have hbd := hΔ_bd z hz_sphere
    rw [hrpow_split] at hbd
    exact (div_le_div_of_nonneg_right hbd (pow_nonneg hr_pos.le _)).trans_eq
      (by dsimp only [K_pref]; ring)
  have hint_lhs : IntervalIntegrable
      (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * θ))‖) volume (-Real.pi) Real.pi := by
    have hmap : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * θ)) := by fun_prop
    exact (hg_cont.comp hmap.continuousOn fun θ _ ↦
      ofReal_mul_exp_I_mem_sphere hr_pos.le θ).norm.intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun θ : ℝ ↦ K_pref * ‖(n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ))‖)
      volume (-Real.pi) Real.pi := by
    have hcont : Continuous
        (fun θ : ℝ ↦ K_pref * ‖(n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ))‖) := by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp_rw [Complex.cpow_def_of_ne_zero hn_ne]
      fun_prop
    exact hcont.intervalIntegrable (-Real.pi) Real.pi
  have hint_mono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have harc_r := harc_bd n hn r hr_pos
  rw [show r * Real.log (n : ℝ) = (k : ℝ) from hrL] at harc_r
  have hnorm_2pi : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := norm_two_pi_I_inv
  have hsqrt_le : 1 / Real.sqrt (k : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
    exact (div_le_one (Real.sqrt_pos.mpr hk_pos)).mpr h1 |>.trans h1
  have hLn := log_div_self_le_four_div_log hn
  have hstirl := exp_mul_sqrt_div_pow_le_factorial hk
  have halg_pref : K_pref * (C_arc * (r / Real.sqrt (k : ℝ))) =
      (C_M * C_arc) * (q ^ n / (n : ℝ)) * (L / (n : ℝ)) * L ^ (k - 1) *
        (Real.exp (k : ℝ) * (1 / Real.sqrt (k : ℝ)) / (k : ℝ) ^ k) := by
    dsimp only [K_pref, r]
    have hLk : L ^ k = L ^ (k - 1) * L := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [pow_succ ((k : ℝ) / L) k, div_pow]
    field_simp [hn_pos.ne', hL_pos.ne', hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']
    rw [hLk]
    ring
  rw [norm_mul, hnorm_2pi]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), g z‖
      ≤ (2 * Real.pi)⁻¹ * (K_pref * (C_arc * (r / Real.sqrt (k : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (harc.trans ?_) (by positivity)
        calc r * ∫ θ in -Real.pi..Real.pi, ‖g ((r : ℂ) * Complex.exp (Complex.I * θ))‖
            ≤ r * (K_pref * ∫ θ in -Real.pi..Real.pi,
                ‖(n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ))‖) :=
              mul_le_mul_of_nonneg_left hint_mono hr_pos.le
          _ = K_pref * (r * ∫ θ in -Real.pi..Real.pi,
                ‖(n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ))‖) := by ring
          _ ≤ K_pref * (C_arc * (r / Real.sqrt (k : ℝ))) :=
              mul_le_mul_of_nonneg_left harc_r hK_pref_nn
    _ = (C_M * C_arc / (2 * Real.pi)) * (q ^ n / (n : ℝ)) * (L / (n : ℝ)) * L ^ (k - 1) *
          (Real.exp (k : ℝ) * (1 / Real.sqrt (k : ℝ)) / (k : ℝ) ^ k) := by
        rw [halg_pref]; ring
    _ ≤ (C_M * C_arc / (2 * Real.pi)) * (q ^ n / (n : ℝ)) * (4 / L) * L ^ (k - 1) *
          (Real.sqrt (2 * Real.pi) * Real.exp 1 / ((k - 1).factorial : ℝ)) := by
        have hk_step : Real.exp (k : ℝ) * (1 / Real.sqrt (k : ℝ)) / (k : ℝ) ^ k ≤
            Real.sqrt (2 * Real.pi) * Real.exp 1 / ((k - 1).factorial : ℝ) :=
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos _).le)
            (pow_nonneg hk_pos.le k)).trans hstirl
        have h1 : (C_M * C_arc / (2 * Real.pi)) * (q ^ n / (n : ℝ)) * (L / (n : ℝ)) *
            L ^ (k - 1) ≤
            (C_M * C_arc / (2 * Real.pi)) * (q ^ n / (n : ℝ)) * (4 / L) * L ^ (k - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLn (by positivity))
            (pow_nonneg hL_pos.le _)
        exact mul_le_mul h1 hk_step (by positivity) (by positivity)
    _ = (4 * C_M * C_arc * Real.sqrt (2 * Real.pi) * Real.exp 1 / (2 * Real.pi)) *
          (q ^ n / (n : ℝ) * (L ^ (k - 1) / ((k - 1).factorial : ℝ))) / L := by ring

private lemma two_pi_I_inv_mul_circleIntegral_const_taylor_eq
    (F : Type*) [Field F] [Finite F] {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hr_lt_q : |(k : ℝ) / Real.log (n : ℝ)| < (Nat.card F : ℝ)) :
    let L : ℝ := Real.log (n : ℝ)
    let r : ℝ := (k : ℝ) / L
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, r),
          (Nat.card F : ℂ) ^ n * ((r : ℂ) * monicEulerH F (r : ℂ)) *
            ((n : ℂ) ^ (z - 1) / z ^ (k + 1))) =
      (((Nat.card F : ℝ) ^ n / (n : ℝ) * realMonicEulerH F r *
        (L ^ (k - 1) / ((k - 1).factorial : ℝ)) : ℝ) : ℂ) := by
  intro L r
  have hn1 : 1 ≤ n := by omega
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hr_pos : 0 < r := div_pos hk_pos hL_pos
  have hcongr0 : (∮ z in C(0, r),
      (Nat.card F : ℂ) ^ n * ((r : ℂ) * monicEulerH F (r : ℂ)) *
        ((n : ℂ) ^ (z - 1) / z ^ (k + 1))) =
      ((Nat.card F : ℂ) ^ n * ((r : ℂ) * monicEulerH F (r : ℂ)) * (n : ℂ)⁻¹) *
        (∮ z in C(0, r), (n : ℂ) ^ z / z ^ (k + 1)) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr_pos.le fun z _ ↦ ?_
    rw [natCast_cpow_sub_one_eq hn1 z]
    ring
  rw [hcongr0, mul_left_comm,
    two_pi_I_inv_mul_circleIntegral_cpow_div_pow hn1 k hr_pos,
    ← ofReal_monicEulerH hr_lt_q]
  have hfac_nat : k.factorial = k * (k - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.factorial_succ, Nat.sub_add_cancel hk1]
  have hfac_succ : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hLk : L ^ k = L * L ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
  have hr_mul : r * (L ^ k / (k.factorial : ℝ)) =
      L ^ (k - 1) / ((k - 1).factorial : ℝ) := by
    dsimp only [r]
    rw [hfac_succ, hLk]
    field_simp [hL_pos.ne', hk_pos.ne',
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1)) : ((k - 1).factorial : ℝ) ≠ 0)]
  have hmain_rew : (Nat.card F : ℝ) ^ n / (n : ℝ) * realMonicEulerH F r *
      (L ^ (k - 1) / ((k - 1).factorial : ℝ)) =
      (Nat.card F : ℝ) ^ n * r * realMonicEulerH F r * (n : ℝ)⁻¹ *
        (L ^ k / (k.factorial : ℝ)) := by
    rw [← hr_mul]
    ring
  rw [show (Real.log (n : ℝ) : ℂ) = (L : ℂ) from rfl, hmain_rew]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

/-! ### 4. Uniform Small-Factor Relative Error Bound and Asymptotic Formula -/

/-- Uniform quantitative $O_{q, \varepsilon}(1 / \log n)$ relative-error bound for
`monicOmegaCount F n k` across the small-factor regime
$1 \le k \le (q - \varepsilon) \log n$: for any finite field $F$ of cardinality
$q = \mathrm{card}(F)$ and any $\varepsilon \in (0, q)$, there exists $C > 0$ such that for all
sufficiently large $n \in \mathbb{N}$ and all $k \in \mathbb{N}$ with
$1 \le k \le (q - \varepsilon) \log n$, the relative error between $N(n, k)$ and
$\frac{q^n}{n} H(k / \log n) \frac{(\log n)^{k - 1}}{(k - 1)!}$ is at most $C / \log n$. -/
theorem exists_abs_monicOmegaCount_div_sub_one_le
    (F : Type*) [Field F] [Finite F] {ε : ℝ} (hε0 : 0 < ε) (hεq : ε < (Nat.card F : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ,
      1 ≤ k → (k : ℝ) ≤ ((Nat.card F : ℝ) - ε) * Real.log (n : ℝ) →
        |(monicOmegaCount F n k : ℝ) /
            ((Nat.card F : ℝ) ^ n / (n : ℝ) *
              realMonicEulerH F ((k : ℝ) / Real.log (n : ℝ)) *
              (Real.log (n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ))) - 1| ≤
          C / Real.log (n : ℝ) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  set R₀ : ℝ := q - ε
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_lower_bound_realMonicEulerH F hε0 hεq
  obtain ⟨M₂, hM₂_nn, hM₂_bd⟩ := exists_norm_mul_monicEulerH_sub_taylor_le F hε0
  obtain ⟨C_M, hC_M_pos, hC_M_bd⟩ :=
    exists_norm_monicOmegaMoment_sub_le (F := F) (r := R₀) (by dsimp only [R₀, q]; linarith)
  obtain ⟨C_arc, hC_arc_pos, harc_bd⟩ := exists_circleArcIntegral_norm_cpow_sub_le
  obtain ⟨C_gauss, hC_gauss_pos, hgauss_bd⟩ := exists_integral_sq_mul_exp_neg_le
  set C₁ : ℝ := M₂ * C_gauss * Real.sqrt (2 * Real.pi) * Real.exp 1 / (2 * Real.pi)
  set C₂ : ℝ := 4 * C_M * C_arc * Real.sqrt (2 * Real.pi) * Real.exp 1 / (2 * Real.pi)
  set C : ℝ := (C₁ + C₂) / c₀ + 1
  have hC_pos : 0 < C := by dsimp only [C, C₁, C₂]; positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn k hk1 hkr
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set L : ℝ := Real.log (n : ℝ)
  have hL_pos : 0 < L := Real.log_pos hn_gt1
  set r : ℝ := (k : ℝ) / L
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hr_pos : 0 < r := div_pos hk_pos hL_pos
  have hr_le_R₀ : r ≤ R₀ := (div_le_iff₀ hL_pos).mpr hkr
  have hr_lt_q : |r| < q := by
    rw [abs_of_pos hr_pos]
    exact hr_le_R₀.trans_lt (sub_lt_self q hε0)
  have hr_Icc : r ∈ Set.Icc (0 : ℝ) R₀ := ⟨hr_pos.le, hr_le_R₀⟩
  have hr_ball : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) R₀ := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_of_nonneg hr_pos.le]
    exact hr_le_R₀
  -- Define `f`, quadratic Taylor remainder `R₂`, and moment remainder `Δ_M`.
  let f : ℂ → ℂ := fun z ↦ z * monicEulerH F z
  let R₂ : ℂ → ℂ := fun z ↦ f z - (f (r : ℂ) + deriv f (r : ℂ) * (z - (r : ℂ)))
  let Δ_M : ℂ → ℂ := fun z ↦
    monicOmegaMoment F z n - f z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)
  have hf_cont_sphere : ContinuousOn f (Metric.sphere (0 : ℂ) r) :=
    (differentiableOn_id.mul (differentiableOn_monicEulerH F)).continuousOn.mono fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have hzn : ‖z‖ = r := by simpa using hz
      exact hzn.trans_lt (hr_le_R₀.trans_lt (sub_lt_self q hε0))
  have hR₂_cont : ContinuousOn R₂ (Metric.sphere (0 : ℂ) r) :=
    hf_cont_sphere.sub (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hcpow_cont : Continuous (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) :=
    continuous_natCast_cpow_sub_one hn1
  have hΔ_cont : ContinuousOn Δ_M (Metric.sphere (0 : ℂ) r) :=
    (differentiable_monicOmegaMoment F n).continuous.continuousOn.sub
      ((hf_cont_sphere.mul continuousOn_const).mul hcpow_cont.continuousOn)
  have hsphere_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 ↦
    hr_pos.ne (by simpa [h0] using hz)
  -- Circle integrability of the four pieces in Cauchy's integral formula.
  let g₀ : ℂ → ℂ := fun z ↦ (Nat.card F : ℂ) ^ n * f (r : ℂ) * ((n : ℂ) ^ (z - 1) / z ^ (k + 1))
  let g₁ : ℂ → ℂ := fun z ↦
    (Nat.card F : ℂ) ^ n * deriv f (r : ℂ) * (((z - (r : ℂ)) * (n : ℂ) ^ (z - 1)) / z ^ (k + 1))
  let g₂ : ℂ → ℂ := fun z ↦ (q : ℂ) ^ n * R₂ z * (n : ℂ) ^ (z - 1) / z ^ (k + 1)
  let g_M : ℂ → ℂ := fun z ↦ Δ_M z / z ^ (k + 1)
  have hg₀_int : CircleIntegrable g₀ 0 r :=
    ContinuousOn.circleIntegrable hr_pos.le <| continuousOn_const.mul <|
      ContinuousOn.div hcpow_cont.continuousOn (by fun_prop) fun z hz ↦
        pow_ne_zero _ (hsphere_ne z hz)
  have hg₁_int : CircleIntegrable g₁ 0 r :=
    ContinuousOn.circleIntegrable hr_pos.le <| continuousOn_const.mul <|
      ContinuousOn.div ((continuousOn_id.sub continuousOn_const).mul hcpow_cont.continuousOn)
        (by fun_prop) fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)
  have hg₂_int : CircleIntegrable g₂ 0 r :=
    ContinuousOn.circleIntegrable hr_pos.le <|
      ContinuousOn.div ((continuousOn_const.mul hR₂_cont).mul hcpow_cont.continuousOn)
        (by fun_prop) fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)
  have hgM_int : CircleIntegrable g_M 0 r :=
    ContinuousOn.circleIntegrable hr_pos.le <|
      ContinuousOn.div hΔ_cont (by fun_prop) fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)
  -- Split `∮ M_z(n) / z ^ (k + 1)` into constant, linear, quadratic, and moment-remainder parts.
  have hsplit_int : (∮ z in C(0, r), monicOmegaMoment F z n / z ^ (k + 1)) =
      (∮ z in C(0, r), g₀ z) + (∮ z in C(0, r), g₁ z) +
        (∮ z in C(0, r), g₂ z) + (∮ z in C(0, r), g_M z) := by
    have h01 := circleIntegral.integral_add hg₀_int hg₁_int
    have h012 := circleIntegral.integral_add (hg₀_int.add hg₁_int) hg₂_int
    have h012M := circleIntegral.integral_add ((hg₀_int.add hg₁_int).add hg₂_int) hgM_int
    dsimp only [Pi.add_apply] at h012 h012M
    rw [← h01, ← h012, ← h012M]
    refine circleIntegral.integral_congr hr_pos.le fun z _ ↦ ?_
    dsimp only [g₀, g₁, g₂, g_M, R₂, Δ_M, f, q]
    push_cast
    ring
  -- Evaluate the constant Taylor term to `mainTerm`.
  set A : ℝ := q ^ n / (n : ℝ) * (L ^ (k - 1) / ((k - 1).factorial : ℝ))
  set mainTerm : ℝ := q ^ n / (n : ℝ) * realMonicEulerH F r *
    (L ^ (k - 1) / ((k - 1).factorial : ℝ))
  have hg₀_eval : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, r), g₀ z) = (mainTerm : ℂ) :=
    two_pi_I_inv_mul_circleIntegral_const_taylor_eq F hn hk1 hr_lt_q
  -- Evaluate the linear Taylor term to `0`.
  have hg₁_eval : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, r), g₁ z) = 0 := by
    dsimp only [g₁]
    rw [circleIntegral.integral_const_mul, mul_left_comm,
      two_pi_I_inv_mul_circleIntegral_sub_mul_cpow_div_pow hn hk1, mul_zero]
  -- Deduce `(monicOmegaCount F n k : ℂ) - mainTerm = I_quad + I_mom`.
  have hcount_eq := two_pi_I_inv_mul_circleIntegral_monicOmegaMoment (F := F) hr_pos n k
  have hdiff_eq : ((monicOmegaCount F n k : ℝ) : ℂ) - (mainTerm : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, r), g₂ z) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, r), g_M z) := by
    rw [Complex.ofReal_natCast, ← hcount_eq, hsplit_int, mul_add, mul_add, mul_add,
      hg₀_eval, hg₁_eval]
    ring
  -- Bound the quadratic and moment-remainder circle integrals.
  have hquad_le : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, r), g₂ z)‖ ≤
      C₁ * A / L :=
    norm_quad_taylor_circleIntegral_le hM₂_nn hC_gauss_pos.le hgauss_bd hq_pos.le hn hk1 hR₂_cont
      (fun z hz ↦ hM₂_bd (r : ℂ) hr_ball z
        (by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (by simpa using hz : ‖z‖ = r).trans_le hr_le_R₀))
  have hmom_le : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, r), g_M z)‖ ≤
      C₂ * A / L :=
    norm_moment_rem_circleIntegral_le hC_M_pos.le hC_arc_pos.le harc_bd hq_pos.le hn hk1 hΔ_cont
      fun z hz ↦ hC_M_bd n hn1 z ((by simpa using hz : ‖z‖ = r).trans_le hr_le_R₀)
  have habs_diff : |(monicOmegaCount F n k : ℝ) - mainTerm| ≤ (C₁ + C₂) * A / L := by
    have hnorm_eq : |(monicOmegaCount F n k : ℝ) - mainTerm| =
        ‖((monicOmegaCount F n k : ℝ) : ℂ) - (mainTerm : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hdiff_eq]
    exact (norm_add_le _ _).trans ((add_le_add hquad_le hmom_le).trans_eq (by ring))
  -- Divide by `mainTerm ≥ c₀ * A > 0`.
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hH_ge : c₀ ≤ realMonicEulerH F r := hc₀_le r hr_Icc
  have hH_pos : 0 < realMonicEulerH F r := hc₀_pos.trans_le hH_ge
  have hmain_eq : mainTerm = realMonicEulerH F r * A := by dsimp only [mainTerm, A]; ring
  have hmain_pos : 0 < mainTerm := hmain_eq ▸ mul_pos hH_pos hA_pos
  have hmain_ge : c₀ * A ≤ mainTerm :=
    hmain_eq ▸ mul_le_mul_of_nonneg_right hH_ge hA_pos.le
  have hdiv_eq : |(monicOmegaCount F n k : ℝ) / mainTerm - 1| =
      |(monicOmegaCount F n k : ℝ) - mainTerm| / mainTerm := by
    rw [show (monicOmegaCount F n k : ℝ) / mainTerm - 1 =
      ((monicOmegaCount F n k : ℝ) - mainTerm) / mainTerm by field_simp [hmain_pos.ne'],
      abs_div, abs_of_pos hmain_pos]
  rw [hdiv_eq]
  calc |(monicOmegaCount F n k : ℝ) - mainTerm| / mainTerm
      ≤ ((C₁ + C₂) * A / L) / (c₀ * A) :=
        div_le_div₀ (by positivity) habs_diff (mul_pos hc₀_pos hA_pos) hmain_ge
    _ = ((C₁ + C₂) / c₀) / L := by field_simp [hc₀_pos.ne', hA_pos.ne', hL_pos.ne']
    _ ≤ C / L := by
        refine div_le_div_of_nonneg_right ?_ hL_pos.le
        dsimp only [C]; linarith

/-- Uniform asymptotic formula for `monicOmegaCount F n k` in the small-factor regime:
for any finite field $F$ of cardinality $q = \mathrm{card}(F)$ and any $\varepsilon \in (0, q)$,
uniformly for $1 \le k \le (q - \varepsilon) \log n$ as $n \to \infty$,
$N(n, k) \sim \frac{q^n}{n} H(k / \log n) \frac{(\log n)^{k - 1}}{(k - 1)!}$. -/
theorem monicOmegaCount_asymptotic_small
    (F : Type*) [Field F] [Finite F] {ε : ℝ} (hε0 : 0 < ε) (hεq : ε < (Nat.card F : ℝ)) :
    ∀ η > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ,
      1 ≤ k → (k : ℝ) ≤ ((Nat.card F : ℝ) - ε) * Real.log (n : ℝ) →
        |(monicOmegaCount F n k : ℝ) /
            ((Nat.card F : ℝ) ^ n / (n : ℝ) *
              realMonicEulerH F ((k : ℝ) / Real.log (n : ℝ)) *
              (Real.log (n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ))) - 1| ≤ η := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_abs_monicOmegaCount_div_sub_one_le F hε0 hεq
  intro η hη
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, eventually_ge_atTop 2, hlog_atTop.eventually_ge_atTop (C / η)]
    with n hn_bd hn2 hn_log k hk1 hkr
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hCη : C / Real.log (n : ℝ) ≤ η := by
    rw [div_le_iff₀ hL_pos]
    have h1 := (div_le_iff₀ hη).mp hn_log
    linarith
  exact (hn_bd k hk1 hkr).trans hCη

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness over `ZMod 3` -/

/-- Intended-domain joint non-vacuity witness over `ZMod 3` ($q = 3$) at $\varepsilon = 1 / 2$:
certifies simultaneously that $0 < 1 / 2 < \mathrm{card}(\mathbb{F}_3)$, that for all sufficiently
large $n$ there exist growing multi-factor counts $k \ge 2$ in $[1, (3 - 1 / 2) \log n]$ with both
the asymptotic main term and `monicOmegaCount (ZMod 3) n k` strictly positive, and that the uniform
asymptotic formula holds across $1 \le k \le (3 - 1 / 2) \log n$. -/
theorem monicOmegaCount_asymptotic_small_zmod_three :
    (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) < (Nat.card (ZMod 3) : ℝ) ∧
      (∀ᶠ n : ℕ in Filter.atTop, ∃ k : ℕ,
        2 ≤ k ∧ 1 ≤ k ∧
          (k : ℝ) ≤ ((Nat.card (ZMod 3) : ℝ) - 1 / 2) * Real.log (n : ℝ) ∧
          0 < (Nat.card (ZMod 3) : ℝ) ^ n / (n : ℝ) *
            realMonicEulerH (ZMod 3) ((k : ℝ) / Real.log (n : ℝ)) *
            (Real.log (n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) ∧
          0 < monicOmegaCount (ZMod 3) n k) ∧
      (∀ η > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ,
        1 ≤ k → (k : ℝ) ≤ ((Nat.card (ZMod 3) : ℝ) - 1 / 2) * Real.log (n : ℝ) →
          |(monicOmegaCount (ZMod 3) n k : ℝ) /
              ((Nat.card (ZMod 3) : ℝ) ^ n / (n : ℝ) *
                realMonicEulerH (ZMod 3) ((k : ℝ) / Real.log (n : ℝ)) *
                (Real.log (n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ))) - 1| ≤ η) := by
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hcard : (Nat.card (ZMod 3) : ℝ) = 3 := by
    rw [Nat.card_zmod]
    norm_num
  have hεq : (1 / 2 : ℝ) < (Nat.card (ZMod 3) : ℝ) := by linarith
  have hasymp := monicOmegaCount_asymptotic_small (ZMod 3) hε0 hεq
  refine ⟨hε0, hεq, ?_, hasymp⟩
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hasymp (1 / 2) (by norm_num), eventually_ge_atTop 2,
    hlog_atTop.eventually_ge_atTop 1] with n hn_half hn2 hn_log
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  set U : ℝ := ((Nat.card (ZMod 3) : ℝ) - 1 / 2) * Real.log (n : ℝ)
  have hU_ge2 : (2 : ℝ) ≤ U := by
    dsimp only [U]
    rw [hcard]
    linarith
  set k : ℕ := ⌊U⌋₊
  have hk2 : 2 ≤ k := Nat.le_floor hU_ge2
  have hk1 : 1 ≤ k := by omega
  have hkU : (k : ℝ) ≤ U := Nat.floor_le (by linarith)
  have hr_nonneg : 0 ≤ (k : ℝ) / Real.log (n : ℝ) := by positivity
  have hr_abs : |(k : ℝ) / Real.log (n : ℝ)| < (Nat.card (ZMod 3) : ℝ) := by
    rw [abs_of_nonneg hr_nonneg, div_lt_iff₀ hL_pos]
    have hlt : U < (Nat.card (ZMod 3) : ℝ) * Real.log (n : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hL_pos
    exact hkU.trans_lt hlt
  have hH_pos : 0 < realMonicEulerH (ZMod 3) ((k : ℝ) / Real.log (n : ℝ)) :=
    realMonicEulerH_pos (by linarith) hr_abs
  set M : ℝ := (Nat.card (ZMod 3) : ℝ) ^ n / (n : ℝ) *
    realMonicEulerH (ZMod 3) ((k : ℝ) / Real.log (n : ℝ)) *
    (Real.log (n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ))
  have hM_pos : 0 < M := by
    dsimp only [M]
    rw [hcard]
    positivity
  have hrel := hn_half k hk1 hkU
  have hratio_ge : (1 / 2 : ℝ) ≤ (monicOmegaCount (ZMod 3) n k : ℝ) / M := by
    linarith [(abs_le.mp hrel).1]
  have hN_pos_real : (0 : ℝ) < (monicOmegaCount (ZMod 3) n k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hratio_ge hM_pos.le
    rw [div_mul_cancel₀ _ hM_pos.ne'] at hmul
    linarith
  exact ⟨k, hk2, hk1, hkU, hM_pos, Nat.cast_pos.mp hN_pos_real⟩

end Papers.arxiv_2206_12743
