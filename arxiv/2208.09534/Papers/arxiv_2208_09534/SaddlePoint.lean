module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.CramerSeries

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Probability.Density

/-!
# Saddle Point, Cramér's Series, and Taylor Expansions

This module formalizes Section 5 ("Saddle Point and Taylor Expansions") and the cumulant-expansion
identities of Section 1 (lines 242–268) of S. G. Bobkov, G. P. Chistyakov, and F. Götze,
*Richter's local limit theorem, its refinement, and related results* (`arXiv:2208.09534v2`), under
standard Lean axioms.

Given a real-valued random variable $X$ on a probability space $(\Omega, \mu)$ satisfying
$\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$),
we establish the absolutely convergent cumulant power-series expansions of the complex log-Laplace
transform $K(z) = \log \mathbb{E}[e^{z X}]$ (`complexCGF`) and its derivative
$K'(z)$ on $|z| \le \alpha / 2$, prove the equivalence between non-normality, existence of a first
non-zero cumulant $\gamma_m$ ($m \ge 3$), and first departure from standard Gaussian moments
$\gamma_m = \mathbb{E}[X^m] - \mathbb{E}[Z^m]$, construct the parameter-free saddle-point map
$z_0(\tau)$ (`saddlePoint`) solving $K'(z) = \tau$ via Banach contraction and the
holomorphic inverse function theorem on $|\tau| \le \alpha^3 / 32$, define Cramér's series
$\lambda(\tau)$ (`cramerSeries`) via iterated divided differences of
$\psi(\tau) = K(z_0(\tau)) - \tau z_0(\tau) + \tau^2 / 2$ (`cramerPsi`) together
with the quantitative Cauchy bound $|\lambda(\tau)| \le 700\,\alpha^{-3}$ on
$|\tau| \le \alpha^3 / 64$, and analyze the secondary local-limit function
$\mu(\tau) = \frac{1}{2} \log K''(z_0(\tau))$ (`richterMu`) along with all
leading-cumulant asymptotic expansions as $\tau \to 0$.

## Main declarations

- `hasSum_complexCGF`, `hasSum_complexCGF_of_three_le`,
  `hasSum_deriv_complexCGF`,
  `hasSum_deriv_complexCGF_of_two_le`: absolutely convergent cumulant power-series
  expansions of $K(z)$ and $K'(z)$ on the closed disc $\|z\| \le \alpha / 2$.
- `map_eq_gaussianReal_std_iff_forall_cumulant_eq_zero`,
  `exists_first_nonzero_cumulant_of_ne_gaussianReal`,
  `integral_pow_eq_gaussianReal_of_cumulant_eq_zero`,
  `cumulant_eq_integral_pow_sub_gaussianReal`,
  `first_nonzero_cumulant_iff_first_ne_gaussianReal_moment`: characterization of
  non-Gaussian laws via their first non-zero cumulant $\gamma_m$ ($m \ge 3$) and standard normal
  moments.
- `IsSaddlePoint`, `saddlePointDomain`,
  `saddlePoint`: saddle-point predicate $K'(z) = \tau$ and canonical
  $\alpha$-independent saddle-point function $z_0(\tau)$, with existence, uniqueness on
  $\|z\| \le \alpha^3 / 16$, holomorphy and injectivity on $\|\tau\| \le \alpha^3 / 32$, norm bound
  $\|z_0(\tau)\| \le 2 \|\tau\| \le \alpha^3 / 16$, real-valuedness and sign preservation on the
  real interval, and asymptotic expansion (5.9).
- `not_norm_saddlePoint_le_two_mul_of_neg`,
  `exists_bounded_pdf_two_saddlePoints_closedBall_half`: genuine-carrier
  counterexamples witnessing both statement slips in Proposition 5.2.
- `cramerPsi`, `cramerSeries`,
  `analyticOnNhd_cramerSeries_closedBall`,
  `isBigO_cramerSeries_sub_cumulant`,
  `norm_cramerSeries_le`: Cramér's series $\lambda(\tau)$, Taylor expansion around
  $z_0(\tau)$, analyticity on $\|\tau\| \le \alpha^3 / 32$, leading-cumulant asymptotics (5.13),
  and quantitative bound $\|\lambda(\tau)\| \le 700\,\alpha^{-3}$ on $\|\tau\| \le \alpha^3 / 64$.
- `richterMu`, `analyticOnNhd_richterMu_closedBall`,
  `isBigO_richterMu_sub_cumulant`,
  `one_div_sqrt_re_iteratedDeriv_two_eq_exp_neg_re_richterMu`,
  `iteratedDeriv_two_cgf_pos`,
  `strictConvexOn_cgf_interior`: analyticity, leading-cumulant asymptotics (5.16),
  real-axis reciprocal square-root identity $K''(z_0(t))^{-1/2} = e^{-\mu(t)}$, and strict
  convexity of $K$ on the real exponential-integrability interior.

## Source correspondence

- `main.tex`, Section 1 (lines 242–268) and Section 5
  (lines 978–1302):
  - Non-Gaussian first non-zero cumulant and normal-moment equivalence (lines 242–268):
    `map_eq_gaussianReal_std_iff_forall_cumulant_eq_zero`,
    `exists_first_nonzero_cumulant_of_ne_gaussianReal`,
    `integral_pow_eq_gaussianReal_of_cumulant_eq_zero`,
    `cumulant_eq_integral_pow_sub_gaussianReal`,
    `first_nonzero_cumulant_iff_first_ne_gaussianReal_moment`,
    `cumulant_three_eq_zero_of_identDistrib_neg`.
  - Cumulant power-series expansions of $K(z)$ and $K'(z)$ (lines 983–1000):
    `cumulant_one_of_integral_eq_zero`,
    `cumulant_two_of_integral_sq_eq_one`,
    `cumulant_three_of_integral_eq_zero`,
    `cumulant_four_of_integral_sq_eq_one`,
    `summable_norm_cumulant_complexCGF`,
    `hasSum_complexCGF`,
    `hasSum_complexCGF_of_three_le`,
    `hasSum_deriv_complexCGF`,
    `hasSum_deriv_complexCGF_of_two_le`.
  - Definition 5.1 and Proposition 5.2 (lines 1005–1095):
    `IsSaddlePoint`,
    `saddlePoint`,
    `existsUnique_saddlePoint_closedBall`,
    `analyticOnNhd_saddlePoint_closedBall`,
    `injOn_saddlePoint_closedBall`,
    `deriv_saddlePoint_zero`,
    `norm_saddlePoint_le_two_mul_norm`,
    `im_saddlePoint_ofReal`,
    `re_saddlePoint_ofReal_pos`,
    `not_norm_saddlePoint_le_two_mul_of_neg`,
    `exists_bounded_pdf_two_saddlePoints_closedBall_half`.
  - Leading-cumulant Taylor expansions and Equations (5.7)–(5.12) (lines 1098–1180):
    `isBigO_complexCGF_sub_cumulant`,
    `isBigO_deriv_complexCGF_sub_cumulant`,
    `isBigO_iteratedDeriv_two_complexCGF_sub_cumulant`,
    `isBigO_saddlePoint_sub_cumulant`,
    `hasSum_complexCGF_sub_saddlePoint`,
    `hasSum_complexCGF_saddlePoint_sub_mul`,
    `complexCGF_saddlePoint_sub_mul_eq`.
  - Proposition 5.3, Definition 5.4, and Proposition 5.5 (lines 1185–1257):
    `cramerPsi`,
    `cramerSeries`,
    `analyticOnNhd_cramerSeries_closedBall`,
    `isBigO_cramerSeries_sub_cumulant`,
    `hasSum_cramerSeries`,
    `norm_iteratedDeriv_two_saddlePoint_le`,
    `norm_cramerPsi_le`,
    `norm_cramerSeries_le`.
  - Proposition 5.6 and real-line convexity remarks (lines 1265–1302):
    `richterMu`,
    `analyticOnNhd_richterMu_closedBall`,
    `isBigO_richterMu_sub_cumulant`,
    `im_richterMu_ofReal`,
    `one_div_sqrt_re_iteratedDeriv_two_eq_exp_neg_re_richterMu`,
    `iteratedDeriv_two_cgf_pos`,
    `strictConvexOn_cgf_interior`.

## Formalization Notes

In `arXiv:2208.09534v2`, Section 5 contains two statement slips in Proposition 5.2 (lines 1019–1025)
and one conservative constant slip in the proof display of Proposition 5.5 (line 1219):
- Equation (5.3) (line 1023) prints $|z_0(\tau)| \le 2 \tau \le \frac{\alpha^3}{16}$ for complex
  $|\tau| \le \frac{\alpha^3}{32}$, omitting modulus bars around $\tau$ in the middle term; for real
  $\tau \in [-\alpha^3 / 32, 0)$ this is false since $2 \tau < 0 \le |z_0(\tau)|$
  (`not_norm_saddlePoint_le_two_mul_of_neg`). The proof (via $|K'(z)| \ge |z| / 2$
  in Equation (5.6)) establishes $|z_0(\tau)| \le 2 |\tau| \le \frac{\alpha^3}{16}$
  (`norm_saddlePoint_le_two_mul_norm`).
- Proposition 5.2 asserts without restricting $|z|$ that in $|\tau| \le \frac{\alpha^3}{32}$ the
  equation $K'(z) = \tau$ has a unique solution $z_0(\tau)$, whereas uniqueness established in the
  proof holds in the disc $|z| \le \frac{\alpha^3}{16}$
  (`existsUnique_saddlePoint_closedBall`) rather than globally on the analyticity
  disc $|z| \le \frac{\alpha}{2}$
  (`exists_bounded_pdf_two_saddlePoints_closedBall_half`).
- On line 1219 in the proof of Proposition 5.5, Cauchy's second-derivative integral writes prefactor
  $4 / (2 \pi i)$ in place of $2! / (2 \pi i) = 2 / (2 \pi i)$, yielding $2^{12} \alpha^{-3}$ in
  (5.15) instead of the sharp $2^9 \alpha^{-3}$; because this overestimates the upper bound, the
  stated inequality $|\lambda(\tau)| \le 700\,\alpha^{-3}$ remains valid as stated.
-/

@[expose] public section

open Asymptotics Complex Filter Function MeasureTheory Metric Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2208_09534

open ProbabilityTheory

/-! ### Secondary local-limit function `richterMu`, Proposition 5.6, and real-line convexity -/

section RichterMuAndConvexity

section Definitions

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- Secondary local-limit analytic function $\mu(\tau) = \frac{1}{2} \log K''(z_0(\tau))$,
defined canonically without $\alpha$. -/
noncomputable def richterMu (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.log (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ))

/-- Definitional unfolding of `richterMu`. -/
theorem richterMu_def (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) :
    richterMu X μ τ =
      (1 / 2 : ℂ) * Complex.log (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ)) := rfl

/-- Under the zero measure, `richterMu` vanishes identically. -/
@[simp, grind =]
theorem richterMu_zero_measure (X : Ω → ℝ) (τ : ℂ) :
    richterMu X (0 : Measure Ω) τ = 0 := by
  have hcgf0 : complexCGF X (0 : Measure Ω) = 0 := funext (complexCGF_zero_measure X)
  simp [richterMu_def, hcgf0]

/-- Almost-everywhere equal random variables have identical `richterMu` functions. -/
theorem richterMu_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    richterMu X μ = richterMu Y μ := by
  ext τ
  simp only [richterMu_def, complexCGF_congr_ae hXY, saddlePoint_congr_ae hXY]

/-- Pushforward invariance of `richterMu` for an almost-everywhere measurable variable. -/
theorem richterMu_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    richterMu id (μ.map X) = richterMu X μ := by
  ext τ
  simp only [richterMu_def, complexCGF_id_map hX, saddlePoint_id_map hX]

/-- Identically distributed random variables have identical `richterMu` functions. -/
theorem richterMu_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω}
    {μ' : Measure Ω'} (h : IdentDistrib X Y μ μ') :
    richterMu X μ = richterMu Y μ' := by
  ext τ
  simp only [richterMu_def, complexCGF_congr_identDistrib h, saddlePoint_congr_identDistrib h]

end Definitions

section Proposition56AndConvexity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- At the origin, `richterMu X μ 0 = 0`. -/
theorem richterMu_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    richterMu X μ 0 = 0 := by
  rw [richterMu_def, saddlePoint_zero hX hα hint hmean hsq,
    iteratedDeriv_two_complexCGF_zero hX hα hint hmean hsq, Complex.log_one, mul_zero]

/-- On the disc $\|\tau\| \le \alpha^3 / 32$, $\|K''(z_0(\tau)) - 1\| \le 1 / 2$ so
$K''(z_0(\tau))$ lies in the open slit plane `Complex.slitPlane`. -/
theorem iteratedDeriv_two_complexCGF_saddlePoint_mem_slitPlane (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ) ∈ Complex.slitPlane := by
  have hsub := norm_iteratedDeriv_two_complexCGF_sub_one_le hX hα hint hbound hmean hsq
    (norm_saddlePoint_le hX hα hint hbound hmean hsq hτ)
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : -‖iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ) - 1‖ ≤
      (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ)).re - 1 := by
    simpa using (abs_le.mp (Complex.abs_re_le_norm
      (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ) - 1))).1
  linarith

/-- **Analyticity of `richterMu`**: `richterMu X μ` is complex-analytic on a
neighborhood of `Metric.closedBall 0 (α ^ 3 / 32)`. -/
theorem analyticOnNhd_richterMu_closedBall (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    AnalyticOnNhd ℂ (richterMu X μ) (Metric.closedBall 0 (α ^ 3 / 32)) := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  intro τ hτ
  rw [Metric.mem_closedBall, dist_zero_right] at hτ
  have hA_sad : AnalyticAt ℂ (saddlePoint X μ) τ :=
    analyticOnNhd_saddlePoint_closedBall hX hα hint hbound hmean hsq τ (by simpa using hτ)
  have hA_K2 : AnalyticAt ℂ (iteratedDeriv 2 (complexCGF X μ)) (saddlePoint X μ τ) := by
    rw [iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_complexCGF_closedBall hX hα hint hbound (saddlePoint X μ τ)
      (by
        rw [Metric.mem_closedBall, dist_zero_right]
        have := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
        linarith)).iterated_deriv 2
  have hslit :=
    iteratedDeriv_two_complexCGF_saddlePoint_mem_slitPlane hX hα hint hbound hmean hsq hτ
  exact (analyticAt_const.mul ((hA_K2.comp hA_sad).clog hslit)).congr
    (Eventually.of_forall fun w ↦ by rfl)

/-- **Exponential identity for `richterMu`**: for $\|\tau\| \le \alpha^3 / 32$,
$\exp(-\mu(\tau)) = K''(z_0(\tau))^{-1/2}$. -/
theorem exp_neg_richterMu (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    Complex.exp (-richterMu X μ τ) =
      (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ)) ^ (-(1 / 2 : ℂ)) := by
  have hne : iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ) ≠ 0 :=
    Complex.slitPlane_ne_zero
      (iteratedDeriv_two_complexCGF_saddlePoint_mem_slitPlane hX hα hint hbound hmean hsq hτ)
  rw [richterMu_def, Complex.cpow_def_of_ne_zero hne]
  congr 1; ring

/-- **Equation (5.16)** (leading-cumulant asymptotic for `richterMu`): if $m \ge 3$ and
$\gamma_k = 0$ for $3 \le k < m$, then
$\mu(\tau) - \frac{\gamma_m}{2(m-2)!} \tau^{m-2} = O(\|\tau\|^{m-1})$ as $\tau \to 0$. -/
theorem isBigO_richterMu_sub_cumulant (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    (fun τ : ℂ ↦ richterMu X μ τ -
      (cumulant X m μ : ℂ) / (2 * ((m - 2).factorial : ℂ)) * τ ^ (m - 2)) =O[𝓝 0]
      (fun τ : ℂ ↦ ‖τ‖ ^ (m - 1)) := by
  have hz₀_tend : Tendsto (saddlePoint X μ) (𝓝 0) (𝓝 0) := by
    have hc := (analyticOnNhd_saddlePoint_closedBall hX hα hint hbound hmean hsq 0
      (Metric.mem_closedBall_self (by positivity))).continuousAt
    simpa [saddlePoint_zero hX hα hint hmean hsq] using hc.tendsto
  have hz₀_O : saddlePoint X μ =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < α ^ 3 / 32)] with τ hτ
    rw [Metric.mem_closedBall, dist_zero_right] at hτ
    simpa using (norm_saddlePoint_le_two_mul_norm hX hα hint hbound hmean hsq hτ).1
  have hK2_z₀ : (fun τ : ℂ ↦ iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ) -
      (1 + (cumulant X m μ : ℂ) / ((m - 2).factorial : ℂ) * saddlePoint X μ τ ^ (m - 2))) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
    have hpow : (fun τ : ℂ ↦ ‖saddlePoint X μ τ‖ ^ (m - 1)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
      simpa only [norm_pow, norm_norm] using hz₀_O.norm_left.pow (m - 1)
    exact ((isBigO_iteratedDeriv_two_complexCGF_sub_cumulant hX hα hint hmean hsq hm
      hzero).comp_tendsto hz₀_tend).trans hpow
  -- Bound `z₀(τ)^(m-2) - τ^(m-2) = O(‖τ‖^(m-1))`.
  have hpow_m2_diff : (fun τ : ℂ ↦ saddlePoint X μ τ ^ (m - 2) - τ ^ (m - 2)) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
    have hz_diff_O2 : (fun τ : ℂ ↦ saddlePoint X μ τ - τ) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ 2 := by
      have hsad := isBigO_saddlePoint_sub_cumulant hX hα hint hbound hmean hsq (m := 3) le_rfl
        fun k hk3 hklt ↦ by omega
      have hquad : (fun τ : ℂ ↦ (cumulant X 3 μ : ℂ) / ((3 - 1).factorial : ℂ) * τ ^ 2) =O[𝓝 0]
          fun τ : ℂ ↦ ‖τ‖ ^ 2 :=
        (Asymptotics.isBigO_const_mul_self _ (fun τ : ℂ ↦ τ ^ 2) (𝓝 0)).trans
          (Asymptotics.isBigO_of_le _ fun τ ↦ by simp)
      have hpow32 : (fun τ : ℂ ↦ ‖τ‖ ^ 3) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ 2 := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
        rw [Metric.mem_closedBall, dist_zero_right] at hτ
        have hn : 0 ≤ ‖τ‖ := norm_nonneg τ
        rw [norm_pow, Real.norm_of_nonneg hn, one_mul, norm_pow, Real.norm_of_nonneg hn]
        exact pow_le_pow_of_le_one hn hτ (by omega)
      exact ((hsad.trans hpow32).sub hquad).congr'
        (Eventually.of_forall fun τ ↦ by simp; ring) EventuallyEq.rfl
    have hnorm_sum : (fun τ : ℂ ↦ ∑ i ∈ Finset.range (m - 2),
        saddlePoint X μ τ ^ i * τ ^ (m - 3 - i)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 3) := by
      refine Asymptotics.IsBigO.fun_sum
        (A := fun i τ ↦ saddlePoint X μ τ ^ i * τ ^ (m - 3 - i)) (fun i hi ↦ ?_)
      have him3 : i ≤ m - 3 := by have := Finset.mem_range.mp hi; omega
      have hterm1 : (fun τ : ℂ ↦ saddlePoint X μ τ ^ i) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ i := by
        simpa only [norm_pow] using hz₀_O.pow i
      have hterm2 : (fun τ : ℂ ↦ τ ^ (m - 3 - i)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 3 - i) :=
        Asymptotics.isBigO_of_le _ fun τ ↦ by simp
      refine (hterm1.mul hterm2).congr' EventuallyEq.rfl (Eventually.of_forall fun τ ↦ ?_)
      change (‖τ‖ : ℝ) ^ i * ‖τ‖ ^ (m - 3 - i) = ‖τ‖ ^ (m - 3)
      rw [← pow_add, show i + (m - 3 - i) = m - 3 by omega]
    have hprod := hz_diff_O2.mul hnorm_sum
    refine hprod.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun τ ↦ ?_)
    · change (saddlePoint X μ τ - τ) *
          ∑ i ∈ Finset.range (m - 2), saddlePoint X μ τ ^ i * τ ^ (m - 3 - i) =
        saddlePoint X μ τ ^ (m - 2) - τ ^ (m - 2)
      have hgm := geom_sum₂_mul (saddlePoint X μ τ) τ (m - 2)
      simp only [show m - 2 - 1 = m - 3 by omega] at hgm
      rw [mul_comm, hgm]
    · change ‖τ‖ ^ 2 * ‖τ‖ ^ (m - 3) = ‖τ‖ ^ (m - 1)
      rw [← pow_add, show 2 + (m - 3) = m - 1 by omega]
  have hK2_τ : (fun τ : ℂ ↦ (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ) - 1) -
      (cumulant X m μ : ℂ) / ((m - 2).factorial : ℂ) * τ ^ (m - 2)) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
    have hc : (fun τ : ℂ ↦ (cumulant X m μ : ℂ) / ((m - 2).factorial : ℂ) *
        (saddlePoint X μ τ ^ (m - 2) - τ ^ (m - 2))) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) :=
      hpow_m2_diff.const_mul_left _
    exact (hK2_z₀.add hc).congr' (Eventually.of_forall fun τ ↦ by ring) EventuallyEq.rfl
  let w : ℂ → ℂ := fun τ ↦ iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ) - 1
  have hw_tend : Tendsto w (𝓝 0) (𝓝 0) := by
    have hcont := (analyticOnNhd_saddlePoint_closedBall hX hα hint hbound hmean hsq 0
      (Metric.mem_closedBall_self (by positivity))).continuousAt
    have hA2 : ContinuousAt (iteratedDeriv 2 (complexCGF X μ)) 0 := by
      rw [iteratedDeriv_eq_iterate]
      exact ((analyticOnNhd_complexCGF_closedBall hX hα hint hbound 0
        (Metric.mem_closedBall_self (by positivity))).iterated_deriv 2).continuousAt
    have hcw : ContinuousAt w 0 :=
      (hA2.comp_of_eq hcont (saddlePoint_zero hX hα hint hmean hsq)).sub continuousAt_const
    have hw0 : w 0 = 0 := by
      simp [w, saddlePoint_zero hX hα hint hmean hsq,
        iteratedDeriv_two_complexCGF_zero hX hα hint hmean hsq]
    simpa [hw0] using hcw.tendsto
  have hw_O : w =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 2) := by
    have hpow_le : (fun τ : ℂ ↦ ‖τ‖ ^ (m - 1)) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 2) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right] at hτ
      have hn : 0 ≤ ‖τ‖ := norm_nonneg τ
      rw [norm_pow, Real.norm_of_nonneg hn, one_mul, norm_pow, Real.norm_of_nonneg hn]
      exact pow_le_pow_of_le_one hn hτ (by omega)
    have hlead : (fun τ : ℂ ↦ (cumulant X m μ : ℂ) / ((m - 2).factorial : ℂ) * τ ^ (m - 2)) =O[𝓝 0]
        fun τ : ℂ ↦ ‖τ‖ ^ (m - 2) :=
      (Asymptotics.isBigO_const_mul_self _ (fun τ : ℂ ↦ τ ^ (m - 2)) (𝓝 0)).trans
        (Asymptotics.isBigO_of_le _ fun τ ↦ by simp)
    exact ((hK2_τ.trans hpow_le).add hlead).congr'
      (Eventually.of_forall fun τ ↦ by dsimp only [w]; ring) EventuallyEq.rfl
  have hlog_rem : (fun τ : ℂ ↦ Complex.log (1 + w τ) - w τ) =O[𝓝 0]
      fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
    have h2 : (fun τ : ℂ ↦ Complex.log (1 + w τ) - w τ) =O[𝓝 0] fun τ : ℂ ↦ w τ ^ 2 :=
      Complex.log_sub_self_isBigO.comp_tendsto hw_tend
    have hw2 : (fun τ : ℂ ↦ w τ ^ 2) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (2 * (m - 2)) := by
      simpa only [norm_pow, mul_comm 2 (m - 2), pow_mul] using hw_O.pow 2
    have hpow_cmp : (fun τ : ℂ ↦ ‖τ‖ ^ (2 * (m - 2))) =O[𝓝 0] fun τ : ℂ ↦ ‖τ‖ ^ (m - 1) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right] at hτ
      have hn : 0 ≤ ‖τ‖ := norm_nonneg τ
      rw [norm_pow, Real.norm_of_nonneg hn, one_mul, norm_pow, Real.norm_of_nonneg hn]
      exact pow_le_pow_of_le_one hn hτ (by omega)
    exact (h2.trans hw2).trans hpow_cmp
  have hhalf := (hlog_rem.add hK2_τ).const_mul_left (1 / 2 : ℂ)
  refine hhalf.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun τ ↦ ?_)
  · dsimp only [w]; rw [richterMu_def]; ring_nf
  · rfl

/-- Real-valuedness of $K''(z_0(t))$ on the real interval $t \in [-\alpha^3 / 32, \alpha^3 / 32]$:
its imaginary part vanishes and its real part lies in $[1/2, 3/2]$. -/
theorem iteratedDeriv_two_complexCGF_saddlePoint_ofReal (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t : ℝ} (ht : t ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ (t : ℂ))).im = 0 ∧
      (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ (t : ℂ))).re ∈
        Set.Icc (1 / 2) (3 / 2) := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  have ht_norm : ‖(t : ℂ)‖ ≤ α ^ 3 / 32 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
  set s : ℝ := (saddlePoint X μ (t : ℂ)).re
  have hs_eq : saddlePoint X μ (t : ℂ) = (s : ℂ) :=
    saddlePoint_ofReal_eq_re hX hα hint hbound hmean hsq ht
  have hs_norm : ‖(s : ℂ)‖ ≤ α ^ 3 / 16 := by
    rw [← hs_eq]; exact norm_saddlePoint_le hX hα hint hbound hmean hsq ht_norm
  have hs_abs : |s| ≤ α ^ 3 / 16 := by simpa using hs_norm
  have hs_int : s ∈ interior (integrableExpSet X μ) :=
    Ioo_neg_subset_interior_integrableExpSet hX hint (abs_lt.mp (by linarith))
  have hopen : IsOpen (Metric.ball (0 : ℂ) (α / 2)) := Metric.isOpen_ball
  have hA_cgf : AnalyticOnNhd ℂ (complexCGF X μ) (Metric.ball 0 (α / 2)) :=
    (analyticOnNhd_complexCGF_closedBall hX hα hint hbound).mono fun z hz ↦
      Metric.ball_subset_closedBall hz
  have hs_in : (s : ℂ) ∈ Metric.ball (0 : ℂ) (α / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hiter1 : deriv (fun r : ℝ ↦ complexCGF X μ (r : ℂ)) =ᶠ[𝓝 s]
      fun r : ℝ ↦ deriv (complexCGF X μ) (r : ℂ) := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
      (hopen.mem_nhds hs_in)] with r hr
    exact ((hA_cgf _ hr).differentiableAt.hasDerivAt.comp_ofReal).deriv
  have hiter2 : iteratedDeriv 2 (fun r : ℝ ↦ complexCGF X μ (r : ℂ)) s =
      iteratedDeriv 2 (complexCGF X μ) (s : ℂ) := by
    have hd1 : DifferentiableAt ℂ (deriv (complexCGF X μ)) (s : ℂ) :=
      (hA_cgf.deriv _ hs_in).differentiableAt
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hiter1.deriv_eq,
      (hd1.hasDerivAt.comp_ofReal).deriv, ← iteratedDeriv_one, ← iteratedDeriv_succ']
  have hofReal1 : deriv (fun r : ℝ ↦ ((cgf X μ r : ℝ) : ℂ)) =ᶠ[𝓝 s]
      fun r : ℝ ↦ ((deriv (cgf X μ) r : ℝ) : ℂ) := by
    filter_upwards [isOpen_interior.eventually_mem hs_int] with r hr
    exact ((analyticOnNhd_cgf _ hr).differentiableAt.hasDerivAt.ofReal_comp).deriv
  have hofReal2 : iteratedDeriv 2 (fun r : ℝ ↦ ((cgf X μ r : ℝ) : ℂ)) s =
      ((iteratedDeriv 2 (cgf X μ) s : ℝ) : ℂ) := by
    have hd1 : DifferentiableAt ℝ (deriv (cgf X μ)) s :=
      (analyticOnNhd_cgf.deriv _ hs_int).differentiableAt
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hofReal1.deriv_eq,
      (hd1.hasDerivAt.ofReal_comp).deriv, ← iteratedDeriv_one, ← iteratedDeriv_succ']
  have hev_cgf : (fun r : ℝ ↦ complexCGF X μ (r : ℂ)) = fun r : ℝ ↦ ((cgf X μ r : ℝ) : ℂ) :=
    funext fun r ↦ complexCGF_ofReal X μ r
  have hiter_eq : iteratedDeriv 2 (complexCGF X μ) (s : ℂ) =
      ((iteratedDeriv 2 (cgf X μ) s : ℝ) : ℂ) := by
    rw [← hiter2, hev_cgf, hofReal2]
  have him : (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ (t : ℂ))).im = 0 := by
    rw [hs_eq, hiter_eq, Complex.ofReal_im]
  have hsub := norm_iteratedDeriv_two_complexCGF_sub_one_le hX hα hint hbound hmean hsq
    (norm_saddlePoint_le hX hα hint hbound hmean hsq ht_norm)
  have hre_sub : |(iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ (t : ℂ))).re - 1| ≤
      1 / 2 := by
    have h :=
      Complex.abs_re_le_norm (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ (t : ℂ)) - 1)
    simp only [Complex.sub_re, Complex.one_re] at h
    exact h.trans (by linarith)
  refine ⟨him, abs_le.mp hre_sub |>.1 |> fun h ↦ by linarith,
    abs_le.mp hre_sub |>.2 |> fun h ↦ by linarith⟩

/-- For real $t \in [-\alpha^3 / 32, \alpha^3 / 32]$, `richterMu X μ (t : ℂ)` is real
(`(richterMu X μ (t : ℂ)).im = 0`). -/
theorem im_richterMu_ofReal (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t : ℝ} (ht : t ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    (richterMu X μ (t : ℂ)).im = 0 := by
  obtain ⟨him, hre_mem⟩ :=
    iteratedDeriv_two_complexCGF_saddlePoint_ofReal hX hα hint hbound hmean hsq ht
  set w := iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ (t : ℂ))
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him
  have hw_pos : 0 < w.re := by linarith [hre_mem.1]
  change ((1 / 2 : ℂ) * Complex.log w).im = 0
  rw [hw_eq, ← Complex.ofReal_log hw_pos.le]
  simp

/-- **Real-axis square-root identity for `richterMu`**:
for $t \in [-\alpha^3 / 32, \alpha^3 / 32]$,
$\frac{1}{\sqrt{\mathrm{Re}\,K''(z_0(t))}} = \exp(-\mathrm{Re}\,\mu(t))$. -/
theorem one_div_sqrt_re_iteratedDeriv_two_eq_exp_neg_re_richterMu (hX : AEMeasurable X μ)
    (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t : ℝ} (ht : t ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    1 / Real.sqrt (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ (t : ℂ))).re =
      Real.exp (-(richterMu X μ (t : ℂ)).re) := by
  obtain ⟨him, hre_mem⟩ :=
    iteratedDeriv_two_complexCGF_saddlePoint_ofReal hX hα hint hbound hmean hsq ht
  set w := iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ (t : ℂ))
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him
  have hw_pos : 0 < w.re := by linarith [hre_mem.1]
  have hmu_re : (richterMu X μ (t : ℂ)).re = (1 / 2 : ℝ) * Real.log w.re := by
    change ((1 / 2 : ℂ) * Complex.log w).re = _
    rw [hw_eq, ← Complex.ofReal_log hw_pos.le]
    simp
  rw [hmu_re, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hw_pos.le,
    Real.rpow_def_of_pos hw_pos]
  congr 1; ring

/-- **Strict positivity of $K''(t)$ on the real exponential-integrability interior**: whenever
$t \in \mathrm{int}(\mathcal{D}_{X,\mu})$ on a probability space and $X$ is not almost surely
constant, `0 < iteratedDeriv 2 (cgf X μ) t`. -/
theorem iteratedDeriv_two_cgf_pos (hnotconst : ¬ ∃ c : ℝ, X =ᵐ[μ] fun _ ↦ c) {t : ℝ}
    (ht : t ∈ interior (integrableExpSet X μ)) :
    0 < iteratedDeriv 2 (cgf X μ) t := by
  rw [iteratedDeriv_two_cgf_eq_integral ht]
  have hpos_mgf : 0 < mgf X μ t := mgf_pos (interior_subset ht)
  refine div_pos ?_ hpos_mgf
  have hint_sq : Integrable (fun ω ↦ (X ω - deriv (cgf X μ) t) ^ 2 * Real.exp (t * X ω)) μ := by
    have h0 : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := interior_subset ht
    have h1 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1
    have h2 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 2
    have hpt : (fun ω ↦ (X ω - deriv (cgf X μ) t) ^ 2 * Real.exp (t * X ω)) =
        fun ω ↦ X ω ^ 2 * Real.exp (t * X ω) -
          2 * deriv (cgf X μ) t * (X ω ^ 1 * Real.exp (t * X ω)) +
          deriv (cgf X μ) t ^ 2 * Real.exp (t * X ω) := by
      ext ω; ring
    rw [hpt]
    exact (h2.sub (h1.const_mul _)).add (h0.const_mul _)
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun ω ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hint_sq]
  rw [pos_iff_ne_zero]
  intro hnull
  refine hnotconst ⟨deriv (cgf X μ) t, ?_⟩
  have hzero : ∀ᵐ ω ∂μ, (X ω - deriv (cgf X μ) t) ^ 2 * Real.exp (t * X ω) = 0 := by
    rwa [ae_iff, show {ω | (X ω - deriv (cgf X μ) t) ^ 2 * Real.exp (t * X ω) ≠ 0} =
      Function.support (fun ω ↦ (X ω - deriv (cgf X μ) t) ^ 2 * Real.exp (t * X ω)) from rfl]
  filter_upwards [hzero] with ω hω
  rcases mul_eq_zero.mp hω with hsq0 | hexp0
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · exact ((Real.exp_pos _).ne' hexp0).elim

/-- **Strict convexity of the real log-Laplace transform `cgf X μ`** on
`interior (integrableExpSet X μ)` whenever $X$ is not almost surely constant. -/
theorem strictConvexOn_cgf_interior (hnotconst : ¬ ∃ c : ℝ, X =ᵐ[μ] fun _ ↦ c) :
    StrictConvexOn ℝ (interior (integrableExpSet X μ)) (cgf X μ) := by
  refine strictConvexOn_of_deriv2_pos convex_integrableExpSet.interior
    (analyticOnNhd_cgf.continuousOn) fun t ht ↦ ?_
  rw [interior_interior] at ht
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    iteratedDeriv_two_cgf_pos hnotconst ht

end Proposition56AndConvexity

end RichterMuAndConvexity

/-! ### Genuine-carrier errata witnesses for Proposition 5.2 -/

section ErrataWitnesses

/-- For every $\alpha > 0$, the negative real point $\tau = -\alpha^3 / 32$ lies in the closed disc
of radius $\alpha^3 / 32$ around $0$ and violates the un-barred inequality
$\|z_0(\tau)\| \le 2 \tau$, since $2 \tau < 0 \le \|z_0(\tau)\|$. -/
theorem not_norm_saddlePoint_le_two_mul_of_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (X : Ω → ℝ) {α : ℝ} (hα : 0 < α) :
    let τ : ℝ := -(α ^ 3 / 32)
    (τ : ℂ) ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 32) ∧
      ¬ (‖saddlePoint X μ (τ : ℂ)‖ ≤ 2 * τ) := by
  intro τ
  have hτ_neg : τ < 0 := by dsimp only [τ]; linarith [pow_pos hα 3]
  refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg hτ_neg]; dsimp only [τ]; ring_nf; exact le_rfl, ?_⟩
  linarith [norm_nonneg (saddlePoint X μ (τ : ℂ))]

private noncomputable def twoSaddleWeight : ℝ := 11 / (24 * 1000 ^ 2)

private noncomputable def twoSaddleDensity (x : ℝ) : ℝ :=
  (if x ∈ Set.Ioo (-(1000 + 1 / 2)) (-(1000 - 1 / 2)) then twoSaddleWeight else 0) +
  (if x ∈ Set.Ioo (-(1 / 2)) (1 / 2) then 1 - 2 * twoSaddleWeight else 0) +
  (if x ∈ Set.Ioo (1000 - 1 / 2) (1000 + 1 / 2) then twoSaddleWeight else 0)

private lemma twoSaddleWeight_pos : 0 < twoSaddleWeight := by
  unfold twoSaddleWeight; norm_num

private lemma one_sub_two_mul_twoSaddleWeight_pos : 0 < 1 - 2 * twoSaddleWeight := by
  unfold twoSaddleWeight; norm_num

private lemma twoSaddleDensity_nonneg (x : ℝ) : 0 ≤ twoSaddleDensity x := by
  unfold twoSaddleDensity
  have h1 : 0 ≤ twoSaddleWeight := twoSaddleWeight_pos.le
  have h2 : 0 ≤ 1 - 2 * twoSaddleWeight := one_sub_two_mul_twoSaddleWeight_pos.le
  positivity

private lemma measurable_twoSaddleDensity : Measurable twoSaddleDensity := by
  unfold twoSaddleDensity
  exact ((measurable_const.ite measurableSet_Ioo measurable_const).add
    (measurable_const.ite measurableSet_Ioo measurable_const)).add
    (measurable_const.ite measurableSet_Ioo measurable_const)

private lemma twoSaddleDensity_le_one (x : ℝ) : twoSaddleDensity x ≤ 1 := by
  unfold twoSaddleDensity
  have hw0 : 0 ≤ twoSaddleWeight := twoSaddleWeight_pos.le
  have hw1 : twoSaddleWeight ≤ 1 := by unfold twoSaddleWeight; norm_num
  have h1w0 : 0 ≤ 1 - 2 * twoSaddleWeight := one_sub_two_mul_twoSaddleWeight_pos.le
  by_cases h1 : x ∈ Set.Ioo (-(1000 + 1 / 2 : ℝ)) (-(1000 - 1 / 2 : ℝ))
  · have h2 : ¬ (x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := fun h ↦ by linarith [h1.2, h.1]
    have h3 : ¬ (x ∈ Set.Ioo (1000 - 1 / 2 : ℝ) (1000 + 1 / 2)) := fun h ↦ by linarith [h1.2, h.1]
    simp only [h1, ↓reduceIte, h2, h3]; linarith
  · by_cases h2 : x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
    · have h3 : ¬ (x ∈ Set.Ioo (1000 - 1 / 2 : ℝ) (1000 + 1 / 2)) := fun h ↦ by linarith [h2.2, h.1]
      simp only [h1, ↓reduceIte, h2, h3]; linarith
    · by_cases h3 : x ∈ Set.Ioo (1000 - 1 / 2 : ℝ) (1000 + 1 / 2)
      · simp only [h1, ↓reduceIte, h2, h3]; linarith
      · simp only [h1, ↓reduceIte, h2, h3]; norm_num

private lemma twoSaddleDensity_even (x : ℝ) : twoSaddleDensity (-x) = twoSaddleDensity x := by
  unfold twoSaddleDensity
  have hI1 : ((-x) ∈ Set.Ioo (-(1000 + 1 / 2 : ℝ)) (-(1000 - 1 / 2))) ↔
      x ∈ Set.Ioo (1000 - 1 / 2 : ℝ) (1000 + 1 / 2) := by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hI2 : ((-x) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) ↔ x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hI3 : ((-x) ∈ Set.Ioo (1000 - 1 / 2 : ℝ) (1000 + 1 / 2)) ↔
      x ∈ Set.Ioo (-(1000 + 1 / 2 : ℝ)) (-(1000 - 1 / 2)) := by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [hI1, hI2, hI3]
  ring

private lemma integral_indicator_Ioo_mul {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x, (if x ∈ Set.Ioo a b then f x else 0) = ∫ x in a..b, f x := by
  have h_eq : (fun x ↦ if x ∈ Set.Ioo a b then f x else 0) = Set.indicator (Set.Ioo a b) f := by
    ext x; simp [Set.indicator]
  calc ∫ x, (if x ∈ Set.Ioo a b then f x else 0)
      = ∫ x, Set.indicator (Set.Ioo a b) f x := by rw [h_eq]
    _ = ∫ x in Set.Ioo a b, f x := integral_indicator measurableSet_Ioo
    _ = ∫ x in Set.Ioc a b, f x := integral_Ioc_eq_integral_Ioo.symm
    _ = ∫ x in a..b, f x := (intervalIntegral.integral_of_le hab).symm

private lemma integrable_if_Ioo {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x ↦ if x ∈ Set.Ioo a b then f x else 0) := by
  have h := (hf.continuousOn.integrableOn_Icc (a := a) (b := b) (μ := volume).mono_set
    Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  exact h.congr (ae_of_all _ fun x ↦ by simp [Set.indicator])

private lemma integral_twoSaddleDensity_mul {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, twoSaddleDensity x * g x =
      twoSaddleWeight * (∫ x in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)), g x) +
      (1 - 2 * twoSaddleWeight) * (∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), g x) +
      twoSaddleWeight * (∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), g x) := by
  let f₁ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo (-(1000 + 1 / 2 : ℝ)) (-(1000 - 1 / 2)) then twoSaddleWeight * g x else 0
  let f₂ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) then (1 - 2 * twoSaddleWeight) * g x else 0
  let f₃ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo (1000 - 1 / 2 : ℝ) (1000 + 1 / 2) then twoSaddleWeight * g x else 0
  have hsplit : (fun x ↦ twoSaddleDensity x * g x) = fun x ↦ f₁ x + f₂ x + f₃ x := by
    ext x
    dsimp only [f₁, f₂, f₃]
    unfold twoSaddleDensity
    split_ifs <;> ring
  have hi1 : Integrable f₁ := integrable_if_Ioo (continuous_const.mul hg)
  have hi2 : Integrable f₂ := integrable_if_Ioo (continuous_const.mul hg)
  have hi3 : Integrable f₃ := integrable_if_Ioo (continuous_const.mul hg)
  rw [hsplit]
  change ∫ x, (f₁ + f₂) x + f₃ x = _
  rw [integral_add (hi1.add hi2) hi3]
  change (∫ x, f₁ x + f₂ x) + ∫ x, f₃ x = _
  rw [integral_add hi1 hi2]
  simp only [f₁, f₂, f₃]
  rw [integral_indicator_Ioo_mul (by norm_num), integral_indicator_Ioo_mul (by norm_num),
    integral_indicator_Ioo_mul (by norm_num), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma integrable_twoSaddleDensity_mul {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ twoSaddleDensity x * g x) := by
  let f₁ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo (-(1000 + 1 / 2 : ℝ)) (-(1000 - 1 / 2)) then twoSaddleWeight * g x else 0
  let f₂ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) then (1 - 2 * twoSaddleWeight) * g x else 0
  let f₃ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo (1000 - 1 / 2 : ℝ) (1000 + 1 / 2) then twoSaddleWeight * g x else 0
  have hsplit : (fun x ↦ twoSaddleDensity x * g x) = fun x ↦ f₁ x + f₂ x + f₃ x := by
    ext x
    dsimp only [f₁, f₂, f₃]
    unfold twoSaddleDensity
    split_ifs <;> ring
  rw [hsplit]
  exact ((integrable_if_Ioo (continuous_const.mul hg)).add
    (integrable_if_Ioo (continuous_const.mul hg))).add
    (integrable_if_Ioo (continuous_const.mul hg))

private noncomputable def twoSaddleMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (twoSaddleDensity x))

private lemma twoSaddleMeasure_univ : twoSaddleMeasure Set.univ = 1 := by
  have hint := integrable_twoSaddleDensity_mul (g := fun _ ↦ (1 : ℝ)) continuous_const
  have h1 := integral_twoSaddleDensity_mul (g := fun _ ↦ (1 : ℝ)) continuous_const
  norm_num at h1
  have h1' : ∫ x, twoSaddleDensity x = 1 := by
    simpa [show twoSaddleWeight + (1 - 2 * twoSaddleWeight) + twoSaddleWeight = 1 by ring] using h1
  rw [twoSaddleMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (by simpa using hint)
      (ae_of_all _ twoSaddleDensity_nonneg), h1', ENNReal.ofReal_one]

/-- **Non-uniqueness of saddle points on the full analyticity disc**: there exists a genuine
continuous probability measure `μ` on `ℝ` (`HasPDF id μ volume`, bounded density
`pdf id μ volume ≤ 1`, zero mean, unit variance, and `∫ exp((1/100) * |x|) dμ ≤ 2`) that admits
**two distinct** saddle points solving $K'(z) = 0$ inside `Metric.closedBall 0 (α / 2)`: both
`z = 0` and a purely imaginary `z₁ = I * y₁` with `0 < y₁ ≤ α / 2`. Consequently, uniqueness of the
saddle point holds on the restricted disc `|z| ≤ α ^ 3 / 16` rather than on the full analyticity
disc `|z| ≤ α / 2`. -/
theorem exists_bounded_pdf_two_saddlePoints_closedBall_half :
    ∃ (μ : Measure ℝ) (α : ℝ), IsProbabilityMeasure μ ∧ 0 < α ∧
      HasPDF (id : ℝ → ℝ) μ volume ∧
      (∀ᵐ x ∂volume, pdf (id : ℝ → ℝ) μ volume x ≤ 1) ∧
      Integrable (fun x : ℝ ↦ Real.exp (α * |x|)) μ ∧
      (∫ x : ℝ, Real.exp (α * |x|) ∂μ) ≤ 2 ∧
      (∫ x : ℝ, x ∂μ) = 0 ∧
      (∫ x : ℝ, x ^ 2 ∂μ) = 1 ∧
      ∃ z₁ ∈ Metric.closedBall (0 : ℂ) (α / 2), z₁ ≠ 0 ∧ IsSaddlePoint id μ 0 z₁ := by
  have hprob : IsProbabilityMeasure twoSaddleMeasure := ⟨twoSaddleMeasure_univ⟩
  have hmeas_d : AEMeasurable twoSaddleDensity volume := measurable_twoSaddleDensity.aemeasurable
  have hnn_d : 0 ≤ᵐ[volume] twoSaddleDensity := ae_of_all _ twoSaddleDensity_nonneg
  have hhasLaw :
      HasLaw (id : ℝ → ℝ) (volume.withDensity (fun x ↦ ENNReal.ofReal (twoSaddleDensity x)))
        twoSaddleMeasure := ⟨aemeasurable_id, by simp [twoSaddleMeasure]⟩
  have hpdf : HasPDF (id : ℝ → ℝ) twoSaddleMeasure volume :=
    TauCeti.Probability.hasPDF_of_hasLaw_withDensity hmeas_d.ennreal_ofReal hhasLaw
  have hpdf_eq := TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hmeas_d.ennreal_ofReal hhasLaw
  have hpdf_le : ∀ᵐ x ∂volume, pdf (id : ℝ → ℝ) twoSaddleMeasure volume x ≤ 1 := by
    filter_upwards [hpdf_eq] with x hx
    rw [hx]
    exact ENNReal.ofReal_le_one.mpr (twoSaddleDensity_le_one x)
  have hα : (0 : ℝ) < 1 / 100 := by norm_num
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp ((1 / 100 : ℝ) * |x|)) twoSaddleMeasure := by
    rw [twoSaddleMeasure, TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas_d hnn_d]
    simpa [smul_eq_mul] using integrable_twoSaddleDensity_mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hbound_exp : (∫ x : ℝ, Real.exp ((1 / 100 : ℝ) * |x|) ∂twoSaddleMeasure) ≤ 2 := by
    rw [twoSaddleMeasure, TauCeti.Probability.integral_withDensity_ofReal hmeas_d hnn_d]
    simp only [smul_eq_mul]
    have hc_exp : Continuous (fun x : ℝ ↦ Real.exp ((1 / 100 : ℝ) * |x|)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_abs)
    have h_int := integral_twoSaddleDensity_mul hc_exp
    rw [h_int]
    have h1 : ∫ x in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)),
        Real.exp ((1 / 100 : ℝ) * |x|) ≤ Real.exp 11 := by
      have hlen : (-(1000 - 1 / 2 : ℝ)) - (-(1000 + 1 / 2 : ℝ)) = 1 := by norm_num
      calc ∫ x in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)),
            Real.exp ((1 / 100 : ℝ) * |x|)
          ≤ ∫ _ in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)), Real.exp 11 := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hc_exp.intervalIntegrable _ _)
              intervalIntegrable_const fun x hx ↦ Real.exp_le_exp.mpr ?_
            rw [abs_of_nonpos (by linarith [hx.2])]
            linarith [hx.1]
        _ = Real.exp 11 := by rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
    have h2 : ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        Real.exp ((1 / 100 : ℝ) * |x|) ≤ Real.exp (1 / 200) := by
      have hlen : (1 / 2 : ℝ) - (-(1 / 2 : ℝ)) = 1 := by norm_num
      calc ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.exp ((1 / 100 : ℝ) * |x|)
          ≤ ∫ _ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.exp (1 / 200) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hc_exp.intervalIntegrable _ _)
              intervalIntegrable_const fun x hx ↦ Real.exp_le_exp.mpr ?_
            have := abs_le.mpr hx
            linarith
        _ = Real.exp (1 / 200) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
    have h3 : ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ),
        Real.exp ((1 / 100 : ℝ) * |x|) ≤ Real.exp 11 := by
      have hlen : (1000 + 1 / 2 : ℝ) - (1000 - 1 / 2 : ℝ) = 1 := by norm_num
      calc ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ),
            Real.exp ((1 / 100 : ℝ) * |x|)
          ≤ ∫ _ in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), Real.exp 11 := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hc_exp.intervalIntegrable _ _)
              intervalIntegrable_const fun x hx ↦ Real.exp_le_exp.mpr ?_
            rw [abs_of_nonneg (by linarith [hx.1])]
            linarith [hx.2]
        _ = Real.exp 11 := by rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
    have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 3)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith [abs_le.mp h |>.2]
    have hexp11 : Real.exp 11 ≤ (4 / 3 : ℝ) ^ 44 := by
      rw [show (11 : ℝ) = (44 : ℕ) • (1 / 4 : ℝ) by norm_num, Real.exp_nsmul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_quarter 44
    have hexp200 : Real.exp (1 / 200 : ℝ) ≤ 200 / 199 := by
      have h := Real.exp_bound (x := (1 / 200 : ℝ)) (by norm_num) (n := 2)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith [abs_le.mp h |>.2]
    have hw0 : 0 ≤ twoSaddleWeight := twoSaddleWeight_pos.le
    have h1w0 : 0 ≤ 1 - 2 * twoSaddleWeight := one_sub_two_mul_twoSaddleWeight_pos.le
    calc twoSaddleWeight * _ + (1 - 2 * twoSaddleWeight) * _ + twoSaddleWeight * _
        ≤ twoSaddleWeight * Real.exp 11 + (1 - 2 * twoSaddleWeight) * Real.exp (1 / 200) +
            twoSaddleWeight * Real.exp 11 := by gcongr
      _ ≤ twoSaddleWeight * (4 / 3 : ℝ) ^ 44 + (1 - 2 * twoSaddleWeight) * (200 / 199) +
            twoSaddleWeight * (4 / 3 : ℝ) ^ 44 := by gcongr
      _ ≤ 2 := by unfold twoSaddleWeight; norm_num
  have hmean : (∫ x : ℝ, x ∂twoSaddleMeasure) = 0 := by
    rw [twoSaddleMeasure, TauCeti.Probability.integral_withDensity_ofReal hmeas_d hnn_d]
    simp only [smul_eq_mul]
    have h_int := integral_twoSaddleDensity_mul (g := id) continuous_id
    change ∫ x : ℝ, twoSaddleDensity x * id x = 0
    rw [h_int]
    have hL : ∫ x in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)), x = -1000 := by
      have hp := integral_pow (a := -(1000 + 1 / 2 : ℝ)) (b := -(1000 - 1 / 2 : ℝ)) 1
      simp only [pow_one] at hp
      linarith
    have hM : ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), x = 0 := by
      have hp := integral_pow (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) 1
      simp only [pow_one] at hp
      linarith
    have hR : ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x = 1000 := by
      have hp := integral_pow (a := (1000 - 1 / 2 : ℝ)) (b := (1000 + 1 / 2 : ℝ)) 1
      simp only [pow_one] at hp
      linarith
    change twoSaddleWeight * (∫ x in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)), x) +
        (1 - 2 * twoSaddleWeight) * (∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), x) +
        twoSaddleWeight * (∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x) = 0
    rw [hL, hM, hR]; ring
  have hsq : (∫ x : ℝ, x ^ 2 ∂twoSaddleMeasure) = 1 := by
    rw [twoSaddleMeasure, TauCeti.Probability.integral_withDensity_ofReal hmeas_d hnn_d]
    simp only [smul_eq_mul]
    rw [integral_twoSaddleDensity_mul (continuous_pow 2)]
    simp only [integral_pow]
    unfold twoSaddleWeight
    norm_num
  -- Study `deriv (complexCGF id twoSaddleMeasure) (I * y)` on `[0, 3 * π / 2000]`.
  refine ⟨twoSaddleMeasure, 1 / 100, hprob, hα, hpdf, hpdf_le, hint_exp, hbound_exp, hmean,
    hsq, ?_⟩
  set y₀ : ℝ := Real.pi / 2000
  set y₁ : ℝ := 3 * Real.pi / 2000
  have hy₀_pos : 0 < y₀ := by positivity
  have hy₀_lt_y₁ : y₀ < y₁ := by dsimp only [y₀, y₁]; linarith [Real.pi_pos]
  have hy₁_le : y₁ ≤ 1 / 200 := by
    dsimp only [y₁]
    linarith [Real.pi_lt_d4]
  have hA_cgf := analyticOnNhd_complexCGF_closedBall aemeasurable_id hα hint_exp hbound_exp
  have hmgf_Iy : ∀ y : ℝ, complexMGF id twoSaddleMeasure (Complex.I * (y : ℂ)) =
      ((∫ x : ℝ, twoSaddleDensity x * Real.cos (y * x) : ℝ) : ℂ) := fun y ↦ by
    rw [complexMGF, twoSaddleMeasure,
      integral_withDensity_eq_integral_toReal_smul₀ hmeas_d.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun x : ℝ ↦ (ENNReal.ofReal (twoSaddleDensity x)).toReal •
          Complex.exp ((Complex.I * (y : ℂ)) * (x : ℂ))) =
        fun x : ℝ ↦ ((twoSaddleDensity x * Real.cos (y * x) : ℝ) : ℂ) +
          Complex.I * ((twoSaddleDensity x * Real.sin (y * x) : ℝ) : ℂ) := by
      ext x
      rw [ENNReal.toReal_ofReal (twoSaddleDensity_nonneg x), Complex.real_smul,
        show (Complex.I * (y : ℂ)) * (x : ℂ) = (((y * x : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hi_cos :
        Integrable (fun x : ℝ ↦ ((twoSaddleDensity x * Real.cos (y * x) : ℝ) : ℂ)) :=
      (integrable_twoSaddleDensity_mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).ofReal
    have hi_sin :
        Integrable (fun x : ℝ ↦ Complex.I * ((twoSaddleDensity x * Real.sin (y * x) : ℝ) : ℂ)) :=
      ((integrable_twoSaddleDensity_mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).ofReal).const_mul _
    change ∫ x : ℝ, (ENNReal.ofReal (twoSaddleDensity x)).toReal •
        Complex.exp ((Complex.I * (y : ℂ)) * (x : ℂ)) = _
    rw [integral_congr_ae (ae_of_all _ fun x ↦ congrFun hpt x), integral_add hi_cos hi_sin,
      integral_const_mul]
    have h1 : ∫ x : ℝ, ((twoSaddleDensity x * Real.cos (y * x) : ℝ) : ℂ) =
        ((∫ x : ℝ, twoSaddleDensity x * Real.cos (y * x) : ℝ) : ℂ) := integral_ofReal
    have h2 : ∫ x : ℝ, ((twoSaddleDensity x * Real.sin (y * x) : ℝ) : ℂ) =
        ((∫ x : ℝ, twoSaddleDensity x * Real.sin (y * x) : ℝ) : ℂ) := integral_ofReal
    rw [h1, h2]
    have h_odd : (∫ x : ℝ, twoSaddleDensity x * Real.sin (y * x)) = 0 := by
      have hc_sin : Continuous (fun x : ℝ ↦ Real.sin (y * x)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have h_int := integral_twoSaddleDensity_mul hc_sin
      have h_neg := intervalIntegral.integral_comp_neg (fun x ↦ Real.sin (y * x))
        (a := 1000 - 1 / 2) (b := 1000 + 1 / 2)
      simp only [neg_sub, neg_add_rev, mul_neg, Real.sin_neg,
        intervalIntegral.integral_neg] at h_neg
      have h_mid : ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.sin (y * x) = 0 := by
        have h_m := intervalIntegral.integral_comp_neg (fun x ↦ Real.sin (y * x))
          (a := -(1 / 2)) (b := 1 / 2)
        simp only [neg_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg] at h_m
        linarith
      change ∫ x : ℝ, twoSaddleDensity x * (fun x ↦ Real.sin (y * x)) x = 0
      rw [h_int]
      have h_neg' : ∫ x in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)), Real.sin (y * x) =
          -(∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), Real.sin (y * x)) := by
        linarith
      change twoSaddleWeight * _ + (1 - 2 * twoSaddleWeight) * _ + twoSaddleWeight * _ = 0
      rw [h_neg', h_mid]; ring
    simp [h_odd]
  have hderiv_mgf_Iy : ∀ y : ℝ, deriv (complexMGF id twoSaddleMeasure) (Complex.I * (y : ℂ)) =
      Complex.I * ((∫ x : ℝ, twoSaddleDensity x * (x * Real.sin (y * x)) : ℝ) : ℂ) := fun y ↦ by
    have hz_re : (Complex.I * (y : ℂ)).re ∈ interior (integrableExpSet id twoSaddleMeasure) := by
      have h0 : (0 : ℝ) ∈ interior (integrableExpSet id twoSaddleMeasure) :=
        zero_mem_interior_integrableExpSet_of_integrable_exp_abs aemeasurable_id hα hint_exp
      simpa using h0
    rw [← iteratedDeriv_one, iteratedDeriv_complexMGF hz_re 1, twoSaddleMeasure,
      integral_withDensity_eq_integral_toReal_smul₀ hmeas_d.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun x : ℝ ↦ (ENNReal.ofReal (twoSaddleDensity x)).toReal •
          ((x : ℂ) ^ 1 * Complex.exp ((Complex.I * (y : ℂ)) * (x : ℂ)))) =
        fun x : ℝ ↦ ((twoSaddleDensity x * (x * Real.cos (y * x)) : ℝ) : ℂ) +
          Complex.I * ((twoSaddleDensity x * (x * Real.sin (y * x)) : ℝ) : ℂ) := by
      ext x
      rw [ENNReal.toReal_ofReal (twoSaddleDensity_nonneg x), Complex.real_smul, pow_one,
        show (Complex.I * (y : ℂ)) * (x : ℂ) = (((y * x : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hc_cos : Continuous (fun x : ℝ ↦ x * Real.cos (y * x)) :=
      continuous_id.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hc_sin : Continuous (fun x : ℝ ↦ x * Real.sin (y * x)) :=
      continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    change ∫ x : ℝ, (ENNReal.ofReal (twoSaddleDensity x)).toReal •
        ((x : ℂ) ^ 1 * Complex.exp ((Complex.I * (y : ℂ)) * (x : ℂ))) = _
    rw [integral_congr_ae (ae_of_all _ fun x ↦ congrFun hpt x),
      integral_add (integrable_twoSaddleDensity_mul hc_cos).ofReal
        ((integrable_twoSaddleDensity_mul hc_sin).ofReal.const_mul _),
      integral_const_mul]
    have h1 : ∫ x : ℝ, ((twoSaddleDensity x * (x * Real.cos (y * x)) : ℝ) : ℂ) =
        ((∫ x : ℝ, twoSaddleDensity x * (x * Real.cos (y * x)) : ℝ) : ℂ) := integral_ofReal
    have h2 : ∫ x : ℝ, ((twoSaddleDensity x * (x * Real.sin (y * x)) : ℝ) : ℂ) =
        ((∫ x : ℝ, twoSaddleDensity x * (x * Real.sin (y * x)) : ℝ) : ℂ) := integral_ofReal
    rw [h1, h2]
    have h_odd : (∫ x : ℝ, twoSaddleDensity x * (x * Real.cos (y * x))) = 0 := by
      have h_int := integral_twoSaddleDensity_mul hc_cos
      have h_neg := intervalIntegral.integral_comp_neg (fun x ↦ x * Real.cos (y * x))
        (a := 1000 - 1 / 2) (b := 1000 + 1 / 2)
      have h_neg_pt : (fun x : ℝ ↦ (-x) * Real.cos (y * (-x))) =
          fun x ↦ -(x * Real.cos (y * x)) := by
        ext x; rw [mul_neg, Real.cos_neg]; ring
      rw [h_neg_pt, intervalIntegral.integral_neg] at h_neg
      have h_mid : ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), x * Real.cos (y * x) = 0 := by
        have h_m := intervalIntegral.integral_comp_neg (fun x ↦ x * Real.cos (y * x))
          (a := -(1 / 2)) (b := 1 / 2)
        rw [h_neg_pt, intervalIntegral.integral_neg] at h_m
        simp only [neg_neg] at h_m
        linarith
      rw [h_int]
      have h_neg' : ∫ x in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)), x * Real.cos (y * x) =
          -(∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x * Real.cos (y * x)) := by
        have h_bnd1 : -(1000 + 1 / 2 : ℝ) = -(1 / 2 : ℝ) + -1000 := by norm_num
        have h_bnd2 : -(1000 - 1 / 2 : ℝ) = 1 / 2 - 1000 := by norm_num
        rw [h_bnd1, h_bnd2]
        linarith
      change twoSaddleWeight * _ + (1 - 2 * twoSaddleWeight) * _ + twoSaddleWeight * _ = 0
      rw [h_neg', h_mid]; ring
    simp [h_odd]
  have hre_K'_Iy_zero : ∀ y ∈ Set.Icc y₀ y₁,
      (deriv (complexCGF id twoSaddleMeasure) (Complex.I * (y : ℂ))).re = 0 := fun y hy ↦ by
    have hy_norm : ‖Complex.I * (y : ℂ)‖ ≤ (1 / 100 : ℝ) / 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg
        (hy₀_pos.le.trans hy.1)]
      linarith [hy.2]
    rw [deriv_complexCGF_eq_div_complexMGF aemeasurable_id hα hint_exp hbound_exp hy_norm,
      hderiv_mgf_Iy y, hmgf_Iy y]
    set A := ∫ x : ℝ, twoSaddleDensity x * (x * Real.sin (y * x))
    set B := ∫ x : ℝ, twoSaddleDensity x * Real.cos (y * x)
    have hdiv : Complex.I * (A : ℂ) / (B : ℂ) = (((A / B : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hdiv]
    simp
  have hmgf_Iy_pos : ∀ y ∈ Set.Icc y₀ y₁,
      0 < ∫ x : ℝ, twoSaddleDensity x * Real.cos (y * x) := fun y hy ↦ by
    have hre_c : complexMGF id twoSaddleMeasure (Complex.I * (y : ℂ)) =
        complexCharFun id twoSaddleMeasure (y : ℂ) := by
      rw [complexCharFun_def]
    have hsub_one := norm_complexCharFun_sub_one_le aemeasurable_id hα hint_exp hbound_exp
      (z := (y : ℂ)) (by
        rw [Complex.norm_real, Real.norm_of_nonneg (hy₀_pos.le.trans hy.1)]; linarith [hy.2])
    rw [← hre_c, hmgf_Iy y] at hsub_one
    have habs : |(∫ x : ℝ, twoSaddleDensity x * Real.cos (y * x)) - 1| ≤ 2 / Real.exp 1 := by
      have hre := Complex.abs_re_le_norm
        (((∫ x : ℝ, twoSaddleDensity x * Real.cos (y * x) : ℝ) : ℂ) - 1)
      simpa only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] using hre.trans hsub_one
    have he2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hpos_rhs : 0 < 1 - 2 / Real.exp 1 := by
      rw [sub_pos, div_lt_one (Real.exp_pos 1)]; exact he2
    linarith [abs_le.mp habs |>.1]
  -- Define continuous scalar function `g y = (deriv (complexCGF id twoSaddleMeasure) (I * y)).im`
  let g : ℝ → ℝ := fun y ↦ (deriv (complexCGF id twoSaddleMeasure) (Complex.I * (y : ℂ))).im
  have hg_eq : ∀ y ∈ Set.Icc y₀ y₁,
      g y = (∫ x : ℝ, twoSaddleDensity x * (x * Real.sin (y * x))) /
        (∫ x : ℝ, twoSaddleDensity x * Real.cos (y * x)) := fun y hy ↦ by
    have hy_norm : ‖Complex.I * (y : ℂ)‖ ≤ (1 / 100 : ℝ) / 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg
        (hy₀_pos.le.trans hy.1)]
      linarith [hy.2]
    dsimp only [g]
    rw [deriv_complexCGF_eq_div_complexMGF aemeasurable_id hα hint_exp hbound_exp hy_norm,
      hderiv_mgf_Iy y, hmgf_Iy y]
    set A := ∫ x : ℝ, twoSaddleDensity x * (x * Real.sin (y * x))
    set B := ∫ x : ℝ, twoSaddleDensity x * Real.cos (y * x)
    have hdiv : Complex.I * (A : ℂ) / (B : ℂ) = (((A / B : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hdiv]
    simp
  have hg_cont : ContinuousOn g (Set.Icc y₀ y₁) := fun y hy ↦ by
    have hy_norm : ‖Complex.I * (y : ℂ)‖ ≤ (1 / 100 : ℝ) / 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg
        (hy₀_pos.le.trans hy.1)]
      linarith [hy.2]
    have hc : ContinuousAt (fun t : ℝ ↦ (deriv (complexCGF id twoSaddleMeasure)
        (Complex.I * (t : ℂ))).im) y :=
      Complex.continuous_im.continuousAt.comp
        ((hA_cgf.deriv _ (by simpa [Metric.mem_closedBall, dist_zero_right] using
          hy_norm)).continuousAt.comp (continuous_const.mul Complex.continuous_ofReal).continuousAt)
    exact hc.continuousWithinAt
  -- Evaluate signs of the numerator `∫ twoSaddleDensity x * (x * sin(y * x))` at `y₀` and `y₁`.
  have hg_y₀ : 0 < g y₀ := by
    rw [hg_eq y₀ ⟨le_rfl, hy₀_lt_y₁.le⟩]
    refine div_pos ?_ (hmgf_Iy_pos y₀ ⟨le_rfl, hy₀_lt_y₁.le⟩)
    have hc_xsin : Continuous (fun x : ℝ ↦ x * Real.sin (y₀ * x)) :=
      continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have h_int := integral_twoSaddleDensity_mul hc_xsin
    change 0 < ∫ x : ℝ, twoSaddleDensity x * (fun x ↦ x * Real.sin (y₀ * x)) x
    rw [h_int]
    have hI0 : 0 ≤ ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), x * Real.sin (y₀ * x) := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
      by_cases hx0 : 0 ≤ x
      · exact mul_nonneg hx0 (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hy₀_pos.le hx0) (by
          dsimp only [y₀]; nlinarith [hx.2, Real.pi_pos]))
      · push Not at hx0
        have hsin : Real.sin (y₀ * x) ≤ 0 := by
          rw [← neg_nonneg, ← Real.sin_neg, ← mul_neg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hy₀_pos.le (by linarith)) (by
            dsimp only [y₀]; nlinarith [hx.1, Real.pi_pos])
        exact mul_nonneg_of_nonpos_of_nonpos hx0.le hsin
    have hI1 : 400 ≤ ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x * Real.sin (y₀ * x) := by
      have hlen : (1000 + 1 / 2 : ℝ) - (1000 - 1 / 2 : ℝ) = 1 := by norm_num
      calc (400 : ℝ) = ∫ _ in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), (400 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
        _ ≤ ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x * Real.sin (y₀ * x) := by
          refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (hc_xsin.continuousOn.intervalIntegrable) fun x hx ↦ ?_
          have hcos : 1 / 2 ≤ Real.cos (y₀ * (x - 1000)) := by
            have habs : |y₀ * (x - 1000)| ≤ Real.pi / 3 := by
              rw [abs_mul, abs_of_pos hy₀_pos]
              have hx_abs : |x - 1000| ≤ 1 / 2 :=
                abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
              dsimp only [y₀]
              nlinarith [Real.pi_pos]
            rw [← Real.cos_abs]
            exact Real.cos_pi_div_three ▸ Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
          have hsin_eq : Real.sin (y₀ * x) = Real.cos (y₀ * (x - 1000)) := by
            have harg : y₀ * x = y₀ * (x - 1000) + Real.pi / 2 := by dsimp only [y₀]; ring
            rw [harg, Real.sin_add_pi_div_two]
          rw [hsin_eq]
          nlinarith [hx.1]
    have hIm1 : ∫ x in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)), x * Real.sin (y₀ * x) =
        ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x * Real.sin (y₀ * x) := by
      have hcomp := intervalIntegral.integral_comp_neg (fun x ↦ x * Real.sin (y₀ * x))
        (a := 1000 - 1 / 2) (b := 1000 + 1 / 2)
      have h_eq : (fun x : ℝ ↦ (-x) * Real.sin (y₀ * (-x))) =
          fun x ↦ x * Real.sin (y₀ * x) := by
        ext x; rw [mul_neg, Real.sin_neg]; ring
      rw [h_eq] at hcomp
      have h1 : -(1000 + 1 / 2 : ℝ) = -(1000 + 1 / 2 : ℝ) := rfl
      have hb1 : -(1000 + 1 / 2 : ℝ) = -(1 / 2 : ℝ) + -1000 := by norm_num
      have hb2 : -(1000 - 1 / 2 : ℝ) = 1 / 2 - 1000 := by norm_num
      simpa only [hb1, hb2] using hcomp.symm
    have hw0 := twoSaddleWeight_pos
    have h1w0 := one_sub_two_mul_twoSaddleWeight_pos
    rw [hIm1]
    nlinarith
  have hg_y₁ : g y₁ < 0 := by
    rw [hg_eq y₁ ⟨hy₀_lt_y₁.le, le_rfl⟩]
    refine div_neg_of_neg_of_pos ?_ (hmgf_Iy_pos y₁ ⟨hy₀_lt_y₁.le, le_rfl⟩)
    have hc_xsin : Continuous (fun x : ℝ ↦ x * Real.sin (y₁ * x)) :=
      continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have h_int := integral_twoSaddleDensity_mul hc_xsin
    change ∫ x : ℝ, twoSaddleDensity x * (fun x ↦ x * Real.sin (y₁ * x)) x < 0
    rw [h_int]
    have hI0 : ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), x * Real.sin (y₁ * x) ≤ y₁ / 12 := by
      calc ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), x * Real.sin (y₁ * x)
          ≤ ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), y₁ * x ^ 2 := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hc_xsin.continuousOn.intervalIntegrable)
              ((continuous_const.mul (continuous_pow 2)).continuousOn.intervalIntegrable)
              fun x _ ↦ ?_
            have hy₁_pos : 0 < y₁ := by dsimp only [y₁]; positivity
            have hsin_le : |x * Real.sin (y₁ * x)| ≤ y₁ * x ^ 2 := by
              rw [abs_mul]
              have hs : |Real.sin (y₁ * x)| ≤ |y₁ * x| := Real.abs_sin_le_abs
              rw [abs_mul, abs_of_pos hy₁_pos] at hs
              calc |x| * |Real.sin (y₁ * x)| ≤ |x| * (y₁ * |x|) :=
                    mul_le_mul_of_nonneg_left hs (abs_nonneg _)
                _ = y₁ * x ^ 2 := by rw [← sq_abs x]; ring
            exact (le_abs_self _).trans hsin_le
        _ = y₁ / 12 := by
            rw [intervalIntegral.integral_const_mul, integral_pow]
            norm_num; ring
    have hI1 : ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x * Real.sin (y₁ * x) ≤ -490 := by
      have hlen : (1000 + 1 / 2 : ℝ) - (1000 - 1 / 2 : ℝ) = 1 := by norm_num
      calc ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x * Real.sin (y₁ * x)
          ≤ ∫ _ in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), (-490 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hc_xsin.continuousOn.intervalIntegrable)
              intervalIntegrable_const fun x hx ↦ ?_
            have hcos : 1 / 2 ≤ Real.cos (y₁ * (x - 1000)) := by
              have habs : |y₁ * (x - 1000)| ≤ Real.pi / 3 := by
                rw [abs_mul, abs_of_pos (by dsimp only [y₁]; positivity)]
                have hx_abs : |x - 1000| ≤ 1 / 2 :=
                  abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
                dsimp only [y₁]
                nlinarith [Real.pi_pos]
              rw [← Real.cos_abs]
              exact Real.cos_pi_div_three ▸ Real.strictAntiOn_cos.antitoneOn
                ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
                ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
            have hsin_eq : Real.sin (y₁ * x) = -Real.cos (y₁ * (x - 1000)) := by
              have harg : y₁ * x = y₁ * (x - 1000) + 3 * Real.pi / 2 := by dsimp only [y₁]; ring
              rw [harg, show y₁ * (x - 1000) + 3 * Real.pi / 2 =
                (y₁ * (x - 1000) + Real.pi / 2) + Real.pi by ring,
                Real.sin_add_pi, Real.sin_add_pi_div_two]
            rw [hsin_eq]
            nlinarith [hx.1]
        _ = -490 := by rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
    have hIm1 : ∫ x in (-(1000 + 1 / 2 : ℝ))..(-(1000 - 1 / 2 : ℝ)), x * Real.sin (y₁ * x) =
        ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x * Real.sin (y₁ * x) := by
      have hcomp := intervalIntegral.integral_comp_neg (fun x ↦ x * Real.sin (y₁ * x))
        (a := 1000 - 1 / 2) (b := 1000 + 1 / 2)
      have h_eq : (fun x : ℝ ↦ (-x) * Real.sin (y₁ * (-x))) =
          fun x ↦ x * Real.sin (y₁ * x) := by
        ext x; rw [mul_neg, Real.sin_neg]; ring
      rw [h_eq] at hcomp
      have hb1 : -(1000 + 1 / 2 : ℝ) = -(1 / 2 : ℝ) + -1000 := by norm_num
      have hb2 : -(1000 - 1 / 2 : ℝ) = 1 / 2 - 1000 := by norm_num
      simpa only [hb1, hb2] using hcomp.symm
    have hy₁_small : y₁ < 1 / 200 := by dsimp only [y₁]; linarith [Real.pi_lt_d4]
    rw [hIm1]
    set I₁ := ∫ x in (1000 - 1 / 2 : ℝ)..(1000 + 1 / 2 : ℝ), x * Real.sin (y₁ * x)
    set I₀ := ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), x * Real.sin (y₁ * x)
    have h_ub : twoSaddleWeight * I₁ + (1 - 2 * twoSaddleWeight) * I₀ + twoSaddleWeight * I₁ ≤
        twoSaddleWeight * (-490) + (1 - 2 * twoSaddleWeight) * (y₁ / 12) +
          twoSaddleWeight * (-490) := by
      have hw0 := twoSaddleWeight_pos.le
      have h1w0 := one_sub_two_mul_twoSaddleWeight_pos.le
      gcongr
    have h_val : twoSaddleWeight * (-490) + (1 - 2 * twoSaddleWeight) * (y₁ / 12) +
        twoSaddleWeight * (-490) < 0 := by
      have hw : twoSaddleWeight = 11 / (24 * 1000 ^ 2) := rfl
      have h1w : 0 ≤ 1 - 2 * twoSaddleWeight := one_sub_two_mul_twoSaddleWeight_pos.le
      nlinarith
    linarith
  obtain ⟨y_root, hy_root_mem, hy_root_zero⟩ :=
    intermediate_value_Icc' hy₀_lt_y₁.le hg_cont ⟨hg_y₁.le, hg_y₀.le⟩
  refine ⟨Complex.I * (y_root : ℂ), ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (hy₀_pos.le.trans hy_root_mem.1)]
    linarith [hy_root_mem.2, hy₁_le]
  · simp [Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hy₀_pos hy_root_mem.1).ne']
  · rw [isSaddlePoint_iff]
    exact Complex.ext (hre_K'_Iy_zero y_root hy_root_mem) hy_root_zero

end ErrataWitnesses

end Papers.arxiv_2208_09534
