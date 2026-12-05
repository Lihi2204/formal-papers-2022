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

public import Papers.arxiv_2208_09534.AnalyticCharFun

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Probability.Moments.Determinacy

/-!
# Cumulant Power Series and the Saddle-Point Map

This module formalizes the first part of Section 5 ("Saddle Point and Taylor Expansions") and the
cumulant-expansion identities of Section 1 (lines 242–268) of S. G. Bobkov, G. P. Chistyakov, and
F. Götze, *Richter's local limit theorem, its refinement, and related results*
(`arXiv:2208.09534v2`), under standard Lean axioms.

Given a real-valued random variable $X$ on a probability space $(\Omega, \mu)$ satisfying
$\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$),
we establish the absolutely convergent cumulant power-series expansions of the complex log-Laplace
transform $K(z) = \log \mathbb{E}[e^{z X}]$ (`complexCGF`) and its derivative
$K'(z)$ on $|z| \le \alpha / 2$, prove the equivalence between non-normality, existence of a first
non-zero cumulant $\gamma_m$ ($m \ge 3$), and first departure from standard Gaussian moments
$\gamma_m = \mathbb{E}[X^m] - \mathbb{E}[Z^m]$, and construct the canonical parameter-free
saddle-point map $z_0(\tau)$ (`saddlePoint`) solving $K'(z) = \tau$ on
$|\tau| \le \alpha^3 / 32$ via Banach contraction and the holomorphic inverse function theorem.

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
  $\|z\| \le \alpha^3 / 16$, holomorphy, right-inverse property, and injectivity on
  $\|\tau\| \le \alpha^3 / 32$, norm bound $\|z_0(\tau)\| \le 2 \|\tau\| \le \alpha^3 / 16$,
  and real-valuedness and sign preservation on $[-\alpha^3 / 32, \alpha^3 / 32]$.

## Source correspondence

- `main.tex`, Section 1 (lines 242–268) and Section 5
  (lines 978–1095):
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
    `analyticAt_and_eventually_deriv_complexCGF_saddlePoint`,
    `injOn_saddlePoint_closedBall`,
    `deriv_saddlePoint_zero`,
    `norm_saddlePoint_le_two_mul_norm`,
    `im_saddlePoint_ofReal`,
    `re_saddlePoint_ofReal_pos`.

## Formalization Notes

In `arXiv:2208.09534v2`, Section 5 contains two statement slips in Proposition 5.2 (lines 1019–1025)
— missing modulus bars in (5.3) and omitted disc restriction on uniqueness — which are documented
and witnessed in `Papers.arxiv_2208_09534.SaddlePoint`.
-/

@[expose] public section

open Complex Filter Function MeasureTheory Metric Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2208_09534

open ProbabilityTheory

/-! ### Private analytic and power-series helpers -/

section AnalyticHelpers

private lemma exists_ball_analyticOnNhd_of_closedBall {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) :
    ∃ R' > R, AnalyticOnNhd ℂ f (Metric.ball c R') := by
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall c R).exists_thickening_subset_open (isOpen_analyticAt ℂ f) hf
  refine ⟨R + δ, by linarith, fun w hw ↦ hthick ?_⟩
  rw [Metric.mem_ball] at hw
  rw [Metric.mem_thickening_iff]
  by_cases hle : dist w c ≤ R
  · exact ⟨w, hle, by simpa using hδ⟩
  · push Not at hle
    have hdist_pos : 0 < dist w c := lt_of_le_of_lt hR hle
    refine ⟨c + ((R / dist w c : ℝ) : ℂ) * (w - c), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hR hdist_pos.le), ← dist_eq_norm,
        div_mul_cancel₀ _ hdist_pos.ne']
    · have hsub : w - (c + ((R / dist w c : ℝ) : ℂ) * (w - c)) =
          ((1 - R / dist w c : ℝ) : ℂ) * (w - c) := by push_cast; ring
      have hpos1 : 0 ≤ 1 - R / dist w c := sub_nonneg.mpr (div_le_one_of_le₀ hle.le hdist_pos.le)
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos1,
        ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hdist_pos.ne']
      linarith

private lemma hasSum_and_summable_taylor_of_analyticOnNhd_closedBall {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) {z : ℂ}
    (hz : z ∈ Metric.closedBall c R) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv k f c / (k.factorial : ℂ) * (z - c) ^ k‖) ∧
      HasSum (fun k : ℕ ↦ iteratedDeriv k f c / (k.factorial : ℂ) * (z - c) ^ k) (f z) := by
  obtain ⟨R', hRR', hball⟩ := exists_ball_analyticOnNhd_of_closedBall hR hf
  have hzb : z ∈ Metric.ball c R' := Metric.closedBall_subset_ball hRR' hz
  have hsum_raw := Complex.hasSum_taylorSeries_on_ball hball.differentiableOn hzb
  have hsum : HasSum (fun k : ℕ ↦ iteratedDeriv k f c / (k.factorial : ℂ) * (z - c) ^ k) (f z) := by
    refine hsum_raw.congr_fun fun k ↦ ?_
    simp only [smul_eq_mul]
    ring
  set r := (R + R') / 2
  have hrR : R < r := by dsimp only [r]; linarith
  have hrR' : r < R' := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt hR hrR
  have hsub_r : Metric.closedBall c r ⊆ Metric.ball c R' := Metric.closedBall_subset_ball hrR'
  have hcont_sp : ContinuousOn (fun w ↦ ‖f w‖) (Metric.sphere c r) :=
    continuous_norm.comp_continuousOn ((hball.mono hsub_r).continuousOn.mono
      Metric.sphere_subset_closedBall)
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).bddAbove_image hcont_sp
  have hM_sp : ∀ w ∈ Metric.sphere c r, ‖f w‖ ≤ max M 0 := fun w hw ↦
    (hM ⟨w, hw, rfl⟩).trans (le_max_left M 0)
  have hdcc : DiffContOnCl ℂ f (Metric.ball c r) :=
    ((hball.mono hsub_r).differentiableOn.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hzc : ‖z - c‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
  have hq0 : 0 ≤ R / r := div_nonneg hR hr_pos.le
  have hq1 : R / r < 1 := (div_lt_one hr_pos).mpr hrR
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (max M 0)), hsum⟩
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr_pos hdcc hM_sp
  have hkf_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
  calc ‖iteratedDeriv k f c‖ / (k.factorial : ℝ) * ‖z - c‖ ^ k
      ≤ ((k.factorial : ℝ) * max M 0 / r ^ k) / (k.factorial : ℝ) * R ^ k := by
        gcongr
    _ = max M 0 * (R / r) ^ k := by
        simp only [r, div_pow]; field_simp [hkf_pos.ne', (by linarith : R + R' ≠ 0)]


end AnalyticHelpers

/-! ### Cumulant power-series expansions and non-Gaussian cumulant–moment equivalence -/

section CumulantSeriesAndNonGaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- Under zero mean $\int X\, d\mu = 0$ and finite exponential moment $\exp(\alpha |X|)$
($\alpha > 0$), the first cumulant vanishes: `cumulant X 1 μ = 0`. -/
theorem cumulant_one_of_integral_eq_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    cumulant X 1 μ = 0 := by
  rw [cumulant_one_eq_integral
    (zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint), hmean]

/-- Under zero mean $\int X\, d\mu = 0$, unit second moment $\int X^2\, d\mu = 1$, and finite
exponential moment $\exp(\alpha |X|)$ ($\alpha > 0$), the second cumulant equals $1$. -/
theorem cumulant_two_of_integral_sq_eq_one (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    cumulant X 2 μ = 1 := by
  rw [cumulant_two_eq_moment
    (zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint), moment_one, hmean,
    moment_def]
  change (∫ ω, X ω ^ 2 ∂μ) - 0 ^ 2 = 1
  rw [hsq]; norm_num

/-- Under zero mean $\int X\, d\mu = 0$ and finite exponential moment $\exp(\alpha |X|)$
($\alpha > 0$), the third cumulant equals the third raw moment $\int X^3\, d\mu$. -/
theorem cumulant_three_of_integral_eq_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    cumulant X 3 μ = ∫ ω, X ω ^ 3 ∂μ := by
  rw [cumulant_three_eq_moment
    (zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint), moment_one, hmean]
  change (∫ ω, X ω ^ 3 ∂μ) - 3 * moment X 2 μ * 0 + 2 * 0 ^ 3 = ∫ ω, X ω ^ 3 ∂μ
  ring

/-- Under zero mean $\int X\, d\mu = 0$, unit second moment $\int X^2\, d\mu = 1$, and finite
exponential moment $\exp(\alpha |X|)$ ($\alpha > 0$), the fourth cumulant equals
$\int X^4\, d\mu - 3$. -/
theorem cumulant_four_of_integral_sq_eq_one (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    cumulant X 4 μ = (∫ ω, X ω ^ 4 ∂μ) - 3 := by
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  rw [cumulant_four_eq_centralMoment h0, ← cumulant_two_eq_centralMoment h0,
    cumulant_two_of_integral_sq_eq_one hX hα hint hmean hsq]
  have hc4 : centralMoment X 4 μ = ∫ ω, X ω ^ 4 ∂μ := by
    simp [centralMoment, hmean]
  rw [hc4]; ring

/-- If the distribution of $X$ is symmetric about the origin (`IdentDistrib (-X) X μ μ`) and
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, then every odd-order cumulant of $X$ vanishes. -/
theorem cumulant_odd_eq_zero_of_identDistrib_neg (h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    (hsym : IdentDistrib (-X) X μ μ) {k : ℕ} (hk : Odd k) :
    cumulant X k μ = 0 := by
  have h1 := cumulant_congr_identDistrib hsym k
  rw [cumulant_neg h0 k, hk.neg_one_pow, neg_one_mul] at h1
  linarith

/-- If the distribution of $X$ is symmetric about the origin (`IdentDistrib (-X) X μ μ`) and
$\exp(\alpha |X|)$ is integrable ($\alpha > 0$), then $\gamma_3 = \mathrm{cumulant}\,X\,3\,\mu = 0$.
-/
theorem cumulant_three_eq_zero_of_identDistrib_neg (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hsym : IdentDistrib (-X) X μ μ) :
    cumulant X 3 μ = 0 :=
  cumulant_odd_eq_zero_of_identDistrib_neg
    (zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint) hsym (by decide)

/-- Absolute convergence of the cumulant power series of `complexCGF X μ` on the closed disc
$\|z\| \le \alpha / 2$ under $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$). -/
theorem summable_norm_cumulant_complexCGF (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    Summable (fun k : ℕ ↦ ‖(cumulant X k μ : ℂ) / (k.factorial : ℂ) * z ^ k‖) := by
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have h := (hasSum_and_summable_taylor_of_analyticOnNhd_closedBall (by positivity)
    (analyticOnNhd_complexCGF_closedBall hX hα hint hbound)
    (by simpa using hz)).1
  simpa [iteratedDeriv_complexCGF_zero_eq_cumulant h0] using h

/-- **Cumulant power-series expansion of `complexCGF`** on $\|z\| \le \alpha / 2$: under
$\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$),
$K(z) = \sum_{k=0}^\infty \frac{\gamma_k}{k!} z^k$. -/
theorem hasSum_complexCGF (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    HasSum (fun k : ℕ ↦ (cumulant X k μ : ℂ) / (k.factorial : ℂ) * z ^ k)
      (complexCGF X μ z) := by
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have h := (hasSum_and_summable_taylor_of_analyticOnNhd_closedBall (by positivity)
    (analyticOnNhd_complexCGF_closedBall hX hα hint hbound)
    (by simpa using hz)).2
  simpa [iteratedDeriv_complexCGF_zero_eq_cumulant h0] using h

/-- Normalized cumulant power-series expansion of `complexCGF` on $\|z\| \le \alpha / 2$: under
$\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$),
$K(z) - \frac{1}{2} z^2 = \sum_{k=0}^\infty \frac{\gamma_{k+3}}{(k+3)!} z^{k+3}$. -/
theorem hasSum_complexCGF_of_three_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    HasSum (fun k : ℕ ↦ (cumulant X (k + 3) μ : ℂ) / ((k + 3).factorial : ℂ) * z ^ (k + 3))
      (complexCGF X μ z - z ^ 2 / 2) := by
  have hsum := (hasSum_nat_add_iff' 3).mpr (hasSum_complexCGF hX hα hint hbound hz)
  have hpre : complexCGF X μ z -
      ∑ i ∈ Finset.range 3, (cumulant X i μ : ℂ) / (i.factorial : ℂ) * z ^ i =
      complexCGF X μ z - z ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cumulant_zero_right, Complex.ofReal_zero, zero_div, zero_mul,
      cumulant_one_of_integral_eq_zero hX hα hint hmean,
      cumulant_two_of_integral_sq_eq_one hX hα hint hmean hsq, Complex.ofReal_one,
      Nat.factorial_two, Nat.cast_ofNat]
    ring
  simpa only [hpre] using hsum

/-- `tsum` form of the normalized cumulant power series
$K(z) = \frac{1}{2} z^2 + \sum_{k=0}^\infty \frac{\gamma_{k+3}}{(k+3)!} z^{k+3}$ on
$\|z\| \le \alpha / 2$. -/
theorem complexCGF_eq_sq_div_two_add_tsum (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    complexCGF X μ z = z ^ 2 / 2 +
      ∑' k : ℕ, (cumulant X (k + 3) μ : ℂ) / ((k + 3).factorial : ℂ) * z ^ (k + 3) := by
  rw [(hasSum_complexCGF_of_three_le hX hα hint hbound hmean hsq hz).tsum_eq]
  ring

/-- Absolute convergence of the cumulant power series of `deriv (complexCGF X μ)` on the closed
disc $\|z\| \le \alpha / 2$ under $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$). -/
theorem summable_norm_cumulant_deriv_complexCGF (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    Summable (fun k : ℕ ↦ ‖(cumulant X (k + 1) μ : ℂ) / (k.factorial : ℂ) * z ^ k‖) := by
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have h := (hasSum_and_summable_taylor_of_analyticOnNhd_closedBall (by positivity)
    (analyticOnNhd_complexCGF_closedBall hX hα hint hbound).deriv
    (by simpa using hz)).1
  have hiter : ∀ k : ℕ,
      iteratedDeriv k (deriv (complexCGF X μ)) 0 = (cumulant X (k + 1) μ : ℂ) :=
    fun k ↦ by rw [← iteratedDeriv_succ', iteratedDeriv_complexCGF_zero_eq_cumulant h0]
  simpa [hiter] using h

/-- **Cumulant power-series expansion of `deriv (complexCGF X μ)`** on $\|z\| \le \alpha / 2$:
$K'(z) = \sum_{k=0}^\infty \frac{\gamma_{k+1}}{k!} z^k$. -/
theorem hasSum_deriv_complexCGF (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    HasSum (fun k : ℕ ↦ (cumulant X (k + 1) μ : ℂ) / (k.factorial : ℂ) * z ^ k)
      (deriv (complexCGF X μ) z) := by
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have h := (hasSum_and_summable_taylor_of_analyticOnNhd_closedBall (by positivity)
    (analyticOnNhd_complexCGF_closedBall hX hα hint hbound).deriv
    (by simpa using hz)).2
  have hiter : ∀ k : ℕ,
      iteratedDeriv k (deriv (complexCGF X μ)) 0 = (cumulant X (k + 1) μ : ℂ) :=
    fun k ↦ by rw [← iteratedDeriv_succ', iteratedDeriv_complexCGF_zero_eq_cumulant h0]
  simpa [hiter] using h

/-- Normalized cumulant power-series expansion of `deriv (complexCGF X μ)` on
$\|z\| \le \alpha / 2$: under $\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and
$\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$),
$K'(z) - z = \sum_{k=0}^\infty \frac{\gamma_{k+3}}{(k+2)!} z^{k+2}$. -/
theorem hasSum_deriv_complexCGF_of_two_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    HasSum (fun k : ℕ ↦ (cumulant X (k + 3) μ : ℂ) / ((k + 2).factorial : ℂ) * z ^ (k + 2))
      (deriv (complexCGF X μ) z - z) := by
  have hsum := (hasSum_nat_add_iff' 2).mpr (hasSum_deriv_complexCGF hX hα hint hbound hz)
  have hpre : deriv (complexCGF X μ) z -
      ∑ i ∈ Finset.range 2, (cumulant X (i + 1) μ : ℂ) / (i.factorial : ℂ) * z ^ i =
      deriv (complexCGF X μ) z - z := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add, cumulant_one_of_integral_eq_zero hX hα hint hmean, Complex.ofReal_zero,
      zero_div, zero_mul, cumulant_two_of_integral_sq_eq_one hX hα hint hmean hsq,
      Complex.ofReal_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    ring
  simpa only [hpre, add_right_comm] using hsum

/-- `tsum` form of the normalized derivative series
$K'(z) = z + \sum_{k=0}^\infty \frac{\gamma_{k+3}}{(k+2)!} z^{k+2}$ on $\|z\| \le \alpha / 2$. -/
theorem deriv_complexCGF_eq_add_tsum (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    deriv (complexCGF X μ) z = z +
      ∑' k : ℕ, (cumulant X (k + 3) μ : ℂ) / ((k + 2).factorial : ℂ) * z ^ (k + 2) := by
  rw [(hasSum_deriv_complexCGF_of_two_le hX hα hint hbound hmean hsq hz).tsum_eq]
  ring

/-- **Cumulant characterization of the standard Gaussian law**: under zero mean, unit second
moment, and finite exponential moment $\exp(\alpha |X|)$ ($\alpha > 0$), the law
$\mu.\mathrm{map}\,X$ is `gaussianReal 0 1` if and only if every cumulant of order $k \ge 3$
vanishes. -/
theorem map_eq_gaussianReal_std_iff_forall_cumulant_eq_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    μ.map X = gaussianReal 0 1 ↔ ∀ k ≥ 3, cumulant X k μ = 0 := by
  refine ⟨fun hmap k hk ↦ cumulant_gaussianReal_of_three_le ⟨hX, hmap⟩ hk, fun hzero ↦ ?_⟩
  have hmap_exp : integrableExpSet id (μ.map X) = integrableExpSet X μ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    exact integrable_map_measure (by fun_prop) hX
  have h0_map : (0 : ℝ) ∈ interior (integrableExpSet id (μ.map X)) := by
    rw [hmap_exp]
    exact zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have h0_gauss : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    simp [integrableExpSet_id_gaussianReal]
  have hA1 : AnalyticAt ℝ (cgf id (μ.map X)) 0 := analyticAt_cgf h0_map
  have hA2 : AnalyticAt ℝ (cgf id (gaussianReal 0 1)) 0 := analyticAt_cgf h0_gauss
  have hprob_map : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hiter : ∀ k : ℕ,
      iteratedDeriv k (fun t ↦ cgf id (μ.map X) t - cgf id (gaussianReal 0 1) t) 0 = 0 := by
    intro k
    rw [iteratedDeriv_fun_sub hA1.contDiffAt hA2.contDiffAt, ← cumulant_def, ← cumulant_def,
      cumulant_id_map hX]
    rcases k with _ | _ | _ | k'
    · simp
    · simp [cumulant_one_of_integral_eq_zero hX hα hint hmean]
    · simp [cumulant_two_of_integral_sq_eq_one hX hα hint hmean hsq]
    · rw [hzero (k' + 3) (by omega), cumulant_id_gaussianReal_of_three_le 0 1 (by omega), sub_self]
  have hord : analyticOrderAt (fun t ↦ cgf id (μ.map X) t - cgf id (gaussianReal 0 1) t) 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.mpr fun m ↦
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hA1.sub hA2)).mpr fun i _ ↦ hiter i
  have hcgf_eq : cgf id (μ.map X) =ᶠ[𝓝 0] cgf id (gaussianReal 0 1) := by
    filter_upwards [analyticOrderAt_eq_top.mp hord] with t ht using sub_eq_zero.mp ht
  have hmgf_eq : mgf id (μ.map X) =ᶠ[𝓝 0] mgf id (gaussianReal 0 1) := by
    filter_upwards [isOpen_interior.eventually_mem h0_map, isOpen_interior.eventually_mem h0_gauss,
      hcgf_eq] with t ht1 ht2 hteq
    rw [← exp_cgf (interior_subset ht1), ← exp_cgf (interior_subset ht2), hteq]
  exact TauCeti.Measure.ext_of_mgf h0_map hmgf_eq

/-- **Existence of the first non-zero cumulant**: if $X$ is not standard normal
($\mu.\mathrm{map}\,X \ne \mathrm{gaussianReal}\,0\,1$) under zero mean, unit second moment, and
finite exponential moment $\exp(\alpha |X|)$ ($\alpha > 0$), then there exists a unique smallest
order $m \ge 3$ with $\gamma_m = \mathrm{cumulant}\,X\,m\,\mu \ne 0$. -/
theorem exists_first_nonzero_cumulant_of_ne_gaussianReal (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) (hne : μ.map X ≠ gaussianReal 0 1) :
    ∃ m ≥ 3, cumulant X m μ ≠ 0 ∧ ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0 := by
  classical
  have hex : ∃ m : ℕ, 3 ≤ m ∧ cumulant X m μ ≠ 0 := by
    by_contra! hall
    exact hne ((map_eq_gaussianReal_std_iff_forall_cumulant_eq_zero hX hα hint hmean hsq).mpr hall)
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk3 hkm ↦ ?_⟩
  by_contra hkne
  exact Nat.find_min hex hkm ⟨hk3, hkne⟩

private lemma moment_eq_gaussianReal_of_cumulant_eq_zero_aux
    (hX : AEMeasurable X μ) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ}
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    ∀ k < m, moment X k μ = moment id k (gaussianReal 0 1) := by
  have h0X := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have h0G : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    simp [integrableExpSet_id_gaussianReal]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkm
    rcases k with _ | j
    · simp [moment_def]
    · rw [moment_succ_eq_sum_moment_mul_cumulant h0X j,
        moment_succ_eq_sum_moment_mul_cumulant h0G j]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hm_eq : moment X (j - i) μ = moment id (j - i) (gaussianReal 0 1) :=
        ih (j - i) (by omega) (by omega)
      have hc_eq : cumulant X (i + 1) μ = cumulant id (i + 1) (gaussianReal 0 1) := by
        rcases i with _ | _ | i'
        · simp [cumulant_one_of_integral_eq_zero hX hα hint hmean]
        · simp [cumulant_two_of_integral_sq_eq_one hX hα hint hmean hsq]
        · rw [hzero (i' + 3) (by omega) (by omega),
            cumulant_id_gaussianReal_of_three_le 0 1 (by omega)]
      rw [hm_eq, hc_eq]

/-- If all cumulants of $X$ of orders $3 \le k < m$ vanish (with $m \ge 3$), then every moment of
$X$ of order $1 \le k < m$ coincides with the corresponding moment of the standard Gaussian law
`gaussianReal 0 1`. -/
theorem integral_pow_eq_gaussianReal_of_cumulant_eq_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ}
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    ∀ k, 1 ≤ k → k < m → ∫ ω, X ω ^ k ∂μ = ∫ x, x ^ k ∂(gaussianReal 0 1) := by
  intro k _ hkm
  have h := moment_eq_gaussianReal_of_cumulant_eq_zero_aux hX hα hint hmean hsq hzero k hkm
  simpa [moment_def] using h

/-- **First non-zero cumulant as normal-moment defect**: if $m \ge 3$ and all cumulants of $X$ of
orders $3 \le k < m$ vanish under zero mean, unit second moment, and finite exponential moment
$\exp(\alpha |X|)$ ($\alpha > 0$), then $\gamma_m = \mathrm{cumulant}\,X\,m\,\mu$ equals
$\int X^m\, d\mu - \int x^m\, d(\mathrm{gaussianReal}\,0\,1)$. -/
theorem cumulant_eq_integral_pow_sub_gaussianReal (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    cumulant X m μ = (∫ ω, X ω ^ m ∂μ) - ∫ x, x ^ m ∂(gaussianReal 0 1) := by
  have h0X := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have h0G : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    simp [integrableExpSet_id_gaussianReal]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hrecX := moment_succ_eq_sum_moment_mul_cumulant h0X j
  have hrecG := moment_succ_eq_sum_moment_mul_cumulant h0G j
  rw [Finset.sum_range_succ] at hrecX hrecG
  have hsum_eq :
      (∑ i ∈ Finset.range j,
          (j.choose i : ℝ) * moment X (j - i) μ * cumulant X (i + 1) μ) =
        ∑ i ∈ Finset.range j,
          (j.choose i : ℝ) * moment id (j - i) (gaussianReal 0 1) *
            cumulant id (i + 1) (gaussianReal 0 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i < j := Finset.mem_range.mp hi
    have hm_eq := moment_eq_gaussianReal_of_cumulant_eq_zero_aux hX hα hint hmean hsq hzero
      (j - i) (by omega)
    have hc_eq : cumulant X (i + 1) μ = cumulant id (i + 1) (gaussianReal 0 1) := by
      rcases i with _ | _ | i'
      · simp [cumulant_one_of_integral_eq_zero hX hα hint hmean]
      · simp [cumulant_two_of_integral_sq_eq_one hX hα hint hmean hsq]
      · rw [hzero (i' + 3) (by omega) (by omega),
          cumulant_id_gaussianReal_of_three_le 0 1 (by omega)]
    rw [hm_eq, hc_eq]
  have hm0X : moment X 0 μ = 1 := by simp [moment_def]
  have hm0G : moment id 0 (gaussianReal 0 1) = 1 := by simp [moment_def]
  have hcG : cumulant id (j + 1) (gaussianReal 0 1) = 0 :=
    cumulant_id_gaussianReal_of_three_le 0 1 hm
  simp only [Nat.choose_self, Nat.cast_one, tsub_self, hm0X, hm0G, hcG, one_mul, mul_zero,
    add_zero] at hrecX hrecG
  have hdiff : cumulant X (j + 1) μ =
      moment X (j + 1) μ - moment id (j + 1) (gaussianReal 0 1) := by linarith
  simpa [moment_def] using hdiff

/-- **Equivalence between first non-zero cumulant and first non-Gaussian moment**: for $m \ge 3$
under zero mean, unit second moment, and $\exp(\alpha |X|)$ integrable ($\alpha > 0$),
$m$ is the smallest order $\ge 3$ with $\mathrm{cumulant}\,X\,m\,\mu \ne 0$ if and only if $m$ is
the smallest positive integer with
$\int X^m\, d\mu \ne \int x^m\, d(\mathrm{gaussianReal}\,0\,1)$. -/
theorem first_nonzero_cumulant_iff_first_ne_gaussianReal_moment (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m) :
    (cumulant X m μ ≠ 0 ∧ ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) ↔
      ((∫ ω, X ω ^ m ∂μ) ≠ ∫ x, x ^ m ∂(gaussianReal 0 1) ∧
        ∀ k, 1 ≤ k → k < m → ∫ ω, X ω ^ k ∂μ = ∫ x, x ^ k ∂(gaussianReal 0 1)) := by
  refine ⟨fun ⟨hne, hzero⟩ ↦ ?_, fun ⟨hmne, hmeq⟩ ↦ ?_⟩
  · refine ⟨?_, integral_pow_eq_gaussianReal_of_cumulant_eq_zero hX hα hint hmean hsq hzero⟩
    have heq := cumulant_eq_integral_pow_sub_gaussianReal hX hα hint hmean hsq hm hzero
    intro hcontra
    exact hne (by linarith)
  · have hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0 := by
      intro k hk3 hkm
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hk_eq := cumulant_eq_integral_pow_sub_gaussianReal hX hα hint hmean hsq hk3
          fun j hj3 hjk ↦ ih j hjk hj3 (hjk.trans hkm)
        rw [hk_eq, hmeq k (by omega) hkm, sub_self]
    refine ⟨?_, hzero⟩
    rw [cumulant_eq_integral_pow_sub_gaussianReal hX hα hint hmean hsq hm hzero]
    exact sub_ne_zero.mpr hmne

end CumulantSeriesAndNonGaussian

/-! ### Saddle point: Definition 5.1 and Proposition 5.2 -/

section SaddlePoint

section Definitions

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- **Saddle-point equation**: given $\tau \in \mathbb{C}$, $z \in \mathbb{C}$ is a *saddle point*
for $X$ under $\mu$ if $K'(z) = \tau$, where $K = \mathrm{complexCGF}\,X\,\mu$. -/
def IsSaddlePoint (X : Ω → ℝ) (μ : Measure Ω) (τ z : ℂ) : Prop :=
  deriv (complexCGF X μ) z = τ

/-- Definitional unfolding of `IsSaddlePoint`. -/
theorem isSaddlePoint_def (X : Ω → ℝ) (μ : Measure Ω) (τ z : ℂ) :
    IsSaddlePoint X μ τ z = (deriv (complexCGF X μ) z = τ) := rfl

@[simp, grind =]
theorem isSaddlePoint_iff {X : Ω → ℝ} {μ : Measure Ω} {τ z : ℂ} :
    IsSaddlePoint X μ τ z ↔ deriv (complexCGF X μ) z = τ := Iff.rfl

/-- Almost-everywhere equal random variables have identical saddle-point predicates. -/
theorem IsSaddlePoint.congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) {τ z : ℂ}
    (h : IsSaddlePoint X μ τ z) : IsSaddlePoint Y μ τ z := by
  rwa [isSaddlePoint_iff, ← complexCGF_congr_ae hXY]

/-- Identically distributed random variables have identical saddle-point predicates. -/
theorem IsSaddlePoint.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {μ' : Measure Ω'}
    (hXY : IdentDistrib X Y μ μ') {τ z : ℂ} (h : IsSaddlePoint X μ τ z) :
    IsSaddlePoint Y μ' τ z := by
  rwa [isSaddlePoint_iff, ← complexCGF_congr_identDistrib hXY]

/-- Pushing forward along an a.e.-measurable random variable preserves `IsSaddlePoint`. -/
@[grind =]
theorem isSaddlePoint_id_map_iff {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) {τ z : ℂ} :
    IsSaddlePoint id (μ.map X) τ z ↔ IsSaddlePoint X μ τ z := by
  simp [complexCGF_id_map hX]

/-- The canonical open star-convex domain around the origin on which `complexCGF X μ` is
complex-analytic and satisfies $\|K''(z) - 1\| \le 3 / 4$, making $z \mapsto K'(z)$ globally
injective on `saddlePointDomain X μ` without reference to any auxiliary exponential-moment scale
$\alpha$. -/
noncomputable def saddlePointDomain (X : Ω → ℝ) (μ : Measure Ω) : Set ℂ :=
  ⋃ (r : ℝ) (_ : 0 < r ∧ AnalyticOnNhd ℂ (complexCGF X μ) (Metric.ball 0 r) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r, ‖iteratedDeriv 2 (complexCGF X μ) z - 1‖ ≤ 3 / 4),
    Metric.ball (0 : ℂ) r

/-- Definitional unfolding of `saddlePointDomain`. -/
theorem saddlePointDomain_def (X : Ω → ℝ) (μ : Measure Ω) :
    saddlePointDomain X μ =
      ⋃ (r : ℝ) (_ : 0 < r ∧ AnalyticOnNhd ℂ (complexCGF X μ) (Metric.ball 0 r) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r, ‖iteratedDeriv 2 (complexCGF X μ) z - 1‖ ≤ 3 / 4),
        Metric.ball (0 : ℂ) r := rfl

/-- The canonical $\alpha$-independent **saddle-point map** $z_0(\tau)$ of $X$ under $\mu$,
selecting the unique solution $z \in \mathrm{saddlePointDomain}\,X\,\mu$ of $K'(z) = \tau$ when
one exists, and $0$ otherwise. -/
noncomputable def saddlePoint (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) : ℂ := by
  classical
  exact if h : ∃ z ∈ saddlePointDomain X μ, deriv (complexCGF X μ) z = τ
    then Classical.choose h else 0

/-- Definitional unfolding of `saddlePoint`. -/
theorem saddlePoint_def (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) :
    saddlePoint X μ τ =
      by classical exact if h : ∃ z ∈ saddlePointDomain X μ, deriv (complexCGF X μ) z = τ
        then Classical.choose h else 0 := rfl

/-- `saddlePointDomain X μ` is open in $\mathbb{C}$. -/
theorem isOpen_saddlePointDomain (X : Ω → ℝ) (μ : Measure Ω) :
    IsOpen (saddlePointDomain X μ) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

/-- Under the zero measure, `saddlePointDomain` is empty. -/
@[simp, grind =]
theorem saddlePointDomain_zero_measure (X : Ω → ℝ) :
    saddlePointDomain X (0 : Measure Ω) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z hz
  rw [saddlePointDomain_def, Set.mem_iUnion₂] at hz
  obtain ⟨r, ⟨hr, _, hbd⟩, _⟩ := hz
  have h0 := hbd 0 (Metric.mem_ball_self hr)
  have hcgf0 : complexCGF X (0 : Measure Ω) = 0 := funext (complexCGF_zero_measure X)
  rw [hcgf0] at h0
  simp only [Pi.zero_def, iteratedDeriv_const] at h0
  norm_num at h0

/-- Under the zero measure, `saddlePoint` vanishes identically. -/
@[simp, grind =]
theorem saddlePoint_zero_measure (X : Ω → ℝ) (τ : ℂ) :
    saddlePoint X (0 : Measure Ω) τ = 0 := by
  simp [saddlePoint_def]

/-- Almost-everywhere equal random variables have identical `saddlePointDomain`. -/
theorem saddlePointDomain_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    saddlePointDomain X μ = saddlePointDomain Y μ := by
  rw [saddlePointDomain_def, saddlePointDomain_def, complexCGF_congr_ae hXY]

/-- Global injectivity of `deriv (complexCGF X μ)` on `saddlePointDomain X μ`. -/
theorem injOn_deriv_complexCGF_saddlePointDomain (X : Ω → ℝ) (μ : Measure Ω) :
    Set.InjOn (deriv (complexCGF X μ)) (saddlePointDomain X μ) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [saddlePointDomain_def, Set.mem_iUnion₂] at hz₁ hz₂
  obtain ⟨r₁, ⟨hr₁, hA₁, hb₁⟩, hz₁_mem⟩ := hz₁
  obtain ⟨r₂, ⟨hr₂, hA₂, hb₂⟩, hz₂_mem⟩ := hz₂
  set R := max r₁ r₂
  have hA_R : AnalyticOnNhd ℂ (complexCGF X μ) (Metric.ball 0 R) := by
    rcases le_total r₁ r₂ with hle | hle
    · simpa [R, max_eq_right hle] using hA₂
    · simpa [R, max_eq_left hle] using hA₁
  have hb_R : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖iteratedDeriv 2 (complexCGF X μ) z - 1‖ ≤ 3 / 4 := by
    rcases le_total r₁ r₂ with hle | hle
    · simpa [R, max_eq_right hle] using hb₂
    · simpa [R, max_eq_left hle] using hb₁
  have hz₁R : z₁ ∈ Metric.ball (0 : ℂ) R :=
    Metric.ball_subset_ball (le_max_left r₁ r₂) hz₁_mem
  have hz₂R : z₂ ∈ Metric.ball (0 : ℂ) R :=
    Metric.ball_subset_ball (le_max_right r₁ r₂) hz₂_mem
  let G : ℂ → ℂ := fun w ↦ w - deriv (complexCGF X μ) w
  have hdiffG : ∀ w ∈ Metric.ball (0 : ℂ) R, DifferentiableAt ℂ G w := fun w hw ↦
    differentiableAt_id.sub (hA_R.deriv w hw).differentiableAt
  have hderivG : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖deriv G w‖ ≤ 3 / 4 := fun w hw ↦ by
    have hd : deriv G w = 1 - iteratedDeriv 2 (complexCGF X μ) w := by
      have hdK : HasDerivAt (deriv (complexCGF X μ)) (iteratedDeriv 2 (complexCGF X μ) w) w := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hA_R.deriv w hw).differentiableAt.hasDerivAt
      exact ((hasDerivAt_id w).sub hdK).deriv
    rw [hd, norm_sub_rev]
    exact hb_R w hw
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le hdiffG hderivG (convex_ball 0 R) hz₂R hz₁R
  have hG_eq : G z₁ - G z₂ = z₁ - z₂ := by
    simp only [G]
    rw [heq]; ring
  rw [hG_eq] at hlip
  have h0 : ‖z₁ - z₂‖ = 0 := by linarith [norm_nonneg (z₁ - z₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma saddlePoint_eq_of_eq {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (hdom : saddlePointDomain X₁ μ₁ = saddlePointDomain X₂ μ₂)
    (hcgf : complexCGF X₁ μ₁ = complexCGF X₂ μ₂) (τ : ℂ) :
    saddlePoint X₁ μ₁ τ = saddlePoint X₂ μ₂ τ := by
  classical
  rw [saddlePoint_def, saddlePoint_def]
  have hp : (∃ z ∈ saddlePointDomain X₁ μ₁, deriv (complexCGF X₁ μ₁) z = τ) ↔
      (∃ z ∈ saddlePointDomain X₂ μ₂, deriv (complexCGF X₂ μ₂) z = τ) := by
    simp only [hdom, hcgf]
  by_cases h₁ : ∃ z ∈ saddlePointDomain X₁ μ₁, deriv (complexCGF X₁ μ₁) z = τ
  · have h₂ : ∃ z ∈ saddlePointDomain X₂ μ₂, deriv (complexCGF X₂ μ₂) z = τ := hp.mp h₁
    rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)]
    have hc1 : deriv (complexCGF X₂ μ₂) (Classical.choose h₁) = τ := by
      rw [← hcgf]; exact (Classical.choose_spec h₁).2
    exact injOn_deriv_complexCGF_saddlePointDomain X₂ μ₂
      (hdom ▸ (Classical.choose_spec h₁).1) (Classical.choose_spec h₂).1
      (hc1.trans (Classical.choose_spec h₂).2.symm)
  · have h₂ : ¬ ∃ z ∈ saddlePointDomain X₂ μ₂, deriv (complexCGF X₂ μ₂) z = τ :=
      fun hh ↦ h₁ (hp.mpr hh)
    rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂)]

/-- Almost-everywhere equal random variables have identical `saddlePoint` functions. -/
theorem saddlePoint_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    saddlePoint X μ = saddlePoint Y μ :=
  funext (saddlePoint_eq_of_eq (saddlePointDomain_congr_ae hXY) (complexCGF_congr_ae hXY))

/-- Pushforward invariance of `saddlePointDomain` for an almost-everywhere measurable variable. -/
theorem saddlePointDomain_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    saddlePointDomain id (μ.map X) = saddlePointDomain X μ := by
  rw [saddlePointDomain_def, saddlePointDomain_def, complexCGF_id_map hX]

/-- Pushforward invariance of `saddlePoint` for an almost-everywhere measurable variable. -/
theorem saddlePoint_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    saddlePoint id (μ.map X) = saddlePoint X μ :=
  funext (saddlePoint_eq_of_eq (saddlePointDomain_id_map hX) (complexCGF_id_map hX))

/-- Identically distributed random variables have identical `saddlePointDomain`. -/
theorem saddlePointDomain_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω}
    {μ' : Measure Ω'} (h : IdentDistrib X Y μ μ') :
    saddlePointDomain X μ = saddlePointDomain Y μ' := by
  rw [saddlePointDomain_def, saddlePointDomain_def, complexCGF_congr_identDistrib h]

/-- Identically distributed random variables have identical `saddlePoint` functions. -/
theorem saddlePoint_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω}
    {μ' : Measure Ω'} (h : IdentDistrib X Y μ μ') :
    saddlePoint X μ = saddlePoint Y μ' :=
  funext (saddlePoint_eq_of_eq (saddlePointDomain_congr_identDistrib h)
    (complexCGF_congr_identDistrib h))

private lemma saddlePoint_eq_of_mem_saddlePointDomain {X : Ω → ℝ} {μ : Measure Ω} {τ z : ℂ}
    (hz : z ∈ saddlePointDomain X μ) (hderiv : deriv (complexCGF X μ) z = τ) :
    saddlePoint X μ τ = z := by
  classical
  have hex : ∃ w ∈ saddlePointDomain X μ, deriv (complexCGF X μ) w = τ := ⟨z, hz, hderiv⟩
  rw [saddlePoint_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact injOn_deriv_complexCGF_saddlePointDomain X μ
    (Classical.choose_spec hex).1 hz ((Classical.choose_spec hex).2.trans hderiv.symm)

end Definitions

section Proposition52

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- Whenever $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, $\int X\, d\mu = 0$, and
$\int X^2\, d\mu = 1$ (without reference to $\alpha$), the saddle point at $\tau = 0$ is $0$. -/
theorem saddlePoint_zero_of_mem_interior (h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    (hmean : ∫ ω, X ω ∂μ = 0) (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    saddlePoint X μ 0 = 0 := by
  have hA0 : AnalyticAt ℂ (complexCGF X μ) 0 := analyticAt_complexCGF_zero h0
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ (complexCGF X μ)) 0 hA0
  have hd2_0 : iteratedDeriv 2 (complexCGF X μ) 0 = 1 := by
    rw [iteratedDeriv_complexCGF_zero_eq_cumulant h0 2, cumulant_two_eq_moment h0, moment_one,
      hmean, moment_def]
    change (((∫ ω, X ω ^ 2 ∂μ) - 0 ^ 2 : ℝ) : ℂ) = 1
    rw [hsq]; norm_num
  have hcont2 : ContinuousAt (iteratedDeriv 2 (complexCGF X μ)) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact (hA0.iterated_deriv 2).continuousAt
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont2 (3 / 4) (by norm_num)
  set r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  have h0_mem : (0 : ℂ) ∈ saddlePointDomain X μ := by
    rw [saddlePointDomain_def, Set.mem_iUnion₂]
    refine ⟨r, ⟨hr_pos, fun w hw ↦ hball₁ (Metric.ball_subset_ball (min_le_left _ _) hw),
      fun w hw ↦ ?_⟩, Metric.mem_ball_self hr_pos⟩
    have hw2 : dist w 0 < r₂ := (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
    have hlt := hball₂ hw2
    rw [dist_eq_norm, hd2_0] at hlt
    exact hlt.le
  have hd1_0 : deriv (complexCGF X μ) 0 = 0 := by
    rw [← iteratedDeriv_one, iteratedDeriv_complexCGF_zero_eq_cumulant h0 1,
      cumulant_one_eq_integral h0, hmean, Complex.ofReal_zero]
  exact saddlePoint_eq_of_mem_saddlePointDomain h0_mem hd1_0

/-- Under $\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and integrable $\exp(\alpha |X|)$
($\alpha > 0$), `saddlePoint X μ 0 = 0`. -/
theorem saddlePoint_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    saddlePoint X μ 0 = 0 :=
  saddlePoint_zero_of_mem_interior
    (zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint) hmean hsq

private lemma closedBall_subset_saddlePointDomain (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    Metric.closedBall (0 : ℂ) (α ^ 3 / 16) ⊆ saddlePointDomain X μ := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  set r := min (α / 16) (3 * α ^ 3 / 32)
  have hα3_pos : 0 < α ^ 3 := pow_pos hα 3
  have h1 : α ^ 3 / 16 < α / 16 := by nlinarith [sq_pos_of_pos hα]
  have h2 : α ^ 3 / 16 < 3 * α ^ 3 / 32 := by linarith
  have hr_gt : α ^ 3 / 16 < r := lt_min h1 h2
  have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
  refine (Metric.closedBall_subset_ball hr_gt).trans fun z hz ↦ ?_
  rw [saddlePointDomain_def, Set.mem_iUnion₂]
  refine ⟨r, ⟨hr_pos, ?_, ?_⟩, hz⟩
  · refine (analyticOnNhd_complexCGF_closedBall hX hα hint hbound).mono fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hw1 : ‖w‖ ≤ α / 16 := hw.le.trans (min_le_left _ _)
    linarith
  · intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw1 : ‖w‖ ≤ α / 16 := hw.le.trans (min_le_left _ _)
    have hw2 : ‖w‖ ≤ 3 * α ^ 3 / 32 := hw.le.trans (min_le_right _ _)
    calc ‖iteratedDeriv 2 (complexCGF X μ) w - 1‖
        ≤ 8 / α ^ 3 * ‖w‖ :=
          norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm_of_le_div_sixteen hX hα hint
            hbound hmean hsq hw1
      _ ≤ 8 / α ^ 3 * (3 * α ^ 3 / 32) := mul_le_mul_of_nonneg_left hw2 (by positivity)
      _ = 3 / 4 := by field_simp [hα.ne']; ring

/-- Quantitative lower Lipschitz bound on `deriv (complexCGF X μ)` across the disc
$\|z\| \le \alpha^3 / 16$: $\|K'(z_2) - K'(z_1)\| \ge \frac{1}{2} \|z_2 - z_1\|$. -/
theorem half_mul_norm_sub_le_norm_deriv_complexCGF_sub (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ α ^ 3 / 16)
    (hz₂ : ‖z₂‖ ≤ α ^ 3 / 16) :
    (1 / 2 : ℝ) * ‖z₂ - z₁‖ ≤ ‖deriv (complexCGF X μ) z₂ - deriv (complexCGF X μ) z₁‖ := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  have hA := analyticOnNhd_complexCGF_closedBall hX hα hint hbound
  let G : ℂ → ℂ := fun w ↦ w - deriv (complexCGF X μ) w
  have hdiffG : ∀ w ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 16), DifferentiableAt ℂ G w :=
    fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact differentiableAt_id.sub
        (hA.deriv w (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).differentiableAt
  have hderivG : ∀ w ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 16), ‖deriv G w‖ ≤ 1 / 2 :=
    fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hdK : HasDerivAt (deriv (complexCGF X μ)) (iteratedDeriv 2 (complexCGF X μ) w) w := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hA.deriv w
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).differentiableAt.hasDerivAt
      have hd : deriv G w = 1 - iteratedDeriv 2 (complexCGF X μ) w :=
        ((hasDerivAt_id w).sub hdK).deriv
      rw [hd, norm_sub_rev]
      exact norm_iteratedDeriv_two_complexCGF_sub_one_le hX hα hint hbound hmean hsq hw
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le hdiffG hderivG
    (convex_closedBall 0 (α ^ 3 / 16)) (by simpa using hz₁) (by simpa using hz₂)
  have htri : ‖z₂ - z₁‖ ≤ ‖deriv (complexCGF X μ) z₂ - deriv (complexCGF X μ) z₁‖ +
      ‖G z₂ - G z₁‖ := by
    have h := norm_add_le (deriv (complexCGF X μ) z₂ - deriv (complexCGF X μ) z₁) (G z₂ - G z₁)
    have halg : (deriv (complexCGF X μ) z₂ - deriv (complexCGF X μ) z₁) + (G z₂ - G z₁) =
        z₂ - z₁ := by simp only [G]; ring
    rwa [halg] at h
  linarith

/-- Injectivity of `deriv (complexCGF X μ)` on `Metric.closedBall 0 (α ^ 3 / 16)`. -/
theorem injOn_deriv_complexCGF_closedBall (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    Set.InjOn (deriv (complexCGF X μ)) (Metric.closedBall 0 (α ^ 3 / 16)) :=
  (injOn_deriv_complexCGF_saddlePointDomain X μ).mono
    (closedBall_subset_saddlePointDomain hX hα hint hbound hmean hsq)

private lemma deriv_complexCGF_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    deriv (complexCGF X μ) 0 = 0 := by
  rw [← iteratedDeriv_one,
    iteratedDeriv_complexCGF_zero_eq_cumulant
      (zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint) 1,
    cumulant_one_of_integral_eq_zero hX hα hint hmean, Complex.ofReal_zero]

/-- Lower modulus bound $\|K'(z)\| \ge \frac{1}{2} \|z\|$ across $\|z\| \le \alpha^3 / 16$. -/
theorem half_mul_norm_le_norm_deriv_complexCGF (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hz : ‖z‖ ≤ α ^ 3 / 16) :
    (1 / 2 : ℝ) * ‖z‖ ≤ ‖deriv (complexCGF X μ) z‖ := by
  have hd0 : deriv (complexCGF X μ) 0 = 0 := deriv_complexCGF_zero hX hα hint hmean
  have hz0 : ‖(0 : ℂ)‖ ≤ α ^ 3 / 16 := by rw [norm_zero]; positivity
  simpa [hd0] using half_mul_norm_sub_le_norm_deriv_complexCGF_sub hX hα hint hbound hmean hsq
    hz0 hz

private lemma exists_closedBall_deriv_complexCGF_eq (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 16), deriv (complexCGF X μ) z = τ := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  have hA := analyticOnNhd_complexCGF_closedBall hX hα hint hbound
  set R := α ^ 3 / 16
  have hR0 : 0 ≤ R := by positivity
  set S := Metric.closedBall (0 : ℂ) R
  have : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self hR0⟩⟩
  let Φ : ℂ → ℂ := fun w ↦ w + τ - deriv (complexCGF X μ) w
  have hdiffΦ : ∀ w ∈ S, DifferentiableAt ℂ Φ w := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw_half : ‖w‖ ≤ α / 2 := by
      have : R ≤ α / 2 := by dsimp only [R]; linarith
      linarith
    exact (differentiableAt_id.add_const τ).sub
      (hA.deriv w (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw_half)).differentiableAt
  have hderivΦ : ∀ w ∈ S, ‖deriv Φ w‖ ≤ 1 / 2 := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw_half : ‖w‖ ≤ α / 2 := by
      have : R ≤ α / 2 := by dsimp only [R]; linarith
      linarith
    have hdK : HasDerivAt (deriv (complexCGF X μ)) (iteratedDeriv 2 (complexCGF X μ) w) w := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hA.deriv w
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw_half)).differentiableAt.hasDerivAt
    have hd : deriv Φ w = 1 - iteratedDeriv 2 (complexCGF X μ) w :=
      (((hasDerivAt_id w).add_const τ).sub hdK).deriv
    rw [hd, norm_sub_rev]
    exact norm_iteratedDeriv_two_complexCGF_sub_one_le hX hα hint hbound hmean hsq hw
  have hlipΦ : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ‖Φ z₁ - Φ z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ :=
    fun z₁ hz₁ z₂ hz₂ ↦ Convex.norm_image_sub_le_of_norm_deriv_le hdiffΦ hderivΦ
      (convex_closedBall 0 R) hz₂ hz₁
  have hΦ0 : Φ 0 = τ := by
    have hd0 : deriv (complexCGF X μ) 0 = 0 := deriv_complexCGF_zero hX hα hint hmean
    simp [Φ, hd0]
  have hmaps : ∀ z : S, Φ z.1 ∈ S := fun z ↦ by
    have hzR : ‖z.1‖ ≤ R := (dist_zero_right z.1).symm.trans_le (Metric.mem_closedBall.mp z.2)
    have h1 := hlipΦ z.1 z.2 0 (Metric.mem_closedBall_self hR0)
    rw [hΦ0, sub_zero] at h1
    have htri := norm_add_le (Φ z.1 - τ) τ
    rw [sub_add_cancel] at htri
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [show R = α ^ 3 / 16 from rfl]
  have hcontr : ContractingWith (1 / 2) (fun z : S ↦ (⟨Φ z.1, hmaps z⟩ : S)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    simpa [Subtype.dist_eq, dist_eq_norm] using hlipΦ z₁.1 z₁.2 z₂.1 z₂.2
  have hfix : Φ (hcontr.fixedPoint _).1 = (hcontr.fixedPoint _).1 :=
    congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  refine ⟨(hcontr.fixedPoint _).1, (hcontr.fixedPoint _).2, ?_⟩
  dsimp only [Φ] at hfix
  linear_combination -hfix

/-- For every $\tau$ in the disc $\|\tau\| \le \alpha^3 / 32$, `saddlePoint X μ τ` lies in
`Metric.closedBall 0 (α ^ 3 / 16)`. -/
theorem saddlePoint_mem_closedBall (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    saddlePoint X μ τ ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 16) := by
  obtain ⟨z, hz, hderiv⟩ :=
    exists_closedBall_deriv_complexCGF_eq hX hα hint hbound hmean hsq hτ
  rwa [saddlePoint_eq_of_mem_saddlePointDomain
    (closedBall_subset_saddlePointDomain hX hα hint hbound hmean hsq hz) hderiv]

/-- Norm bound $\|z_0(\tau)\| \le \alpha^3 / 16$ for $\|\tau\| \le \alpha^3 / 32$. -/
theorem norm_saddlePoint_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    ‖saddlePoint X μ τ‖ ≤ α ^ 3 / 16 := by
  simpa using saddlePoint_mem_closedBall hX hα hint hbound hmean hsq hτ

/-- For every $\tau$ with $\|\tau\| \le \alpha^3 / 32$, `saddlePoint X μ τ` solves
$K'(z_0(\tau)) = \tau$. -/
theorem deriv_complexCGF_saddlePoint (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    deriv (complexCGF X μ) (saddlePoint X μ τ) = τ := by
  obtain ⟨z, hz, hderiv⟩ :=
    exists_closedBall_deriv_complexCGF_eq hX hα hint hbound hmean hsq hτ
  rwa [saddlePoint_eq_of_mem_saddlePointDomain
    (closedBall_subset_saddlePointDomain hX hα hint hbound hmean hsq hz) hderiv]

/-- Predicate form of `deriv_complexCGF_saddlePoint`. -/
theorem isSaddlePoint_saddlePoint (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    IsSaddlePoint X μ τ (saddlePoint X μ τ) :=
  deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ

/-- Uniqueness of the saddle point in $\|z\| \le \alpha^3 / 16$: if $\|z\| \le \alpha^3 / 16$ and
$K'(z) = \tau$, then $z = \mathrm{saddlePoint}\,X\,\mu\,\tau$. -/
theorem eq_saddlePoint_of_isSaddlePoint (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ z : ℂ} (hz : ‖z‖ ≤ α ^ 3 / 16)
    (hsad : IsSaddlePoint X μ τ z) :
    z = saddlePoint X μ τ :=
  (saddlePoint_eq_of_mem_saddlePointDomain
    (closedBall_subset_saddlePointDomain hX hα hint hbound hmean hsq (by simpa using hz))
    hsad).symm

/-- **Existence and uniqueness of the saddle point on $\|z\| \le \alpha^3 / 16$** for
$\|\tau\| \le \alpha^3 / 32$: `saddlePoint X μ τ` is the unique point in the closed disc
`Metric.closedBall 0 (α ^ 3 / 16)` satisfying `IsSaddlePoint X μ τ z`. -/
theorem existsUnique_saddlePoint_closedBall (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    ∃! z : ℂ, z ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 16) ∧ IsSaddlePoint X μ τ z :=
  ⟨saddlePoint X μ τ,
    ⟨saddlePoint_mem_closedBall hX hα hint hbound hmean hsq hτ,
      isSaddlePoint_saddlePoint hX hα hint hbound hmean hsq hτ⟩,
    fun _ ⟨hz, hsad⟩ ↦ eq_saddlePoint_of_isSaddlePoint hX hα hint hbound hmean hsq
      (by simpa using hz) hsad⟩

/-- **Saddle-point modulus estimate**: for every $\tau \in \mathbb{C}$ with
$\|\tau\| \le \alpha^3 / 32$, $\|z_0(\tau)\| \le 2 \|\tau\|$ and $2 \|\tau\| \le \alpha^3 / 16$. -/
theorem norm_saddlePoint_le_two_mul_norm (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    ‖saddlePoint X μ τ‖ ≤ 2 * ‖τ‖ ∧ 2 * ‖τ‖ ≤ α ^ 3 / 16 := by
  have h1 := half_mul_norm_le_norm_deriv_complexCGF hX hα hint hbound hmean hsq
    (norm_saddlePoint_le hX hα hint hbound hmean hsq hτ)
  rw [deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ] at h1
  exact ⟨by linarith, by linarith⟩

/-- Injectivity of `saddlePoint X μ` on the closed disc $\|\tau\| \le \alpha^3 / 32$. -/
theorem injOn_saddlePoint_closedBall (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    Set.InjOn (saddlePoint X μ) (Metric.closedBall 0 (α ^ 3 / 32)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ heq
  rw [Metric.mem_closedBall, dist_zero_right] at hτ₁ hτ₂
  have h := congrArg (deriv (complexCGF X μ)) heq
  rwa [deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ₁,
    deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ₂] at h

/-- Local holomorphy and right-inverse property of `saddlePoint X μ` near any point
$\tau_0$ with $\|\tau_0\| \le \alpha^3 / 32$: `saddlePoint X μ` is analytic at $\tau_0$ and
$K'(z_0(\tau)) = \tau$ on a neighborhood of $\tau_0$. -/
theorem analyticAt_and_eventually_deriv_complexCGF_saddlePoint (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ₀ : ℂ} (hτ₀ : ‖τ₀‖ ≤ α ^ 3 / 32) :
    AnalyticAt ℂ (saddlePoint X μ) τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, deriv (complexCGF X μ) (saddlePoint X μ τ) = τ) := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  set z₀ := saddlePoint X μ τ₀
  have hz₀_norm : ‖z₀‖ ≤ α ^ 3 / 16 := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ₀
  have hz₀_dom : z₀ ∈ saddlePointDomain X μ :=
    closedBall_subset_saddlePointDomain hX hα hint hbound hmean hsq (by simpa using hz₀_norm)
  set F := deriv (complexCGF X μ)
  have hAF : AnalyticAt ℂ F z₀ :=
    (analyticOnNhd_complexCGF_closedBall hX hα hint hbound).deriv z₀
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
  have hdF_eq : deriv F z₀ = iteratedDeriv 2 (complexCGF X μ) z₀ := by
    dsimp only [F]
    rw [← iteratedDeriv_one (f := complexCGF X μ), ← iteratedDeriv_succ]
  have hdF_sub : ‖deriv F z₀ - 1‖ ≤ 1 / 2 := by
    rw [hdF_eq]
    exact norm_iteratedDeriv_two_complexCGF_sub_one_le hX hα hint hbound hmean hsq hz₀_norm
  have hdF_ne : deriv F z₀ ≠ 0 := by
    intro h0
    rw [h0] at hdF_sub
    norm_num at hdF_sub
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv F z₀) hdF_ne)
  have hfderiv : fderiv ℂ F z₀ = (L : ℂ →L[ℂ] ℂ) := by
    ext
    simp [L, ContinuousLinearEquiv.unitsEquivAut_apply]
  obtain ⟨Θ, hΘ_coe, hz₀_src, hsrc_sub, -, hΘ_symm_anal⟩ :=
    hAF.exists_openPartialHomeomorph hfderiv
      ((isOpen_saddlePointDomain X μ).mem_nhds hz₀_dom)
  have hF_z₀ : F z₀ = τ₀ := deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ₀
  have hτ₀_tgt : τ₀ ∈ Θ.target := by
    rw [← hF_z₀, ← hΘ_coe]
    exact Θ.map_source hz₀_src
  have hev_eq : Θ.symm =ᶠ[𝓝 τ₀] saddlePoint X μ := by
    filter_upwards [Θ.open_target.mem_nhds hτ₀_tgt] with τ hτ
    have hw_src : Θ.symm τ ∈ Θ.source := Θ.map_target hτ
    have hw_eq : F (Θ.symm τ) = τ := by
      rw [← hΘ_coe]
      exact Θ.right_inv hτ
    exact (saddlePoint_eq_of_mem_saddlePointDomain (hsrc_sub hw_src) hw_eq).symm
  refine ⟨(hΘ_symm_anal τ₀ hτ₀_tgt).congr hev_eq, ?_⟩
  filter_upwards [Θ.open_target.mem_nhds hτ₀_tgt, hev_eq] with τ hτ hsymm
  rw [← hsymm, ← hΘ_coe]
  exact Θ.right_inv hτ

/-- **Analyticity of the saddle-point map**: `saddlePoint X μ` is complex-analytic on a
neighborhood of the closed disc `Metric.closedBall 0 (α ^ 3 / 32)`. -/
theorem analyticOnNhd_saddlePoint_closedBall (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    AnalyticOnNhd ℂ (saddlePoint X μ) (Metric.closedBall 0 (α ^ 3 / 32)) := fun _ hτ ↦
  (analyticAt_and_eventually_deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq
    (by simpa using hτ)).1

/-- Complex derivative of `saddlePoint X μ` on $\|\tau\| \le \alpha^3 / 32$:
$z_0'(\tau) = K''(z_0(\tau))^{-1}$. -/
theorem deriv_saddlePoint (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    deriv (saddlePoint X μ) τ = (iteratedDeriv 2 (complexCGF X μ) (saddlePoint X μ τ))⁻¹ := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  obtain ⟨hanal, hev⟩ :=
    analyticAt_and_eventually_deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ
  have hz_norm : ‖saddlePoint X μ τ‖ ≤ α ^ 3 / 16 :=
    norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
  have hdK : DifferentiableAt ℂ (deriv (complexCGF X μ)) (saddlePoint X μ τ) :=
    ((analyticOnNhd_complexCGF_closedBall hX hα hint hbound).deriv (saddlePoint X μ τ)
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).differentiableAt
  have hcomp := Filter.EventuallyEq.deriv_eq hev
  rw [← Function.comp_def (deriv (complexCGF X μ)) (saddlePoint X μ),
    deriv_comp τ hdK hanal.differentiableAt, deriv_id'',
    ← iteratedDeriv_one (f := complexCGF X μ), ← iteratedDeriv_succ] at hcomp
  exact eq_inv_of_mul_eq_one_right hcomp

/-- At the origin, `deriv (saddlePoint X μ) 0 = 1`. -/
theorem deriv_saddlePoint_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    deriv (saddlePoint X μ) 0 = 1 := by
  have h0 : ‖(0 : ℂ)‖ ≤ α ^ 3 / 32 := by rw [norm_zero]; positivity
  rw [deriv_saddlePoint hX hα hint hbound hmean hsq h0,
    saddlePoint_zero hX hα hint hmean hsq, iteratedDeriv_two_complexCGF_zero hX hα hint hmean hsq,
    inv_one]

private lemma deriv_complexCGF_conj (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    deriv (complexCGF X μ) (starRingEnd ℂ z) = starRingEnd ℂ (deriv (complexCGF X μ) z) := by
  have hz_conj : ‖starRingEnd ℂ z‖ ≤ α / 2 := by simpa using hz
  have hs1 : HasSum
      (fun k : ℕ ↦ starRingEnd ℂ ((cumulant X (k + 1) μ : ℂ) / (k.factorial : ℂ) * z ^ k))
      (starRingEnd ℂ (deriv (complexCGF X μ) z)) :=
    (hasSum_deriv_complexCGF hX hα hint hbound hz).star
  have hs2 := hasSum_deriv_complexCGF hX hα hint hbound hz_conj
  refine hs2.unique (hs1.congr_fun fun k ↦ ?_)
  simp

/-- For real $t \in [-\alpha^3 / 32, \alpha^3 / 32]$, `saddlePoint X μ (t : ℂ)` is real
(`(saddlePoint X μ (t : ℂ)).im = 0`). -/
theorem im_saddlePoint_ofReal (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t : ℝ} (ht : t ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    (saddlePoint X μ (t : ℂ)).im = 0 := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  have ht_norm : ‖(t : ℂ)‖ ≤ α ^ 3 / 32 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ht
  set z := saddlePoint X μ (t : ℂ)
  have hz_norm : ‖z‖ ≤ α ^ 3 / 16 := norm_saddlePoint_le hX hα hint hbound hmean hsq ht_norm
  have hconj_norm : ‖starRingEnd ℂ z‖ ≤ α ^ 3 / 16 := by simpa using hz_norm
  have hconj_sad : IsSaddlePoint X μ (t : ℂ) (starRingEnd ℂ z) := by
    rw [isSaddlePoint_iff, deriv_complexCGF_conj hX hα hint hbound (by linarith),
      deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq ht_norm, Complex.conj_ofReal]
  exact Complex.conj_eq_iff_im.mp
    (eq_saddlePoint_of_isSaddlePoint hX hα hint hbound hmean hsq hconj_norm hconj_sad)

/-- Real-cast representation `saddlePoint X μ (t : ℂ) = ((saddlePoint X μ (t : ℂ)).re : ℂ)` for
$t \in [-\alpha^3 / 32, \alpha^3 / 32]$. -/
theorem saddlePoint_ofReal_eq_re (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t : ℝ} (ht : t ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    saddlePoint X μ (t : ℂ) = ((saddlePoint X μ (t : ℂ)).re : ℂ) := by
  apply Complex.ext <;> simp [im_saddlePoint_ofReal hX hα hint hbound hmean hsq ht]

/-- For real $t \in (0, \alpha^3 / 32]$, `saddlePoint X μ (t : ℂ)` has strictly positive real
part. -/
theorem re_saddlePoint_ofReal_pos (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t : ℝ} (ht : t ∈ Set.Ioc 0 (α ^ 3 / 32)) :
    0 < (saddlePoint X μ (t : ℂ)).re := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  have ht_Icc : t ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32) := ⟨by linarith [ht.1, ht.2], ht.2⟩
  have ht_norm : ‖(t : ℂ)‖ ≤ α ^ 3 / 32 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht_Icc
  set x₀ := (saddlePoint X μ (t : ℂ)).re
  have hx₀_eq : saddlePoint X μ (t : ℂ) = (x₀ : ℂ) :=
    saddlePoint_ofReal_eq_re hX hα hint hbound hmean hsq ht_Icc
  have hx₀_norm : ‖(x₀ : ℂ)‖ ≤ α ^ 3 / 16 := by
    rw [← hx₀_eq]; exact norm_saddlePoint_le hX hα hint hbound hmean hsq ht_norm
  have hA := analyticOnNhd_complexCGF_closedBall hX hα hint hbound
  let G : ℂ → ℂ := fun w ↦ w - deriv (complexCGF X μ) w
  have hdiffG : ∀ w ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 16), DifferentiableAt ℂ G w :=
    fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact differentiableAt_id.sub
        (hA.deriv w (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).differentiableAt
  have hderivG : ∀ w ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 16), ‖deriv G w‖ ≤ 1 / 2 :=
    fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hdK : HasDerivAt (deriv (complexCGF X μ)) (iteratedDeriv 2 (complexCGF X μ) w) w := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hA.deriv w
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).differentiableAt.hasDerivAt
      have hd : deriv G w = 1 - iteratedDeriv 2 (complexCGF X μ) w :=
        ((hasDerivAt_id w).sub hdK).deriv
      rw [hd, norm_sub_rev]
      exact norm_iteratedDeriv_two_complexCGF_sub_one_le hX hα hint hbound hmean hsq hw
  have hx₀_mem : (x₀ : ℂ) ∈ Metric.closedBall (0 : ℂ) (α ^ 3 / 16) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx₀_norm
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le hdiffG hderivG
    (convex_closedBall 0 (α ^ 3 / 16)) (Metric.mem_closedBall_self (by positivity)) hx₀_mem
  have hd0 : deriv (complexCGF X μ) 0 = 0 := deriv_complexCGF_zero hX hα hint hmean
  have hG0 : G 0 = 0 := by simp [G, hd0]
  have hGx₀ : G (x₀ : ℂ) = ((x₀ - t : ℝ) : ℂ) := by
    dsimp only [G]
    rw [← hx₀_eq, deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq ht_norm, hx₀_eq]
    push_cast; rfl
  rw [hG0, hGx₀, sub_zero, sub_zero, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at hlip
  by_contra! hle
  have habs1 : |x₀| = -x₀ := abs_of_nonpos hle
  have habs2 : |x₀ - t| = t - x₀ := by rw [abs_of_neg (by linarith [ht.1])]; ring
  linarith [ht.1]

/-- For real $t \in [0, \alpha^3 / 32]$, `0 ≤ (saddlePoint X μ (t : ℂ)).re`. -/
theorem re_saddlePoint_ofReal_nonneg (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t : ℝ} (ht : t ∈ Set.Icc 0 (α ^ 3 / 32)) :
    0 ≤ (saddlePoint X μ (t : ℂ)).re := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp [saddlePoint_zero hX hα hint hmean hsq]
  · exact (re_saddlePoint_ofReal_pos hX hα hint hbound hmean hsq ⟨hpos, ht.2⟩).le

end Proposition52

end SaddlePoint

end Papers.arxiv_2208_09534
