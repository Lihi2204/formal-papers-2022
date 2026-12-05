module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15932.TutteSeries

import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Kernel Method Enumeration and Radius of Convergence of `𝐅_0`

Bousquet-Mélou–Jehanne kernel method for Tutte's functional equation of fully parked binary trees
(`ParkingBinary.tex`, Sections `\label{sec:enumeration}` and
`\label{sec:Y(x)}`): radial continuity of `G`, `G'`, and `G''`, Lagrange map `ψ(y)` and kernel
discriminant, subcritical kernel positivity and critical time `(⋆)`, divergence criteria for
`(⋆)`, analytic inverse `Y(x)` and divergence of `Y'(x)` at `x_c = ψ(t_c)`,
parametric formula `\label{eq:F1}` for `𝐅_0(x)` on `[0, x_c]`, and divergence of `𝐅_0''(x)`
yielding the exact radius `x_c`.

In Section `\label{sec:Y(x)}`, the displayed formula for `𝐅'_0(x)` omits `√(G(0)) = √(μ({0}))`
from `\label{eq:F1}` in the denominator (and `𝐅_0''(x)` omits `√(G(0))` while writing extra
positive factors, without affecting the `+∞` limit); see `hasDerivAt_fptBoldZero` and
`deriv_fptBoldZero_counterexample`.
-/

public section
open scoped BigOperators ENNReal NNReal PowerSeries Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2205_15932
variable {μ : Measure ℕ} {R T tc x y : ℝ}

/-! ### Analyticity, Derivatives, and Radial Continuity of `G`, `G'`, and `G''` -/
private lemma onOpenDisc_of_le_radius {f : ℝ⟦X⟧} (hrad : ENNReal.ofReal R ≤ f.radius) :
    f.OnOpenDisc R :=
  PowerSeries.onOpenDisc_iff.mpr fun _ hr0 hrR ↦ PowerSeries.isRestricted_of_lt_radius <|
    Real.eNorm_eq_ofReal hr0.le ▸ ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans hrR)).mpr hrR).trans_le
    hrad
private lemma le_radius_derivative {f : ℝ⟦X⟧} (hrad : ENNReal.ofReal R ≤ f.radius) :
    ENNReal.ofReal R ≤ (d⁄dX f).radius := by
  have hf := (onOpenDisc_of_le_radius hrad).derivative
  refine le_of_forall_lt_imp_le_of_dense fun w hw ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw0; · simp
  have hwt := ne_top_of_lt hw; have hwp := ENNReal.toReal_pos hw0 hwt
  have hle := PowerSeries.le_radius_of_isRestricted <| hf.isRestricted <| by
    rw [abs_of_pos hwp]; exact ENNReal.toReal_lt_of_lt_ofReal hw
  rwa [Real.eNorm_eq_ofReal hwp.le, ENNReal.ofReal_toReal hwt] at hle
private lemma exists_gt_ofReal_le_radius {t : ℝ} (ht : 0 ≤ t) {rad : ℝ≥0∞}
    (hlt : ENNReal.ofReal t < rad) : ∃ R : ℝ, t < R ∧ ENNReal.ofReal R ≤ rad := by
  rcases eq_or_ne rad ⊤ with htop | hne; · exact ⟨t + 1, by linarith, by simp [htop]⟩
  have htr := (ENNReal.ofReal_lt_iff_lt_toReal ht hne).mp hlt
  have hle := ENNReal.ofReal_le_ofReal (by linarith : (t + rad.toReal) / 2 ≤ rad.toReal)
  rw [ENNReal.ofReal_toReal hne] at hle; exact ⟨(t + rad.toReal) / 2, by linarith, hle⟩
private lemma hasFPowerSeriesOnBall_evalAt {f : ℝ⟦X⟧} (hR : 0 < R) (hrad : ENNReal.ofReal R ≤
    f.radius) : HasFPowerSeriesOnBall f.evalAt (.ofScalars ℝ fun k ↦ PowerSeries.coeff k f) 0
    (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun k ↦ PowerSeries.coeff k f
  have hpr : ENNReal.ofReal R ≤ p.radius := by rwa [← PowerSeries.radius_eq_radius_ofScalars ℝ f]
  rw [funext (PowerSeries.evalAt_eq_ofScalarsSum f)]; exact (p.hasFPowerSeriesOnBall
    ((ENNReal.ofReal_pos.mpr hR).trans_le hpr)).mono (ENNReal.ofReal_pos.mpr hR) hpr
private lemma analyticOnNhd_evalAt_Ioo {f : ℝ⟦X⟧} (hR : 0 < R) (hrad : ENNReal.ofReal R ≤ f.radius)
    : AnalyticOnNhd ℝ f.evalAt (Ioo (-R) R) := by
  have hb : Metric.eball (0 : ℝ) (ENNReal.ofReal R) = Ioo (-R) R := by
    rw [Metric.eball_ofReal]; ext z; simp [abs_lt]
  simpa [hb] using (hasFPowerSeriesOnBall_evalAt hR hrad).analyticOnNhd
private lemma hasDerivAt_evalAt_Ioo {f : ℝ⟦X⟧} (hR : 0 < R) (hrad : ENNReal.ofReal R ≤ f.radius) (hy
    : y ∈ Ioo (-R) R) : HasDerivAt f.evalAt ((d⁄dX f).evalAt y) y := by
  have hye := Real.eNorm_eq_ofReal_abs y ▸ (ENNReal.ofReal_lt_ofReal_iff hR).mpr (abs_lt.mpr hy)
  refine (analyticOnNhd_evalAt_Ioo hR hrad y hy).differentiableAt.hasDerivAt.congr_deriv ?_
  rw [← iteratedDeriv_one, (hasFPowerSeriesOnBall_evalAt hR
    hrad).iteratedDeriv_eq_tsum_descFactorial_mul_pow hye 1, ← (add_left_injective 1).tsum_eq (fun k
    hk ↦ by cases k with | zero => simp at hk | succ m => exact ⟨m, rfl⟩), PowerSeries.evalAt_def]
  exact tsum_congr fun k ↦ by
    simp only [Nat.add_sub_cancel, Nat.descFactorial_one, PowerSeries.coeff_derivative,
      smul_eq_mul]; push_cast; ring
private lemma continuousOn_evalAt_Icc {f : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs f] (hsum : Summable
    fun k : ℕ ↦ PowerSeries.coeff k f * T ^ k) : ContinuousOn f.evalAt (Icc 0 T) := by
  rw [show f.evalAt = fun z : ℝ ↦ ∑' k : ℕ, PowerSeries.coeff k f * z ^ k by
    ext z; simp [PowerSeries.evalAt_def, smul_eq_mul]]
  refine continuousOn_tsum (fun k ↦ by fun_prop) hsum fun k z hz ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (PowerSeries.coeff_nonneg f k) (pow_nonneg hz.1 k))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 k) (PowerSeries.coeff_nonneg f k)
private lemma tendsto_nhdsLT_of_continuousOn {f : ℝ → ℝ} (hT : 0 < T) (hcont : ContinuousOn f (Icc 0
    T)) : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
  (hcont T ⟨hT.le, le_rfl⟩).tendsto.mono_left <| nhdsWithin_le_iff.mpr <| by
    filter_upwards [Ioo_mem_nhdsLT hT] with z hz using ⟨hz.1.le, hz.2.le⟩
/-- Summability of the second formal derivative `G''(t)` at `t`. -/
def HasSecondDerivSeriesAt (μ : Measure ℕ) (t : ℝ) : Prop :=
  Summable fun k : ℕ ↦ PowerSeries.coeff k (pgfSecondDerivSeries μ) * t ^ k
theorem hasSecondDerivSeriesAt_def (μ : Measure ℕ) (t : ℝ) : HasSecondDerivSeriesAt μ t ↔ Summable
    fun k : ℕ ↦ PowerSeries.coeff k (pgfSecondDerivSeries μ) * t ^ k := by rfl
theorem analyticOnNhd_pgfVal (hR : 0 < R) (hrad : ENNReal.ofReal R ≤ (pgfSeries μ).radius) :
    AnalyticOnNhd ℝ (pgfVal μ) (Ioo (-R) R) :=
  funext (pgfVal_def μ) ▸ analyticOnNhd_evalAt_Ioo hR hrad
theorem analyticOnNhd_pgfDerivVal (hR : 0 < R) (hrad : ENNReal.ofReal R ≤ (pgfSeries μ).radius) :
    AnalyticOnNhd ℝ (pgfDerivVal μ) (Ioo (-R) R) :=
  funext (pgfDerivVal_def μ) ▸ pgfDerivSeries_def μ ▸ analyticOnNhd_evalAt_Ioo hR
    (le_radius_derivative hrad)
theorem analyticOnNhd_pgfSecondDerivVal (hR : 0 < R) (hrad : ENNReal.ofReal R ≤ (pgfSeries
    μ).radius) : AnalyticOnNhd ℝ (pgfSecondDerivVal μ) (Ioo (-R) R) :=
  funext (pgfSecondDerivVal_def μ) ▸ pgfSecondDerivSeries_def μ ▸ pgfDerivSeries_def μ ▸
    analyticOnNhd_evalAt_Ioo hR (le_radius_derivative (le_radius_derivative hrad))
theorem hasDerivAt_pgfVal (hR : 0 < R) (hrad : ENNReal.ofReal R ≤ (pgfSeries μ).radius) (hy : y ∈
    Ioo (-R) R) : HasDerivAt (pgfVal μ) (pgfDerivVal μ y) y :=
  funext (pgfVal_def μ) ▸ pgfDerivVal_def μ y ▸ pgfDerivSeries_def μ ▸ hasDerivAt_evalAt_Ioo hR hrad
    hy
theorem hasDerivAt_pgfDerivVal (hR : 0 < R) (hrad : ENNReal.ofReal R ≤ (pgfSeries μ).radius) (hy : y
    ∈ Ioo (-R) R) : HasDerivAt (pgfDerivVal μ) (pgfSecondDerivVal μ y) y := by
  rw [funext (pgfDerivVal_def μ), pgfSecondDerivVal_def, pgfSecondDerivSeries_def,
    pgfDerivSeries_def]; exact hasDerivAt_evalAt_Ioo hR (le_radius_derivative hrad) hy
private lemma HasSecondDerivSeriesAt.summable_pgfDerivSeries (hT0 : 0 ≤ T) (hT :
    HasSecondDerivSeriesAt μ T) : Summable fun k : ℕ ↦ PowerSeries.coeff k (pgfDerivSeries μ) * T ^
    k := by
  rw [hasSecondDerivSeriesAt_def, pgfSecondDerivSeries_def] at hT; exact
    summable_of_summable_derivative hT0 hT
private lemma HasSecondDerivSeriesAt.summable_pgfSeries (hT0 : 0 ≤ T) (hT : HasSecondDerivSeriesAt μ
    T) : Summable fun k : ℕ ↦ PowerSeries.coeff k (pgfSeries μ) * T ^ k := by
  have h1 := hT.summable_pgfDerivSeries hT0; rw [pgfDerivSeries_def] at h1; exact
    summable_of_summable_derivative hT0 h1
private lemma HasSecondDerivSeriesAt.le_radius (hT0 : 0 ≤ T) (hT : HasSecondDerivSeriesAt μ T) :
    ENNReal.ofReal T ≤ (pgfSeries μ).radius :=
  ofReal_le_radius_of_summable hT0 (hT.summable_pgfSeries hT0)
/-- Radial continuity of `pgfVal μ` on `[0, T]` when `G''(T)` converges. -/
theorem HasSecondDerivSeriesAt.continuousOn_pgfVal (hT0 : 0 ≤ T) (hT : HasSecondDerivSeriesAt μ T) :
    ContinuousOn (pgfVal μ) (Icc 0 T) :=
  funext (pgfVal_def μ) ▸ continuousOn_evalAt_Icc (hT.summable_pgfSeries hT0)
theorem HasSecondDerivSeriesAt.continuousOn_pgfDerivVal (hT0 : 0 ≤ T) (hT : HasSecondDerivSeriesAt μ
    T) : ContinuousOn (pgfDerivVal μ) (Icc 0 T) :=
  funext (pgfDerivVal_def μ) ▸ continuousOn_evalAt_Icc (hT.summable_pgfDerivSeries hT0)
theorem HasSecondDerivSeriesAt.continuousOn_pgfSecondDerivVal (hT : HasSecondDerivSeriesAt μ T) :
    ContinuousOn (pgfSecondDerivVal μ) (Icc 0 T) :=
  funext (pgfSecondDerivVal_def μ) ▸ continuousOn_evalAt_Icc hT
theorem HasSecondDerivSeriesAt.mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht :
    HasSecondDerivSeriesAt μ t) : HasSecondDerivSeriesAt μ s :=
  ht.of_nonneg_of_le (fun k ↦ mul_nonneg (PowerSeries.coeff_nonneg _ k) (pow_nonneg hs k)) fun k ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst k) (PowerSeries.coeff_nonneg _ k)
private lemma pgf_nonneg_bounds (hy : 0 ≤ y) : 0 ≤ pgfVal μ y ∧ 0 ≤ pgfDerivVal μ y ∧ 0 ≤
    pgfSecondDerivVal μ y :=
  ⟨pgfVal_eq_tsum μ y ▸ tsum_nonneg fun k ↦ mul_nonneg measureReal_nonneg (pow_nonneg hy k),
    pgfDerivVal_eq_tsum μ y ▸ tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg measureReal_nonneg (by
    positivity)) (pow_nonneg hy k), pgfSecondDerivVal_eq_tsum μ y ▸ tsum_nonneg fun k ↦ mul_nonneg
    (mul_nonneg (mul_nonneg measureReal_nonneg (by positivity)) (by positivity)) (pow_nonneg hy k)⟩
private lemma mu_zero_le_pgfVal (hy : 0 ≤ y) (hT : HasSecondDerivSeriesAt μ y) :
    μ.real {0} ≤ pgfVal μ y := by
  have hs : Summable fun k : ℕ ↦ μ.real {k} * y ^ k := (hT.summable_pgfSeries hy).congr fun k ↦ by
    rw [coeff_pgfSeries]
  rw [pgfVal_eq_tsum]; simpa using hs.le_tsum 0 fun k _ ↦
    mul_nonneg measureReal_nonneg (pow_nonneg hy k)
private lemma pgf_decomp_tsum (hy : 0 ≤ y) (hsum : Summable fun k : ℕ ↦ PowerSeries.coeff k
    (pgfDerivSeries μ) * y ^ k) : Summable (fun k : ℕ ↦ μ.real {k + 2} * ((k : ℝ) + 1) * y ^ (k +
    2)) ∧ pgfVal μ y - y * pgfDerivVal μ y = μ.real {0} - ∑' k : ℕ, μ.real {k + 2} * ((k : ℝ) + 1) *
    y ^ (k + 2) ∧ 2 * pgfVal μ y - y * pgfDerivVal μ y ≤ 2 * μ.real {0} + μ.real {1} * y := by
  have hsr := hsum; rw [pgfDerivSeries_def] at hsr
  have hs0 : Summable fun k : ℕ ↦ μ.real {k} * y ^ k := (summable_of_summable_derivative hy
    hsr).congr fun k ↦ by rw [coeff_pgfSeries]
  have hs1 : Summable fun k : ℕ ↦ μ.real {k + 1} * ((k : ℝ) + 1) * y ^ k := hsum.congr fun k ↦ by
    rw [coeff_pgfDerivSeries]
  have hg := hs0.sum_add_tsum_nat_add 2; have hd := hs1.sum_add_tsum_nat_add 1
  rw [← pgfVal_eq_tsum, Finset.sum_range_succ, Finset.sum_range_one] at hg
  rw [← pgfDerivVal_eq_tsum, Finset.sum_range_one] at hd
  let a : ℕ → ℝ := fun k ↦ μ.real {k + 2} * y ^ (k + 2); let b : ℕ → ℝ := fun k ↦ μ.real {k + 2} *
    ((k : ℝ) + 2) * y ^ (k + 2); have hst0 : Summable a := (summable_nat_add_iff 2).mpr hs0
  have hst1 : Summable b := (((summable_nat_add_iff 1).mpr hs1).mul_left y).congr fun k ↦ by
    dsimp [b]; push_cast; rw [pow_succ]; ring
  have hyd : y * (∑' k : ℕ, μ.real {k + 1 + 1} * (↑(k + 1) + 1) * y ^ (k + 1)) = ∑' k, b k :=
    tsum_mul_left.symm.trans (tsum_congr fun k ↦ by dsimp [b]; push_cast; rw [pow_succ]; ring)
  have hsu : Summable fun k : ℕ ↦ μ.real {k + 2} * ((k : ℝ) + 1) * y ^ (k + 2) :=
    (hst1.sub hst0).congr fun k ↦ by dsimp [a, b]; ring
  have h1 : (∑' k, a k) - ∑' k, b k = -∑' k : ℕ, μ.real {k + 2} * ((k : ℝ) + 1) * y ^ (k + 2) := by
    rw [← hst0.tsum_sub hst1, ← tsum_neg]; exact tsum_congr fun k ↦ by dsimp [a, b]; ring
  have h2 : 2 * (∑' k, a k) - ∑' k, b k ≤ 0 := by
    rw [← tsum_mul_left, ← (hst0.mul_left 2).tsum_sub hst1]; exact tsum_nonpos fun k ↦ by
      dsimp [a, b]; nlinarith [show 0 ≤ μ.real {k + 2} * (k : ℝ) * y ^ (k + 2) by positivity]
  simp only [CharP.cast_eq_zero, pow_zero, pow_one, mul_one, zero_add] at hg hd
  have : y * pgfDerivVal μ y = μ.real {1} * y + ∑' k, b k := by rw [← hd, mul_add, hyd, mul_comm]
  exact ⟨hsu, by linarith, by linarith⟩
/-! ### Change of Variable `ψ(y)`, Kernel Discriminant, and Critical-Time Assumption -/
/-- Lagrange change-of-variable function `ψ(y) = y (2 G(y) - y G'(y)) / (4 G(y)^2)`. -/
noncomputable def lagrangePsi (μ : Measure ℕ) (y : ℝ) : ℝ :=
  y * (2 * pgfVal μ y - y * pgfDerivVal μ y) / (4 * (pgfVal μ y) ^ 2)
theorem lagrangePsi_def (μ : Measure ℕ) (y : ℝ) : lagrangePsi μ y = y * (2 * pgfVal μ y - y *
    pgfDerivVal μ y) / (4 * (pgfVal μ y) ^ 2) := by rfl
@[simp] theorem lagrangePsi_zero (μ : Measure ℕ) : lagrangePsi μ 0 = 0 := by simp [lagrangePsi]
/-- Kernel discriminant `2 (G(y) - y G'(y))^2 - y^2 G(y) G''(y)` appearing in `ψ'(y)`. -/
noncomputable def starDisc (μ : Measure ℕ) (y : ℝ) : ℝ :=
  2 * (pgfVal μ y - y * pgfDerivVal μ y) ^ 2 - y ^ 2 * pgfVal μ y * pgfSecondDerivVal μ y
theorem starDisc_def (μ : Measure ℕ) (y : ℝ) : starDisc μ y = 2 * (pgfVal μ y - y * pgfDerivVal μ y)
    ^ 2 - y ^ 2 * pgfVal μ y * pgfSecondDerivVal μ y := by
  rfl
@[simp] theorem starDisc_zero (μ : Measure ℕ) : starDisc μ 0 = 2 * (μ.real {0}) ^ 2 := by
  simp [starDisc]
/-- Subcritical kernel positivity on `[0, T]`: `T > 0`, `μ({0}) > 0`, `G''(T)` converges, and
`starDisc μ` is strictly positive on `[0, T)`. -/
def HasSubcriticalKernel (μ : Measure ℕ) (T : ℝ) : Prop :=
  0 < T ∧ 0 < μ.real {0} ∧ HasSecondDerivSeriesAt μ T ∧ ∀ y ∈ Ico 0 T, 0 < starDisc μ y
theorem hasSubcriticalKernel_def (μ : Measure ℕ) (T : ℝ) : HasSubcriticalKernel μ T ↔ 0 < T ∧ 0 <
    μ.real {0} ∧ HasSecondDerivSeriesAt μ T ∧ ∀ y ∈ Ico 0 T, 0 < starDisc μ y := by rfl
/-- Critical-time condition `(⋆)`: least `t ≥ 0` with `G''(t)` summable and `starDisc μ t = 0`. -/
def HasCriticalTime (μ : Measure ℕ) (tc : ℝ) : Prop :=
  0 < tc ∧ IsLeast {t : ℝ | 0 ≤ t ∧ HasSecondDerivSeriesAt μ t ∧ starDisc μ t = 0} tc
theorem hasCriticalTime_def (μ : Measure ℕ) (tc : ℝ) : HasCriticalTime μ tc ↔ 0 < tc ∧ IsLeast {t :
    ℝ | 0 ≤ t ∧ HasSecondDerivSeriesAt μ t ∧ starDisc μ t = 0} tc := by rfl
/-- Derivative formula `ψ'(y) = starDisc μ y / (4 G(y)^3)` where `G(y) ≠ 0`. -/
theorem hasDerivAt_lagrangePsi (hR : 0 < R) (hrad : ENNReal.ofReal R ≤ (pgfSeries μ).radius) (hy : y
    ∈ Ioo (-R) R) (hG : pgfVal μ y ≠ 0) : HasDerivAt (lagrangePsi μ) (starDisc μ y / (4 * (pgfVal μ
    y) ^ 3)) y := by
  have hdG := hasDerivAt_pgfVal hR hrad hy; have hdG' := hasDerivAt_pgfDerivVal hR hrad hy; exact
    (((hasDerivAt_id' y).fun_mul ((hdG.const_mul 2).fun_sub ((hasDerivAt_id' y).fun_mul
    hdG'))).fun_div ((hdG.fun_pow 2).const_mul 4) (by positivity)).congr_deriv (by
    rw [starDisc_def]; field_simp [hG]; ring)
private lemma continuousOn_starDisc_Icc (hT0 : 0 ≤ T) (hT : HasSecondDerivSeriesAt μ T) :
    ContinuousOn (starDisc μ) (Icc 0 T) := by
  have := hT.continuousOn_pgfVal hT0; have := hT.continuousOn_pgfDerivVal hT0; have :=
    hT.continuousOn_pgfSecondDerivVal; unfold starDisc; fun_prop
private lemma exists_starDisc_nonpos (hμ0 : 0 < μ.real {0}) (hy : 0 ≤ y) (hser :
    HasSecondDerivSeriesAt μ y) (hle : pgfVal μ y - y * pgfDerivVal μ y ≤ 0) : ∃ z₀ ∈ Ioc 0 y,
    pgfVal μ z₀ - z₀ * pgfDerivVal μ z₀ = 0 ∧ starDisc μ z₀ ≤ 0 := by
  have hc : ContinuousOn (fun z ↦ pgfVal μ z - z * pgfDerivVal μ z) (Icc 0 y) := by
    have := hser.continuousOn_pgfVal hy; have := hser.continuousOn_pgfDerivVal hy; fun_prop
  obtain ⟨z₀, hz₀, huz₀⟩ := intermediate_value_Icc' hy hc ⟨hle, by simp [hμ0.le]⟩
  dsimp only at huz₀; obtain ⟨hG, _, hG''⟩ := pgf_nonneg_bounds (μ := μ) hz₀.1; refine ⟨z₀,
    ⟨lt_of_le_of_ne hz₀.1 fun h0 ↦ ?_, hz₀.2⟩, huz₀, ?_⟩
  · rw [← h0] at huz₀; simp only [pgfVal_zero, zero_mul, sub_zero] at huz₀; linarith
  · rw [starDisc_def, huz₀]; nlinarith [mul_nonneg (mul_nonneg (sq_nonneg z₀) hG) hG'']
theorem HasSubcriticalKernel.pos (h : HasSubcriticalKernel μ T) : 0 < T := h.1
theorem HasSubcriticalKernel.mu_zero_pos (h : HasSubcriticalKernel μ T) : 0 < μ.real {0} := h.2.1
theorem HasSubcriticalKernel.hasSecondDerivSeriesAt (h : HasSubcriticalKernel μ T) :
    HasSecondDerivSeriesAt μ T := h.2.2.1
theorem HasSubcriticalKernel.starDisc_pos (h : HasSubcriticalKernel μ T) (hy : y ∈ Ico 0 T) : 0 <
    starDisc μ y := h.2.2.2 y hy
theorem HasSubcriticalKernel.le_radius (h : HasSubcriticalKernel μ T) : ENNReal.ofReal T ≤
    (pgfSeries μ).radius := h.hasSecondDerivSeriesAt.le_radius h.pos.le
theorem HasSubcriticalKernel.hasCriticalTime (hk : HasSubcriticalKernel μ tc) (h0 : starDisc μ tc =
    0) : HasCriticalTime μ tc :=
  ⟨hk.pos, ⟨hk.pos.le, hk.hasSecondDerivSeriesAt, h0⟩, fun _ ht ↦ le_of_not_gt fun hlt ↦
    (hk.starDisc_pos ⟨ht.1, hlt⟩).ne' ht.2.2⟩
theorem HasSubcriticalKernel.pgfVal_pos (hkern : HasSubcriticalKernel μ T) (hy : y ∈ Icc 0 T) : 0 <
    pgfVal μ y :=
  hkern.mu_zero_pos.trans_le (mu_zero_le_pgfVal hy.1 (hkern.hasSecondDerivSeriesAt.mono hy.1 hy.2))
/-- Positivity of `G(y) - y G'(y)` on `[0, T]` under `HasSubcriticalKernel μ T`. -/
theorem HasSubcriticalKernel.pgfVal_sub_mul_deriv_pos (hkern : HasSubcriticalKernel μ T) (hy : y ∈
    Icc 0 T) : 0 < pgfVal μ y - y * pgfDerivVal μ y := by
  by_contra! hle; obtain ⟨z, hz, huz, hdl⟩ := exists_starDisc_nonpos hkern.mu_zero_pos hy.1
    (hkern.hasSecondDerivSeriesAt.mono hy.1 hy.2) hle; rcases (hz.2.trans hy.2).eq_or_lt with rfl |
    hlt; swap
  · linarith [hkern.starDisc_pos ⟨hz.1.le, hlt⟩]
  have hnn : 0 ≤ starDisc μ z := ge_of_tendsto (tendsto_nhdsLT_of_continuousOn hkern.pos
    (continuousOn_starDisc_Icc hkern.pos.le hkern.hasSecondDerivSeriesAt)) <| by
      filter_upwards [Ioo_mem_nhdsLT hkern.pos] with w hw using (hkern.starDisc_pos ⟨hw.1.le,
        hw.2⟩).le
  have hde := le_antisymm hdl hnn; have hp := mul_pos (sq_pos_of_pos hz.1)
    (hkern.pgfVal_pos ⟨hz.1.le, le_rfl⟩); have hG''0 : pgfSecondDerivVal μ z = 0 := by
    rw [starDisc_def, huz] at hde; nlinarith
  have hμk : ∀ k : ℕ, μ.real {k + 2} = 0 := fun k ↦ by
    have hs := (hasSecondDerivSeriesAt_def μ z).mp hkern.hasSecondDerivSeriesAt
    have htl : PowerSeries.coeff k (pgfSecondDerivSeries μ) * z ^ k ≤ pgfSecondDerivVal μ z := by
      rw [pgfSecondDerivVal_eq_tsum]; simpa only [coeff_pgfSecondDerivSeries] using
        hs.le_tsum k fun m _ ↦ mul_nonneg (PowerSeries.coeff_nonneg _ m) (pow_nonneg hz.1.le m)
    rw [hG''0, coeff_pgfSecondDerivSeries] at htl
    have : 0 < ((k : ℝ) + 2) * ((k : ℝ) + 1) * z ^ k := by have := hz.1; positivity
    nlinarith [measureReal_nonneg (μ := μ) (s := {k + 2})]
  have hue := (pgf_decomp_tsum hz.1.le (hkern.hasSecondDerivSeriesAt.summable_pgfDerivSeries
    hz.1.le)).2.1; simp only [hμk, zero_mul, tsum_zero, sub_zero] at hue;
    linarith [hkern.mu_zero_pos]
theorem HasSubcriticalKernel.two_pgfVal_sub_mul_deriv_pos (hkern : HasSubcriticalKernel μ T) (hy : y
    ∈ Icc 0 T) : 0 < 2 * pgfVal μ y - y * pgfDerivVal μ y := by
  linarith [hkern.pgfVal_pos hy, hkern.pgfVal_sub_mul_deriv_pos hy]
theorem continuousOn_lagrangePsi (hkern : HasSubcriticalKernel μ T) : ContinuousOn (lagrangePsi μ)
    (Icc 0 T) := by
  have := hkern.hasSecondDerivSeriesAt.continuousOn_pgfVal hkern.pos.le; have :=
    hkern.hasSecondDerivSeriesAt.continuousOn_pgfDerivVal hkern.pos.le
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ by
    have := hkern.pgfVal_pos hz; positivity
/-- Strict monotonicity of `lagrangePsi μ` on `[0, T]` under `HasSubcriticalKernel μ T`. -/
theorem strictMonoOn_lagrangePsi (hkern : HasSubcriticalKernel μ T) : StrictMonoOn (lagrangePsi μ)
    (Icc 0 T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) (continuousOn_lagrangePsi hkern) ?_;
    rw [interior_Icc]; intro z hz; rw [(hasDerivAt_lagrangePsi hkern.pos hkern.le_radius ⟨by
    linarith [hz.1, hkern.pos], hz.2⟩ (hkern.pgfVal_pos ⟨hz.1.le, hz.2.le⟩).ne').deriv]; have :=
    hkern.starDisc_pos ⟨hz.1.le, hz.2⟩; have := hkern.pgfVal_pos ⟨hz.1.le, hz.2.le⟩; positivity
theorem HasCriticalTime.pos (h : HasCriticalTime μ tc) : 0 < tc := h.1
theorem HasCriticalTime.hasSecondDerivSeriesAt (h : HasCriticalTime μ tc) : HasSecondDerivSeriesAt μ
    tc := h.2.1.2.1
theorem HasCriticalTime.starDisc_eq_zero (h : HasCriticalTime μ tc) : starDisc μ tc = 0 := h.2.1.2.2
theorem HasCriticalTime.mu_zero_pos (hstar : HasCriticalTime μ tc) : 0 < μ.real {0} :=
  (measureReal_nonneg (μ := μ) (s := {0})).eq_or_lt.resolve_left fun h0 ↦ by
    have hm : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ HasSecondDerivSeriesAt μ t ∧ starDisc μ t = 0} := ⟨le_rfl,
      (hasSecondDerivSeriesAt_def μ 0).mpr <| summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      rw [zero_pow (by simpa using hk), mul_zero], by simp [← h0]⟩; linarith [hstar.pos, hstar.2.2
      hm]
theorem HasCriticalTime.le_radius (hstar : HasCriticalTime μ tc) : ENNReal.ofReal tc ≤ (pgfSeries
    μ).radius := hstar.hasSecondDerivSeriesAt.le_radius hstar.pos.le
theorem HasCriticalTime.starDisc_pos (hstar : HasCriticalTime μ tc) (hy : y ∈ Ico 0 tc) : 0 <
    starDisc μ y := by
  by_contra! hle; have h0 : 0 < starDisc μ 0 := starDisc_zero μ ▸ mul_pos two_pos (sq_pos_of_pos
    hstar.mu_zero_pos); obtain ⟨z, hz, hdz⟩ := intermediate_value_Icc' hy.1
    ((continuousOn_starDisc_Icc hstar.pos.le hstar.hasSecondDerivSeriesAt).mono
    (Icc_subset_Icc_right hy.2.le)) ⟨hle, h0.le⟩; linarith [hstar.2.2 ⟨hz.1,
    hstar.hasSecondDerivSeriesAt.mono hz.1 (hz.2.trans hy.2.le), hdz⟩, hz.2, hy.2]
/-- Any critical time `tc` satisfies `HasSubcriticalKernel μ tc`. -/
theorem HasCriticalTime.hasSubcriticalKernel (hstar : HasCriticalTime μ tc) : HasSubcriticalKernel μ
    tc :=
  ⟨hstar.pos, hstar.mu_zero_pos, hstar.hasSecondDerivSeriesAt, fun _ hy ↦ hstar.starDisc_pos hy⟩
theorem HasCriticalTime.pgfVal_pos (hstar : HasCriticalTime μ tc) (hy : y ∈ Icc 0 tc) : 0 < pgfVal μ
    y := hstar.hasSubcriticalKernel.pgfVal_pos hy
theorem HasCriticalTime.pgfVal_sub_mul_deriv_pos (hstar : HasCriticalTime μ tc) (hy : y ∈ Icc 0 tc)
    : 0 < pgfVal μ y - y * pgfDerivVal μ y := hstar.hasSubcriticalKernel.pgfVal_sub_mul_deriv_pos hy
theorem HasCriticalTime.two_pgfVal_sub_mul_deriv_pos (hstar : HasCriticalTime μ tc) (hy : y ∈ Icc 0
    tc) : 0 < 2 * pgfVal μ y - y * pgfDerivVal μ y :=
  hstar.hasSubcriticalKernel.two_pgfVal_sub_mul_deriv_pos hy
/-! ### Sufficient Criteria for Existence of Critical Time `t_c` -/
private lemma exists_critTime_of_nonpos (hμ0 : 0 < μ.real {0}) {z₀ : ℝ} (hz₀ : 0 < z₀) (hser :
    HasSecondDerivSeriesAt μ z₀) (hdisc : starDisc μ z₀ ≤ 0) : ∃ tc ∈ Ioc 0 z₀, HasCriticalTime μ tc
    := by
  let S : Set ℝ := Icc 0 z₀ ∩ starDisc μ ⁻¹' {0}; have hc := continuousOn_starDisc_Icc hz₀.le hser;
    have h0p : 0 < starDisc μ 0 := starDisc_zero μ ▸ mul_pos two_pos (sq_pos_of_pos hμ0); obtain ⟨w,
    hw, hw0⟩ := intermediate_value_Icc' hz₀.le hc ⟨hdisc, h0p.le⟩; have hl :=
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).isLeast_csInf ⟨w, hw, hw0⟩
    ⟨0, fun _ ht ↦ ht.1.1⟩
  have hpos := lt_of_le_of_ne hl.1.1.1 fun h0 ↦ by
    have hd : starDisc μ (sInf S) = 0 := hl.1.2; rw [← h0] at hd; linarith
  exact ⟨sInf S, ⟨hpos, hl.1.1.2⟩, hpos, ⟨hl.1.1.1, hser.mono hl.1.1.1 hl.1.1.2, hl.1.2⟩, fun t ht ↦
    (le_or_gt t z₀).elim (fun h ↦ hl.2 ⟨⟨ht.1, h⟩, ht.2.2⟩) (hl.1.1.2.trans ·.le)⟩
private lemma hasSecondDerivSeriesAt_of_lt {t : ℝ} (ht : 0 ≤ t) (hlt : ENNReal.ofReal t < (pgfSeries
    μ).radius) : HasSecondDerivSeriesAt μ t := by
  obtain ⟨R, htR, hRr⟩ := exists_gt_ofReal_le_radius ht hlt; rw [hasSecondDerivSeriesAt_def,
    pgfSecondDerivSeries_def, pgfDerivSeries_def]
  exact ((onOpenDisc_of_le_radius hRr).derivative.derivative.summable_norm_coeff_mul_pow
    (t := t) (by rw [abs_of_nonneg ht]; exact htR)).congr fun k ↦ by
      rw [Real.norm_of_nonneg (PowerSeries.coeff_nonneg _ k)]
/-- Existence of a critical time `tc` when `G` is entire and `μ({0}) + μ({1}) < 1`. -/
theorem exists_hasCriticalTime_of_radius_eq_top [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0}) (hμ
    : μ.real {0} + μ.real {1} < 1) (hrad : (pgfSeries μ).radius = ⊤) : ∃ tc : ℝ, HasCriticalTime μ
    tc := by
  have hsa : ∀ t ≥ 0, HasSecondDerivSeriesAt μ t := fun _ ht ↦ hasSecondDerivSeriesAt_of_lt ht (by
    simp [hrad])
  have ⟨k₀, hk₀⟩ : ∃ k : ℕ, 0 < μ.real {k + 2} := by
    by_contra! hall; have hz : ∀ k, μ.real {k + 2} = 0 := fun k ↦ le_antisymm (hall k)
      measureReal_nonneg; have h1 := pgfVal_one μ; have hs0 := (hsa 1
      zero_le_one).summable_pgfSeries zero_le_one; simp only [coeff_pgfSeries, one_pow, mul_one]
      at hs0; rw [pgfVal_eq_tsum] at h1; simp only [one_pow, mul_one] at h1; rw [←
      hs0.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one] at h1; simp only [hz,
      tsum_zero, add_zero] at h1; linarith
  let y₀ := max 1 ((μ.real {0} + 1) / μ.real {k₀ + 2}); have hy1 : 1 ≤ y₀ := le_max_left _ _
  have hyp := zero_lt_one.trans_le hy1; obtain ⟨hsu, hue, _⟩ := pgf_decomp_tsum hyp.le ((hsa y₀
    hyp.le).summable_pgfDerivSeries hyp.le); have htl := hsu.le_tsum k₀ fun _ _ ↦ mul_nonneg
    (mul_nonneg measureReal_nonneg (by positivity)) (pow_nonneg hyp.le _)
  have hmul : μ.real {0} + 1 ≤ μ.real {k₀ + 2} * y₀ := by
    have hd : (μ.real {0} + 1) / μ.real {k₀ + 2} ≤ y₀ := le_max_right _ _
    rwa [div_le_iff₀ hk₀, mul_comm] at hd
  have hlow := mul_le_mul (le_mul_of_one_le_right hk₀.le (by linarith [k₀.cast_nonneg (α := ℝ)] : (1
    : ℝ) ≤ (k₀ : ℝ) + 1)) (le_self_pow₀ hy1 (by positivity : k₀ + 2 ≠ 0)) hyp.le (by positivity)
  obtain ⟨z₀, hz₀, _, hd⟩ := exists_starDisc_nonpos hμ0 hyp.le (hsa y₀ hyp.le) (by linarith)
  obtain ⟨tc, _, htc⟩ := exists_critTime_of_nonpos hμ0 hz₀.1 (hsa z₀ hz₀.1.le) hd; exact ⟨tc, htc⟩
/-- Critical time `tc < yc` when `G` has radius `yc` and `G`, `G'`, or `G''` diverges at `yc⁻`. -/
theorem exists_hasCriticalTime_of_tendsto_at_radius (hμ0 : 0 < μ.real {0}) {yc : ℝ} (hyc : 0 < yc)
    (hrad : (pgfSeries μ).radius = ENNReal.ofReal yc) (hdiv : Tendsto (pgfVal μ) (𝓝[<] yc) atTop ∨
    Tendsto (pgfDerivVal μ) (𝓝[<] yc) atTop ∨ Tendsto (pgfSecondDerivVal μ) (𝓝[<] yc) atTop) :
    ∃ tc : ℝ, tc < yc ∧ HasCriticalTime μ tc := by
  have hser : ∀ z ∈ Ioo 0 yc, HasSecondDerivSeriesAt μ z := fun z hz ↦ hasSecondDerivSeriesAt_of_lt
    hz.1.le (hrad ▸ (ENNReal.ofReal_lt_ofReal_iff hyc).mpr hz.2)
  let B := 2 * μ.real {0} + μ.real {1} * yc; have hB : 0 ≤ B := by dsimp [B]; positivity
  let M := 2 * B ^ 2 / ((yc / 2) ^ 2 * μ.real {0})
  have hex : ∃ z₀ ∈ Ioo 0 yc, starDisc μ z₀ ≤ 0 := by
    by_contra! hpos; have hbd : ∀ z ∈ Ioo (yc / 2) yc,
        pgfVal μ z ≤ B ∧ pgfDerivVal μ z ≤ 2 * B / yc ∧ pgfSecondDerivVal μ z ≤ M := fun z hzI ↦ by
      have hzm : z ∈ Ioo 0 yc := ⟨(half_pos hyc).trans hzI.1, hzI.2⟩; obtain ⟨_, hG'0, hG''0⟩
        := pgf_nonneg_bounds (μ := μ) hzm.1.le; have hu : 0 < pgfVal μ z - z * pgfDerivVal μ z := by
        by_contra! hle; obtain ⟨z₀, hz₀, _, hd⟩ := exists_starDisc_nonpos hμ0 hzm.1.le (hser z hzm)
          hle; linarith [hpos z₀ ⟨hz₀.1, hz₀.2.trans_lt hzm.2⟩]
      have hv0 := (pgf_decomp_tsum hzm.1.le ((hser z hzm).summable_pgfDerivSeries hzm.1.le)).2.2;
        have hv : 2 * pgfVal μ z - z * pgfDerivVal μ z ≤ B := (by
        linarith [mul_le_mul_of_nonneg_left hzm.2.le (measureReal_nonneg (μ := μ) (s := {1}))]);
        have hm : (yc / 2) ^ 2 * μ.real {0} ≤ z ^ 2 * pgfVal μ z := mul_le_mul (pow_le_pow_left₀ (by
        positivity) hzI.1.le 2) (mu_zero_le_pgfVal hzm.1.le (hser z hzm)) hμ0.le (sq_nonneg z); have
        hus := pow_le_pow_left₀ hu.le (by linarith : pgfVal μ z - z * pgfDerivVal μ z ≤ B) 2; have
        hds := hpos z hzm; rw [starDisc_def] at hds; exact ⟨by linarith, (le_div_iff₀ hyc).mpr (by
        nlinarith [hzI.1]), (le_div_iff₀ (by positivity)).mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hm hG''0])⟩
    have hI := Ioo_mem_nhdsLT (half_lt_self hyc); rcases hdiv with hG | hG' | hG''
    · obtain ⟨z, _, hz2⟩ := ((tendsto_atTop.mp hG (B + 1)).and hI).exists; linarith [(hbd z hz2).1]
    · obtain ⟨z, _, hz⟩ := ((tendsto_atTop.mp hG' (2 * B / yc + 1)).and hI).exists
      linarith [(hbd z hz).2.1]
    · obtain ⟨z, _, hz⟩ := ((tendsto_atTop.mp hG'' (M + 1)).and hI).exists; linarith [(hbd z hz).2]
  obtain ⟨z₀, hz₀, hd⟩ := hex; obtain ⟨tc, htcI, htc⟩ := exists_critTime_of_nonpos hμ0 hz₀.1 (hser
    z₀ hz₀) hd; exact ⟨tc, htcI.2.trans_lt hz₀.2, htc⟩
/-! ### Critical Radius `x_c`, Analytic Inverse `Y(x)`, and Divergence of `Y'(x)` -/
/-- Critical radius `x_c = ψ(tc)` associated to `tc`. -/
noncomputable def critRadius (μ : Measure ℕ) (tc : ℝ) : ℝ := lagrangePsi μ tc
theorem critRadius_def (μ : Measure ℕ) (tc : ℝ) : critRadius μ tc = lagrangePsi μ tc := by rfl
private def HasExtendedKernel (μ : Measure ℕ) (T ε : ℝ) : Prop :=
  ε ∈ Ioo 0 T ∧ (∀ y ∈ Ioo (-ε) T, 0 < pgfVal μ y ∧ 0 < starDisc μ y) ∧ ContinuousOn (lagrangePsi μ)
    (Icc (-ε) T) ∧ StrictMonoOn (lagrangePsi μ) (Icc (-ε) T)
/-- Inverse change-of-variable `Y(x)` of `lagrangePsi μ` up to `x_c = critRadius μ T`. -/
noncomputable def kernelY (μ : Measure ℕ) (T : ℝ) (x : ℝ) : ℝ :=
  @dite ℝ (∃ ε : ℝ, HasExtendedKernel μ T ε) (Classical.propDecidable _) (fun h ↦ sInf {y ∈ Icc
    (-Classical.choose h) T | lagrangePsi μ y = x}) (fun _ ↦ 0)
theorem critRadius_pos (hkern : HasSubcriticalKernel μ T) : 0 < critRadius μ T :=
  critRadius_def μ T ▸ lagrangePsi_zero μ ▸ strictMonoOn_lagrangePsi hkern ⟨le_rfl, hkern.pos.le⟩
    ⟨hkern.pos.le, le_rfl⟩ hkern.pos
private lemma analyticAt_lagrangePsi (hR : 0 < R) (hrad : ENNReal.ofReal R ≤ (pgfSeries μ).radius)
    (hy : y ∈ Ioo (-R) R) (hG : pgfVal μ y ≠ 0) : AnalyticAt ℝ (lagrangePsi μ) y := by
  have := analyticOnNhd_pgfVal hR hrad y hy; have := analyticOnNhd_pgfDerivVal hR hrad y hy; exact
    AnalyticAt.fun_div (by fun_prop) (by fun_prop) (by positivity)
private lemma exists_extKernel (hkern : HasSubcriticalKernel μ T) : ∃ ε : ℝ, HasExtendedKernel μ T ε
    := by
  have h0m : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith [hkern.pos], hkern.pos⟩; have hcG :=
    (analyticOnNhd_pgfVal hkern.pos hkern.le_radius 0 h0m).continuousAt; have :=
    (analyticOnNhd_pgfDerivVal hkern.pos hkern.le_radius 0 h0m).continuousAt; have :=
    (analyticOnNhd_pgfSecondDerivVal hkern.pos hkern.le_radius 0 h0m).continuousAt
  have hcS : ContinuousAt (starDisc μ) 0 := by unfold starDisc; fun_prop
  have hS0 : 0 < starDisc μ 0 := starDisc_zero μ ▸ mul_pos two_pos (sq_pos_of_pos
    hkern.mu_zero_pos); obtain ⟨δ, hδp, hδ⟩ := Metric.eventually_nhds_iff_ball.mp ((hcG.eventually
    (Ioi_mem_nhds (by simpa using hkern.mu_zero_pos))).and (hcS.eventually (Ioi_mem_nhds hS0))); let
    ε := min (T / 2) (δ / 2); have hε : ε ∈ Ioo 0 T := ⟨lt_min (half_pos hkern.pos) (half_pos hδp),
    (min_le_left _ _).trans_lt (half_lt_self hkern.pos)⟩
  have hneg : ∀ z ∈ Icc (-ε) 0, 0 < pgfVal μ z ∧ 0 < starDisc μ z := fun z hz ↦ hδ z <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hz.2]; linarith [hz.1, min_le_right
      (T / 2) (δ / 2)]
  have hpos_all : ∀ z ∈ Ioo (-ε) T, 0 < pgfVal μ z ∧ 0 < starDisc μ z := fun z hz ↦ (le_or_gt z
    0).elim (fun h ↦ hneg z ⟨hz.1.le, h⟩) fun h ↦ ⟨hkern.pgfVal_pos ⟨h.le, hz.2.le⟩,
    hkern.starDisc_pos ⟨h.le, hz.2⟩⟩; have hcn : ContinuousOn (lagrangePsi μ) (Icc (-ε) 0) := (show
    AnalyticOnNhd ℝ (lagrangePsi μ) (Icc (-ε) 0) from fun z hz ↦ analyticAt_lagrangePsi hkern.pos
    hkern.le_radius ⟨by linarith [hz.1, hε.2], by linarith [hz.2, hkern.pos]⟩ (hneg z
    hz).1.ne').continuousOn; have hca : ContinuousOn (lagrangePsi μ) (Icc (-ε) T) :=
    Icc_union_Icc_eq_Icc (by linarith [hε.1] : -ε ≤ 0) hkern.pos.le ▸ hcn.union_of_isClosed
    (continuousOn_lagrangePsi hkern) isClosed_Icc isClosed_Icc; refine ⟨ε, hε, hpos_all, hca,
    strictMonoOn_of_deriv_pos (convex_Icc (-ε) T) hca ?_⟩; rw [interior_Icc]; intro z hz; obtain
    ⟨hGz, hSz⟩ := hpos_all z hz; rw [(hasDerivAt_lagrangePsi hkern.pos hkern.le_radius ⟨by
    linarith [hz.1, hε.2], hz.2⟩ hGz.ne').deriv]; positivity
private noncomputable abbrev extEps (h : ∃ ε : ℝ, HasExtendedKernel μ T ε) : ℝ := Classical.choose h
private lemma kernelY_lagrangePsi_ext (h : ∃ ε : ℝ, HasExtendedKernel μ T ε) (hy : y ∈ Icc (-extEps
    h) T) : kernelY μ T (lagrangePsi μ y) = y := by
  let hs := Classical.choose_spec h; simp only [kernelY, h, ↓reduceDIte]; have hset : {z ∈ Icc
    (-extEps h) T | lagrangePsi μ z = lagrangePsi μ y} = {y} := Subset.antisymm (fun z hz ↦
    hs.2.2.2.injOn hz.1 hy hz.2) (singleton_subset_iff.mpr ⟨hy, rfl⟩); rw [hset, csInf_singleton]
private lemma kernelY_spec_ext (h : ∃ ε : ℝ, HasExtendedKernel μ T ε) (hx : x ∈ Icc (lagrangePsi μ
    (-extEps h)) (critRadius μ T)) : kernelY μ T x ∈ Icc (-extEps h) T ∧ lagrangePsi μ (kernelY μ T
    x) = x := by
  let hs := Classical.choose_spec h; obtain ⟨z, hz, rfl⟩ := (critRadius_def μ T ▸
    hs.2.2.1.image_Icc_of_monotoneOn (by linarith [hs.1.1, hs.1.2]) hs.2.2.2.monotoneOn) ▸ hx;
    rw [kernelY_lagrangePsi_ext h hz]; exact ⟨hz, rfl⟩
private lemma lagrangePsi_neg_extEps_lt (h : ∃ ε : ℝ, HasExtendedKernel μ T ε) : lagrangePsi μ
    (-extEps h) < 0 := by
  let hs := Classical.choose_spec h; exact lagrangePsi_zero μ ▸ hs.2.2.2 ⟨le_rfl, by
    linarith [hs.1.1, hs.1.2]⟩ ⟨by linarith [hs.1.1], by linarith [hs.1.1, hs.1.2]⟩ (by
    linarith [hs.1.1])
private lemma continuousOn_kernelY_ext (h : ∃ ε : ℝ, HasExtendedKernel μ T ε) : ContinuousOn
    (kernelY μ T) (Icc (lagrangePsi μ (-extEps h)) (critRadius μ T)) := by
  let hs := Classical.choose_spec h; let A := Icc (-extEps h) T; let B := Icc (lagrangePsi μ
    (-extEps h)) (critRadius μ T); have hm : ∀ a : A, lagrangePsi μ a.1 ∈ B := fun a ↦
    ⟨hs.2.2.2.monotoneOn ⟨le_rfl, by linarith [hs.1.1, hs.1.2]⟩ a.2 a.2.1, critRadius_def μ T ▸
    hs.2.2.2.monotoneOn a.2 ⟨by linarith [hs.1.1, hs.1.2], le_rfl⟩ a.2.2⟩; let e : A ≃ B := ⟨fun a ↦
    ⟨lagrangePsi μ a.1, hm a⟩, fun b ↦ ⟨kernelY μ T b.1, (kernelY_spec_ext h b.2).1⟩, fun a ↦
    Subtype.ext (kernelY_lagrangePsi_ext h a.2), fun b ↦ Subtype.ext (kernelY_spec_ext h b.2).2⟩;
    have hc : Continuous e := Continuous.subtype_mk (hs.2.2.1.comp_continuous continuous_subtype_val
    fun a ↦ a.2) hm; have _ : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc; exact
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp
    hc.homeoOfEquivCompactToT2.symm.continuous)
private noncomputable def kernelOPH (h : ∃ ε : ℝ, HasExtendedKernel μ T ε) : OpenPartialHomeomorph ℝ
    ℝ :=
  { toFun := lagrangePsi μ, invFun := kernelY μ T, source := Ioo (-extEps h) T
    target := Ioo (lagrangePsi μ (-extEps h)) (critRadius μ T), open_source := isOpen_Ioo
    open_target := isOpen_Ioo
    map_source' := fun _ hz ↦ by
      let hs := Classical.choose_spec h; have h0T : -extEps h ≤ T := by linarith [hs.1.1, hs.1.2]
      exact ⟨hs.2.2.2 ⟨le_rfl, h0T⟩ ⟨hz.1.le, hz.2.le⟩ hz.1, critRadius_def μ T ▸ hs.2.2.2 ⟨hz.1.le,
        hz.2.le⟩ ⟨h0T, le_rfl⟩ hz.2⟩
    map_target' := fun _ hz ↦ by
      obtain ⟨hm, heq⟩ := kernelY_spec_ext h ⟨hz.1.le, hz.2.le⟩; exact ⟨lt_of_le_of_ne hm.1 fun h0 ↦
        by rw [← h0] at heq; linarith [hz.1], lt_of_le_of_ne hm.2 fun hT ↦ hz.2.ne (by
        rw [critRadius_def, ← hT, heq])⟩
    left_inv' := fun _ hz ↦ kernelY_lagrangePsi_ext h ⟨hz.1.le, hz.2.le⟩
    right_inv' := fun _ hz ↦ (kernelY_spec_ext h ⟨hz.1.le, hz.2.le⟩).2
    continuousOn_toFun := (Classical.choose_spec h).2.2.1.mono Ioo_subset_Icc_self
    continuousOn_invFun := (continuousOn_kernelY_ext h).mono Ioo_subset_Icc_self }
theorem kernelY_zero (hkern : HasSubcriticalKernel μ T) : kernelY μ T 0 = 0 := by
  have h := exists_extKernel hkern; simpa using kernelY_lagrangePsi_ext h ⟨by
    linarith [(Classical.choose_spec h).1.1], hkern.pos.le⟩
theorem kernelY_critRadius (hkern : HasSubcriticalKernel μ T) : kernelY μ T (critRadius μ T) = T :=
    by
  have h := exists_extKernel hkern; rw [critRadius_def]; exact kernelY_lagrangePsi_ext h ⟨by
    linarith [(Classical.choose_spec h).1.1, hkern.pos], le_rfl⟩
theorem lagrangePsi_kernelY (hkern : HasSubcriticalKernel μ T) (hx : x ∈ Icc 0 (critRadius μ T)) :
    lagrangePsi μ (kernelY μ T x) = x :=
  let h := exists_extKernel hkern
  (kernelY_spec_ext h (Icc_subset_Icc_left (lagrangePsi_neg_extEps_lt h).le hx)).2
theorem kernelY_lagrangePsi (hkern : HasSubcriticalKernel μ T) (hy : y ∈ Icc 0 T) : kernelY μ T
    (lagrangePsi μ y) = y :=
  let h := exists_extKernel hkern
  kernelY_lagrangePsi_ext h ⟨by linarith [(Classical.choose_spec h).1.1, hy.1], hy.2⟩
/-- Strict monotonicity of `kernelY μ T` on `[0, critRadius μ T]`. -/
theorem strictMonoOn_kernelY (hkern : HasSubcriticalKernel μ T) : StrictMonoOn (kernelY μ T) (Icc 0
    (critRadius μ T)) := by
  have h := exists_extKernel hkern; have hsub := Icc_subset_Icc_left (b := critRadius μ T)
    (lagrangePsi_neg_extEps_lt h).le; intro x₁ hx₁ x₂ hx₂ hlt; obtain ⟨hm₁, _⟩ := kernelY_spec_ext h
    (hsub hx₁); obtain ⟨hm₂, _⟩ := kernelY_spec_ext h (hsub hx₂); by_contra! hge;
    linarith [(Classical.choose_spec h).2.2.2.monotoneOn hm₂ hm₁ hge]
theorem kernelY_mem_Icc (hkern : HasSubcriticalKernel μ T) (hx : x ∈ Icc 0 (critRadius μ T)) :
    kernelY μ T x ∈ Icc 0 T := by
  have hm := (strictMonoOn_kernelY hkern).monotoneOn; have hxc := (critRadius_pos hkern).le
  exact ⟨by linarith [kernelY_zero hkern, hm ⟨le_rfl, hxc⟩ hx hx.1],
    by linarith [kernelY_critRadius hkern, hm hx ⟨hxc, le_rfl⟩ hx.2]⟩
theorem kernelY_lt_of_lt (hkern : HasSubcriticalKernel μ T) (hx : x ∈ Ico 0 (critRadius μ T)) :
    kernelY μ T x < T := by
  linarith [kernelY_critRadius hkern, strictMonoOn_kernelY hkern ⟨hx.1, hx.2.le⟩ ⟨(critRadius_pos
    hkern).le, le_rfl⟩ hx.2]
theorem continuousOn_kernelY (hkern : HasSubcriticalKernel μ T) : ContinuousOn (kernelY μ T) (Icc 0
    (critRadius μ T)) :=
  let h := exists_extKernel hkern
  (continuousOn_kernelY_ext h).mono (Icc_subset_Icc_left (lagrangePsi_neg_extEps_lt h).le)
/-- Real-analyticity of `kernelY μ T` on `[0, critRadius μ T)` (including a neighborhood of `0`). -/
theorem analyticOnNhd_kernelY (hkern : HasSubcriticalKernel μ T) : AnalyticOnNhd ℝ (kernelY μ T)
    (Ico 0 (critRadius μ T)) := by
  have h := exists_extKernel hkern; let hs := Classical.choose_spec h; let oph := kernelOPH h; intro
    z hz; have hzt : z ∈ oph.target := ⟨(lagrangePsi_neg_extEps_lt h).trans_le hz.1, hz.2⟩; let w :=
    kernelY μ T z; have hws : w ∈ Ioo (-extEps h) T := oph.map_target hzt; have hwI : w ∈ Ioo (-T) T
    := ⟨by linarith [hws.1, hs.1.2], hws.2⟩
  obtain ⟨hGw, hSw⟩ := hs.2.1 w hws; have hpos : 0 < starDisc μ w / (4 * (pgfVal μ w) ^ 3) := by
    positivity
  exact oph.analyticAt_symm hzt (analyticAt_lagrangePsi hkern.pos hkern.le_radius hwI hGw.ne')
    ((hasDerivAt_lagrangePsi hkern.pos hkern.le_radius hwI hGw.ne').hasFDerivAt_equiv
    hpos.ne').fderiv
/-- Derivative formula `Y'(x) = 4 G(Y(x))^3 / starDisc μ (Y(x))` on `[0, critRadius μ T)`. -/
theorem hasDerivAt_kernelY (hkern : HasSubcriticalKernel μ T) (hx : x ∈ Ico 0 (critRadius μ T)) :
    HasDerivAt (kernelY μ T) (4 * (pgfVal μ (kernelY μ T x)) ^ 3 / starDisc μ (kernelY μ T x)) x :=
    by
  have h := exists_extKernel hkern; let oph := kernelOPH h; have hxt : x ∈ oph.target :=
    ⟨(lagrangePsi_neg_extEps_lt h).trans_le hx.1, hx.2⟩; let z := kernelY μ T x; have hzI : z ∈ Ico
    0 T := ⟨(kernelY_mem_Icc hkern ⟨hx.1, hx.2.le⟩).1, kernelY_lt_of_lt hkern hx⟩; have hGz :=
    hkern.pgfVal_pos ⟨hzI.1, hzI.2.le⟩; have hSz := hkern.starDisc_pos hzI
  have hpos : 0 < starDisc μ z / (4 * (pgfVal μ z) ^ 3) := by positivity
  exact (oph.hasDerivAt_symm hxt hpos.ne' (hasDerivAt_lagrangePsi hkern.pos hkern.le_radius ⟨by
    linarith [hzI.1, hkern.pos], hzI.2⟩ hGz.ne')).congr_deriv (inv_div _ _)
private lemma tendsto_kernelY_nhdsLT (hkern : HasSubcriticalKernel μ T) : Tendsto (kernelY μ T)
    (𝓝[<] (critRadius μ T)) (𝓝[<] T) := by
  rw [tendsto_nhdsWithin_iff]; have ht := tendsto_nhdsLT_of_continuousOn (critRadius_pos hkern)
    (continuousOn_kernelY hkern); rw [kernelY_critRadius hkern] at ht; refine ⟨ht, ?_⟩;
    filter_upwards [Ioo_mem_nhdsLT (critRadius_pos hkern)] with z hz using kernelY_lt_of_lt hkern
    ⟨hz.1.le, hz.2⟩
/-- Left-hand divergence `Y'(x) → +∞` as `x → x_c⁻` under `HasCriticalTime μ tc`. -/
theorem tendsto_deriv_kernelY_atTop (hstar : HasCriticalTime μ tc) : Tendsto (deriv (kernelY μ tc))
    (𝓝[<] (critRadius μ tc)) atTop := by
  have hkern := hstar.hasSubcriticalKernel; have htS : Tendsto (starDisc μ) (𝓝[<] tc) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; have ht := tendsto_nhdsLT_of_continuousOn hstar.pos
      (continuousOn_starDisc_Icc hstar.pos.le hstar.hasSecondDerivSeriesAt)
    rw [hstar.starDisc_eq_zero] at ht; refine ⟨ht, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hstar.pos] with z hz using hstar.starDisc_pos ⟨hz.1.le, hz.2⟩
  have hcn : ContinuousOn (fun z ↦ 4 * (pgfVal μ z) ^ 3) (Icc 0 tc) := by
    have := hstar.hasSecondDerivSeriesAt.continuousOn_pgfVal hstar.pos.le; fun_prop
  have hp := mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos (hstar.pgfVal_pos ⟨hstar.pos.le, le_rfl⟩)
    3)
  have htq : Tendsto (fun z ↦ 4 * (pgfVal μ z) ^ 3 / starDisc μ z) (𝓝[<] tc) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using (tendsto_nhdsLT_of_continuousOn
      hstar.pos hcn).pos_mul_atTop hp (tendsto_inv_nhdsGT_zero.comp htS)
  refine (htq.comp (tendsto_kernelY_nhdsLT hkern)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (critRadius_pos hkern)] with z hz using
    (hasDerivAt_kernelY hkern ⟨hz.1.le, hz.2⟩).deriv.symm
/-! ### Explicit Formula for `𝐅_0(x)`, Subcriticality Parameter, and Radius of Convergence -/
/-- Parametric expression `2 G(y) √(G(y) - y G'(y)) / ((2 G(y) - y G'(y)) √(μ({0})))`. -/
noncomputable def fptZeroFormula (μ : Measure ℕ) (y : ℝ) : ℝ :=
  2 * pgfVal μ y * Real.sqrt (pgfVal μ y - y * pgfDerivVal μ y) / ((2 * pgfVal μ y - y * pgfDerivVal
    μ y) * Real.sqrt (μ.real {0}))
theorem fptZeroFormula_def (μ : Measure ℕ) (y : ℝ) : fptZeroFormula μ y = 2 * pgfVal μ y * Real.sqrt
    (pgfVal μ y - y * pgfDerivVal μ y) / ((2 * pgfVal μ y - y * pgfDerivVal μ y) * Real.sqrt (μ.real
    {0})) := by rfl
/-- Monotone subcriticality parameter `y (G(y) - y G'(y)) / (2 G(y) - y G'(y))`. -/
noncomputable def subcritParam (μ : Measure ℕ) (y : ℝ) : ℝ :=
  y * (pgfVal μ y - y * pgfDerivVal μ y) / (2 * pgfVal μ y - y * pgfDerivVal μ y)
theorem subcritParam_def (μ : Measure ℕ) (y : ℝ) : subcritParam μ y = y * (pgfVal μ y - y *
    pgfDerivVal μ y) / (2 * pgfVal μ y - y * pgfDerivVal μ y) := by rfl
@[simp] theorem subcritParam_zero (μ : Measure ℕ) : subcritParam μ 0 = 0 := by simp [subcritParam]
private lemma exists_complex_analyticAt {φ : ℝ → ℝ} {r : ℝ} (hφ : AnalyticAt ℝ φ r) : ∃ g : ℂ → ℂ,
    AnalyticAt ℂ g (r : ℂ) ∧ ∀ z : ℝ, g z = (φ z : ℂ) := by
  classical rcases hφ with ⟨p, R, hp⟩; let c : ℕ → ℝ := fun n ↦ p n (fun _ ↦ 1); let pc :
    FormalMultilinearSeries ℂ ℂ ℂ := .ofScalars ℂ fun n ↦ (c n : ℂ)
  have hrl : p.radius ≤ pc.radius := FormalMultilinearSeries.radius_le_of_le fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]; have h1 := (p n).le_opNorm fun _
      : Fin n ↦ (1 : ℝ); simp [c] at h1 ⊢
  have hpc := (hp.r_pos.trans_le hp.r_le).trans_le hrl; obtain ⟨δ, hδp, hδl⟩ : ∃ δ : ℝ, 0 < δ ∧
    ENNReal.ofReal δ ≤ R := (eq_or_ne R ⊤).elim (fun h ↦ ⟨1, one_pos, by simp [h]⟩) fun h ↦
    ⟨R.toReal, ENNReal.toReal_pos hp.r_pos.ne' h, by simp [ENNReal.ofReal_toReal h]⟩; have hang :
    AnalyticAt ℂ (fun z : ℂ ↦ pc.sum (z - r)) r := AnalyticAt.comp (g := pc.sum) (f := fun z : ℂ ↦ z
    - r) (by simpa using (pc.hasFPowerSeriesOnBall hpc).analyticAt) (analyticAt_id.fun_sub
    analyticAt_const); let g : ℂ → ℂ := fun z ↦ if dist z (r : ℂ) < δ then pc.sum (z - r) else φ
    z.re; refine ⟨g, hang.congr ?_, fun z ↦ ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (r : ℂ) hδp] with z hz
    simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd (Metric.mem_ball.mp hz) h]
  simp only [g]; split_ifs with hz; swap; · simp
  have hm : z - r ∈ Metric.eball (0 : ℝ) R := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ((ENNReal.ofReal_lt_ofReal_iff hδp).mpr
      (by simpa [dist_eq_norm, ← Complex.ofReal_sub] using hz)).trans_le hδl
  have hsc : HasSum (fun n ↦ c n * (z - r) ^ n) (φ z) := (add_sub_cancel r z ▸ hp.hasSum
    hm).congr_fun fun n ↦ by
      rw [show (fun _ : Fin n ↦ z - r) = fun _ ↦ (z - r) • (1 : ℝ) by simp, (p n).map_smul_univ]
      simp [c, mul_comm]
  rw [FormalMultilinearSeries.sum, show (fun n ↦ pc n fun _ ↦ (z : ℂ) - (r : ℂ)) = fun n ↦ ((c n *
    (z - r) ^ n : ℝ) : ℂ) by ext n; rw [← Complex.ofReal_sub,
    FormalMultilinearSeries.ofScalars_apply_eq]; simp [smul_eq_mul], (Complex.hasSum_ofReal.mpr
    hsc).tsum_eq]
theorem mu0_mul_lagrangePsi_mul_fptZeroFormula_sq (hkern : HasSubcriticalKernel μ T) (hy : y ∈ Icc 0
    T) : μ.real {0} * lagrangePsi μ y * (fptZeroFormula μ y) ^ 2 = subcritParam μ y := by
  have hμ0 := hkern.mu_zero_pos; rw [lagrangePsi_def, fptZeroFormula_def, subcritParam_def];
    field_simp [(hkern.pgfVal_pos hy).ne', (hkern.two_pgfVal_sub_mul_deriv_pos hy).ne',
    (Real.sqrt_pos.mpr hμ0).ne']; rw [Real.sq_sqrt (hkern.pgfVal_sub_mul_deriv_pos hy).le,
    Real.sq_sqrt hμ0.le]; ring
theorem hasDerivAt_subcritParam (hkern : HasSubcriticalKernel μ T) (hy : y ∈ Ico 0 T) : HasDerivAt
    (subcritParam μ) (starDisc μ y / (2 * pgfVal μ y - y * pgfDerivVal μ y) ^ 2) y := by
  have hyI : y ∈ Ioo (-T) T := ⟨by linarith [hy.1, hkern.pos], hy.2⟩; have hdG := hasDerivAt_pgfVal
    hkern.pos hkern.le_radius hyI; have hdG' := hasDerivAt_pgfDerivVal hkern.pos hkern.le_radius
    hyI; unfold subcritParam; refine (((hasDerivAt_id' y).fun_mul (hdG.fun_sub ((hasDerivAt_id'
    y).fun_mul hdG'))).fun_div ((hdG.const_mul 2).fun_sub ((hasDerivAt_id' y).fun_mul hdG'))
    (hkern.two_pgfVal_sub_mul_deriv_pos ⟨hy.1, hy.2.le⟩).ne').congr_deriv ?_; rw [starDisc_def];
    congr 1; ring
/-- Strict monotonicity of `subcritParam μ` on `[0, T]` under `HasSubcriticalKernel μ T`. -/
theorem strictMonoOn_subcritParam (hkern : HasSubcriticalKernel μ T) : StrictMonoOn (subcritParam μ)
    (Icc 0 T) := by
  have := hkern.hasSecondDerivSeriesAt.continuousOn_pgfVal hkern.pos.le; have :=
    hkern.hasSecondDerivSeriesAt.continuousOn_pgfDerivVal hkern.pos.le; refine
    strictMonoOn_of_deriv_pos (convex_Icc 0 T) (ContinuousOn.div (by fun_prop) (by fun_prop) fun z
    hz ↦ (hkern.two_pgfVal_sub_mul_deriv_pos hz).ne') ?_; rw [interior_Icc]; intro z hz;
    rw [(hasDerivAt_subcritParam hkern ⟨hz.1.le, hz.2⟩).deriv]; have := hkern.starDisc_pos ⟨hz.1.le,
    hz.2⟩; have := hkern.two_pgfVal_sub_mul_deriv_pos ⟨hz.1.le, hz.2.le⟩; positivity
private lemma analyticOnNhd_fptZero_kernelY (hkern : HasSubcriticalKernel μ T) : AnalyticOnNhd ℝ
    (fun z ↦ fptZeroFormula μ (kernelY μ T z)) (Ico 0 (critRadius μ T)) := by
  intro z hz; let w := kernelY μ T z; have hwc := kernelY_mem_Icc hkern ⟨hz.1, hz.2.le⟩; have hwI :
    w ∈ Ioo (-T) T := ⟨by linarith [hwc.1, hkern.pos], kernelY_lt_of_lt hkern hz⟩; have :=
    analyticOnNhd_pgfVal hkern.pos hkern.le_radius w hwI; have := analyticOnNhd_pgfDerivVal
    hkern.pos hkern.le_radius w hwI; let u : ℝ → ℝ := fun s ↦ pgfVal μ s - s * pgfDerivVal μ s
  have han_u : AnalyticAt ℝ u w := by fun_prop
  have hu : 0 < u w := hkern.pgfVal_sub_mul_deriv_pos hwc
  have han_sq : AnalyticAt ℝ (fun s ↦ Real.sqrt (u s)) w :=
    (((han_u.log hu).fun_div analyticAt_const two_ne_zero).rexp').congr <| by
      filter_upwards [han_u.continuousAt.eventually (Ioi_mem_nhds hu)] with s hs;
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs]; ring_nf
  have hanF : AnalyticAt ℝ (fptZeroFormula μ) w := AnalyticAt.fun_div (by fun_prop) (by fun_prop)
    (mul_pos (hkern.two_pgfVal_sub_mul_deriv_pos hwc) (Real.sqrt_pos.mpr hkern.mu_zero_pos)).ne';
    exact hanF.comp (analyticOnNhd_kernelY hkern z hz)
private lemma continuousOn_fptZero_kernelY (hkern : HasSubcriticalKernel μ T) : ContinuousOn (fun z
    ↦ fptZeroFormula μ (kernelY μ T z)) (Icc 0 (critRadius μ T)) := by
  have := hkern.hasSecondDerivSeriesAt.continuousOn_pgfVal hkern.pos.le; have :=
    hkern.hasSecondDerivSeriesAt.continuousOn_pgfDerivVal hkern.pos.le; have hcF : ContinuousOn
    (fptZeroFormula μ) (Icc 0 T) := ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ (mul_pos
    (hkern.two_pgfVal_sub_mul_deriv_pos hz) (Real.sqrt_pos.mpr hkern.mu_zero_pos)).ne'; exact
    hcF.comp (continuousOn_kernelY hkern) fun _ hz ↦ kernelY_mem_Icc hkern hz
private noncomputable def fptFirstDerivParam (μ : Measure ℕ) (y : ℝ) : ℝ :=
  4 * (pgfVal μ y) ^ 3 * pgfDerivVal μ y / (Real.sqrt (μ.real {0}) * Real.sqrt (pgfVal μ y - y *
    pgfDerivVal μ y) * (2 * pgfVal μ y - y * pgfDerivVal μ y) ^ 2)
section FptEnumeration
variable [IsProbabilityMeasure μ]
private lemma fptBoldZero_eq_near_zero (hkern : HasSubcriticalKernel μ T) : ∃ δ : ℝ, 0 < δ ∧ δ ≤
    critRadius μ T ∧ ∀ z ∈ Ioo 0 δ, fptBoldZero μ z = fptZeroFormula μ (kernelY μ T z) := by
  let r₀ := min (1 / 2) (T / 2); have hr₀ : 0 < r₀ := lt_min (by norm_num) (half_pos hkern.pos);
    have hr₀h : r₀ ≤ 1 / 2 := min_le_left _ _; have hr₀T := (min_le_right (1 / 2) (T / 2)).trans_lt
    (half_lt_self hkern.pos); have hGr₀ := hkern.pgfVal_pos ⟨hr₀.le, hr₀T.le⟩; let δ := min (min (1
    / 8) (r₀ / (9 * pgfVal μ r₀))) (critRadius μ T); refine ⟨δ, lt_min (lt_min (by norm_num) (by
    positivity)) (critRadius_pos hkern), min_le_right _ _, fun z hz ↦ ?_⟩; have hz8 : z < 1 / 8 :=
    (hz.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hzr : z < r₀ / (9 * pgfVal μ r₀) := (hz.2.trans_le (min_le_left _ _)).trans_le
    (min_le_right _ _); have hza : |z| < 1 / 4 := by rw [abs_of_pos hz.1]; linarith
  have hsF0 : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * z ^ n :=
    ((onOpenDisc_of_le_radius (quarter_le_radius_fptBoldZeroSeries μ)).summable_coeff_mul_pow
      (by rwa [Real.norm_eq_abs])).congr fun n ↦ by rw [coeff_fptBoldZeroSeries]
  have hF0p : 0 < fptBoldZero μ z := fptBoldZero_eq_tsum μ z ▸ lt_of_lt_of_le one_pos (by
    simpa using hsF0.le_tsum 0 fun n _ ↦
      mul_nonneg (fptBoldCoeff_nonneg μ n 0) (pow_nonneg hz.1.le n))
  let h : ℝ → ℝ := fun y ↦ 2 * z * pgfVal μ y * fptBoldSeries μ z y - y
  have hI1 : Icc 0 r₀ ⊆ Ioo (-1) 1 := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hanF := analyticOnNhd_fptBoldSeries_right (μ := μ) hza
  have hhc : ContinuousOn h (Icc 0 r₀) := by
    have := (hkern.hasSecondDerivSeriesAt.continuousOn_pgfVal hkern.pos.le).mono
      (Icc_subset_Icc_right hr₀T.le); have := hanF.continuousOn.mono hI1; fun_prop
  have hh0 : 0 < h 0 := by
    simp only [h, pgfVal_zero, fptBoldSeries_zero μ z hsF0, sub_zero]
    have := hz.1; have := hkern.mu_zero_pos; positivity
  have hhr : h r₀ < 0 := by
    let g := hasSum_geometric_two; have hs2 := g.mul_left 2
    have hfl : ∀ p : ℕ, 0 ≤ fptFluxSeries μ z p * r₀ ^ p ∧
        fptFluxSeries μ z p * r₀ ^ p ≤ 2 * (1 / 2 : ℝ) ^ p := fun p ↦ by
      have hbd : ∀ n : ℕ, fptBoldCoeff μ n p * z ^ n ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
        rw [show (1 / 2 : ℝ) ^ n = (4 : ℝ) ^ n * (1 / 8 : ℝ) ^ n by rw [← mul_pow]; norm_num]
        exact mul_le_mul (((summable_fptBoldCoeff μ n).le_tsum p fun _ _ ↦
          fptBoldCoeff_nonneg _ _ _).trans (tsum_fptBoldCoeff_le_four_pow μ n))
          (pow_le_pow_left₀ hz.1.le hz8.le n) (pow_nonneg hz.1.le n) (by positivity)
      exact ⟨mul_nonneg (fptFluxSeries_def μ z p ▸ tsum_nonneg fun n ↦ mul_nonneg
        (fptBoldCoeff_nonneg _ _ _) (pow_nonneg hz.1.le n)) (pow_nonneg hr₀.le p), mul_le_mul
        (fptFluxSeries_def μ z p ▸ ((g.summable.of_nonneg_of_le (fun n ↦ mul_nonneg
        (fptBoldCoeff_nonneg _ _ _) (pow_nonneg hz.1.le n)) hbd).tsum_le_tsum hbd g.summable).trans
        g.tsum_eq.le) (pow_le_pow_left₀ hr₀.le hr₀h p) (pow_nonneg hr₀.le p) zero_le_two⟩
    have hF4 : fptBoldSeries μ z r₀ ≤ 4 := by
      rw [fptBoldSeries_eq_tsum_fptFluxSeries hza (by rw [abs_of_pos hr₀]; linarith)]
      exact ((hs2.summable.of_nonneg_of_le (fun p ↦ (hfl p).1) fun p ↦ (hfl p).2).tsum_le_tsum
        (fun p ↦ (hfl p).2) hs2.summable).trans (by norm_num [hs2.tsum_eq])
    have hzG := (lt_div_iff₀ (by positivity : 0 < 9 * pgfVal μ r₀)).mp hzr
    have hm := mul_le_mul_of_nonneg_left hF4 (by have := hz.1; positivity : 0 ≤ 2 * z * pgfVal μ r₀)
    simp only [h]; linarith
  obtain ⟨y₁, hyI, hhy₁⟩ := intermediate_value_Icc' hr₀.le hhc ⟨hhr.le, hh0.le⟩
  have hy₁p := lt_of_le_of_ne hyI.1 fun h0 ↦ by rw [← h0] at hhy₁; linarith
  have hy₁r := lt_of_le_of_ne hyI.2 fun hr ↦ by rw [hr] at hhy₁; linarith
  have hy₁1 := hI1 hyI; let F₁ := fptBoldSeries μ z y₁; let G₁ := pgfVal μ y₁
  let G₁' := pgfDerivVal μ y₁; have h2zGF : 2 * z * G₁ * F₁ = y₁ := by dsimp [h] at hhy₁; linarith
  let Q : ℝ → ℝ := fun y ↦ y + (fptBoldSeries μ z y) ^ 2 * z * pgfVal μ y - y * fptBoldSeries μ z y
    - (fptBoldZero μ z) ^ 2 * z * μ.real {0}
  have hdQ0 : HasDerivAt Q 0 y₁ := (hasDerivAt_const y₁ (0 : ℝ)).congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds hy₁1] with y hy using tutte_eq hza (abs_lt.mpr hy).le
  have hdF := (hanF y₁ hy₁1).differentiableAt.hasDerivAt; have hdG := hasDerivAt_pgfVal hkern.pos
    hkern.le_radius ⟨by linarith [hkern.pos], hy₁r.trans hr₀T⟩; have hdQ := (((hasDerivAt_id'
    y₁).fun_add (((hdF.fun_pow 2).mul_const z).fun_mul hdG)).fun_sub ((hasDerivAt_id' y₁).fun_mul
    hdF)).fun_sub (hasDerivAt_const y₁ ((fptBoldZero μ z) ^ 2 * z * μ.real {0}))
  have hsys2 : F₁ = 1 + z * G₁' * F₁ ^ 2 := by
    have hu := hdQ.unique hdQ0; simp only [Nat.cast_ofNat] at hu
    linear_combination deriv (fptBoldSeries μ z) y₁ * h2zGF - hu
  have hyT : y₁ ∈ Icc 0 T := ⟨hy₁p.le, (hy₁r.trans hr₀T).le⟩; have hGy := hkern.pgfVal_pos hyT
  have hv_pos := hkern.two_pgfVal_sub_mul_deriv_pos hyT
  have hQy := tutte_eq (μ := μ) hza (abs_lt.mpr hy₁1).le
  have hz_psi : z = lagrangePsi μ y₁ := by
    have h4 : 4 * z * G₁ ^ 2 = y₁ * (2 * G₁ - y₁ * G₁') := by
      linear_combination -4 * z * G₁ ^ 2 * hsys2 + (2 * G₁ - G₁' * (2 * z * G₁ * F₁ + y₁)) * h2zGF
    rw [lagrangePsi_def, eq_div_iff (by positivity : 4 * G₁ ^ 2 ≠ 0)]; linarith
  have hm1 : 4 * z * G₁ * (μ.real {0} * z * (fptBoldZero μ z) ^ 2) = y₁ * (4 * z * G₁ - y₁) := by
    dsimp only [F₁, G₁] at h2zGF ⊢; linear_combination
      (2 * z * pgfVal μ y₁ * fptBoldSeries μ z y₁ - y₁) * h2zGF - 4 * z * pgfVal μ y₁ * hQy
  have hm2 :
      4 * z * G₁ * (μ.real {0} * z * (fptZeroFormula μ y₁) ^ 2) = y₁ * (4 * z * G₁ - y₁) := by
    rw [hz_psi, mu0_mul_lagrangePsi_mul_fptZeroFormula_sq hkern hyT, lagrangePsi_def,
      subcritParam_def]; dsimp only [G₁]; field_simp [hGy.ne', hv_pos.ne']; ring
  have hcp := mul_pos (mul_pos (by have := hz.1; positivity : 0 < 4 * z ^ 2) hGy) hkern.mu_zero_pos
  rw [show kernelY μ T z = y₁ by rw [hz_psi, kernelY_lagrangePsi hkern hyT]]
  exact (sq_eq_sq₀ hF0p.le (by rw [fptZeroFormula_def]; positivity)).mp
    (mul_left_cancel₀ hcp.ne' (by linarith))
private lemma critRadius_le_radius_and_eqOn (hkern : HasSubcriticalKernel μ T) : ENNReal.ofReal
    (critRadius μ T) ≤ (fptBoldZeroSeries μ).radius ∧ ∀ z ∈ Ico 0 (critRadius μ T), fptBoldZero μ z
    = fptZeroFormula μ (kernelY μ T z) := by
  have hxcp := critRadius_pos hkern; let φ : ℝ → ℝ := fun z ↦ fptZeroFormula μ (kernelY μ T z); have
    hanφ := analyticOnNhd_fptZero_kernelY hkern; obtain ⟨δ, hδp, _, hδe⟩ := fptBoldZero_eq_near_zero
    hkern
  have heq_on : ∀ R : ℝ, 0 < R → R ≤ critRadius μ T →
      ENNReal.ofReal R ≤ (fptBoldZeroSeries μ).radius →
      EqOn (fptBoldZero μ) φ (Ioo 0 R) := fun R hR hRl hRr ↦ by
    have hanF : AnalyticOnNhd ℝ (fptBoldZero μ) (Ioo 0 R) := funext (fptBoldZero_def μ) ▸
      (analyticOnNhd_evalAt_Ioo hR hRr).mono fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩; let x₀ := min (δ
      / 2) (R / 2); have hx₀ : x₀ ∈ Ioo 0 (min δ R) := ⟨lt_min (half_pos hδp) (half_pos hR), lt_min
      ((min_le_left _ _).trans_lt (half_lt_self hδp)) ((min_le_right _ _).trans_lt (half_lt_self
      hR))⟩; refine hanF.eqOn_of_preconnected_of_eventuallyEq (hanφ.mono fun z hz ↦ ⟨hz.1.le,
      hz.2.trans_le hRl⟩) isPreconnected_Ioo ⟨hx₀.1, hx₀.2.trans_le (min_le_right _ _)⟩ ?_;
      filter_upwards [isOpen_Ioo.mem_nhds hx₀] with z hz using hδe z ⟨hz.1, hz.2.trans_le
      (min_le_left _ _)⟩
  have hrad : ENNReal.ofReal (critRadius μ T) ≤ (fptBoldZeroSeries μ).radius := by
    by_contra! hlt; have hrnt := ne_top_of_lt hlt; have hrp0 := (ENNReal.ofReal_pos.mpr
      (by norm_num)).trans_le (quarter_le_radius_fptBoldZeroSeries μ)
    let r := (fptBoldZeroSeries μ).radius.toReal; have hrp := ENNReal.toReal_pos hrp0.ne' hrnt
    have hrl := ENNReal.toReal_lt_of_lt_ofReal hlt; have hre := (ENNReal.ofReal_toReal hrnt).symm
    obtain ⟨g, hga, hge⟩ := exists_complex_analyticAt (hanφ r ⟨hrp.le, hrl⟩)
    refine PowerSeries.not_exists_analyticAt_radius_of_hasNonnegCoeffs hrp hre ⟨g, hga, fun z hz ↦
      ?_⟩; have hze := heq_on r hrp hrl.le hre.ge hz; dsimp only [φ] at hze
    rw [hge z, ← hze, fptBoldZero_def, ← PowerSeries.evalAt_complex_ofReal]
  refine ⟨hrad, fun z hz ↦ hz.1.eq_or_lt.elim (fun h0 ↦ ?_) fun hp ↦ heq_on _ hxcp le_rfl hrad ⟨hp,
    hz.2⟩⟩; subst h0; simp only [fptBoldZero_zero, kernelY_zero hkern, fptZeroFormula_def,
    pgfVal_zero, zero_mul, sub_zero]; have hμ0 := hkern.mu_zero_pos
  field_simp [hμ0.ne', (Real.sqrt_pos.mpr hμ0).ne']
/-- Summability of `𝐅_0(x) = ∑_{n ≥ 0} 𝐜_{n, 0} x^n` on `[0, critRadius μ T]`. -/
theorem summable_fptBoldZero_of_le_critRadius (hkern : HasSubcriticalKernel μ T) (hx : x ∈ Icc 0
    (critRadius μ T)) : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n := by
  have hxcp := critRadius_pos hkern; obtain ⟨hrad, heq⟩ := critRadius_le_radius_and_eqOn hkern
  have hsxc : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * (critRadius μ T) ^ n := by
    refine summable_of_sum_range_le (c := fptZeroFormula μ (kernelY μ T (critRadius μ T))) (fun n ↦
      mul_nonneg (fptBoldCoeff_nonneg μ n 0) (pow_nonneg hxcp.le n)) fun N ↦ ?_
    have hcs : Continuous fun z ↦ ∑ n ∈ Finset.range N, fptBoldCoeff μ n 0 * z ^ n := by fun_prop
    refine le_of_tendsto_of_tendsto ((hcs.tendsto (critRadius μ T)).mono_left nhdsWithin_le_nhds)
      (tendsto_nhdsLT_of_continuousOn hxcp (continuousOn_fptZero_kernelY hkern)) ?_
    filter_upwards [Ioo_mem_nhdsLT hxcp] with z hz
    rw [← heq z ⟨hz.1.le, hz.2⟩, fptBoldZero_eq_tsum]
    have hsz : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * z ^ n :=
      ((onOpenDisc_of_le_radius hrad).summable_coeff_mul_pow
        (by rw [Real.norm_eq_abs, abs_of_pos hz.1]; exact hz.2)).congr fun n ↦ by
          rw [coeff_fptBoldZeroSeries]
    exact hsz.sum_le_tsum (Finset.range N) fun n _ ↦
      mul_nonneg (fptBoldCoeff_nonneg μ n 0) (pow_nonneg hz.1.le n)
  exact hsxc.of_nonneg_of_le (fun n ↦ mul_nonneg (fptBoldCoeff_nonneg μ n 0) (pow_nonneg hx.1 n))
    fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) (fptBoldCoeff_nonneg μ n 0)
/-- Explicit formula `𝐅_0(x) = fptZeroFormula μ (kernelY μ T x)` on `[0, critRadius μ T]`. -/
theorem fptBoldZero_eq_fptZeroFormula (hkern : HasSubcriticalKernel μ T) (hx : x ∈ Icc 0 (critRadius
    μ T)) : fptBoldZero μ x = fptZeroFormula μ (kernelY μ T x) := by
  obtain ⟨_, heq⟩ := critRadius_le_radius_and_eqOn hkern; rcases hx.2.eq_or_lt with rfl | hlt; swap
  · exact heq x ⟨hx.1, hlt⟩
  have hxcp := critRadius_pos hkern
  have hsxc : Summable fun n ↦ PowerSeries.coeff n (fptBoldZeroSeries μ) * (critRadius μ T) ^ n :=
    by simpa using summable_fptBoldZero_of_le_critRadius hkern ⟨hxcp.le, le_rfl⟩
  refine tendsto_nhds_unique ((tendsto_nhdsLT_of_continuousOn hxcp (funext (fptBoldZero_def μ) ▸
    continuousOn_evalAt_Icc hsxc)).congr' ?_) (tendsto_nhdsLT_of_continuousOn hxcp
    (continuousOn_fptZero_kernelY hkern)); filter_upwards [Ioo_mem_nhdsLT hxcp] with z hz using heq
    z ⟨hz.1.le, hz.2⟩
/-- First-derivative formula for `𝐅_0(x)` on `(0, critRadius μ T)` with the `√(μ({0}))` factor. -/
theorem hasDerivAt_fptBoldZero (hkern : HasSubcriticalKernel μ T) (hx : x ∈ Ioo 0 (critRadius μ T))
    : HasDerivAt (fptBoldZero μ) (4 * (pgfVal μ (kernelY μ T x)) ^ 3 * pgfDerivVal μ (kernelY μ T x)
    / (Real.sqrt (μ.real {0}) * Real.sqrt (pgfVal μ (kernelY μ T x) - kernelY μ T x * pgfDerivVal μ
    (kernelY μ T x)) * (2 * pgfVal μ (kernelY μ T x) - kernelY μ T x * pgfDerivVal μ (kernelY μ T
    x)) ^ 2)) x := by
  have hev : fptBoldZero μ =ᶠ[𝓝 x] fun z ↦ fptZeroFormula μ (kernelY μ T z) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using
      fptBoldZero_eq_fptZeroFormula hkern ⟨hz.1.le, hz.2.le⟩
  have hdY := hasDerivAt_kernelY hkern ⟨hx.1.le, hx.2⟩; have hyc :=
    kernelY_mem_Icc hkern ⟨hx.1.le, hx.2.le⟩; have hyl := kernelY_lt_of_lt hkern ⟨hx.1.le, hx.2⟩;
    set y := kernelY μ T x; have hyI : y ∈ Ioo (-T) T := ⟨by linarith [hyc.1, hkern.pos], hyl⟩; have
    hdG := hasDerivAt_pgfVal hkern.pos hkern.le_radius hyI; have hdG' := hasDerivAt_pgfDerivVal
    hkern.pos hkern.le_radius hyI; have hup := hkern.pgfVal_sub_mul_deriv_pos hyc; have hvp :=
    hkern.two_pgfVal_sub_mul_deriv_pos hyc; have hSy := hkern.starDisc_pos ⟨hyc.1, hyl⟩; have hc0 :=
    Real.sqrt_pos.mpr hkern.mu_zero_pos; have hdf := ((hdG.const_mul 2).fun_mul ((hdG.fun_sub
    ((hasDerivAt_id' y).fun_mul hdG')).sqrt hup.ne')).fun_div (((hdG.const_mul 2).fun_sub
    ((hasDerivAt_id' y).fun_mul hdG')).mul_const (Real.sqrt (μ.real {0}))) (mul_pos hvp hc0).ne';
    rw [← funext (fptZeroFormula_def μ)] at hdf; refine ((hdf.comp x hdY).congr_of_eventuallyEq
    hev).congr_deriv ?_; generalize hs : Real.sqrt (pgfVal μ y - y * pgfDerivVal μ y) = s; have hsp
    := hs ▸ Real.sqrt_pos.mpr hup
  have hss : s ^ 2 = pgfVal μ y - y * pgfDerivVal μ y := by rw [← hs, Real.sq_sqrt hup.le]
  field_simp [hc0.ne', hsp.ne', hvp.ne', hSy.ne']; rw [hss, starDisc_def]; ring
/-- Left-hand divergence `𝐅_0''(x) → +∞` as `x → x_c⁻` under `HasCriticalTime μ tc`. -/
theorem tendsto_iteratedDeriv_two_fptBoldZero_atTop (hstar : HasCriticalTime μ tc) : Tendsto
    (iteratedDeriv 2 (fptBoldZero μ)) (𝓝[<] (critRadius μ tc)) atTop := by
  have hkern := hstar.hasSubcriticalKernel; have hxcp := critRadius_pos hkern; let G := pgfVal μ;
    let G' := pgfDerivVal μ; let G'' := pgfSecondDerivVal μ; let u : ℝ → ℝ := fun y ↦ G y - y * G'
    y; let v : ℝ → ℝ := fun y ↦ 2 * G y - y * G' y; let c₀ := Real.sqrt (μ.real {0}); have hc₀ :=
    Real.sqrt_pos.mpr hstar.mu_zero_pos; let M : ℝ → ℝ := fun y ↦ 2 * u y * v y * (3 * (G' y) ^ 2 +
    G y * G'' y) - G y * G' y * (-y * G'' y * v y + 4 * u y * (G' y - y * G'' y)); let Φ' : ℝ → ℝ :=
    fun y ↦ 2 * (G y) ^ 2 * M y / (c₀ * u y * Real.sqrt (u y) * (v y) ^ 3)
  have hit : ∀ z ∈ Ioo 0 (critRadius μ tc),
      iteratedDeriv 2 (fptBoldZero μ) z = Φ' (kernelY μ tc z) * deriv (kernelY μ tc) z := by
    intro z hz; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fptBoldZero μ) =ᶠ[𝓝 z] fun w ↦ fptFirstDerivParam μ (kernelY μ tc w) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      exact (hasDerivAt_fptBoldZero hkern hw).deriv
    let y := kernelY μ tc z; have hyc := kernelY_mem_Icc hkern ⟨hz.1.le, hz.2.le⟩
    have hyI : y ∈ Ioo (-tc) tc := ⟨by linarith [hyc.1, hstar.pos], kernelY_lt_of_lt hkern
      ⟨hz.1.le, hz.2⟩⟩; have hdG := hasDerivAt_pgfVal hstar.pos hstar.le_radius hyI; have hdG' :=
      hasDerivAt_pgfDerivVal hstar.pos hstar.le_radius hyI; have hup :=
      hstar.pgfVal_sub_mul_deriv_pos hyc; have hsup := Real.sqrt_pos.mpr hup; have hvp :=
      hstar.two_pgfVal_sub_mul_deriv_pos hyc; have hdu : HasDerivAt u (-y * G'' y) y := (hdG.fun_sub
      ((hasDerivAt_id' y).fun_mul hdG')).congr_deriv (by ring); have hdv : HasDerivAt v (G' y - y *
      G'' y) y := ((hdG.const_mul 2).fun_sub ((hasDerivAt_id' y).fun_mul hdG')).congr_deriv (by
      ring)
    have hdp : HasDerivAt (fptFirstDerivParam μ) (Φ' y) y := by
      rw [show fptFirstDerivParam μ = fun w ↦ 4 * (G w) ^ 3 * G' w / (c₀ * Real.sqrt (u w) * (v w) ^
        2) from rfl]; refine ((((hdG.fun_pow 3).const_mul 4).fun_mul hdG').fun_div (((hdu.sqrt
        hup.ne').const_mul c₀).fun_mul (hdv.fun_pow 2)) (by positivity)).congr_deriv ?_; dsimp
        only [Φ', M, u, v, G, G', G''] at hup hsup hvp ⊢; generalize hs : Real.sqrt (pgfVal μ y - y
        * pgfDerivVal μ y) = s at hsup ⊢
      have hss : s ^ 2 = pgfVal μ y - y * pgfDerivVal μ y := by rw [← hs, Real.sq_sqrt hup.le]
      field_simp [hc₀.ne', hup.ne', hsup.ne', hvp.ne']; rw [hss]; field_simp [(by linarith [hup] :
        pgfVal μ y - pgfDerivVal μ y * y ≠ 0), (by linarith [hvp] : pgfVal μ y * 2 - pgfDerivVal μ y
        * y ≠ 0)]; ring
    exact ((hdp.comp z (hasDerivAt_kernelY hkern ⟨hz.1.le,
      hz.2⟩).differentiableAt.hasDerivAt).congr_of_eventuallyEq hev).deriv
  have := hstar.hasSecondDerivSeriesAt.continuousOn_pgfVal hstar.pos.le; have :=
    hstar.hasSecondDerivSeriesAt.continuousOn_pgfDerivVal hstar.pos.le; have :=
    hstar.hasSecondDerivSeriesAt.continuousOn_pgfSecondDerivVal
  have hcΦ' : ContinuousOn Φ' (Icc 0 tc) := ContinuousOn.div (by fun_prop) (by fun_prop)
    fun y hy ↦ by
      have hu := hstar.pgfVal_sub_mul_deriv_pos hy; have := Real.sqrt_pos.mpr hu; have :=
        hstar.two_pgfVal_sub_mul_deriv_pos hy; positivity
  have hMtc : tc ^ 2 * M tc = 2 * u tc * G tc * (v tc) ^ 2 := by
    have hp : tc ^ 2 * M tc = 2 * u tc * G tc * (v tc) ^ 2 -
        (2 * u tc * v tc + tc * G' tc * (v tc + 4 * u tc)) * starDisc μ tc := by
      simp only [M, u, v, G, G', G'', starDisc_def]; ring
    rw [hp, hstar.starDisc_eq_zero, mul_zero, sub_zero]
  have hΦp : 0 < Φ' tc := by
    have hm : tc ∈ Icc 0 tc := ⟨hstar.pos.le, le_rfl⟩; have := hstar.pgfVal_pos hm
    have hu0 := hstar.pgfVal_sub_mul_deriv_pos hm; have := Real.sqrt_pos.mpr hu0
    have := hstar.two_pgfVal_sub_mul_deriv_pos hm
    have hMp : 0 < M tc := by
      nlinarith [sq_pos_of_pos hstar.pos, show 0 < 2 * u tc * G tc * (v tc) ^ 2 by positivity]
    simp only [Φ']; positivity
  refine (((tendsto_nhdsLT_of_continuousOn hstar.pos hcΦ').comp
    (tendsto_kernelY_nhdsLT hkern)).pos_mul_atTop hΦp (tendsto_deriv_kernelY_atTop hstar)).congr'
    ?_; filter_upwards [Ioo_mem_nhdsLT hxcp] with z hz using (hit z hz).symm
/-- Exact radius `(fptBoldZeroSeries μ).radius = ENNReal.ofReal (critRadius μ tc)` under `(⋆)`. -/
theorem radius_fptBoldZeroSeries_eq_critRadius (hstar : HasCriticalTime μ tc) : (fptBoldZeroSeries
    μ).radius = ENNReal.ofReal (critRadius μ tc) := by
  have hkern := hstar.hasSubcriticalKernel; have hxcp := critRadius_pos hkern; refine le_antisymm ?_
    (critRadius_le_radius_and_eqOn hkern).1; by_contra! hgt; obtain ⟨R, hltR, hRr⟩ :=
    exists_gt_ofReal_le_radius hxcp.le hgt; have han : AnalyticOnNhd ℝ (fptBoldZero μ) (Ioo (-R) R)
    := funext (fptBoldZero_def μ) ▸ analyticOnNhd_evalAt_Ioo (hxcp.trans hltR) hRr; have han2 :=
    han.iterated_deriv 2 (critRadius μ tc) ⟨by linarith, hltR⟩; rw [show deriv^[2] (fptBoldZero μ) =
    iteratedDeriv 2 (fptBoldZero μ) by ext z; simp [iteratedDeriv_succ, iteratedDeriv_zero]]
    at han2; exact not_tendsto_atTop_of_tendsto_nhds (han2.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (tendsto_iteratedDeriv_two_fptBoldZero_atTop hstar)
end FptEnumeration
/-- Non-vacuity and counterexample to the omitted `√(G(0))` factor in the printed `𝐅'_0(x)` formula
for `μ = (4/9) δ_0 + (5/9) δ_2` on `(0, x_c)`. -/
theorem deriv_fptBoldZero_counterexample : ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (tc x :
    ℝ), 0 < μ.real {0} ∧ μ.real {0} + μ.real {1} < 1 ∧ HasCriticalTime μ tc ∧ x ∈ Ioo 0 (critRadius
    μ tc) ∧ deriv (fptBoldZero μ) x ≠ 4 * (pgfVal μ (kernelY μ tc x)) ^ 3 * pgfDerivVal μ (kernelY μ
    tc x) / (Real.sqrt (pgfVal μ (kernelY μ tc x) - kernelY μ tc x * pgfDerivVal μ (kernelY μ tc x))
    * (2 * pgfVal μ (kernelY μ tc x) - kernelY μ tc x * pgfDerivVal μ (kernelY μ tc x)) ^ 2) := by
  let μ : Measure ℕ := ENNReal.ofReal (4 / 9 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (5 / 9 : ℝ) •
    Measure.dirac 2
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have h0 : μ.real {0} = 4 / 9 := by simp [μ, measureReal_def]; norm_num
  have h1 : μ.real {1} = 0 := by simp [μ, measureReal_def]
  have h2 : μ.real {2} = 5 / 9 := by simp [μ, measureReal_def]; norm_num
  have hrad : (pgfSeries μ).radius = ⊤ := ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
    simpa only [ENNReal.ofReal_coe_nnreal] using ofReal_le_radius_of_summable r.coe_nonneg
      (summable_of_ne_finset_zero (s := {0, 2}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [coeff_pgfSeries, μ, measureReal_def, hk.1, hk.2])
  obtain ⟨tc, htc⟩ := exists_hasCriticalTime_of_radius_eq_top (μ := μ) (by linarith) (by linarith)
    hrad; have hk := htc.hasSubcriticalKernel; have hxcp := critRadius_pos hk; let x₀ := critRadius
    μ tc / 2; have hx₀ : x₀ ∈ Ioo 0 (critRadius μ tc) := ⟨half_pos hxcp, half_lt_self hxcp⟩; refine
    ⟨μ, hprob, tc, x₀, by linarith, by linarith, htc, hx₀, fun heq ↦ ?_⟩; set y₀ := kernelY μ tc x₀;
    have hyc := kernelY_mem_Icc hk ⟨hx₀.1.le, hx₀.2.le⟩; have hy₀p := kernelY_zero hk ▸
    strictMonoOn_kernelY hk ⟨le_rfl, hxcp.le⟩ ⟨hx₀.1.le, hx₀.2.le⟩ hx₀.1; have hGp := htc.pgfVal_pos
    hyc; have hup := Real.sqrt_pos.mpr (htc.pgfVal_sub_mul_deriv_pos hyc); have hvp :=
    htc.two_pgfVal_sub_mul_deriv_pos hyc
  have hG'p : 0 < pgfDerivVal μ y₀ := by
    have hs : Summable fun k : ℕ ↦ μ.real {k + 1} * ((k : ℝ) + 1) * y₀ ^ k :=
      ((htc.hasSecondDerivSeriesAt.mono hyc.1 hyc.2).summable_pgfDerivSeries hyc.1).congr
        fun k ↦ by rw [coeff_pgfDerivSeries]
    have hle := hs.le_tsum 1 fun k _ ↦ mul_nonneg (mul_nonneg measureReal_nonneg (by positivity))
      (pow_nonneg hyc.1 k)
    rw [pgfDerivVal_eq_tsum]; norm_num [h2] at hle; linarith
  have hD := (hasDerivAt_fptBoldZero hk hx₀).deriv
  have hc₀ : 0 < Real.sqrt (μ.real {0}) := Real.sqrt_pos.mpr (by linarith)
  have hp : 0 < deriv (fptBoldZero μ) x₀ := by rw [hD]; positivity
  rw [show Real.sqrt (μ.real {0}) = 2 / 3 by rw [h0, show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]] at hD; simp only [div_eq_mul_inv, mul_inv] at hD heq
  norm_num at hD; have h0D : -deriv (fptBoldZero μ) x₀ = 0 := by linear_combination 2 * hD - 3 * heq
  linarith
end Papers.arxiv_2205_15932
