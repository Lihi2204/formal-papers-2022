module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyadarshi Mukherjee, Constantinos Psomas,
   Ioannis Krikidis, "On the Level Crossing Rate of Fluid Antenna Systems", arXiv:2205.01711
   (v1), https://arxiv.org/abs/2205.01711. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01711.TwoPortLCR
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.LogConcave
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Two-Port LCR Structural Unimodality, Normalized LCR, and Section IV Parameter Regimes

Formalizes the post-Corollary-3 structural analysis of the two-port fluid antenna system level
crossing rate—establishing both the unimodal/monotone factorization and the full strict
log-concavity and unique-mode strict unimodality of $L(x_{\mathrm{th}})$ itself via the
Prékopa–Leindler inequality—together with the normalized LCR $L(x_{\mathrm{th}}) / f_D$ and
concrete intended-domain non-vacuity witnesses for the Section IV parameter regimes
($N \in \{2, 3, 4\}$, $W \in \{0.1, 0.2, 0.3\}$, $\sigma = 1$) of Priyadarshi Mukherjee,
Constantinos Psomas, and Ioannis Krikidis, *On the Level Crossing Rate of Fluid Antenna Systems*
(`arXiv:2205.01711v1`).

## Main declarations

* `Papers.arxiv_2205_01711.twoPortUnimodalFactor`,
  `Papers.arxiv_2205_01711.twoPortIncreasingSeriesFactor`,
  `Papers.arxiv_2205_01711.twoPortFASLCRSeries_eq_mul_factors`,
  `Papers.arxiv_2205_01711.strictMonoOn_twoPortUnimodalFactor`,
  `Papers.arxiv_2205_01711.strictAntiOn_twoPortUnimodalFactor`,
  `Papers.arxiv_2205_01711.twoPortUnimodalFactor_le_at_mode`,
  `Papers.arxiv_2205_01711.monotoneOn_twoPortIncreasingSeriesFactor`,
  `Papers.arxiv_2205_01711.strictMonoOn_twoPortIncreasingSeriesFactor`: factorization of the
  two-port LCR into a strictly unimodal Rayleigh-like factor and a strictly increasing
  lower-incomplete-gamma series.
* `Papers.arxiv_2205_01711.continuousOn_twoPortFASLCRSeries`,
  `Papers.arxiv_2205_01711.tendsto_twoPortFASLCRSeries_atTop`,
  `Papers.arxiv_2205_01711.strictConcaveOn_log_twoPortFASLCRSeries`,
  `Papers.arxiv_2205_01711.existsUnique_mode_twoPortFASLCRSeries`: continuity, vanishing at
  $0$ and $\infty$, strict log-concavity on $(0, \infty)$ via Prékopa–Leindler, and unique-mode
  strict unimodality of `twoPortFASLCRSeries` itself.
* `Papers.arxiv_2205_01711.fasNormalizedLCR`,
  `Papers.arxiv_2205_01711.twoPortNormalizedLCR`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRateClosedForm_div_fD_eq_fasNormalizedLCR`,
  `Papers.arxiv_2205_01711.twoPortFASLCRSeries_div_fD_eq_twoPortNormalizedLCR`,
  `Papers.arxiv_2205_01711.twoPortNormalizedLCR_pos`,
  `Papers.arxiv_2205_01711.sectionIV_fasClosedForm_witness`,
  `Papers.arxiv_2205_01711.sectionIV_twoPortNormalizedLCR_witness`: Section IV normalized LCR
  and intended-domain witnesses for $N \in \{2, 3, 4\}$, $W \in \{0.1, 0.2, 0.3\}$, $\sigma = 1$.

## Source correspondence

* `Draft_SPAWC22.tex` (`arXiv:2205.01711v1`):
  - Section III, post-Corollary-3 structural remarks (lines 157–158): `twoPortUnimodalFactor`,
    `twoPortIncreasingSeriesFactor`, `twoPortFASLCRSeries_eq_mul_factors`,
    `strictMonoOn_twoPortUnimodalFactor`, `strictAntiOn_twoPortUnimodalFactor`,
    `twoPortUnimodalFactor_le_at_mode`, `strictMonoOn_twoPortIncreasingSeriesFactor`,
    `strictConcaveOn_log_twoPortFASLCRSeries`, `existsUnique_mode_twoPortFASLCRSeries`.
  - Section IV (*Numerical Results*, lines 166–170): `fasNormalizedLCR`, `twoPortNormalizedLCR`,
    `twoPortFASLCRSeries_div_fD_eq_twoPortNormalizedLCR`, `twoPortNormalizedLCR_pos`,
    `sectionIV_fasClosedForm_witness`, `sectionIV_twoPortNormalizedLCR_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2205_01711

/-! ### Unimodal and monotonically increasing factorization of the two-port LCR -/

/-- The unimodal Rayleigh-like envelope prefactor in the two-port LCR series expansion. -/
def twoPortUnimodalFactor (σ fD μ xth : ℝ) : ℝ :=
  2 * √(2 * π) * fD * xth / (σ ^ 3 * (1 - μ ^ 2)) *
    Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2)))

/-- Unfolds `twoPortUnimodalFactor`. -/
theorem twoPortUnimodalFactor_def (σ fD μ xth : ℝ) :
    twoPortUnimodalFactor σ fD μ xth =
      2 * √(2 * π) * fD * xth / (σ ^ 3 * (1 - μ ^ 2)) *
        Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) := by rfl

/-- The monotonically increasing infinite series factor in the two-port LCR expansion. -/
def twoPortIncreasingSeriesFactor (σ μ xth : ℝ) : ℝ :=
  ∑' k : ℕ, twoPortFASLCRTerm σ μ xth k

/-- Unfolds `twoPortIncreasingSeriesFactor`. -/
theorem twoPortIncreasingSeriesFactor_def (σ μ xth : ℝ) :
    twoPortIncreasingSeriesFactor σ μ xth = ∑' k : ℕ, twoPortFASLCRTerm σ μ xth k := by rfl

/-- The two-port FAS LCR factors as the product of `twoPortUnimodalFactor` and
`twoPortIncreasingSeriesFactor`. -/
theorem twoPortFASLCRSeries_eq_mul_factors (σ fD μ xth : ℝ) :
    twoPortFASLCRSeries σ fD μ xth =
      twoPortUnimodalFactor σ fD μ xth * twoPortIncreasingSeriesFactor σ μ xth := by
  rw [twoPortFASLCRSeries_def, twoPortUnimodalFactor_def, twoPortIncreasingSeriesFactor_def]

/-- Each series term `twoPortFASLCRTerm σ μ · k` is monotone increasing in $x_{\mathrm{th}}$ on
$[0, \infty)$ when $\sigma > 0$ and $\mu^2 < 1$. -/
theorem monotoneOn_twoPortFASLCRTerm {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (k : ℕ) :
    MonotoneOn (fun xth ↦ twoPortFASLCRTerm σ μ xth k) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [twoPortFASLCRTerm_def, twoPortFASLCRTerm_def]
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  have hden : 0 < (k.factorial : ℝ) ^ 2 * A ^ ((k : ℤ) - 1) := by positivity
  have hpow : (μ * x) ^ (2 * k) ≤ (μ * y) ^ (2 * k) := by
    rw [pow_mul, pow_mul]; refine pow_le_pow_left₀ (sq_nonneg _) ?_ k
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (sq_nonneg μ)
  have hgamma :
      TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (x ^ 2 / A) ≤
        TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (y ^ 2 / A) :=
    TauCeti.lowerIncompleteGamma_monotone ((k : ℝ) + 1)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy 2) hA.le)
  have hnum_x : 0 ≤ (μ * x) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hnum_y : 0 ≤ (μ * y) ^ (2 * k) := hnum_x.trans hpow
  have hgamma_nonneg := TauCeti.lowerIncompleteGamma_nonneg ((k : ℝ) + 1) (x ^ 2 / A)
  exact mul_le_mul (div_le_div_of_nonneg_right hpow hden.le) hgamma hgamma_nonneg
    (div_nonneg hnum_y hden.le)

/-- For $\sigma > 0$ and $\mu^2 < 1$, the $k = 0$ term `twoPortFASLCRTerm σ μ · 0` is strictly
increasing on $[0, \infty)$. -/
theorem strictMonoOn_twoPortFASLCRTerm_zero {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1) :
    StrictMonoOn (fun xth ↦ twoPortFASLCRTerm σ μ xth 0) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [twoPortFASLCRTerm_def, twoPortFASLCRTerm_def]
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  have hsq : x ^ 2 / A < y ^ 2 / A := by
    have hx' : 0 ≤ x := hx
    have hxy2 : x ^ 2 < y ^ 2 := by nlinarith
    exact div_lt_div_of_pos_right hxy2 hA
  have hgx : TauCeti.lowerIncompleteGamma (((0 : ℕ) : ℝ) + 1) (x ^ 2 / A) =
      1 - Real.exp (-(x ^ 2 / A)) := by
    rw [Nat.cast_zero, zero_add, TauCeti.lowerIncompleteGamma_one (div_nonneg (sq_nonneg x) hA.le)]
  have hgy : TauCeti.lowerIncompleteGamma (((0 : ℕ) : ℝ) + 1) (y ^ 2 / A) =
      1 - Real.exp (-(y ^ 2 / A)) := by
    rw [Nat.cast_zero, zero_add, TauCeti.lowerIncompleteGamma_one (div_nonneg (sq_nonneg y) hA.le)]
  rw [hgx, hgy]
  have hden : (0 : ℝ) < ((0 : ℕ).factorial : ℝ) ^ 2 * A ^ ((0 : ℤ) - 1) := by positivity
  have hnum : ((μ * x) ^ (2 * 0) : ℝ) = 1 := by simp
  have hnum' : ((μ * y) ^ (2 * 0) : ℝ) = 1 := by simp
  rw [hnum, hnum']
  have hexp : Real.exp (-(y ^ 2 / A)) < Real.exp (-(x ^ 2 / A)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hsq)
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos one_pos hden)

/-- For $\sigma > 0$ and $\mu^2 < 1$, `twoPortIncreasingSeriesFactor σ μ` is strictly increasing
with respect to $x_{\mathrm{th}}$ on $[0, \infty)$. -/
theorem strictMonoOn_twoPortIncreasingSeriesFactor {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1) :
    StrictMonoOn (twoPortIncreasingSeriesFactor σ μ) (Ici 0) := by
  intro x hx y hy hxy
  unfold twoPortIncreasingSeriesFactor
  exact (summable_twoPortFASLCRTerm hσ hμ hx).tsum_lt_tsum (i := 0)
    (fun k ↦ monotoneOn_twoPortFASLCRTerm hσ hμ k hx hy hxy.le)
    (strictMonoOn_twoPortFASLCRTerm_zero hσ hμ hx hy hxy)
    (summable_twoPortFASLCRTerm hσ hμ hy)

/-- For $\sigma > 0$ and $\mu^2 < 1$, `twoPortIncreasingSeriesFactor σ μ` is monotone increasing on
$[0, \infty)$. -/
theorem monotoneOn_twoPortIncreasingSeriesFactor {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1) :
    MonotoneOn (twoPortIncreasingSeriesFactor σ μ) (Ici 0) :=
  (strictMonoOn_twoPortIncreasingSeriesFactor hσ hμ).monotoneOn

private lemma hasDerivAt_twoPortUnimodalFactor {σ fD μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1)
    (x : ℝ) :
    HasDerivAt (twoPortUnimodalFactor σ fD μ)
      (2 * √(2 * π) * fD / (σ ^ 3 * (1 - μ ^ 2)) *
        (1 - 2 * x ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) *
        Real.exp (-x ^ 2 / (σ ^ 2 * (1 - μ ^ 2)))) x := by
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  set C : ℝ := 2 * √(2 * π) * fD / (σ ^ 3 * (1 - μ ^ 2))
  have hfun : twoPortUnimodalFactor σ fD μ = fun t ↦ C * (t * Real.exp (-t ^ 2 / A)) := by
    ext t; unfold twoPortUnimodalFactor; dsimp [C, A]; ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / A) (-2 * x / A) x := by
    convert (hasDerivAt_pow 2 x).neg.div_const A using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t ^ 2 / A))
      (1 * Real.exp (-x ^ 2 / A) + x * (Real.exp (-x ^ 2 / A) * (-2 * x / A))) x :=
    (hasDerivAt_id x).mul h1.exp
  refine (h2.const_mul C).congr_deriv ?_
  dsimp [C, A]; ring

/-- For $\sigma > 0$, $f_D > 0$, and $\mu^2 < 1$, `twoPortUnimodalFactor σ fD μ` is strictly
increasing on $[0, \sigma \sqrt{(1 - \mu^2) / 2}]$. -/
theorem strictMonoOn_twoPortUnimodalFactor {σ fD μ : ℝ}
    (hσ : 0 < σ) (hfD : 0 < fD) (hμ : μ ^ 2 < 1) :
    StrictMonoOn (twoPortUnimodalFactor σ fD μ) (Icc 0 (σ * √((1 - μ ^ 2) / 2))) := by
  have h1μ : 0 < 1 - μ ^ 2 := sub_pos.mpr hμ
  have hA : 0 < σ ^ 2 * (1 - μ ^ 2) := mul_pos (sq_pos_of_pos hσ) h1μ
  have hcont : Continuous (twoPortUnimodalFactor σ fD μ) := by
    unfold twoPortUnimodalFactor; fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_twoPortUnimodalFactor hσ hμ x).deriv]
  have hxm_sq : (σ * √((1 - μ ^ 2) / 2)) ^ 2 = σ ^ 2 * (1 - μ ^ 2) / 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hx2 : x ^ 2 < σ ^ 2 * (1 - μ ^ 2) / 2 := by
    have : x ^ 2 < (σ * √((1 - μ ^ 2) / 2)) ^ 2 := by nlinarith [hx.1, hx.2]
    linarith
  have hfac : 0 < 1 - 2 * x ^ 2 / (σ ^ 2 * (1 - μ ^ 2)) := by
    rw [sub_pos, div_lt_one hA]; linarith
  positivity

/-- For $\sigma > 0$, $f_D > 0$, and $\mu^2 < 1$, `twoPortUnimodalFactor σ fD μ` is strictly
decreasing on $[\sigma \sqrt{(1 - \mu^2) / 2}, \infty)$. -/
theorem strictAntiOn_twoPortUnimodalFactor {σ fD μ : ℝ}
    (hσ : 0 < σ) (hfD : 0 < fD) (hμ : μ ^ 2 < 1) :
    StrictAntiOn (twoPortUnimodalFactor σ fD μ) (Ici (σ * √((1 - μ ^ 2) / 2))) := by
  have h1μ : 0 < 1 - μ ^ 2 := sub_pos.mpr hμ
  have hA : 0 < σ ^ 2 * (1 - μ ^ 2) := mul_pos (sq_pos_of_pos hσ) h1μ
  have hcont : Continuous (twoPortUnimodalFactor σ fD μ) := by
    unfold twoPortUnimodalFactor; fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_twoPortUnimodalFactor hσ hμ x).deriv]
  have hxm_pos : 0 ≤ σ * √((1 - μ ^ 2) / 2) := by positivity
  have hxm_sq : (σ * √((1 - μ ^ 2) / 2)) ^ 2 = σ ^ 2 * (1 - μ ^ 2) / 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hx2 : σ ^ 2 * (1 - μ ^ 2) / 2 < x ^ 2 := by
    have hx' : σ * √((1 - μ ^ 2) / 2) < x := hx
    have : (σ * √((1 - μ ^ 2) / 2)) ^ 2 < x ^ 2 := by nlinarith [hx', hxm_pos]
    linarith
  have hfac : 1 - 2 * x ^ 2 / (σ ^ 2 * (1 - μ ^ 2)) < 0 := by
    rw [sub_lt_zero, one_lt_div hA]; linarith
  have hpos1 : 0 < 2 * √(2 * π) * fD / (σ ^ 3 * (1 - μ ^ 2)) := by positivity
  have hpos2 : 0 < Real.exp (-x ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) := Real.exp_pos _
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos1 hfac) hpos2

/-- For $\sigma > 0$, $f_D \ge 0$, $\mu^2 < 1$, and any threshold $x_{\mathrm{th}} \in \mathbb{R}$,
`twoPortUnimodalFactor σ fD μ xth` is bounded above by its value at the mode
$x_{\mathrm{mode}} = \sigma \sqrt{(1 - \mu^2) / 2}$. -/
theorem twoPortUnimodalFactor_le_at_mode {σ fD μ : ℝ}
    (hσ : 0 < σ) (hfD : 0 ≤ fD) (hμ : μ ^ 2 < 1) (xth : ℝ) :
    twoPortUnimodalFactor σ fD μ xth ≤
      twoPortUnimodalFactor σ fD μ (σ * √((1 - μ ^ 2) / 2)) := by
  rcases hfD.eq_or_lt with rfl | hfD_pos
  · simp [twoPortUnimodalFactor]
  · rcases le_or_gt xth 0 with hxth | hxth
    · have h1 : 0 < 1 - μ ^ 2 := sub_pos.mpr hμ
      have hlhs : twoPortUnimodalFactor σ fD μ xth ≤ 0 := by
        unfold twoPortUnimodalFactor
        have hc : 0 ≤ 2 * √(2 * π) * fD / (σ ^ 3 * (1 - μ ^ 2)) := by positivity
        have hexp : 0 ≤ Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) := (Real.exp_pos _).le
        rw [show 2 * √(2 * π) * fD * xth / (σ ^ 3 * (1 - μ ^ 2)) =
          (2 * √(2 * π) * fD / (σ ^ 3 * (1 - μ ^ 2))) * xth by ring]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hxth) hexp
      have hrhs : 0 ≤ twoPortUnimodalFactor σ fD μ (σ * √((1 - μ ^ 2) / 2)) := by
        unfold twoPortUnimodalFactor; positivity
      exact hlhs.trans hrhs
    · set xm : ℝ := σ * √((1 - μ ^ 2) / 2)
      have hxm_nonneg : 0 ≤ xm := by positivity
      rcases le_or_gt xth xm with hle | hgt
      · exact (strictMonoOn_twoPortUnimodalFactor hσ hfD_pos hμ).monotoneOn
          ⟨hxth.le, hle⟩ ⟨hxm_nonneg, le_rfl⟩ hle
      · exact (strictAntiOn_twoPortUnimodalFactor hσ hfD_pos hμ).antitoneOn
          le_rfl hgt.le hgt.le

/-! ### Positivity, continuity, tail decay, strict log-concavity, and unimodality -/

/-- At $x_{\mathrm{th}} = 0$, the two-port FAS LCR vanishes. -/
@[simp]
theorem twoPortFASLCRSeries_zero (σ fD μ : ℝ) : twoPortFASLCRSeries σ fD μ 0 = 0 := by
  simp [twoPortFASLCRSeries_def]

/-- Strict positivity of `twoPortFASLCRTerm` at $k = 0$ for $\sigma > 0$, $\mu^2 < 1$, and
$x_{\mathrm{th}} > 0$. -/
theorem twoPortFASLCRTerm_zero_pos {σ μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 < xth) :
    0 < twoPortFASLCRTerm σ μ xth 0 := by
  rw [twoPortFASLCRTerm_def]
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  have harg : 0 < xth ^ 2 / A := div_pos (sq_pos_of_pos hxth) hA
  have hgamma : 0 < TauCeti.lowerIncompleteGamma (((0 : ℕ) : ℝ) + 1) (xth ^ 2 / A) := by
    rw [Nat.cast_zero, zero_add, TauCeti.lowerIncompleteGamma_one harg.le, sub_pos,
      Real.exp_lt_one_iff]
    linarith
  have hnum : (0 : ℝ) < (μ * xth) ^ (2 * 0) := by simp
  have hden : (0 : ℝ) < ((0 : ℕ).factorial : ℝ) ^ 2 * A ^ ((0 : ℤ) - 1) := by positivity
  exact mul_pos (div_pos hnum hden) hgamma

/-- Strict positivity of `twoPortFASLCRSeries` on the intended physical domain
($\sigma > 0$, $f_D > 0$, $\mu^2 < 1$, $x_{\mathrm{th}} > 0$). -/
theorem twoPortFASLCRSeries_pos {σ fD μ xth : ℝ}
    (hσ : 0 < σ) (hfD : 0 < fD) (hμ : μ ^ 2 < 1) (hxth : 0 < xth) :
    0 < twoPortFASLCRSeries σ fD μ xth := by
  rw [twoPortFASLCRSeries_def]
  have h1μ : 0 < 1 - μ ^ 2 := sub_pos.mpr hμ
  have htsum : 0 < ∑' k : ℕ, twoPortFASLCRTerm σ μ xth k :=
    (twoPortFASLCRTerm_zero_pos hσ hμ hxth).trans_le
      ((summable_twoPortFASLCRTerm hσ hμ hxth.le).le_tsum 0
        fun k _ ↦ twoPortFASLCRTerm_nonneg hσ hμ xth k)
  positivity

/-- The two-port FAS LCR `twoPortFASLCRSeries σ fD μ` is continuous on $[0, \infty)$. -/
theorem continuousOn_twoPortFASLCRSeries {σ fD μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1) :
    ContinuousOn (twoPortFASLCRSeries σ fD μ) (Ici 0) := by
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  let F : ℝ → ℝ := fun xth ↦
    4 * √(2 * π) * σ * fD * xth / (σ ^ 4 * (1 - μ ^ 2)) *
      Real.exp (-xth ^ 2 / A) *
      ∫ x₂ in (0 : ℝ)..xth,
        x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A)
  have hker : Continuous (Function.uncurry fun xth x₂ : ℝ ↦
      x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A)) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ p.2 * Real.exp (-p.2 ^ 2 / A)) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ ↦ Real.besselI 0 (2 * μ * p.1 * p.2 / A)) :=
      hI0.comp (by fun_prop)
    exact h1.mul h2
  have hint_cont : Continuous (fun xth : ℝ ↦
      ∫ x₂ in (0 : ℝ)..xth,
        x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hker continuous_id
  have hF_cont : Continuous F := ((by fun_prop : Continuous fun xth : ℝ ↦
    4 * √(2 * π) * σ * fD * xth / (σ ^ 4 * (1 - μ ^ 2)) *
      Real.exp (-xth ^ 2 / A))).mul hint_cont
  refine hF_cont.continuousOn.congr fun xth hxth ↦ ?_
  rw [← twoPortLCRFromClosedForm_eq_twoPortFASLCRSeries hσ hμ hxth,
    twoPortLCRFromClosedForm_eq_besselI_integral hσ hμ hxth]

private lemma besselI_zero_le_exp_abs (z : ℝ) : Real.besselI 0 z ≤ Real.exp |z| := by
  have h := Real.integral_exp_mul_cos_mul_cos z 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
  have hle : (∫ θ in -π..π, Real.exp (z * Real.cos θ)) ≤ ∫ _ in -π..π, Real.exp |z| := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((by fun_prop : Continuous fun θ ↦ Real.exp (z * Real.cos θ)).intervalIntegrable (-π) π)
      intervalIntegrable_const fun θ _ ↦ Real.exp_le_exp.mpr ?_
    calc z * Real.cos θ ≤ |z * Real.cos θ| := le_abs_self _
      _ = |z| * |Real.cos θ| := abs_mul z _
      _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg z)
      _ = |z| := mul_one _
  rw [h, intervalIntegral.integral_const, smul_eq_mul] at hle
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  nlinarith

/-- As $x_{\mathrm{th}} \to +\infty$, the two-port FAS LCR decays to $0$. -/
theorem tendsto_twoPortFASLCRSeries_atTop {σ fD μ : ℝ}
    (hσ : 0 < σ) (hfD : 0 ≤ fD) (hμ : μ ^ 2 < 1) :
    Tendsto (twoPortFASLCRSeries σ fD μ) atTop (𝓝 0) := by
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have h1μ : 0 < 1 - μ ^ 2 := sub_pos.mpr hμ
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) h1μ
  set C : ℝ := 2 * √(2 * π) * σ * fD / (σ ^ 4 * (1 - μ ^ 2))
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ xth : ℝ, 0 ≤ xth →
      twoPortFASLCRSeries σ fD μ xth ≤ C * (xth ^ 3 * Real.exp (-xth ^ 2 / σ ^ 2)) := by
    intro xth hxth
    rw [← twoPortLCRFromClosedForm_eq_twoPortFASLCRSeries hσ hμ hxth,
      twoPortLCRFromClosedForm_eq_besselI_integral hσ hμ hxth]
    have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
    have hint_le :
        (∫ x₂ in (0 : ℝ)..xth,
          x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A)) ≤
        ∫ x₂ in (0 : ℝ)..xth, x₂ * Real.exp (μ ^ 2 * xth ^ 2 / A) := by
      refine intervalIntegral.integral_mono_on hxth
        (((by fun_prop : Continuous fun x₂ : ℝ ↦ x₂ * Real.exp (-x₂ ^ 2 / A)).mul
          (hI0.comp (by fun_prop))).intervalIntegrable 0 xth)
        ((by fun_prop : Continuous fun x₂ : ℝ ↦
          x₂ * Real.exp (μ ^ 2 * xth ^ 2 / A)).intervalIntegrable 0 xth)
        fun x₂ hx₂ ↦ ?_
      have harg : |2 * μ * xth * x₂ / A| = 2 * |μ| * xth * x₂ / A := by
        rw [abs_div, abs_of_pos hA, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_nonneg hxth, abs_of_nonneg hx₂.1]
      have hcomp : -x₂ ^ 2 / A + 2 * |μ| * xth * x₂ / A ≤ μ ^ 2 * xth ^ 2 / A := by
        have hsq : 0 ≤ (x₂ - |μ| * xth) ^ 2 / A := div_nonneg (sq_nonneg _) hA.le
        have hid : (x₂ - |μ| * xth) ^ 2 / A =
            μ ^ 2 * xth ^ 2 / A - (-x₂ ^ 2 / A + 2 * |μ| * xth * x₂ / A) := by
          rw [sub_sq, mul_pow, sq_abs]; ring
        linarith
      calc x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A)
          ≤ x₂ * Real.exp (-x₂ ^ 2 / A) * Real.exp (2 * |μ| * xth * x₂ / A) := by
            rw [← harg]
            exact mul_le_mul_of_nonneg_left (besselI_zero_le_exp_abs _)
              (mul_nonneg hx₂.1 (Real.exp_pos _).le)
        _ = x₂ * Real.exp (-x₂ ^ 2 / A + 2 * |μ| * xth * x₂ / A) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ x₂ * Real.exp (μ ^ 2 * xth ^ 2 / A) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomp) hx₂.1
    have hrhs_int :
        (∫ x₂ in (0 : ℝ)..xth, x₂ * Real.exp (μ ^ 2 * xth ^ 2 / A)) =
          xth ^ 2 / 2 * Real.exp (μ ^ 2 * xth ^ 2 / A) := by
      rw [intervalIntegral.integral_mul_const]
      have hlin : (∫ x₂ in (0 : ℝ)..xth, x₂) = xth ^ 2 / 2 := by
        rw [integral_id]; ring
      rw [hlin]
    rw [hrhs_int] at hint_le
    have hexp_comb : Real.exp (-xth ^ 2 / A) * Real.exp (μ ^ 2 * xth ^ 2 / A) =
        Real.exp (-xth ^ 2 / σ ^ 2) := by
      rw [← Real.exp_add]; congr 1
      dsimp [A]; field_simp [hσ.ne', h1μ.ne']; ring
    have hpref_nn : 0 ≤ 4 * √(2 * π) * σ * fD * xth / (σ ^ 4 * (1 - μ ^ 2)) *
        Real.exp (-xth ^ 2 / A) := by positivity
    calc 4 * √(2 * π) * σ * fD * xth / (σ ^ 4 * (1 - μ ^ 2)) * Real.exp (-xth ^ 2 / A) *
          (∫ x₂ in (0 : ℝ)..xth,
            x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A))
        ≤ 4 * √(2 * π) * σ * fD * xth / (σ ^ 4 * (1 - μ ^ 2)) * Real.exp (-xth ^ 2 / A) *
            (xth ^ 2 / 2 * Real.exp (μ ^ 2 * xth ^ 2 / A)) :=
          mul_le_mul_of_nonneg_left hint_le hpref_nn
      _ = C * (xth ^ 3 * (Real.exp (-xth ^ 2 / A) * Real.exp (μ ^ 2 * xth ^ 2 / A))) := by
          dsimp [C]; ring
      _ = C * (xth ^ 3 * Real.exp (-xth ^ 2 / σ ^ 2)) := by rw [hexp_comb]
  have hzero : Tendsto (fun x : ℝ ↦ C * (x ^ 3 * Real.exp (-x ^ 2 / σ ^ 2))) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ x ^ 2 / σ ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (sq_pos_of_pos hσ)
    have hpoly : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-u)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hcomp : Tendsto (fun x : ℝ ↦ (x ^ 2 / σ ^ 2) ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2)))
        atTop (𝓝 0) := hpoly.comp ht
    have hdom : Tendsto (fun x : ℝ ↦ C * σ ^ 4 * ((x ^ 2 / σ ^ 2) ^ 2 *
        Real.exp (-(x ^ 2 / σ ^ 2)))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul (C * σ ^ 4)
    refine squeeze_zero' (eventually_atTop.2 ⟨0, fun x hx ↦ by positivity⟩)
      (eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩) hdom
    have hcube : x ^ 3 ≤ x ^ 4 := by
      have hx3 : 0 ≤ x ^ 3 := by positivity
      calc x ^ 3 = x ^ 3 * 1 := (mul_one _).symm
        _ ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left hx hx3
        _ = x ^ 4 := by ring
    have hrel : C * σ ^ 4 * ((x ^ 2 / σ ^ 2) ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2))) =
        C * (x ^ 4 * Real.exp (-x ^ 2 / σ ^ 2)) := by
      rw [show -(x ^ 2 / σ ^ 2) = -x ^ 2 / σ ^ 2 by ring]
      field_simp [hσ.ne']
    rw [hrel]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcube (Real.exp_pos _).le) hC
  refine squeeze_zero' (eventually_atTop.2 ⟨0, fun x hx ↦ ?_⟩)
    (eventually_atTop.2 ⟨0, fun x hx ↦ hbound x hx⟩) hzero
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · rcases hfD.eq_or_lt with rfl | hfDpos
    · simp [twoPortFASLCRSeries_def]
    · exact (twoPortFASLCRSeries_pos hσ hfDpos hμ hxpos).le

/-- Two-dimensional Gaussian ball integral
$H(\mu, u) = \int_{\|z\| \le u} e^{-\|z - \mu u\|^2}\, dz$ in `ℝ≥0∞`, used to prove
log-concavity of the two-port FAS LCR via the Prékopa–Leindler inequality. -/
private def twoPortGaussianBallLIntegral (μ u : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, if ‖z‖ ≤ u then ENNReal.ofReal (Real.exp (-‖z - ((μ * u : ℝ) : ℂ)‖ ^ 2)) else 0

private lemma logConcave_twoPortGaussianBallLIntegral (μ : ℝ) :
    TauCeti.LogConcave (twoPortGaussianBallLIntegral μ) := by
  let S : Set (ℝ × ℂ) := {p | ‖p.2‖ ≤ p.1}
  have hS_conv : Convex ℝ S := by
    intro p hp q hq a b ha hb _
    change ‖a • p.2 + b • q.2‖ ≤ a * p.1 + b * q.1
    calc ‖a • p.2 + b • q.2‖
        ≤ ‖a • p.2‖ + ‖b • q.2‖ := norm_add_le _ _
      _ = a * ‖p.2‖ + b * ‖q.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * p.1 + b * q.1 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
          (mul_le_mul_of_nonneg_left hq hb)
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_norm.comp continuous_snd) continuous_fst).measurableSet
  let L : (ℝ × ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun p ↦ p.2 - ((μ * p.1 : ℝ) : ℂ)
      map_add' := fun p q ↦ by simp [mul_add]; ring
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
        push_cast; ring }
  have hgauss_lc : TauCeti.LogConcave
      (fun p : ℝ × ℂ ↦ ENNReal.ofReal (Real.exp (-‖p.2 - ((μ * p.1 : ℝ) : ℂ)‖ ^ 2))) := by
    have h := (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (G := ℂ) zero_le_one).comp_linearMap L
    convert h using 2 with p
    simp [L]
  have hK_lc : TauCeti.LogConcave (fun p : ℝ × ℂ ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p *
        ENNReal.ofReal (Real.exp (-‖p.2 - ((μ * p.1 : ℝ) : ℂ)‖ ^ 2))) :=
    (hS_conv.logConcave_indicator 1).mul hgauss_lc
  have hK_meas : Measurable (fun p : ℝ × ℂ ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p *
        ENNReal.ofReal (Real.exp (-‖p.2 - ((μ * p.1 : ℝ) : ℂ)‖ ^ 2))) := by
    refine (measurable_const.indicator hS_meas).mul ?_
    have hcont : Continuous (fun p : ℝ × ℂ ↦
        Real.exp (-‖p.2 - ((μ * p.1 : ℝ) : ℂ)‖ ^ 2)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hPL := hK_lc.lintegral_prod_right
    (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume ℂ h0 h1) hK_meas
  convert hPL using 2 with u
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : ‖z‖ ≤ u
  · have hmem : (u, z) ∈ S := hz
    simp [hz, Set.indicator_of_mem hmem]
  · have hmem : (u, z) ∉ S := hz
    simp [hz, Set.indicator_of_notMem hmem]

private lemma twoPortGaussianBallLIntegral_eq_ofReal (μ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    twoPortGaussianBallLIntegral μ u =
      ENNReal.ofReal (2 * π * Real.exp (-μ ^ 2 * u ^ 2) *
        ∫ r in (0 : ℝ)..u, r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r)) := by
  unfold twoPortGaussianBallLIntegral
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hvol_prod : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) =
      ((volume : Measure ℝ).restrict (Ioi 0)).prod
        ((volume : Measure ℝ).restrict (Ioo (-π) π)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hpolar_cont : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
    have hfun : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
      funext Complex.polarCoord_symm_apply
    rw [hfun]; fun_prop
  have hmeas_int : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 •
        (if ‖Complex.polarCoord.symm p‖ ≤ u then
          ENNReal.ofReal (Real.exp (-‖Complex.polarCoord.symm p - ((μ * u : ℝ) : ℂ)‖ ^ 2))
        else 0)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    have hset : MeasurableSet {p : ℝ × ℝ | ‖Complex.polarCoord.symm p‖ ≤ u} :=
      (isClosed_le (continuous_norm.comp hpolar_cont) continuous_const).measurableSet
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (-‖Complex.polarCoord.symm p - ((μ * u : ℝ) : ℂ)‖ ^ 2)) :=
      Real.continuous_exp.comp (((hpolar_cont.sub continuous_const).norm.pow 2).neg)
    exact Measurable.ite hset (ENNReal.measurable_ofReal.comp hcont.measurable) measurable_const
  rw [hvol_prod, lintegral_prod _ hmeas_int.aemeasurable]
  have hinner (r : ℝ) :
      (∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r •
          (if ‖Complex.polarCoord.symm (r, θ)‖ ≤ u then
            ENNReal.ofReal
              (Real.exp (-‖Complex.polarCoord.symm (r, θ) - ((μ * u : ℝ) : ℂ)‖ ^ 2))
          else 0)) =
      if |r| ≤ u then
        ENNReal.ofReal (2 * π * Real.exp (-μ ^ 2 * u ^ 2) *
          (r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r)))
      else 0 := by
    by_cases hru : |r| ≤ u
    · simp only [Complex.norm_polarCoord_symm, hru, ↓reduceIte, smul_eq_mul]
      have hsq (θ : ℝ) :
          ‖Complex.polarCoord.symm (r, θ) - ((μ * u : ℝ) : ℂ)‖ ^ 2 =
            r ^ 2 - 2 * μ * u * r * Real.cos θ + μ ^ 2 * u ^ 2 := by
        rw [Complex.polarCoord_symm_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.add_re,
          Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_im,
          Complex.sub_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith [hcs]
      have hfactor (θ : ℝ) :
          ENNReal.ofReal r *
              ENNReal.ofReal
                (Real.exp (-‖Complex.polarCoord.symm (r, θ) - ((μ * u : ℝ) : ℂ)‖ ^ 2)) =
            ENNReal.ofReal (Real.exp (-μ ^ 2 * u ^ 2) * (r * Real.exp (-r ^ 2))) *
              ENNReal.ofReal (Real.exp (2 * μ * u * r * Real.cos θ)) := by
        rcases le_or_gt 0 r with hr | hr
        · rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (by positivity), hsq θ]
          congr 1
          rw [show -(r ^ 2 - 2 * μ * u * r * Real.cos θ + μ ^ 2 * u ^ 2) =
            (-μ ^ 2 * u ^ 2 + -r ^ 2) + 2 * μ * u * r * Real.cos θ by ring,
            Real.exp_add, Real.exp_add]
          ring
        · have h1 : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos hr.le
          have h2 : ENNReal.ofReal (Real.exp (-μ ^ 2 * u ^ 2) * (r * Real.exp (-r ^ 2))) = 0 :=
            ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
              (mul_nonpos_of_nonpos_of_nonneg hr.le (Real.exp_pos _).le))
          rw [h1, h2, zero_mul, zero_mul]
      have hconst_pull :
          (∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal r *
              ENNReal.ofReal
                (Real.exp (-‖Complex.polarCoord.symm (r, θ) - ((μ * u : ℝ) : ℂ)‖ ^ 2))) =
            ENNReal.ofReal (Real.exp (-μ ^ 2 * u ^ 2) * (r * Real.exp (-r ^ 2))) *
              ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Real.exp (2 * μ * u * r * Real.cos θ)) := by
        rw [lintegral_congr hfactor, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [hconst_pull]
      have hθ_int :
          (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Real.exp (2 * μ * u * r * Real.cos θ))) =
            ENNReal.ofReal (2 * π * Real.besselI 0 (2 * μ * u * r)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((by fun_prop : Continuous fun θ : ℝ ↦
            Real.exp (2 * μ * u * r * Real.cos θ)).continuousOn.integrableOn_compact
            isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
          (ae_of_all _ fun θ ↦ (Real.exp_pos _).le),
          setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        have hb := Real.integral_exp_mul_cos_mul_cos (2 * μ * u * r) 0
        simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hb
        rw [hb]
      rw [hθ_int]
      rcases le_or_gt 0 r with hr | hr
      · rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · have h1 : ENNReal.ofReal (Real.exp (-μ ^ 2 * u ^ 2) * (r * Real.exp (-r ^ 2))) = 0 :=
          ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (mul_nonpos_of_nonpos_of_nonneg hr.le (Real.exp_pos _).le))
        have h2 : ENNReal.ofReal (2 * π * Real.exp (-μ ^ 2 * u ^ 2) *
            (r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r))) = 0 := by
          refine ENNReal.ofReal_of_nonpos ?_
          have hIpos := Real.besselI_zero_left_pos (2 * μ * u * r)
          have hneg : r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hr.le (Real.exp_pos _).le) hIpos.le
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
        rw [h1, zero_mul, h2]
    · simp [hru]
  simp_rw [hinner]
  have hrestrict :
      (∫⁻ r in Ioi (0 : ℝ),
        if |r| ≤ u then
          ENNReal.ofReal (2 * π * Real.exp (-μ ^ 2 * u ^ 2) *
            (r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r)))
        else 0) =
      ∫⁻ r in Ioc (0 : ℝ) u,
        ENNReal.ofReal (2 * π * Real.exp (-μ ^ 2 * u ^ 2) *
          (r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r))) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr0 : 0 < r
    · by_cases hru : r ≤ u
      · simp [hr0, hru, abs_of_pos hr0]
      · simp [hr0, hru, abs_of_pos hr0]
    · simp [hr0]
  rw [hrestrict]
  have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hcont : Continuous (fun r : ℝ ↦
      2 * π * Real.exp (-μ ^ 2 * u ^ 2) *
        (r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r))) :=
    continuous_const.mul
      ((by fun_prop : Continuous fun r : ℝ ↦ r * Real.exp (-r ^ 2)).mul (hI0.comp (by fun_prop)))
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hcont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
      have hIpos := Real.besselI_zero_left_pos (2 * μ * u * r)
      have hr0 : 0 ≤ r := hr.1.le
      positivity),
    ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_const_mul]

/-- **Strict log-concavity of the two-port FAS level crossing rate.** For $\sigma > 0$, $f_D > 0$,
and $\mu^2 < 1$, the function $x_{\mathrm{th}} \mapsto \log L(x_{\mathrm{th}})$ is strictly
concave on $(0, \infty)$. -/
theorem strictConcaveOn_log_twoPortFASLCRSeries {σ fD μ : ℝ}
    (hσ : 0 < σ) (hfD : 0 < fD) (hμ : μ ^ 2 < 1) :
    StrictConcaveOn ℝ (Ioi 0) (fun xth ↦ Real.log (twoPortFASLCRSeries σ fD μ xth)) := by
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have h1μ : 0 < 1 - μ ^ 2 := sub_pos.mpr hμ
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) h1μ
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  set K : ℝ := 4 * √(2 * π) * σ * fD * A / (2 * π * σ ^ 4 * (1 - μ ^ 2))
  have hK : 0 < K := by positivity
  let H : ℝ → ℝ := fun u ↦ (twoPortGaussianBallLIntegral μ u).toReal
  have hH_pos : ∀ {u : ℝ}, 0 < u → 0 < H u := by
    intro u hu
    dsimp [H]
    rw [twoPortGaussianBallLIntegral_eq_ofReal μ hu.le]
    have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
    have hcont : Continuous (fun r : ℝ ↦
        r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r)) :=
      (by fun_prop : Continuous fun r : ℝ ↦ r * Real.exp (-r ^ 2)).mul (hI0.comp (by fun_prop))
    have hint_pos :
        0 < ∫ r in (0 : ℝ)..u, r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r) := by
      refine intervalIntegral.integral_pos hu hcont.continuousOn (fun r hr ↦ ?_)
        ⟨u / 2, ⟨by linarith, by linarith⟩, ?_⟩
      · have hIpos := Real.besselI_zero_left_pos (2 * μ * u * r)
        have hr0 : 0 ≤ r := hr.1.le
        positivity
      · have hIpos := Real.besselI_zero_left_pos (2 * μ * u * (u / 2))
        positivity
    have hval_pos : 0 < 2 * π * Real.exp (-μ ^ 2 * u ^ 2) *
        ∫ r in (0 : ℝ)..u, r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r) := by positivity
    rw [ENNReal.toReal_ofReal hval_pos.le]
    exact hval_pos
  have hrepr : ∀ {xth : ℝ}, 0 < xth →
      twoPortFASLCRSeries σ fD μ xth =
        K * xth * Real.exp (-xth ^ 2 / σ ^ 2) * H (xth / √A) := by
    intro xth hxth
    set u : ℝ := xth / √A
    have hu : 0 < u := div_pos hxth hsA
    have hxth_eq : xth = √A * u := (mul_div_cancel₀ xth hsA.ne').symm
    rw [← twoPortLCRFromClosedForm_eq_twoPortFASLCRSeries hσ hμ hxth.le,
      twoPortLCRFromClosedForm_eq_besselI_integral hσ hμ hxth.le]
    have hsub : (∫ x₂ in (0 : ℝ)..xth,
        x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A)) =
        A * ∫ r in (0 : ℝ)..u, r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun x₂ : ℝ ↦ x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A))
        hsA.ne' (a := 0) (b := u)
      simp only [mul_zero, smul_eq_mul, ← hxth_eq] at hcomp
      have h1 : (∫ x₂ in (0 : ℝ)..xth,
            x₂ * Real.exp (-x₂ ^ 2 / A) * Real.besselI 0 (2 * μ * xth * x₂ / A)) =
          √A * ∫ r in (0 : ℝ)..u,
            (√A * r) * Real.exp (-(√A * r) ^ 2 / A) *
              Real.besselI 0 (2 * μ * xth * (√A * r) / A) := by
        rw [hcomp, mul_inv_cancel_left₀ hsA.ne']
      rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hsA2 : √A ^ 2 = A := Real.sq_sqrt hA.le
      have hexp : -(√A * r) ^ 2 / A = -r ^ 2 := by
        rw [mul_pow, hsA2]; field_simp [hA.ne']
      have hbess : 2 * μ * xth * (√A * r) / A = 2 * μ * u * r := by
        rw [hxth_eq]
        calc 2 * μ * (√A * u) * (√A * r) / A = 2 * μ * (√A ^ 2) * u * r / A := by ring
          _ = 2 * μ * u * r := by rw [hsA2]; field_simp [hA.ne']
      rw [hexp, hbess]
      calc √A * (√A * r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r))
          = (√A ^ 2) * (r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r)) := by ring
        _ = A * (r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r)) := by rw [hsA2]
    have hH_val : H u = 2 * π * Real.exp (-μ ^ 2 * u ^ 2) *
        ∫ r in (0 : ℝ)..u, r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r) := by
      dsimp [H]
      rw [twoPortGaussianBallLIntegral_eq_ofReal μ hu.le, ENNReal.toReal_ofReal]
      have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
      have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..u,
          r * Real.exp (-r ^ 2) * Real.besselI 0 (2 * μ * u * r) :=
        intervalIntegral.integral_nonneg hu.le fun r hr ↦
          mul_nonneg (mul_nonneg hr.1 (Real.exp_pos _).le) (Real.besselI_zero_left_pos _).le
      positivity
    have hexp_eq : Real.exp (-xth ^ 2 / A) =
        Real.exp (-xth ^ 2 / σ ^ 2) * Real.exp (-μ ^ 2 * u ^ 2) := by
      rw [← Real.exp_add]; congr 1
      dsimp [u, A]; rw [div_pow, Real.sq_sqrt hA.le]
      field_simp [hσ.ne', h1μ.ne']; ring
    rw [hsub, hH_val, hexp_eq]
    dsimp [K]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp [hσ.ne', h1μ.ne', hpi]
  have hlogH_conc : ConcaveOn ℝ (Ioi 0) (fun xth ↦ Real.log (H (xth / √A))) := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have hxy_pos : 0 < a • x + b • y := by
      simp only [smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy'
      · nlinarith
    have hlc := (logConcave_twoPortGaussianBallLIntegral μ).rpow_mul_rpow_le
      (x := x / √A) (y := y / √A) ha hb hab
    have hcomb : a • (x / √A) + b • (y / √A) = (a • x + b • y) / √A := by
      simp only [smul_eq_mul]; ring
    rw [hcomb] at hlc
    have hHu_pos : 0 < H (x / √A) := hH_pos (div_pos hx' hsA)
    have hHv_pos : 0 < H (y / √A) := hH_pos (div_pos hy' hsA)
    have hHw_pos : 0 < H ((a • x + b • y) / √A) := hH_pos (div_pos hxy_pos hsA)
    have hofReal (t : ℝ) (ht : 0 < t) :
        twoPortGaussianBallLIntegral μ t = ENNReal.ofReal (H t) := by
      dsimp [H]
      rw [twoPortGaussianBallLIntegral_eq_ofReal μ ht.le, ENNReal.ofReal_toReal (by simp)]
    rw [hofReal _ (div_pos hx' hsA), hofReal _ (div_pos hy' hsA),
      hofReal _ (div_pos hxy_pos hsA)] at hlc
    rw [ENNReal.ofReal_rpow_of_nonneg hHu_pos.le ha,
      ENNReal.ofReal_rpow_of_nonneg hHv_pos.le hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hHu_pos.le a),
      ENNReal.ofReal_le_ofReal_iff hHw_pos.le] at hlc
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hHu_pos a)
      (Real.rpow_pos_of_pos hHv_pos b)) hlc
    rw [Real.log_mul (Real.rpow_pos_of_pos hHu_pos a).ne' (Real.rpow_pos_of_pos hHv_pos b).ne',
      Real.log_rpow hHu_pos, Real.log_rpow hHv_pos] at hlog
    simpa only [smul_eq_mul] using hlog
  have hquad_conc : ConcaveOn ℝ (Ioi 0) (fun xth : ℝ ↦ Real.log K + (-xth ^ 2 / σ ^ 2)) := by
    refine (concaveOn_const (Real.log K) (convex_Ioi 0)).add ?_
    have hsq : ConvexOn ℝ (Ioi 0) (fun xth : ℝ ↦ xth ^ 2) := (convexOn_pow 2).subset
      (fun _ hx ↦ hx.le) (convex_Ioi 0)
    have hneg : ConcaveOn ℝ (Ioi 0) (fun xth : ℝ ↦ -((1 / σ ^ 2) • (xth ^ 2))) :=
      (hsq.smul (by positivity : 0 ≤ 1 / σ ^ 2)).neg
    exact hneg.congr fun x _ ↦ by simp only [smul_eq_mul]; ring
  have hsum_sconc : StrictConcaveOn ℝ (Ioi 0)
      (fun xth : ℝ ↦ Real.log xth + (Real.log K + (-xth ^ 2 / σ ^ 2)) +
        Real.log (H (xth / √A))) :=
    (strictConcaveOn_log_Ioi.add_concaveOn hquad_conc).add_concaveOn hlogH_conc
  refine hsum_sconc.congr fun xth hxth ↦ ?_
  have hxth' : 0 < xth := hxth
  rw [hrepr hxth', Real.log_mul (by positivity) (hH_pos (div_pos hxth' hsA)).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hK.ne' hxth'.ne', Real.log_exp]
  ring

/-- **Strict unimodality of the two-port FAS level crossing rate.** For $\sigma > 0$, $f_D > 0$,
and $\mu^2 < 1$, there exists a unique mode $x_* > 0$ at which `twoPortFASLCRSeries σ fD μ` attains
its strict global maximum on $[0, \infty)$; moreover, `twoPortFASLCRSeries σ fD μ` is strictly
increasing on $[0, x_*]$ and strictly decreasing on $[x_*, \infty)$. -/
theorem existsUnique_mode_twoPortFASLCRSeries {σ fD μ : ℝ}
    (hσ : 0 < σ) (hfD : 0 < fD) (hμ : μ ^ 2 < 1) :
    ∃! xm : ℝ, 0 < xm ∧
      (∀ x ∈ Ici (0 : ℝ), x ≠ xm → twoPortFASLCRSeries σ fD μ x < twoPortFASLCRSeries σ fD μ xm) ∧
      StrictMonoOn (twoPortFASLCRSeries σ fD μ) (Icc 0 xm) ∧
      StrictAntiOn (twoPortFASLCRSeries σ fD μ) (Ici xm) := by
  let L : ℝ → ℝ := twoPortFASLCRSeries σ fD μ
  have hL_pos : ∀ {x : ℝ}, 0 < x → 0 < L x := fun hx ↦ twoPortFASLCRSeries_pos hσ hfD hμ hx
  have hL1 : 0 < L 1 := hL_pos one_pos
  have htend := tendsto_twoPortFASLCRSeries_atTop hσ hfD.le hμ
  have hev : ∀ᶠ x in atTop, L x < L 1 := htend.eventually (gt_mem_nhds hL1)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  let M : ℝ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_gt : ∀ x ≥ M, L x < L 1 := fun x hx ↦ hM₀ x ((le_max_right 1 M₀).trans hx)
  have hcont_Icc : ContinuousOn L (Icc 0 M) :=
    (continuousOn_twoPortFASLCRSeries hσ hμ).mono fun _ hx ↦ hx.1
  obtain ⟨xm, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (zero_le_one.trans hM1)) hcont_Icc
  have hxm_ge1 : L 1 ≤ L xm := hxm_max ⟨zero_le_one, hM1⟩
  have hxm_pos : 0 < xm := by
    rcases hxm_mem.1.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0] at hxm_ge1; simp [L] at hxm_ge1; linarith
    · exact hpos
  have hxm_global : ∀ x ∈ Ici (0 : ℝ), L x ≤ L xm := by
    intro x hx
    rcases le_or_gt x M with hle | hgt
    · exact hxm_max ⟨hx, hle⟩
    · exact (hM_gt x hgt.le).le.trans hxm_ge1
  have hlog_sc : StrictConcaveOn ℝ (Ioi 0) (fun x ↦ Real.log (L x)) :=
    strictConcaveOn_log_twoPortFASLCRSeries hσ hfD hμ
  have hstrict_max : ∀ x ∈ Ici (0 : ℝ), x ≠ xm → L x < L xm := by
    intro x hx hne
    rcases hx.eq_or_lt with rfl | hxpos
    · simpa [L] using hL_pos hxm_pos
    · by_contra! hge
      have heq : L x = L xm := le_antisymm (hxm_global x hx) hge
      have hmid_pos : 0 < (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * xm := by positivity
      have hlt := hlog_sc.2 hxpos hxm_pos hne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul, heq] at hlt
      have hlog_max : Real.log (L ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * xm)) ≤ Real.log (L xm) :=
        Real.log_le_log (hL_pos hmid_pos) (hxm_global _ hmid_pos.le)
      linarith
  have hmono : StrictMonoOn L (Icc 0 xm) := by
    intro x hx y hy hxy
    rcases hx.1.eq_or_lt with rfl | hxpos
    · simpa [L] using hL_pos (hx.1.trans_lt hxy)
    · rcases hy.2.eq_or_lt with rfl | hy_lt
      · exact hstrict_max x hx.1 hxy.ne
      · have hypos : 0 < y := hxpos.trans hxy
        let a : ℝ := (xm - y) / (xm - x)
        let b : ℝ := (y - x) / (xm - x)
        have hden : 0 < xm - x := by linarith
        have ha : 0 < a := div_pos (by linarith) hden
        have hb : 0 < b := div_pos (by linarith) hden
        have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']; ring
        have hy_comb : a • x + b • xm = y := by
          dsimp only [a, b, smul_eq_mul]; field_simp [hden.ne']; ring
        have hlt := hlog_sc.2 hxpos hxm_pos (by linarith) ha hb hab
        rw [hy_comb] at hlt
        simp only [smul_eq_mul] at hlt
        have hlog_le : Real.log (L x) ≤ Real.log (L xm) :=
          Real.log_le_log (hL_pos hxpos) (hxm_global x hx.1)
        have hlog_lt : Real.log (L x) < Real.log (L y) := by
          have h1 : Real.log (L x) = a * Real.log (L x) + b * Real.log (L x) := by
            rw [← add_mul, hab, one_mul]
          have h2 : b * Real.log (L x) ≤ b * Real.log (L xm) :=
            mul_le_mul_of_nonneg_left hlog_le hb.le
          linarith
        exact (Real.log_lt_log_iff (hL_pos hxpos) (hL_pos hypos)).1 hlog_lt
  have hanti : StrictAntiOn L (Ici xm) := by
    intro x hx y hy hxy
    rcases hx.eq_or_lt with rfl | hx_gt
    · exact hstrict_max y (hxm_pos.le.trans hy) hxy.ne'
    · have hxpos : 0 < x := hxm_pos.trans hx_gt
      have hypos : 0 < y := hxpos.trans hxy
      let a : ℝ := (y - x) / (y - xm)
      let b : ℝ := (x - xm) / (y - xm)
      have hden : 0 < y - xm := by linarith
      have ha : 0 < a := div_pos (by linarith) hden
      have hb : 0 < b := div_pos (by linarith) hden
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']; ring
      have hx_comb : a • xm + b • y = x := by
        dsimp only [a, b, smul_eq_mul]; field_simp [hden.ne']; ring
      have hlt := hlog_sc.2 hxm_pos hypos (by linarith) ha hb hab
      rw [hx_comb] at hlt
      simp only [smul_eq_mul] at hlt
      have hlog_le : Real.log (L y) ≤ Real.log (L xm) :=
        Real.log_le_log (hL_pos hypos) (hxm_global y hypos.le)
      have hlog_lt : Real.log (L y) < Real.log (L x) := by
        have h1 : Real.log (L y) = a * Real.log (L y) + b * Real.log (L y) := by
          rw [← add_mul, hab, one_mul]
        have h2 : a * Real.log (L y) ≤ a * Real.log (L xm) :=
          mul_le_mul_of_nonneg_left hlog_le ha.le
        linarith
      exact (Real.log_lt_log_iff (hL_pos hypos) (hL_pos hxpos)).1 hlog_lt
  refine ⟨xm, ⟨hxm_pos, hstrict_max, hmono, hanti⟩, fun x' hx' ↦ ?_⟩
  by_contra hne
  have h1 := hstrict_max x' hx'.1.le hne
  have h2 := hx'.2.1 xm hxm_pos.le (Ne.symm hne)
  linarith

/-! ### Normalized LCR (NLCR) and Section IV intended-domain witnesses -/

/-- Normalized level crossing rate (NLCR) $L(x_{\mathrm{th}}) / f_D$ for a general $N$-port fluid
antenna system. -/
def fasNormalizedLCR {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ) (xth : ℝ) : ℝ :=
  fasLevelCrossingRateClosedForm σ 1 μ xth

/-- Unfolds `fasNormalizedLCR`. -/
theorem fasNormalizedLCR_def {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ) (xth : ℝ) :
    fasNormalizedLCR σ μ xth = fasLevelCrossingRateClosedForm σ 1 μ xth := by rfl

/-- For any nonzero Doppler frequency $f_D \neq 0$, dividing `fasLevelCrossingRateClosedForm` by
$f_D$ yields `fasNormalizedLCR`. -/
theorem fasLevelCrossingRateClosedForm_div_fD_eq_fasNormalizedLCR {N : ℕ} [NeZero N] (σ : ℝ)
    {fD : ℝ} (hfD : fD ≠ 0) (μ : Fin N → ℝ) (xth : ℝ) :
    fasLevelCrossingRateClosedForm σ fD μ xth / fD = fasNormalizedLCR σ μ xth := by
  rw [fasNormalizedLCR_def, fasLevelCrossingRateClosedForm_def, fasLevelCrossingRateClosedForm_def]
  field_simp [hfD]

/-- Normalized level crossing rate (NLCR) $L(x_{\mathrm{th}}) / f_D$ for a two-port fluid antenna
system. -/
def twoPortNormalizedLCR (σ μ xth : ℝ) : ℝ :=
  twoPortFASLCRSeries σ 1 μ xth

/-- Unfolds `twoPortNormalizedLCR`. -/
theorem twoPortNormalizedLCR_def (σ μ xth : ℝ) :
    twoPortNormalizedLCR σ μ xth = twoPortFASLCRSeries σ 1 μ xth := by rfl

/-- For any nonzero Doppler frequency $f_D \neq 0$, dividing `twoPortFASLCRSeries` by $f_D$ yields
`twoPortNormalizedLCR`. -/
theorem twoPortFASLCRSeries_div_fD_eq_twoPortNormalizedLCR (σ : ℝ) {fD : ℝ} (hfD : fD ≠ 0)
    (μ xth : ℝ) :
    twoPortFASLCRSeries σ fD μ xth / fD = twoPortNormalizedLCR σ μ xth := by
  rw [twoPortNormalizedLCR_def, twoPortFASLCRSeries_def, twoPortFASLCRSeries_def]
  field_simp [hfD]

/-- At $N = 2$, `fasNormalizedLCR` coincides with `twoPortNormalizedLCR`. -/
theorem fasNormalizedLCR_two_eq_twoPortNormalizedLCR {σ : ℝ} (hσ : 0 < σ) {μ : Fin 2 → ℝ}
    (hμ₁ : μ 1 ^ 2 < 1) {xth : ℝ} (hxth : 0 ≤ xth) :
    fasNormalizedLCR (N := 2) σ μ xth = twoPortNormalizedLCR σ (μ 1) xth :=
  fasLevelCrossingRateClosedForm_two_eq_twoPortFASLCRSeries hσ hμ₁ hxth

/-- Strict positivity of `twoPortNormalizedLCR` on the intended physical domain
($\sigma > 0$, $\mu^2 < 1$, $x_{\mathrm{th}} > 0$). -/
theorem twoPortNormalizedLCR_pos {σ μ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 < xth) :
    0 < twoPortNormalizedLCR σ μ xth :=
  twoPortFASLCRSeries_pos hσ one_pos hμ hxth

/-- Intended-domain witness covering the Section IV numerical regimes: for any $N \in \{2, 3, 4\}$,
$W \in \{0.1, 0.2, 0.3\}$, $\sigma = 1$, $f_D > 0$, and $x_{\mathrm{th}} \ge 0$, the Bessel
spatial correlation vector `spatialCorrelationVec N W` satisfies all hypotheses of the $N$-port
closed-form LCR theorem (`fasLevelCrossingRate_eq_closedForm`) and yields
`riceLevelCrossingRate ... / fD = fasNormalizedLCR 1 (spatialCorrelationVec N W) xth`. -/
theorem sectionIV_fasClosedForm_witness {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {W fD xth : ℝ} (hW : W ∈ ({1 / 10, 2 / 10, 3 / 10} : Set ℝ))
    (hfD : 0 < fD) (hxth : 0 ≤ xth) :
    spatialCorrelationVec N W 0 = 0 ∧
      (∀ k : Fin N, spatialCorrelationVec N W k ^ 2 < 1) ∧
      riceLevelCrossingRate
          (fasJointDerivativeEnvelopePDF (fun _ ↦ envelopeDerivativePDF 1 fD)
            (fasJointEnvelopePDF 1 (spatialCorrelationVec N W))) xth / fD =
        fasNormalizedLCR 1 (spatialCorrelationVec N W) xth := by
  have hW_mem : W ∈ Ioc (0 : ℝ) (38 / 100) := by
    rcases hW with rfl | rfl | rfl <;> constructor <;> norm_num
  refine ⟨spatialCorrelationVec_zero W,
    spatialCorrelationVec_sq_lt_one_of_mem_Ioc_038 hN hW_mem, ?_⟩
  rw [fasLevelCrossingRate_spatialCorrelationVec_eq_closedForm hN one_pos hfD.le hW_mem hxth,
    fasLevelCrossingRateClosedForm_div_fD_eq_fasNormalizedLCR 1 hfD.ne']

/-- Concrete Section IV two-port witness at $N = 2$, $W \in \{0.1, 0.2, 0.3\}$, $\sigma = 1$, and
$x_{\mathrm{th}} > 0$: the two-port normalized LCR equals the Rice-integral normalized LCR, is
strictly positive, and is strictly unimodal with a unique mode $x_* > 0$. -/
theorem sectionIV_twoPortNormalizedLCR_witness {W xth : ℝ}
    (hW : W ∈ ({1 / 10, 2 / 10, 3 / 10} : Set ℝ)) (hxth : 0 < xth) :
    0 < twoPortNormalizedLCR 1 (spatialCorrelation 2 W 1) xth ∧
      riceLevelCrossingRate
          (fasJointDerivativeEnvelopePDF (fun _ ↦ envelopeDerivativePDF 1 1)
            (fasJointEnvelopePDF (N := 2) 1 (spatialCorrelationVec 2 W))) xth =
        twoPortNormalizedLCR 1 (spatialCorrelation 2 W 1) xth ∧
      ∃! xm : ℝ, 0 < xm ∧
        (∀ x ∈ Ici (0 : ℝ), x ≠ xm →
          twoPortNormalizedLCR 1 (spatialCorrelation 2 W 1) x <
            twoPortNormalizedLCR 1 (spatialCorrelation 2 W 1) xm) ∧
        StrictMonoOn (twoPortNormalizedLCR 1 (spatialCorrelation 2 W 1)) (Icc 0 xm) ∧
        StrictAntiOn (twoPortNormalizedLCR 1 (spatialCorrelation 2 W 1)) (Ici xm) := by
  have hW_mem : W ∈ Ioc (0 : ℝ) (38 / 100) := by
    rcases hW with rfl | rfl | rfl <;> constructor <;> norm_num
  have hμ₁ : spatialCorrelation 2 W 1 ^ 2 < 1 := by
    have h := spatialCorrelationVec_sq_lt_one_of_mem_Ioc_038 (N := 2) le_rfl hW_mem 1
    simpa [spatialCorrelationVec_def] using h
  have hfn : twoPortNormalizedLCR 1 (spatialCorrelation 2 W 1) =
      twoPortFASLCRSeries 1 1 (spatialCorrelation 2 W 1) :=
    funext (twoPortNormalizedLCR_def 1 _)
  refine ⟨twoPortNormalizedLCR_pos one_pos hμ₁ hxth, ?_, ?_⟩
  · simpa [twoPortNormalizedLCR_def] using
      fasLevelCrossingRate_two_spatialCorrelationVec_eq_series one_pos zero_le_one hW_mem hxth.le
  · rw [hfn]
    exact existsUnique_mode_twoPortFASLCRSeries one_pos one_pos hμ₁

end Papers.arxiv_2205_01711
