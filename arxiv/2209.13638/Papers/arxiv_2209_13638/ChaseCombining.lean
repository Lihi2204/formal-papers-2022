module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Song, Zheng Shi, Qingping Dou,
   Guanghua Yang, Yunfei Li, Shaodan Ma, "Outage Probability Analysis of HARQ-Aided Terahertz
   Communications", arXiv:2209.13638 (v1), https://arxiv.org/abs/2209.13638. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import Papers.arxiv_2209_13638.ChannelModel
public import Papers.arxiv_2209_13638.ChaseCombiningMellin
public import Papers.arxiv_2209_13638.EnvelopeDistribution

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Exact Outage Probability Analysis of HARQ-CC-Aided Terahertz Communications

Formalizes Section III-B.1 ("HARQ-CC-Aided THz Communications — Exact analysis") of
`arXiv:2209.13638v1` (`thz-harq_202107042109.tex`, lines 167–232),
building on the single-round Laplace transform and Mellin–Barnes identities in
`Papers.«arxiv-2209.13638».ChaseCombiningMellin`: combined-SNR outage characterization
(`\eqref{eqn:mgf}`), MGF factorization (`\eqref{eqn:mgff}`), extended Fox's $H$-function
(`\eqref{eqn:HF}`), vertical contour integrability and right-half-plane decay, and exact HARQ-CC
outage probability (`\eqref{eqn:lap}`, `\eqref{eqn:lapp}`, `\eqref{eqn:harq_ccc}`).

## Main declarations

* `Papers.«arxiv-2209.13638».chaseCombiningOutageProb_eq_totalChaseSnr`,
  `Papers.«arxiv-2209.13638».chaseCombiningOutageProb_eq_zero_of_nonpos`
* `Papers.«arxiv-2209.13638».integral_cexp_neg_totalChaseSnr_eq_prod`
* `Papers.«arxiv-2209.13638».extendedFoxH`, `Papers.«arxiv-2209.13638».harqCCFoxH`,
  `Papers.«arxiv-2209.13638».singleRoundSnrLaplace_eq_harqCCFoxH`
* `Papers.«arxiv-2209.13638».hasHalfPlaneDecay_singleRoundSnrLaplace_pow_div`,
  `Papers.«arxiv-2209.13638».verticalIntegrable_singleRoundSnrLaplace_pow_div`
* `Papers.«arxiv-2209.13638».chaseCombiningOutageProb_eq_bromwichFoxH`

## Source correspondence

* `thz-harq_202107042109.tex` (`\label{sec:opa}`, lines 167–232):
  - `\eqref{eqn:mgf}`: `chaseCombiningOutageProb_eq_totalChaseSnr`,
    `chaseCombiningOutageProb_eq_zero_of_nonpos`.
  - `\eqref{eqn:mgff}`: `integral_cexp_neg_totalChaseSnr_eq_prod`.
  - `\eqref{eqn:HF}`: `extendedFoxH`.
  - `\eqref{eqn:lap}`, `\eqref{eqn:lapp}`, `\eqref{eqn:harq_ccc}`: `harqCCFoxH`,
    `singleRoundSnrLaplace_eq_harqCCFoxH`, `hasHalfPlaneDecay_singleRoundSnrLaplace_pow_div`,
    `verticalIntegrable_singleRoundSnrLaplace_pow_div`, `chaseCombiningOutageProb_eq_bromwichFoxH`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval ENNReal FourierTransform

namespace Papers.arxiv_2209_13638

/-! ### 1. HARQ-CC Outage Probability in Terms of Combined SNR -/

/-- **Combined-SNR outage characterization (`\eqref{eqn:mgf}`)**: for nonnegative SNR `0 ≤ ρ`
and target rate `R : ℝ`, the HARQ-CC outage probability `P_{out}^{CC} = Pr{I^{CC} < R}` equals
`Pr{γ < 2 ^ R - 1}` where `γ = totalChaseSnr ρ h_l (fun k ↦ h_pf k ω)`. -/
theorem chaseCombiningOutageProb_eq_totalChaseSnr {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (P : Measure Ω) {ρ : ℝ} (hρ : 0 ≤ ρ) (h_l : ℝ) (h_pf : Fin M → Ω → ℝ) (R : ℝ) :
    outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R =
      P.real {ω | totalChaseSnr ρ h_l (fun k ↦ h_pf k ω) < 2 ^ R - 1} := by
  rw [outageProb_def]; congr 1; ext ω
  simp only [mem_ofPred_eq, chaseCombiningMutualInfo_def]
  have hγ := totalChaseSnr_nonneg hρ h_l (fun k ↦ h_pf k ω)
  rw [Real.logb_lt_iff_lt_rpow one_lt_two (by linarith), lt_sub_iff_add_lt']

/-- For non-positive target rate `R ≤ 0` and `0 ≤ ρ`, the HARQ-CC outage probability vanishes. -/
theorem chaseCombiningOutageProb_eq_zero_of_nonpos {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (P : Measure Ω) {ρ : ℝ} (hρ : 0 ≤ ρ) (h_l : ℝ) (h_pf : Fin M → Ω → ℝ) {R : ℝ} (hR : R ≤ 0) :
    outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R = 0 := by
  rw [outageProb_def, show {ω | chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω) < R} = ∅ by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt,
      chaseCombiningMutualInfo_def]
    have hγ := totalChaseSnr_nonneg hρ h_l (fun k ↦ h_pf k ω)
    exact hR.trans (Real.logb_nonneg one_lt_two (by linarith)), measureReal_empty]

/-! ### 2. MGF Factorization Across Independent HARQ Rounds -/

/-- **MGF / Laplace transform factorization for HARQ-CC (`\eqref{eqn:mgff}`)**: across `M`
independent fast-fading HARQ rounds, `𝔼[exp(-t * γ)]` equals the `M`-th power of
`singleRoundSnrLaplace`. -/
theorem integral_cexp_neg_totalChaseSnr_eq_prod {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat : ℝ}
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat)
    (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) (ρ h_l : ℝ) (t : ℂ) :
    (∫ ω, Complex.exp (-t * (totalChaseSnr ρ h_l (fun k ↦ h_pf k ω) : ℂ)) ∂P) =
      (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t) ^ M := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-t * (instantaneousSnr ρ h_l x : ℂ))
  have hf_cont : Continuous f := by
    rw [show f = fun x : ℝ ↦ Complex.exp (-t * ((ρ * h_l ^ 2 * x ^ 2 : ℝ) : ℂ)) from
      funext fun x ↦ (by simp [f, instantaneousSnr_def])]; fun_prop
  have hterm : ∀ k : Fin M,
      (∫ ω, f |h_pf k ω| ∂P) = singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t := fun k ↦ by
    rw [singleRoundSnrLaplace_eq_integral_measure hμ hϕ hS hh ρ h_l t,
      ← (hfam.hasLaw_abs k).map_eq,
      integral_map (hfam.hasLaw_abs k).aemeasurable hf_cont.aestronglyMeasurable]
  rw [show (fun ω ↦ Complex.exp (-t * (totalChaseSnr ρ h_l (fun k ↦ h_pf k ω) : ℂ))) =
      fun ω ↦ ∏ k : Fin M, f |h_pf k ω| from funext fun ω ↦ by
    simp only [f, totalChaseSnr_def, instantaneousSnr_def, sq_abs, Complex.ofReal_sum,
      Finset.mul_sum, Complex.exp_sum],
    hfam.iIndepFun_abs.integral_fun_prod_comp (f := fun _ ↦ f)
      (fun k ↦ (hfam.hasLaw_abs k).aemeasurable) (fun _ ↦ hf_cont.aestronglyMeasurable)]
  simp [hterm]

/-! ### 3. Extended Fox's $H$-Function Representation -/

/-- **Extended Fox's $H$-function (`\eqref{eqn:HF}`)**: Mellin–Barnes vertical contour integral
$$H_{p,q}^{m,n}\!\left[ z \,\middle|\, \begin{matrix} (\alpha_j, A_j, a_j)_{1,p} \\
(\beta_j, B_j, b_j)_{1,q} \end{matrix} \right]
= \frac{1}{2\pi i} \int_{c - i\infty}^{c + i\infty}
  \frac{\prod_{j=1}^n \Gamma(1 - \alpha_j + A_j s)^{a_j}
        \prod_{j=1}^m \Gamma(\beta_j - B_j s)^{b_j}}
       {\prod_{j=n+1}^p \Gamma(\alpha_j - A_j s)^{a_j}
        \prod_{j=m+1}^q \Gamma(1 - \beta_j + B_j s)^{b_j}} z^s \, ds$$
along $\mathrm{Re}(s) = c$. -/
def extendedFoxH (m n p q : ℕ) (upper : Fin p → ℂ × ℂ × ℂ) (lower : Fin q → ℂ × ℂ × ℂ)
    (c : ℝ) (z : ℂ) : ℂ :=
  verticalLineIntegral c (fun s : ℂ ↦
    ((∏ j : Fin p, if (j : ℕ) < n then
        (Complex.Gamma (1 - (upper j).1 + (upper j).2.1 * s)) ^ (upper j).2.2 else 1) *
     (∏ j : Fin q, if (j : ℕ) < m then
        (Complex.Gamma ((lower j).1 - (lower j).2.1 * s)) ^ (lower j).2.2 else 1)) /
    ((∏ j : Fin p, if n ≤ (j : ℕ) then
        (Complex.Gamma ((upper j).1 - (upper j).2.1 * s)) ^ (upper j).2.2 else 1) *
     (∏ j : Fin q, if m ≤ (j : ℕ) then
        (Complex.Gamma (1 - (lower j).1 + (lower j).2.1 * s)) ^ (lower j).2.2 else 1)) * z ^ s)

/-- Unfolding lemma for `extendedFoxH`. -/
theorem extendedFoxH_def (m n p q : ℕ) (upper : Fin p → ℂ × ℂ × ℂ) (lower : Fin q → ℂ × ℂ × ℂ)
    (c : ℝ) (z : ℂ) :
    extendedFoxH m n p q upper lower c z =
      verticalLineIntegral c (fun s : ℂ ↦
        ((∏ j : Fin p, if (j : ℕ) < n then
            (Complex.Gamma (1 - (upper j).1 + (upper j).2.1 * s)) ^ (upper j).2.2 else 1) *
         (∏ j : Fin q, if (j : ℕ) < m then
            (Complex.Gamma ((lower j).1 - (lower j).2.1 * s)) ^ (lower j).2.2 else 1)) /
        ((∏ j : Fin p, if n ≤ (j : ℕ) then
            (Complex.Gamma ((upper j).1 - (upper j).2.1 * s)) ^ (upper j).2.2 else 1) *
         (∏ j : Fin q, if m ≤ (j : ℕ) then
            (Complex.Gamma (1 - (lower j).1 + (lower j).2.1 * s)) ^ (lower j).2.2 else 1)) *
        z ^ s) := by
  rfl

/-- Specialized extended Fox's $H$-function appearing in the single-round MGF and exact HARQ-CC
outage probability (`\eqref{eqn:harq_ccc}`), with upper parameters
`((1 - ϕ, 1, 1), (1 - μ, 1 / α, 1))`, lower parameters `((0, 1 / 2, 1), (-ϕ, 1, 1))`, and
Mellin–Barnes contour abscissa `-c` (corresponding under `s ↦ -s` to `Re(s) = c`). -/
def harqCCFoxH (α μ ϕ c : ℝ) (z : ℂ) : ℂ :=
  extendedFoxH 1 2 2 2
    ![(1 - (ϕ : ℂ), 1, 1), (1 - (μ : ℂ), 1 / (α : ℂ), 1)]
    ![(0, 1 / 2, 1), (-(ϕ : ℂ), 1, 1)] (-c) z

/-- Unfolding lemma for `harqCCFoxH`. -/
theorem harqCCFoxH_def (α μ ϕ c : ℝ) (z : ℂ) :
    harqCCFoxH α μ ϕ c z =
      extendedFoxH 1 2 2 2
        ![(1 - (ϕ : ℂ), 1, 1), (1 - (μ : ℂ), 1 / (α : ℂ), 1)]
        ![(0, 1 / 2, 1), (-(ϕ : ℂ), 1, 1)] (-c) z := by
  rfl

/-- Vertical contour evaluation of `harqCCFoxH` along `Re(s) = c`. -/
theorem harqCCFoxH_eq_verticalLineIntegral (α μ ϕ c : ℝ) (z : ℂ) :
    harqCCFoxH α μ ϕ c z =
      verticalLineIntegral c (fun s : ℂ ↦
        (Complex.Gamma (s / 2) * Complex.Gamma ((ϕ : ℂ) - s) *
          Complex.Gamma ((μ : ℂ) - s / (α : ℂ)) /
          Complex.Gamma (1 + (ϕ : ℂ) - s)) * z ^ (-s)) := by
  rw [harqCCFoxH_def, extendedFoxH_def, verticalLineIntegral_def, verticalLineIntegral_def]
  congr 1; rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_lt_succ, Nat.one_lt_succ_succ,
    lt_self_iff_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.cpow_one,
    show ¬ (2 ≤ (0 : ℕ)) by norm_num, show ¬ (2 ≤ (1 : ℕ)) by norm_num,
    show ¬ (1 ≤ (0 : ℕ)) by norm_num, show 1 ≤ (1 : ℕ) by norm_num, mul_one, one_mul]
  let s : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
  rw [show ((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = -s by dsimp [s]; push_cast; ring,
    show 1 - (1 - (ϕ : ℂ)) + -s = (ϕ : ℂ) - s by ring,
    show 1 - (1 - (μ : ℂ)) + (1 / (α : ℂ)) * -s = (μ : ℂ) - s / (α : ℂ) by ring,
    show (0 : ℂ) - (1 / 2 : ℂ) * -s = s / 2 by ring,
    show 1 - -(ϕ : ℂ) + -s = 1 + (ϕ : ℂ) - s by ring]
  congr 2; dsimp [s]; ring

/-- **Single-round SNR Laplace transform in terms of `harqCCFoxH` (`\eqref{eqn:Parr}`,
`\eqref{eqn:harq_ccc}`)**: for positive parameters `α, μ, ϕ, S_0, h_hat, ρ`, `h_l ≠ 0`,
`0 < t.re`, and `0 < c < min ϕ (α * μ)`, `singleRoundSnrLaplace` equals
`(ϕ / (2 * Γ(μ))) * harqCCFoxH α μ ϕ c ((ρ * h_l ^ 2 * t) ^ (1 / 2) *`
`(μ / (h_hat ^ α * S_0 ^ α)) ^ (-1 / α))`. -/
theorem singleRoundSnrLaplace_eq_harqCCFoxH {α μ ϕ S_0 h_hat ρ h_l c : ℝ} {t : ℂ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (ht : 0 < t.re)
    (hc0 : 0 < c) (hc1 : c < min ϕ (α * μ)) :
    singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t =
      ((ϕ / (2 * Real.Gamma μ) : ℝ) : ℂ) *
        harqCCFoxH α μ ϕ c
          ((((ρ * h_l ^ 2 : ℝ) : ℂ) * t) ^ (1 / 2 : ℂ) *
            (((μ / (h_hat ^ α * S_0 ^ α) : ℝ) : ℂ) ^ (-(1 / (α : ℂ))))) := by
  rw [singleRoundSnrLaplace_eq_mellinBarnes hα hμ hϕ hS hh hρ hhl ht hc0 hc1,
    harqCCFoxH_eq_verticalLineIntegral]

/-! ### 4. Bromwich Contour Inversion and Exact HARQ-CC Outage Probability -/

private lemma aestronglyMeasurable_Ioi_gt_of_ca {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] {η : ℝ}
    {f : ℝ → α} (hf : ∀ x : ℝ, η < x → ContinuousAt f x) :
    AEStronglyMeasurable f (volume.restrict (Ioi η)) :=
  ContinuousOn.aestronglyMeasurable (fun x hx ↦ (hf x hx).continuousWithinAt) measurableSet_Ioi

private lemma cexp_neg_mul_cpow_two_eq (c : ℝ) (z : ℂ) (x : ℝ) :
    Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ)) =
      Complex.exp (-((c : ℝ) : ℂ) * z * ((x ^ 2 : ℝ) : ℂ)) := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, Complex.ofReal_pow]

private lemma continuous_cexp_neg_mul_cpow_two (c : ℝ) (z : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ))) := by
  rw [funext (cexp_neg_mul_cpow_two_eq c z)]; fun_prop

private lemma re_neg_mul_cpow_two (c : ℝ) (z : ℂ) (x : ℝ) :
    (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ)).re = -(c * z.re) * x ^ 2 := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, ← Complex.ofReal_pow,
    show -((c : ℝ) : ℂ) * z * ((x ^ 2 : ℝ) : ℂ) =
      ((-(c * x ^ 2) : ℝ) : ℂ) * z by push_cast; ring, Complex.re_ofReal_mul]; ring

private lemma norm_cexp_neg_mul_cpow_two_le {q : ℝ} (hq : 0 < q) {t : ℂ} (ht : 0 < t.re) (x : ℝ) :
    ‖Complex.exp (-((q : ℝ) : ℂ) * t * (x : ℂ) ^ (2 : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, re_neg_mul_cpow_two]
  exact Real.exp_le_one_iff.2 (by have : 0 < q * t.re := mul_pos hq ht; nlinarith [sq_nonneg x])

private lemma continuousAt_ofReal_cpow_sub_one (w : ℂ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ (w - 1)) x :=
  (((Complex.continuous_ofReal.continuousOn).cpow_const
    (fun y hy ↦ Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hy)))) x hx).continuousAt
    (Ioi_mem_nhds hx)

private abbrev uigShape (α μ ϕ : ℝ) : ℝ := (α * μ - ϕ) / α

private abbrev uigScale (α μ S_0 h_hat : ℝ) : ℝ := μ / (h_hat ^ α * S_0 ^ α)

private abbrev uigCoeff (α μ ϕ S_0 h_hat : ℝ) : ℝ :=
  α * uigScale α μ S_0 h_hat ^ uigShape α μ ϕ

private def uigArg (α μ ϕ S_0 h_hat x : ℝ) : ℝ :=
  Real.upperIncompleteGamma (uigShape α μ ϕ) (μ * x ^ α / (S_0 ^ α * h_hat ^ α))

private lemma uigArg_eq (α μ ϕ S_0 h_hat x : ℝ) :
    uigArg α μ ϕ S_0 h_hat x =
      Real.upperIncompleteGamma (uigShape α μ ϕ) (uigScale α μ S_0 h_hat * x ^ α) := by
  dsimp [uigArg, uigScale]; congr 1; ring

private lemma uigArg_nonneg (α μ ϕ S_0 h_hat x : ℝ) : 0 ≤ uigArg α μ ϕ S_0 h_hat x :=
  Real.upperIncompleteGamma_nonneg _ _

private lemma continuousAt_uigArg {α μ ϕ S_0 h_hat x : ℝ}
    (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) (hx : 0 < x) :
    ContinuousAt (uigArg α μ ϕ S_0 h_hat) x :=
  ContinuousAt.comp (f := fun y : ℝ ↦ μ * y ^ α / (S_0 ^ α * h_hat ^ α))
    (g := Real.upperIncompleteGamma (uigShape α μ ϕ))
    ((Real.continuousOn_upperIncompleteGamma_Ioi _).continuousAt (Ioi_mem_nhds (by positivity)))
    ((continuousAt_const.mul (Real.continuousAt_rpow_const x α (Or.inl hx.ne'))).div_const _)

private lemma hasDerivAt_uigArg {α μ ϕ S_0 h_hat x : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) (hx : 0 < x) :
    HasDerivAt (uigArg α μ ϕ S_0 h_hat)
      (-uigCoeff α μ ϕ S_0 h_hat * x ^ (α * μ - ϕ - 1) *
        Real.exp (-uigScale α μ S_0 h_hat * x ^ α)) x := by
  let a : ℝ := uigShape α μ ϕ; let b : ℝ := uigScale α μ S_0 h_hat; have hb : 0 < b := by positivity
  rw [funext (uigArg_eq α μ ϕ S_0 h_hat)]
  refine ((Real.hasDerivAt_upperIncompleteGamma a (by positivity)).comp x
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul b)).congr_deriv ?_
  have hb_pow : (b * x ^ α) ^ (a - 1) * (b * (α * x ^ (α - 1))) =
      α * b ^ a * x ^ (α * μ - ϕ - 1) := by
    rw [Real.mul_rpow hb.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
      show b ^ (a - 1) * x ^ (α * (a - 1)) * (b * (α * x ^ (α - 1))) =
        α * (b ^ (a - 1) * b) * (x ^ (α * (a - 1)) * x ^ (α - 1)) by ring,
      ← Real.rpow_add_one hb.ne', sub_add_cancel, ← Real.rpow_add hx]
    congr 2; dsimp [a, uigShape]; field_simp [hα.ne']; ring
  calc
    -((b * x ^ α) ^ (a - 1) * Real.exp (-(b * x ^ α))) * (b * (α * x ^ (α - 1)))
      = -((b * x ^ α) ^ (a - 1) * (b * (α * x ^ (α - 1)))) * Real.exp (-b * x ^ α) := by ring
    _ = -α * b ^ a * x ^ (α * μ - ϕ - 1) * Real.exp (-b * x ^ α) := by rw [hb_pow]; ring
    _ = -uigCoeff α μ ϕ S_0 h_hat * x ^ (α * μ - ϕ - 1) *
          Real.exp (-uigScale α μ S_0 h_hat * x ^ α) := by dsimp [uigCoeff, a, b]; ring

private lemma integrableOn_rpow_mul_exp_neg_rpow_Ioi {r b α : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ x ^ (r - 1) * Real.exp (-b * x ^ α)) (Ioi 0) := by
  have himg : (fun x : ℝ ↦ x ^ α) '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ Real.rpow_pos_of_pos hx _, fun hu ↦ ⟨u ^ (1 / α),
      Real.rpow_pos_of_pos hu _, by rw [← Real.rpow_mul hu.le, one_div_mul_cancel hα.ne',
        Real.rpow_one]⟩⟩
  have h1 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
    (s := r / α) (c := b) (a := 0) (div_pos hr hα) hb le_rfl
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).hasDerivWithinAt)
      (fun x₁ hx₁ x₂ hx₂ h ↦
        (Real.rpow_left_inj (le_of_lt hx₁) (le_of_lt hx₂) hα.ne').1 h)] at h1
  refine IntegrableOn.congr_fun (h1.const_mul (1 / α)) (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := hx; simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity), ← Real.rpow_mul hx0.le, ← mul_assoc, ← mul_assoc]
  congr 1
  · rw [show (1 / α) * (α * x ^ (α - 1)) * x ^ (α * (r / α - 1)) =
        ((1 / α) * α) * (x ^ (α - 1) * x ^ (α * (r / α - 1))) by ring,
      one_div_mul_cancel hα.ne', one_mul, ← Real.rpow_add hx0]
    congr 1; field_simp [hα.ne']; ring
  · congr 2; ring

private lemma integrableOn_rpow_mul_upperIncompleteGamma_rpow {α μ ϕ S_0 h_hat r : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hr : 0 < r) (hhar : 0 < (α * μ + r - ϕ) / α) :
    IntegrableOn (fun x : ℝ ↦ x ^ (r - 1) * uigArg α μ ϕ S_0 h_hat x) (Ioi 0) := by
  have hm := mellin_upperIncompleteGamma_rpow_eq (s := (r : ℂ)) (ϕ := ϕ) hα hμ hS hh
    (by simpa using hr) (by simpa using hhar)
  have hc_pos : 0 < μ / (h_hat ^ α * S_0 ^ α) := by positivity
  have hrhs_ne : (1 / (r : ℂ)) *
      (((μ / (h_hat ^ α * S_0 ^ α) : ℝ) : ℂ) ^ (-(r : ℂ) / (α : ℂ))) *
      Complex.Gamma (((α * μ : ℂ) + (r : ℂ) - ϕ) / (α : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (one_div_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'))
      fun h ↦ Complex.ofReal_ne_zero.2 hc_pos.ne' ((Complex.cpow_eq_zero_iff _ _).1 h).1)
      (Complex.Gamma_ne_zero_of_re_pos ?_)
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal]
    simpa [div_eq_mul_inv] using hhar
  have hc_int : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((r : ℂ) - 1) *
      (uigArg α μ ϕ S_0 h_hat x : ℂ)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by dsimp [uigArg, uigShape]; rw [hm]; exact hrhs_ne)
  refine IntegrableOn.congr_fun hc_int.norm (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
    Real.norm_of_nonneg (uigArg_nonneg _ _ _ _ _ x), sub_re, one_re, Complex.ofReal_re]

private lemma integrableOn_Ioi_of_le_rpow_uig {α μ ϕ S_0 h_hat r : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hr : 0 < r) (hhar : 0 < (α * μ + r - ϕ) / α) {g : ℝ → ℂ}
    (hg_cont : ∀ x : ℝ, 0 < x → ContinuousAt g x)
    (hg_le : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ x ^ (r - 1) * uigArg α μ ϕ S_0 h_hat x) :
    IntegrableOn g (Ioi 0) :=
  (integrableOn_rpow_mul_upperIncompleteGamma_rpow hα hμ hS hh hr hhar).mono'
    (aestronglyMeasurable_Ioi_gt_of_ca hg_cont)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hg_le x hx)

private lemma setIntegral_rpow_uig_mono {α μ ϕ S_0 h_hat r : ℝ} {s : Set ℝ}
    (hs : s ⊆ Ioi 0) (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hr : 0 < r) (hhar : 0 < (α * μ + r - ϕ) / α) :
    (∫ x in s, x ^ (r - 1) * uigArg α μ ϕ S_0 h_hat x) ≤
      ∫ x in Ioi (0 : ℝ), x ^ (r - 1) * uigArg α μ ϕ S_0 h_hat x :=
  setIntegral_mono_set (integrableOn_rpow_mul_upperIncompleteGamma_rpow hα hμ hS hh hr hhar)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.rpow_nonneg hx.le _) (uigArg_nonneg _ _ _ _ _ x))
    hs.eventuallySubset

private lemma norm_singleRound_integrand_le {α μ ϕ S_0 h_hat q : ℝ} {t : ℂ}
    (hq : 0 < q) (ht : 0 < t.re) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ ((ϕ : ℂ) - 1) * Complex.exp (-((q : ℝ) : ℂ) * t * (x : ℂ) ^ (2 : ℂ)) *
      (uigArg α μ ϕ S_0 h_hat x : ℂ)‖ ≤ x ^ (ϕ - 1) * uigArg α μ ϕ S_0 h_hat x := by
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real,
    Real.norm_of_nonneg (uigArg_nonneg _ _ _ _ _ x), sub_re, one_re, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Real.rpow_nonneg hx.le _) (norm_cexp_neg_mul_cpow_two_le hq ht x))
    (uigArg_nonneg _ _ _ _ _ x)

private lemma integrableOn_singleRound_integrand {α μ ϕ S_0 h_hat ρ h_l : ℝ} {t : ℂ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (ht : 0 < t.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((ϕ : ℂ) - 1) *
      Complex.exp (-((ρ * h_l ^ 2 : ℝ) : ℂ) * t * (x : ℂ) ^ (2 : ℂ)) *
      (uigArg α μ ϕ S_0 h_hat x : ℂ)) (Ioi 0) :=
  integrableOn_Ioi_of_le_rpow_uig hα hμ hS hh hϕ
    ((div_pos_iff_of_pos_right hα).2 (by nlinarith [mul_pos hα hμ]))
    (fun x hx ↦ ((continuousAt_ofReal_cpow_sub_one ϕ hx).mul
      (continuous_cexp_neg_mul_cpow_two (ρ * h_l ^ 2) t).continuousAt).mul
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_uigArg hμ hS hh hx)))
    (fun _ hx ↦ norm_singleRound_integrand_le (mul_pos hρ (sq_pos_of_ne_zero hhl)) ht hx)

private lemma upperIncompleteGamma_anti_Ioi (a : ℝ) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) :
    Real.upperIncompleteGamma a u₂ ≤ Real.upperIncompleteGamma a u₁ := by
  rw [Real.upperIncompleteGamma_eq_integral hu₁.le,
    Real.upperIncompleteGamma_eq_integral (hu₁.trans_le hu₁₂).le]
  exact setIntegral_mono_set (Real.integrableOn_rpow_mul_exp_neg_Ioi hu₁)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt (hu₁.trans hs)) _) (Real.exp_nonneg _))
    (Ioi_subset_Ioi hu₁₂).eventuallySubset

private def uigWeightedDeriv (α μ ϕ S_0 h_hat x : ℝ) : ℝ :=
  (ϕ - 2) * x ^ (ϕ - 3) * uigArg α μ ϕ S_0 h_hat x -
    uigCoeff α μ ϕ S_0 h_hat * x ^ (α * μ - 3) * Real.exp (-uigScale α μ S_0 h_hat * x ^ α)

private lemma continuousAt_uigWeightedDeriv {α μ ϕ S_0 h_hat x : ℝ}
    (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) (hx : 0 < x) :
    ContinuousAt (uigWeightedDeriv α μ ϕ S_0 h_hat) x :=
  ((continuousAt_const.mul (Real.continuousAt_rpow_const x (ϕ - 3) (Or.inl hx.ne'))).mul
    (continuousAt_uigArg hμ hS hh hx)).sub
    ((continuousAt_const.mul (Real.continuousAt_rpow_const x (α * μ - 3) (Or.inl hx.ne'))).mul
      (Real.continuous_exp.continuousAt.comp
        ((Real.continuousAt_rpow_const x α (Or.inl hx.ne')).const_mul (-uigScale α μ S_0 h_hat))))

private lemma abs_uigWeightedDeriv_le {α μ ϕ S_0 h_hat η x r : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hη : 0 < η) (hx : η < x) (hr : r ≤ 0) :
    |uigWeightedDeriv α μ ϕ S_0 h_hat x| ≤
      |ϕ - 2| * η ^ r * (x ^ (ϕ - r - 3) * uigArg α μ ϕ S_0 h_hat x) +
      uigCoeff α μ ϕ S_0 h_hat * η ^ r *
        (x ^ (α * μ - r - 3) * Real.exp (-uigScale α μ S_0 h_hat * x ^ α)) := by
  have hx0 : 0 < x := hη.trans hx
  have hxr : x ^ r ≤ η ^ r := Real.rpow_le_rpow_of_nonpos hη hx.le hr
  have hp1 : x ^ (ϕ - 3) ≤ η ^ r * x ^ (ϕ - r - 3) := by
    rw [(show x ^ (ϕ - 3) = x ^ (r + (ϕ - r - 3)) by congr 1; ring).trans
      (Real.rpow_add hx0 r (ϕ - r - 3))]; gcongr
  have hp2 : x ^ (α * μ - 3) ≤ η ^ r * x ^ (α * μ - r - 3) := by
    rw [(show x ^ (α * μ - 3) = x ^ (r + (α * μ - r - 3)) by congr 1; ring).trans
      (Real.rpow_add hx0 r (α * μ - r - 3))]; gcongr
  have hg_nn : 0 ≤ uigArg α μ ϕ S_0 h_hat x := uigArg_nonneg _ _ _ _ _ x
  dsimp [uigWeightedDeriv, uigCoeff]; refine (abs_sub _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _), abs_of_nonneg hg_nn,
    abs_of_nonneg (Real.exp_nonneg _), abs_of_pos hα,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < uigScale α μ S_0 h_hat) _)]
  calc |ϕ - 2| * x ^ (ϕ - 3) * uigArg α μ ϕ S_0 h_hat x +
          α * uigScale α μ S_0 h_hat ^ uigShape α μ ϕ * x ^ (α * μ - 3) *
            Real.exp (-uigScale α μ S_0 h_hat * x ^ α)
      ≤ |ϕ - 2| * (η ^ r * x ^ (ϕ - r - 3)) * uigArg α μ ϕ S_0 h_hat x +
          α * uigScale α μ S_0 h_hat ^ uigShape α μ ϕ * (η ^ r * x ^ (α * μ - r - 3)) *
            Real.exp (-uigScale α μ S_0 h_hat * x ^ α) := by gcongr
    _ = |ϕ - 2| * η ^ r * (x ^ (ϕ - r - 3) * uigArg α μ ϕ S_0 h_hat x) +
          α * uigScale α μ S_0 h_hat ^ uigShape α μ ϕ * η ^ r *
            (x ^ (α * μ - r - 3) * Real.exp (-uigScale α μ S_0 h_hat * x ^ α)) := by ring

private lemma integral_Ioi_singleRound_bound {α μ ϕ S_0 h_hat ρ h_l σ₁ η : ℝ} {t : ℂ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (hσ₁ : 0 < σ₁) (ht : σ₁ ≤ t.re) (hη : 0 < η) :
    ‖∫ x in Ioi η, (x : ℂ) ^ ((ϕ : ℂ) - 1) *
        Complex.exp (-((ρ * h_l ^ 2 : ℝ) : ℂ) * t * (x : ℂ) ^ (2 : ℂ)) *
        (uigArg α μ ϕ S_0 h_hat x : ℂ)‖ ≤
      (1 / (2 * (ρ * h_l ^ 2) * ‖t‖)) *
        (η ^ (ϕ - 2) * uigArg α μ ϕ S_0 h_hat η +
          ∫ x in Ioi η, |uigWeightedDeriv α μ ϕ S_0 h_hat x|) := by
  let q : ℝ := ρ * h_l ^ 2; have hq : 0 < q := mul_pos hρ (sq_pos_of_ne_zero hhl)
  have ht_pos : 0 < t.re := hσ₁.trans_le ht
  have ht_ne : t ≠ 0 := by intro h; simp [h] at ht_pos
  have hnorm_t : σ₁ ≤ ‖t‖ := ht.trans (Complex.re_le_norm t)
  let g := uigArg α μ ϕ S_0 h_hat; let h : ℝ → ℝ := fun x ↦ x ^ (ϕ - 2) * g x
  let h' := uigWeightedDeriv α μ ϕ S_0 h_hat
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-((q : ℝ) : ℂ) * t * (x : ℂ) ^ (2 : ℂ))
  let F : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((ϕ : ℂ) - 1) * E x * (g x : ℂ)
  let v : ℝ → ℂ := fun x ↦ (-1 / (2 * (q : ℂ) * t)) * E x
  let v' : ℝ → ℂ := fun x ↦ (x : ℂ) * E x
  have hv_norm : ∀ x : ℝ, ‖v x‖ ≤ (1 / (2 * q * ‖t‖)) * Real.exp (-(q * σ₁) * x ^ 2) := fun x ↦ by
    dsimp [v, E]; rw [norm_mul, norm_div, norm_neg, norm_one, norm_mul, norm_mul, norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hq.le, Complex.norm_exp, re_neg_mul_cpow_two]
    have hqσ : q * σ₁ ≤ q * t.re := mul_le_mul_of_nonneg_left ht hq.le
    have : Real.exp (-(q * t.re) * x ^ 2) ≤ Real.exp (-(q * σ₁) * x ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])
    gcongr
  have hv_norm_le : ∀ x : ℝ, ‖v x‖ ≤ 1 / (2 * q * ‖t‖) := fun x ↦
    (hv_norm x).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (by have : 0 < q * σ₁ := mul_pos hq hσ₁; nlinarith [sq_nonneg x])))
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    have hd_pow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (2 : ℂ)) (2 * (x : ℂ)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) (((2 * x : ℝ) : ℂ)) x :=
        ((hasDerivAt_pow 2 x).congr_deriv (by simp)).ofReal_comp
      convert h1 using 1
      · ext y; rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
          Complex.cpow_natCast, Complex.ofReal_pow]
      · push_cast; ring
    refine (((hd_pow.const_mul (-((q : ℝ) : ℂ) * t)).cexp).const_mul
      (-1 / (2 * (q : ℂ) * t))).congr_deriv ?_
    dsimp [v', E]; field_simp [Complex.ofReal_ne_zero.2 hq.ne', ht_ne]
  have h_ibp : ∀ R : ℝ, η ≤ R →
      (∫ x in Ioc η R, F x) =
        (h R : ℂ) * v R - (h η : ℂ) * v η - ∫ x in Ioc η R, (h' x : ℂ) * v x := fun R hηR ↦ by
    rw [← intervalIntegral.integral_of_le hηR, ← intervalIntegral.integral_of_le hηR,
      intervalIntegral.integral_congr (g := fun x : ℝ ↦ (h x : ℂ) * v' x) fun x hx ↦ by
        rw [uIcc_of_le hηR] at hx; have hx0 : 0 < x := hη.trans_le hx.1; dsimp [F, h, v']
        have hx_pow : ((x ^ (ϕ - 2) : ℝ) : ℂ) * (x : ℂ) = (x : ℂ) ^ ((ϕ : ℂ) - 1) := by
          have h1 : (x : ℂ) ^ ((ϕ - 2 : ℝ) : ℂ) * (x : ℂ) ^ (1 : ℂ) = (x : ℂ) ^ ((ϕ : ℂ) - 1) := by
            rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hx0.ne')]; congr 1; push_cast; ring
          simpa [Complex.ofReal_cpow hx0.le] using h1
        push_cast; rw [← hx_pow]; ring]
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by rw [uIcc_of_le hηR]; exact Complex.continuous_ofReal.comp_continuousOn fun x hx ↦
        ((Real.continuousAt_rpow_const x (ϕ - 2) (Or.inl (hη.trans_le hx.1).ne')).mul
          (continuousAt_uigArg hμ hS hh (hη.trans_le hx.1))).continuousWithinAt)
      (fun x _ ↦ (hv_deriv x).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [min_eq_left hηR, max_eq_right hηR] at hx; have hx0 : 0 < x := hη.trans hx.1
        refine (((by convert Real.hasDerivAt_rpow_const (Or.inl hx0.ne') using 2; ring :
            HasDerivAt (fun y : ℝ ↦ y ^ (ϕ - 2)) ((ϕ - 2) * x ^ (ϕ - 3)) x).mul
          (hasDerivAt_uigArg hα hμ hS hh hx0)).congr_deriv ?_).ofReal_comp
        have hx_merge : x ^ (ϕ - 2) * x ^ (α * μ - ϕ - 1) = x ^ (α * μ - 3) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        dsimp [h', uigWeightedDeriv]; rw [← hx_merge]; ring)
      (fun x _ ↦ hv_deriv x)
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hηR]; exact Complex.continuous_ofReal.comp_continuousOn fun x hx ↦
          (continuousAt_uigWeightedDeriv hμ hS hh (hη.trans_le hx.1)).continuousWithinAt))
      ((by dsimp [v', E]; simp_rw [cexp_neg_mul_cpow_two_eq]; fun_prop :
          Continuous v').intervalIntegrable η R)
  have hh'_int : IntegrableOn h' (Ioi η) := by
    refine (((((integrableOn_rpow_mul_upperIncompleteGamma_rpow (ϕ := ϕ) hα hμ hS hh hϕ
      ((div_pos_iff_of_pos_right hα).2 (by nlinarith [mul_pos hα hμ]))).mono_set
      (Ioi_subset_Ioi hη.le)).const_mul (|ϕ - 2| * η ^ (-2 : ℝ))).add
      (((integrableOn_rpow_mul_exp_neg_rpow_Ioi (by positivity : 0 < α * μ)
        (by positivity : 0 < uigScale α μ S_0 h_hat) hα).mono_set
        (Ioi_subset_Ioi hη.le)).const_mul (uigCoeff α μ ϕ S_0 h_hat * η ^ (-2 : ℝ)))).mono'
      (aestronglyMeasurable_Ioi_gt_of_ca fun x hx ↦
        continuousAt_uigWeightedDeriv hμ hS hh (hη.trans hx)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; rw [Real.norm_eq_abs]
    refine (abs_uigWeightedDeriv_le hα hμ hS hh hη hx (by norm_num : (-2 : ℝ) ≤ 0)).trans_eq ?_
    rw [show ϕ - (-2 : ℝ) - 3 = ϕ - 1 by ring, show α * μ - (-2 : ℝ) - 3 = α * μ - 1 by ring]; rfl
  let Rseq : ℕ → ℝ := fun n ↦ max η 1 + (n : ℝ)
  have hR_tendsto : Tendsto Rseq atTop atTop :=
    tendsto_atTop_add_const_left atTop (max η 1) tendsto_natCast_atTop_atTop
  have h_lim_Ioi : ∀ {G : ℝ → ℂ}, IntegrableOn G (Ioi η) →
      Tendsto (fun n ↦ ∫ x in Ioc η (Rseq n), G x) atTop (𝓝 (∫ x in Ioi η, G x)) :=
    fun {G} hG_int ↦ by
      have h_ind : ∀ n : ℕ, (∫ x in Ioc η (Rseq n), G x) =
          ∫ x in Ioi η, (Ioc η (Rseq n)).indicator G x := fun n ↦ by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi,
          Set.indicator_indicator, inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
      simp_rw [h_ind]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖G x‖)
        (Eventually.of_forall fun n ↦ hG_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Ioc η (Rseq n) <;> simp [hx])
        hG_int.norm (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
      exact tendsto_const_nhds.congr' (((hR_tendsto.eventually (eventually_ge_atTop x)).mono
        fun n hn ↦ ⟨hx, hn⟩).mono fun n hn ↦ (Set.indicator_of_mem hn G).symm)
  have h_lim_bdry : Tendsto (fun n ↦ (h (Rseq n) : ℂ) * v (Rseq n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; obtain ⟨k, hk⟩ := exists_nat_ge (ϕ / 2)
    let c₀ : ℝ := q * σ₁ / ((k + 1 : ℕ) : ℝ)
    let C_b : ℝ := (1 / (2 * q * ‖t‖)) * g 1 * (c₀⁻¹ ^ (k + 1))
    refine squeeze_zero (g := fun n : ℕ ↦ C_b * (Rseq n) ^ (-2 : ℝ)) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
        hR_tendsto).const_mul C_b)
    have hRn1 : 1 ≤ Rseq n := (le_max_right η 1).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
    have hRn0 : 0 < Rseq n := zero_lt_one.trans_le hRn1
    have hg_le : g (Rseq n) ≤ g 1 := by
      dsimp [g]; rw [uigArg_eq, uigArg_eq]
      exact upperIncompleteGamma_anti_Ioi _ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow zero_le_one hRn1 hα.le) (by positivity))
    have hexp_le : Real.exp (-(q * σ₁) * (Rseq n) ^ 2) ≤
        c₀⁻¹ ^ (k + 1) * (Rseq n) ^ (-2 * ((k + 1 : ℕ) : ℝ)) := by
      let z : ℝ := c₀ * (Rseq n) ^ 2; have hz : 0 < z := by positivity
      have hexp1 : Real.exp (-z) ≤ z⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ hz (by linarith [Real.add_one_le_exp z])
      rw [show -(q * σ₁) * (Rseq n) ^ 2 = ((k + 1 : ℕ) : ℝ) * (-z) by dsimp [z, c₀]; field_simp,
        Real.exp_nat_mul]
      calc
        (Real.exp (-z)) ^ (k + 1) ≤ (z⁻¹) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 _
        _ = c₀⁻¹ ^ (k + 1) * (Rseq n) ^ (-2 * ((k + 1 : ℕ) : ℝ)) := by
          dsimp [z]; rw [mul_inv, mul_pow]; congr 1
          rw [← Real.rpow_natCast (Rseq n) 2, ← Real.rpow_neg hRn0.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hRn0.le]; congr 1
    have h1_nn : 0 ≤ (Rseq n) ^ (ϕ - 2) * g 1 :=
      mul_nonneg (Real.rpow_nonneg hRn0.le _) (uigArg_nonneg _ _ _ _ _ 1)
    have hCb_nn : 0 ≤ C_b :=
      mul_nonneg (mul_nonneg (by positivity) (uigArg_nonneg _ _ _ _ _ 1)) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hRn0.le _) (uigArg_nonneg _ _ _ _ _ (Rseq n)))]
    calc
      (Rseq n) ^ (ϕ - 2) * g (Rseq n) * ‖v (Rseq n)‖
        ≤ (Rseq n) ^ (ϕ - 2) * g 1 *
            ((1 / (2 * q * ‖t‖)) * (c₀⁻¹ ^ (k + 1) * (Rseq n) ^ (-2 * ((k + 1 : ℕ) : ℝ)))) := by
            gcongr
            exact (hv_norm (Rseq n)).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ = C_b * ((Rseq n) ^ (ϕ - 2) * (Rseq n) ^ (-2 * ((k + 1 : ℕ) : ℝ))) := by dsimp [C_b]; ring
      _ ≤ C_b * (Rseq n) ^ (-2 : ℝ) := by
            gcongr; rw [← Real.rpow_add hRn0]
            exact Real.rpow_le_rpow_of_exponent_le hRn1 (by push_cast; linarith)
  have hh'v_int : IntegrableOn (fun x : ℝ ↦ (h' x : ℂ) * v x) (Ioi η) :=
    (hh'_int.norm.const_mul (1 / (2 * q * ‖t‖))).mono'
      (aestronglyMeasurable_Ioi_gt_of_ca fun x hx ↦
        (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_uigWeightedDeriv hμ hS hh (hη.trans hx))).mul (hv_deriv x).continuousAt)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          rw [norm_mul, Complex.norm_real]
          exact (mul_le_mul_of_nonneg_left (hv_norm_le x) (norm_nonneg _)).trans_eq (by ring))
  have h_eq : (∫ x in Ioi η, F x) = 0 - (h η : ℂ) * v η - ∫ x in Ioi η, (h' x : ℂ) * v x :=
    tendsto_nhds_unique
      (h_lim_Ioi ((integrableOn_singleRound_integrand hα hμ hϕ hS hh hρ hhl ht_pos).mono_set
        (Ioi_subset_Ioi hη.le)))
      (((h_lim_bdry.sub tendsto_const_nhds).sub (h_lim_Ioi hh'v_int)).congr fun n ↦
        (h_ibp (Rseq n)
          ((le_max_left η 1).trans (le_add_of_nonneg_right (Nat.cast_nonneg n)))).symm)
  rw [h_eq, zero_sub, sub_eq_add_neg, ← neg_add, norm_neg]
  have h_b1 : ‖(h η : ℂ) * v η‖ ≤ (1 / (2 * q * ‖t‖)) * (η ^ (ϕ - 2) * g η) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hη.le _) (uigArg_nonneg _ _ _ _ _ η))]
    exact (mul_le_mul_of_nonneg_left (hv_norm_le η)
      (mul_nonneg (Real.rpow_nonneg hη.le _) (uigArg_nonneg _ _ _ _ _ η))).trans_eq (by ring)
  have h_b2 : (∫ x in Ioi η, ‖(h' x : ℂ) * v x‖) ≤ (1 / (2 * q * ‖t‖)) * ∫ x in Ioi η, |h' x| := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hh'v_int.norm (hh'_int.norm.const_mul _) measurableSet_Ioi
      fun x _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hv_norm_le x) (abs_nonneg _)).trans_eq (by ring)
  calc
    ‖(h η : ℂ) * v η + ∫ x in Ioi η, (h' x : ℂ) * v x‖
      ≤ ‖(h η : ℂ) * v η‖ + ∫ x in Ioi η, ‖(h' x : ℂ) * v x‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_integral_le_integral_norm _) _)
    _ ≤ (1 / (2 * q * ‖t‖)) * (η ^ (ϕ - 2) * g η + ∫ x in Ioi η, |h' x|) := by linarith

private lemma norm_singleRoundSnrLaplace_le_of_lt {α μ ϕ S_0 h_hat ρ h_l σ₁ δ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (hσ₁ : 0 < σ₁)
    (hδ0 : 0 < δ) (h2δ_le : 2 * δ ≤ 2) (h2δ_lt_min : 2 * δ < min ϕ (α * μ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, σ₁ ≤ t.re →
      ‖singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t‖ ≤ C * ‖t‖ ^ (-δ) := by
  have h2δ_lt_ϕ : 2 * δ < ϕ := lt_of_lt_of_le h2δ_lt_min (min_le_left _ _)
  have h2δ_lt_αμ : 2 * δ < α * μ := lt_of_lt_of_le h2δ_lt_min (min_le_right _ _)
  have hϕ_har : 0 < (α * μ + (ϕ - 2 * δ) - ϕ) / α := (div_pos_iff_of_pos_right hα).2 (by linarith)
  let q : ℝ := ρ * h_l ^ 2; have hq : 0 < q := mul_pos hρ (sq_pos_of_ne_zero hhl)
  let b := uigScale α μ S_0 h_hat; let K := uigCoeff α μ ϕ S_0 h_hat
  let g := uigArg α μ ϕ S_0 h_hat; let h' := uigWeightedDeriv α μ ϕ S_0 h_hat
  let p : ℝ := ϕ - 2 * δ - 1; let r : ℝ := 2 * δ - 2
  have hr0 : r ≤ 0 := by dsimp [r]; linarith
  have hg_int : IntegrableOn (fun x : ℝ ↦ x ^ p * g x) (Ioi 0) :=
    integrableOn_rpow_mul_upperIncompleteGamma_rpow hα hμ hS hh (by linarith) hϕ_har
  have hexp_int : IntegrableOn (fun x : ℝ ↦
      x ^ (α * μ - 2 * δ - 1) * Real.exp (-b * x ^ α)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow_Ioi (by positivity) (by positivity) hα
  let I₁ : ℝ := ∫ x in Ioi (0 : ℝ), x ^ p * g x
  let I₂ : ℝ := ∫ x in Ioi (0 : ℝ), x ^ (α * μ - 2 * δ - 1) * Real.exp (-b * x ^ α)
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (uigArg_nonneg _ _ _ _ _ x)
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_nonneg _)
  let c₀ : ℝ := min ((1 / 2 : ℝ) ^ p) 1
  have hc₀_pos : 0 < c₀ := lt_min (Real.rpow_pos_of_pos one_half_pos _) zero_lt_one
  let C_step : ℝ := |ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)| *
    (I₁ + (1 / (2 * q)) * (2 * I₁ / c₀ + |ϕ - 2| * I₁ + K * I₂))
  have hC_step_nn : 0 ≤ C_step := by dsimp [C_step]; positivity
  refine ⟨C_step, hC_step_nn, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t.re := hσ₁.trans_le ht
  have hnorm_t : σ₁ ≤ ‖t‖ := ht.trans (Complex.re_le_norm t)
  have ht_norm_pos : 0 < ‖t‖ := hσ₁.trans_le hnorm_t
  let η : ℝ := ‖t‖ ^ (-(1 / 2 : ℝ)); have hη_pos : 0 < η := Real.rpow_pos_of_pos ht_norm_pos _
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-((q : ℝ) : ℂ) * t * (x : ℂ) ^ (2 : ℂ))
  let F : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((ϕ : ℂ) - 1) * E x * (g x : ℂ)
  have hF_full_int := integrableOn_singleRound_integrand hα hμ hϕ hS hh hρ hhl ht_pos
  have h_small : ‖∫ x in Ioc 0 η, F x‖ ≤ I₁ * ‖t‖ ^ (-δ) := by
    refine ((norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hF_full_int.mono_set Ioc_subset_Ioi_self).norm
        ((hg_int.mono_set Ioc_subset_Ioi_self).const_mul (η ^ (2 * δ))) measurableSet_Ioc
        fun x hx ↦ ?_)).trans ?_
    · refine (norm_singleRound_integrand_le hq ht_pos hx.1).trans ?_
      rw [(show x ^ (ϕ - 1) * g x = x ^ (2 * δ) * (x ^ p * g x) by
        rw [← mul_assoc, ← Real.rpow_add hx.1]; congr 2; dsimp [p]; ring)]
      have := mul_nonneg (Real.rpow_nonneg hx.1.le p) (uigArg_nonneg α μ ϕ S_0 h_hat x)
      have hx0 := hx.1.le; have := hx.2; gcongr
    · rw [integral_const_mul, show η ^ (2 * δ) = ‖t‖ ^ (-δ) by
        dsimp [η]; rw [← Real.rpow_mul ht_norm_pos.le]; congr 1; ring, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (setIntegral_rpow_uig_mono Ioc_subset_Ioi_self hα hμ hS hh (by linarith) hϕ_har)
        (Real.rpow_nonneg ht_norm_pos.le _)
  have h_bdry_g : η ^ (ϕ - 2) * g η ≤ (2 * I₁ / c₀) * η ^ r := by
    have h_sub : Ioc (η / 2) η ⊆ Ioi (0 : ℝ) := fun _ h ↦ lt_trans (by linarith) h.1
    have h_mono : (∫ _ in Ioc (η / 2) η, c₀ * η ^ p * g η) ≤ ∫ x in Ioc (η / 2) η, x ^ p * g x := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hg_int.mono_set h_sub) measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := lt_trans (by linarith) hx.1
      have hg_le : g η ≤ g x := by
        dsimp [g]; rw [uigArg_eq, uigArg_eq]
        exact upperIncompleteGamma_anti_Ioi _ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hx.2 hα.le) (by positivity))
      have hratio : x / η ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨(le_div_iff₀ hη_pos).2 (by linarith [hx.1]), (div_le_one hη_pos).2 hx.2⟩
      have hc₀_le : c₀ ≤ (x / η) ^ p := by
        by_cases hexp : 0 ≤ p
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hratio.1 hexp)
        · push Not at hexp; exact (min_le_right _ _).trans ((Real.one_rpow _).symm.trans_le
            (Real.rpow_le_rpow_of_nonpos (by positivity) hratio.2 hexp.le))
      have hr_le : c₀ * η ^ p ≤ x ^ p :=
        (mul_le_mul_of_nonneg_right hc₀_le (Real.rpow_nonneg hη_pos.le _)).trans_eq
          (by rw [← Real.mul_rpow (by positivity) hη_pos.le, div_mul_cancel₀ _ hη_pos.ne'])
      have := uigArg_nonneg α μ ϕ S_0 h_hat η; gcongr
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), show η - η / 2 = η / 2 by ring] at h_mono
    have h_half : (η / 2) * (c₀ * η ^ p * g η) ≤ I₁ :=
      h_mono.trans (setIntegral_rpow_uig_mono h_sub hα hμ hS hh (by linarith) hϕ_har)
    have h_g_le : g η ≤ (2 * I₁ / c₀) * η ^ (2 * δ - ϕ) := by
      have h_half' : (η / 2) * c₀ * η ^ p * g η ≤ I₁ := by linarith
      refine ((le_div_iff₀' (by positivity)).2 h_half').trans_eq ?_
      rw [show η ^ (2 * δ - ϕ) = (η ^ (ϕ - 2 * δ))⁻¹ by
            rw [← Real.rpow_neg hη_pos.le]; congr 1; ring,
        show (η / 2) * c₀ * η ^ p = (1 / 2) * c₀ * (η * η ^ p) by ring,
        show η * η ^ p = η ^ (ϕ - 2 * δ) by
          rw [← Real.rpow_one_add' hη_pos.le (by dsimp [p]; linarith : 1 + p ≠ 0)]
          congr 1; dsimp [p]; ring]
      field_simp [hη_pos.ne', hc₀_pos.ne']
    refine (mul_le_mul_of_nonneg_left h_g_le (Real.rpow_nonneg hη_pos.le _)).trans_eq ?_
    rw [← mul_left_comm, ← Real.rpow_add hη_pos]; congr 2; dsimp [r]; ring
  have h_tail_int : (∫ x in Ioi η, |h' x|) ≤ (|ϕ - 2| * I₁ + K * I₂) * η ^ r := by
    have h_pt : ∀ x ∈ Ioi η, |h' x| ≤ |ϕ - 2| * η ^ r * (x ^ p * g x) +
        K * η ^ r * (x ^ (α * μ - 2 * δ - 1) * Real.exp (-b * x ^ α)) := fun x hx ↦
      (abs_uigWeightedDeriv_le hα hμ hS hh hη_pos hx hr0).trans_eq (by
        rw [show ϕ - r - 3 = p by dsimp [p, r]; ring,
          show α * μ - r - 3 = α * μ - 2 * δ - 1 by dsimp [r]; ring])
    have h_dom := ((hg_int.mono_set (Ioi_subset_Ioi hη_pos.le)).const_mul (|ϕ - 2| * η ^ r)).add
      ((hexp_int.mono_set (Ioi_subset_Ioi hη_pos.le)).const_mul (K * η ^ r))
    have h_mono := setIntegral_mono_on (h_dom.mono'
      (ContinuousOn.aestronglyMeasurable (fun x hx ↦
        (continuousAt_uigWeightedDeriv hμ hS hh (hη_pos.trans hx)).norm.continuousWithinAt)
        measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          dsimp [h']; rw [abs_abs]; exact h_pt x hx))
      h_dom measurableSet_Ioi h_pt
    simp only [Pi.add_apply] at h_mono
    rw [integral_add ((hg_int.mono_set (Ioi_subset_Ioi hη_pos.le)).const_mul _)
        ((hexp_int.mono_set (Ioi_subset_Ioi hη_pos.le)).const_mul _),
      integral_const_mul, integral_const_mul] at h_mono
    have h_s1 := setIntegral_rpow_uig_mono (Ioi_subset_Ioi hη_pos.le)
      hα hμ hS hh (by linarith) hϕ_har
    have h_s2 : (∫ x in Ioi η, x ^ (α * μ - 2 * δ - 1) * Real.exp (-b * x ^ α)) ≤ I₂ :=
      setIntegral_mono_set hexp_int (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))
        (Ioi_subset_Ioi hη_pos.le).eventuallySubset
    refine h_mono.trans ?_
    calc
      |ϕ - 2| * η ^ r * (∫ x in Ioi η, x ^ p * g x) +
          K * η ^ r * (∫ x in Ioi η, x ^ (α * μ - 2 * δ - 1) * Real.exp (-b * x ^ α))
        ≤ |ϕ - 2| * η ^ r * I₁ + K * η ^ r * I₂ := by gcongr
      _ = (|ϕ - 2| * I₁ + K * I₂) * η ^ r := by ring
  have h_large : ‖∫ x in Ioi η, F x‖ ≤
      ((1 / (2 * q)) * (2 * I₁ / c₀ + |ϕ - 2| * I₁ + K * I₂)) * ‖t‖ ^ (-δ) := by
    have hη_pow2 : (1 / ‖t‖) * η ^ r = ‖t‖ ^ (-δ) := by
      dsimp [η, r]; rw [one_div, ← Real.rpow_neg_one ‖t‖, ← Real.rpow_mul ht_norm_pos.le,
        ← Real.rpow_add ht_norm_pos]; congr 1; ring
    refine (integral_Ioi_singleRound_bound hα hμ hϕ hS hh hρ hhl hσ₁ ht hη_pos).trans ?_
    calc
      (1 / (2 * q * ‖t‖)) * (η ^ (ϕ - 2) * g η + ∫ x in Ioi η, |h' x|)
        ≤ (1 / (2 * q * ‖t‖)) * ((2 * I₁ / c₀) * η ^ r + (|ϕ - 2| * I₁ + K * I₂) * η ^ r) := by
            gcongr
      _ = ((1 / (2 * q)) * (2 * I₁ / c₀ + |ϕ - 2| * I₁ + K * I₂)) * ((1 / ‖t‖) * η ^ r) := by ring
      _ = _ := by rw [hη_pow2]
  rw [singleRoundSnrLaplace_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    setIntegral_congr_fun measurableSet_Ioi (g := F) fun x _ ↦ by
      dsimp [F, E, g, uigArg, q]; congr 2
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring,
    ← Ioc_union_Ioi_eq_Ioi hη_pos.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_full_int.mono_set Ioc_subset_Ioi_self)
      (hF_full_int.mono_set (Ioi_subset_Ioi hη_pos.le))]
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add h_small h_large)) (abs_nonneg _)).trans_eq ?_
  dsimp [C_step]; ring

/-- Half-plane analyticity and `O(1 / (1 + ‖t‖)^2)` decay for `(1 / t) * MGF(t)^M` on
`{t : ℂ | 0 < t.re}` whenever `M ≥ 1` and `2 < min ϕ (α * μ) * M`, justifying Bromwich
contour inversion (`\eqref{eqn:lap}`, `\eqref{eqn:lapp}`). -/
theorem hasHalfPlaneDecay_singleRoundSnrLaplace_pow_div
    {α μ ϕ S_0 h_hat ρ h_l : ℝ} {M : ℕ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (hM : 1 ≤ M) (hM_decay : 2 < min ϕ (α * μ) * (M : ℝ)) :
    HasHalfPlaneDecay 0 0
      (fun t : ℂ ↦ (1 / t) * (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t) ^ M) := by
  refine ⟨fun t ht ↦ (((differentiableAt_const (1 : ℂ)).div differentiableAt_id
      (by intro h; simp [id] at h; simp [h] at ht)).mul
    (((differentiableOn_singleRoundSnrLaplace hα hμ hϕ hS hh hρ hhl) t ht).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ht) |>.pow M))
      |>.differentiableWithinAt, fun σ₁ hσ₁ ↦ ?_⟩
  let δ : ℝ := 1 / (M : ℝ); have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hM)
  have h2δ_le : 2 * δ ≤ 2 := by
    dsimp [δ]; rw [← div_eq_mul_one_div, div_le_iff₀ hM_pos]
    have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM; linarith
  have h2δ_lt_min : 2 * δ < min ϕ (α * μ) := by
    rw [show 2 * δ = 2 / (M : ℝ) by dsimp [δ]; ring, div_lt_iff₀ hM_pos]; exact hM_decay
  obtain ⟨C_step, hC_step_nn, h_step⟩ := norm_singleRoundSnrLaplace_le_of_lt
    hα hμ hϕ hS hh hρ hhl hσ₁ (one_div_pos.2 hM_pos) h2δ_le h2δ_lt_min
  refine ⟨C_step ^ M * (1 + 1 / σ₁) ^ 2,
    mul_nonneg (pow_nonneg hC_step_nn M) (sq_nonneg _), fun t ht ↦ ?_⟩
  have hnorm_t : σ₁ ≤ ‖t‖ := ht.trans (Complex.re_le_norm t)
  have ht_norm_pos : 0 < ‖t‖ := hσ₁.trans_le hnorm_t
  rw [norm_mul, norm_div, norm_one, norm_pow]
  have h_pow : ‖singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t‖ ^ M ≤
      C_step ^ M * ‖t‖ ^ (-1 : ℝ) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h_step t ht) M).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (‖t‖ ^ (-δ)) M, ← Real.rpow_mul ht_norm_pos.le]
    congr 2; dsimp [δ]; field_simp [hM_pos.ne']
  have h_1t : 1 + ‖t‖ ≤ (1 + 1 / σ₁) * ‖t‖ := by
    have : 1 ≤ (1 / σ₁) * ‖t‖ := by rw [one_div_mul_eq_div]; exact (one_le_div hσ₁).2 hnorm_t
    linarith
  calc
    (1 / ‖t‖) * ‖singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t‖ ^ M
      ≤ (1 / ‖t‖) * (C_step ^ M * ‖t‖ ^ (-1 : ℝ)) := by gcongr
    _ = C_step ^ M * (1 / ‖t‖ ^ 2) := by rw [Real.rpow_neg_one]; ring
    _ ≤ C_step ^ M * ((1 + 1 / σ₁) ^ 2 / (1 + ‖t‖) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC_step_nn M)
        rw [div_le_div_iff₀ (sq_pos_of_pos ht_norm_pos) (sq_pos_of_pos (by positivity)),
          one_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h_1t 2
    _ = C_step ^ M * (1 + 1 / σ₁) ^ 2 / (1 + ‖t‖) ^ 2 := by ring

private lemma integrable_max_one_abs_rpow_neg {p : ℝ} (hp : 1 < p) :
    Integrable (fun y : ℝ ↦ (max 1 |y|) ^ (-p)) volume := by
  let f : ℝ → ℝ := fun y ↦ (max 1 |y|) ^ (-p)
  have hf_ioc : IntegrableOn f (Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioc
    simp [f, abs_of_pos hy.1, max_eq_left hy.2]
  have hf_ioi1 : IntegrableOn f (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : 0 < y := zero_lt_one.trans hy
    simp [f, abs_of_pos hy0, max_eq_right (le_of_lt hy)]
  have hf_ioi : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hf_ioc.union hf_ioi1
  have h1 : Integrable (Set.indicator (Ioi 0) f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hf_ioi
  have h2 : Integrable (fun y : ℝ ↦ Set.indicator (Ioi 0) f (-y)) volume := h1.comp_neg
  have hsub : {y : ℝ | Set.indicator (Ioi 0) f y + Set.indicator (Ioi 0) f (-y) ≠ f y} ⊆
      {(0 : ℝ)} := fun y hy ↦ by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have : Set.indicator (Ioi 0) f y + Set.indicator (Ioi 0) f (-y) = f y := by
        simp [Set.indicator_of_notMem (notMem_Ioi.2 hlt.le),
          Set.indicator_of_mem (mem_Ioi.2 (neg_pos.2 hlt)), f, abs_neg]
      exact hy this
    · have : Set.indicator (Ioi 0) f y + Set.indicator (Ioi 0) f (-y) = f y := by
        simp [Set.indicator_of_mem (mem_Ioi.2 hgt),
          Set.indicator_of_notMem (notMem_Ioi.2 (neg_nonpos.2 hgt.le)), f]
      exact hy this
  exact (h1.add h2).congr (ae_iff.2 (measure_mono_null hsub (measure_singleton (0 : ℝ))))

/-- **Vertical-line $L^1$ integrability for all `M ≥ 1` and all `α, μ, ϕ > 0`**: for any positive
channel parameters and `0 < σ`, `(1 / t) * (singleRoundSnrLaplace ... t) ^ M` is integrable
along `Re(t) = σ`, with decay exponent `-(1 + M * δ) < -1` (`δ = min(ϕ/4, αμ/4, 1/2)`). -/
theorem verticalIntegrable_singleRoundSnrLaplace_pow_div
    {α μ ϕ S_0 h_hat ρ h_l σ : ℝ} {M : ℕ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (hσ : 0 < σ) (hM : 1 ≤ M) :
    Complex.VerticalIntegrable
      (fun t : ℂ ↦ (1 / t) * (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t) ^ M) σ := by
  let δ : ℝ := min (min ϕ (α * μ) / 4) (1 / 2)
  have hmin : 0 < min ϕ (α * μ) := lt_min hϕ (mul_pos hα hμ)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have h2δ_le : 2 * δ ≤ 2 := by
    have : δ ≤ 1 / 2 := min_le_right _ _; linarith
  have h2δ_lt_min : 2 * δ < min ϕ (α * μ) := by
    have : δ ≤ min ϕ (α * μ) / 4 := min_le_left _ _; linarith
  obtain ⟨C, hC_nn, hbound⟩ := norm_singleRoundSnrLaplace_le_of_lt
    hα hμ hϕ hS hh hρ hhl hσ hδ0 h2δ_le h2δ_lt_min
  let p : ℝ := 1 + (M : ℝ) * δ
  have hp : 1 < p := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM
    dsimp [p]; nlinarith
  let K : ℝ := C ^ M * max (σ ^ (-p)) 1
  have hF_diff : DifferentiableOn ℂ
      (fun t : ℂ ↦ (1 / t) * (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t) ^ M)
      {t : ℂ | 0 < t.re} := by
    intro t ht
    exact (((differentiableAt_const (1 : ℂ)).div differentiableAt_id
        (by intro h; simp [id] at h; simp [h] at ht)).mul
      (((differentiableOn_singleRoundSnrLaplace hα hμ hϕ hS hh hρ hhl) t ht).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ht) |>.pow M))
      |>.differentiableWithinAt
  have hF_cont : Continuous (fun y : ℝ ↦
      (1 / ((σ : ℂ) + (y : ℂ) * Complex.I)) *
        (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l ((σ : ℂ) + (y : ℂ) * Complex.I)) ^ M) :=
    hF_diff.continuousOn.comp_continuous (by fun_prop) fun _ ↦ by simpa using hσ
  refine ((integrable_max_one_abs_rpow_neg hp).const_mul K).mono' hF_cont.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  let t : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have ht_re : σ ≤ t.re := by simp [t]
  have ht_norm_ge_σ : σ ≤ ‖t‖ := ht_re.trans (Complex.re_le_norm t)
  have ht_norm_pos : 0 < ‖t‖ := hσ.trans_le ht_norm_ge_σ
  have ht_norm_ge_y : |y| ≤ ‖t‖ := by
    simpa [t] using Complex.abs_im_le_norm t
  have h_step : ‖(1 / t) * (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t) ^ M‖ ≤
      C ^ M * ‖t‖ ^ (-p) := by
    rw [norm_mul, norm_div, norm_one, norm_pow]
    calc
      (1 / ‖t‖) * ‖singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t‖ ^ M
        ≤ (1 / ‖t‖) * (C * ‖t‖ ^ (-δ)) ^ M := by gcongr; exact hbound t ht_re
      _ = C ^ M * (‖t‖ ^ (-1 : ℝ) * ‖t‖ ^ (-(M : ℝ) * δ)) := by
            rw [mul_pow, ← Real.rpow_natCast (‖t‖ ^ (-δ)) M, ← Real.rpow_mul ht_norm_pos.le,
              one_div, Real.rpow_neg_one, show -δ * (M : ℝ) = -(M : ℝ) * δ by ring]; ring
      _ = C ^ M * ‖t‖ ^ (-p) := by
            rw [← Real.rpow_add ht_norm_pos]; congr 2; dsimp [p]; ring
  have h_rpow : ‖t‖ ^ (-p) ≤ max (σ ^ (-p)) 1 * (max 1 |y|) ^ (-p) := by
    rcases le_or_gt |y| 1 with hy1 | hy1
    · rw [max_eq_left hy1, Real.one_rpow, mul_one]
      exact (Real.rpow_le_rpow_of_nonpos hσ ht_norm_ge_σ (by linarith)).trans (le_max_left _ _)
    · rw [max_eq_right hy1.le]
      have h_le : ‖t‖ ^ (-p) ≤ |y| ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hy1) ht_norm_ge_y (by linarith)
      exact h_le.trans (by
        calc
          |y| ^ (-p) = 1 * |y| ^ (-p) := (one_mul _).symm
          _ ≤ max (σ ^ (-p)) 1 * |y| ^ (-p) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg y) _))
  exact h_step.trans ((mul_le_mul_of_nonneg_left h_rpow (pow_nonneg hC_nn M)).trans_eq
    (by dsimp [K]; ring))

private lemma aemeasurable_instantaneousSnr {M : ℕ} {α μ ϕ S_0 h_hat : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_pf : Fin M → Ω → ℝ} (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat)
    (ρ h_l : ℝ) (k : Fin M) :
    AEMeasurable (fun ω ↦ instantaneousSnr ρ h_l (h_pf k ω)) P := by
  rw [show (fun ω ↦ instantaneousSnr ρ h_l (h_pf k ω)) =
      fun ω ↦ ρ * h_l ^ 2 * (|h_pf k ω| * |h_pf k ω|) from
    funext fun ω ↦ (by simp [instantaneousSnr_def, sq])]
  exact ((hfam.hasLaw_abs k).aemeasurable.mul (hfam.hasLaw_abs k).aemeasurable).const_mul _

private lemma aemeasurable_totalChaseSnr {M : ℕ} {α μ ϕ S_0 h_hat : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_pf : Fin M → Ω → ℝ} (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat)
    (ρ h_l : ℝ) :
    AEMeasurable (fun ω ↦ totalChaseSnr ρ h_l (fun k ↦ h_pf k ω)) P := by
  rw [show (fun ω ↦ totalChaseSnr ρ h_l (fun k ↦ h_pf k ω)) =
      fun ω ↦ ∑ k : Fin M, instantaneousSnr ρ h_l (h_pf k ω) from
    funext fun ω ↦ totalChaseSnr_def ρ h_l _]
  exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ aemeasurable_instantaneousSnr hfam ρ h_l k

private lemma continuous_cdf_of_atom_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {γ : Ω → ℝ} (haemeas : AEMeasurable γ P)
    (h_atom : ∀ x : ℝ, P {ω | γ ω = x} = 0) :
    Continuous (fun x : ℝ ↦ P.real {ω | γ ω < x}) := by
  let F : ℝ → ℝ := fun x ↦ P.real {ω | γ ω < x}
  have hF_mono : Monotone F := fun _ _ hab ↦ measureReal_mono (fun _ hω ↦ lt_of_lt_of_le hω hab)
  rw [continuous_iff_continuousAt]; intro x
  have h_anti : Antitone (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := fun _ _ hmn ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have h_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_left : Tendsto F (𝓝[<] x) (𝓝 (F x)) := by
    let u : ℕ → ℝ := fun n ↦ x - 1 / ((n : ℝ) + 1)
    have hu_lt : ∀ n : ℕ, u n < x := fun n ↦ by
      dsimp [u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hu_lim : Tendsto u atTop (𝓝 x) := by simpa [u] using tendsto_const_nhds.sub h_lim
    have hP := tendsto_measure_iUnion_atTop (μ := P) (s := fun n ↦ γ ⁻¹' Iio (u n))
      fun _ _ hmn ↦ Set.preimage_mono (Iio_subset_Iio (sub_le_sub_left (h_anti hmn) x))
    rw [← show (γ ⁻¹' Iio x) = ⋃ n : ℕ, (γ ⁻¹' Iio (u n)) by
      ext ω; simp only [mem_preimage, mem_Iio, mem_iUnion]
      exact ⟨fun hlt ↦ ((tendsto_order.1 hu_lim).1 (γ ω) hlt).exists,
        fun ⟨n, hn⟩ ↦ hn.trans (hu_lt n)⟩] at hP
    have hFu : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F x)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp hP
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hFu) ε hε
    refine ⟨x - u N, sub_pos.2 (hu_lt N), fun {y} hy hdist ↦ ?_⟩
    have huN_lt : u N < y := by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy)] at hdist; linarith
    have hN0 := hN N le_rfl
    rw [Real.dist_eq,
      abs_of_nonpos (sub_nonpos.2 ((hF_mono huN_lt.le).trans (hF_mono hy.le)))] at hN0
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hF_mono hy.le))]
    have := hF_mono huN_lt.le; linarith
  have h_right : Tendsto F (𝓝[>] x) (𝓝 (F x)) := by
    let v : ℕ → ℝ := fun n ↦ x + 1 / ((n : ℝ) + 1)
    have hv_gt : ∀ n : ℕ, x < v n := fun n ↦ by
      dsimp [v]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hv_lim : Tendsto v atTop (𝓝 x) := by simpa [v] using tendsto_const_nhds.add h_lim
    have hP := tendsto_measure_iInter_atTop (μ := P) (s := fun n ↦ γ ⁻¹' Iio (v n))
      (fun _ ↦ haemeas.nullMeasurable measurableSet_Iio)
      (fun _ _ hmn ↦ Set.preimage_mono (Iio_subset_Iio (add_le_add_right (h_anti hmn) x)))
      ⟨0, measure_ne_top P _⟩
    rw [show (⋂ n : ℕ, (γ ⁻¹' Iio (v n))) = (γ ⁻¹' Iic x) by
          ext ω; simp only [mem_iInter, mem_preimage, mem_Iio, mem_Iic]
          exact ⟨fun hall ↦ ge_of_tendsto' hv_lim fun n ↦ (mem_Iio.1 (hall n)).le,
            fun hle n ↦ hle.trans_lt (hv_gt n)⟩,
        show P (γ ⁻¹' Iic x) = P (γ ⁻¹' Iio x) by
          rw [(show (γ ⁻¹' Iic x) = (γ ⁻¹' Iio x) ∪ {ω | γ ω = x} by
            ext ω; simp [le_iff_lt_or_eq])]
          exact le_antisymm ((measure_union_le _ _).trans (by simp [h_atom x]))
            (measure_mono subset_union_left)] at hP
    have hFv : Tendsto (fun n ↦ F (v n)) atTop (𝓝 (F x)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp hP
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hFv) ε hε
    refine ⟨v N - x, sub_pos.2 (hv_gt N), fun {y} hy hdist ↦ ?_⟩
    have hy_lt : y < v N := by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy)] at hdist; linarith
    have hN0 := hN N le_rfl
    rw [Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 ((hF_mono hy.le).trans (hF_mono hy_lt.le)))] at hN0
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hF_mono hy.le))]
    have := hF_mono hy_lt.le; linarith
  exact continuousAt_iff_continuous_left'_right'.2 ⟨h_left, h_right⟩

private lemma continuousOn_totalChaseSnr_cdf {M : ℕ} {α μ ϕ S_0 h_hat ρ h_l : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h_pf : Fin M → Ω → ℝ} (hM : 1 ≤ M) (hρ : 0 < ρ) (hhl : h_l ≠ 0)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    ContinuousOn
      (fun x : ℝ ↦ P.real {ω | totalChaseSnr ρ h_l (fun k ↦ h_pf k ω) < x}) (Ioi 0) := by
  refine (continuous_cdf_of_atom_zero P
    (aemeasurable_totalChaseSnr hfam ρ h_l) fun x ↦ ?_).continuousOn
  let k₀ : Fin M := ⟨0, hM⟩
  let X : Ω → ℝ := fun ω ↦ instantaneousSnr ρ h_l (h_pf k₀ ω)
  let Y : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.univ.erase k₀, instantaneousSnr ρ h_l (h_pf k ω)
  have hae := aemeasurable_instantaneousSnr hfam ρ h_l
  have hY_meas := Finset.aemeasurable_fun_sum (Finset.univ.erase k₀) fun k _ ↦ hae k
  have h_ms : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = x} :=
    isClosed_eq (continuous_fst.add continuous_snd) continuous_const |>.measurableSet
  rw [show {ω | totalChaseSnr ρ h_l (fun k ↦ h_pf k ω) = x} =
        (fun ω ↦ (Y ω, X ω)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = x} by
      ext ω; simp only [mem_ofPred_eq, mem_preimage, X, Y, totalChaseSnr_def]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), add_comm],
    ← Measure.map_apply_of_aemeasurable (hY_meas.prodMk (hae k₀)) h_ms,
    (indepFun_iff_map_prod_eq_prod_map_map hY_meas (hae k₀)).1 (by
      have h0 := ProbabilityTheory.iIndepFun.indepFun_finsetSum_of_notMem₀
        (hfam.iIndepFun_instantaneousSnr ρ h_l) hae (Finset.notMem_erase k₀ Finset.univ)
      rwa [show (∑ j ∈ Finset.univ.erase k₀, fun ω ↦ instantaneousSnr ρ h_l (h_pf j ω)) = Y from
        funext fun ω ↦ Finset.sum_apply ω (Finset.univ.erase k₀) _] at h0),
    Measure.prod_apply h_ms, lintegral_congr fun y ↦ ?_, lintegral_zero]
  rw [show Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = x} = {x - y} by
      ext u; simp [eq_sub_iff_add_eq, add_comm],
    Measure.map_apply_of_aemeasurable (hae k₀) (measurableSet_singleton _)]
  let q : ℝ := ρ * h_l ^ 2; have hq : 0 < q := mul_pos hρ (sq_pos_of_ne_zero hhl)
  by_cases hz : x - y ≤ 0
  · refine measure_mono_null (fun ω hω ↦ ?_) (by
      rw [← Measure.map_apply_of_aemeasurable (hfam.hasLaw_abs k₀).aemeasurable measurableSet_Iic,
        (hfam.hasLaw_abs k₀).map_eq]; exact alphaMuPointingMeasure_Iic_zero α μ ϕ S_0 h_hat)
    simp only [mem_preimage, mem_singleton_iff, instantaneousSnr_def] at hω
    have : h_pf k₀ ω ^ 2 = 0 := by nlinarith [sq_nonneg (h_pf k₀ ω)]
    exact abs_nonpos_iff.2 (sq_eq_zero_iff.1 this)
  · push Not at hz; let r : ℝ := Real.sqrt ((x - y) / q)
    refine measure_mono_null (fun ω hω ↦ ?_) (by
      rw [← Measure.map_apply_of_aemeasurable (hfam.hasLaw_abs k₀).aemeasurable
          (measurableSet_singleton r), (hfam.hasLaw_abs k₀).map_eq,
        alphaMuPointingMeasure_def, withDensity_apply _ (measurableSet_singleton r)]; simp)
    simp only [mem_preimage, mem_singleton_iff, instantaneousSnr_def] at hω ⊢
    have hsq : |h_pf k₀ ω| ^ 2 = (x - y) / q := by
      rw [sq_abs]; exact (eq_div_iff hq.ne').2 (by dsimp [q] at *; linarith)
    dsimp [r]; rw [← hsq, Real.sqrt_sq (abs_nonneg _)]

private lemma integral_Ioi_cexp_neg_mul_totalChaseSnr_cdf {M : ℕ} {α μ ϕ S_0 h_hat ρ h_l : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h_pf : Fin M → Ω → ℝ} (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) {z : ℂ} (hz : 0 < z.re)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) *
        (P.real {ω | totalChaseSnr ρ h_l (fun k ↦ h_pf k ω) < x} : ℂ) =
      (1 / z) * (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l z) ^ M := by
  have hz_ne : z ≠ 0 := by intro h; simp [h] at hz
  let γ : Ω → ℝ := fun ω ↦ totalChaseSnr ρ h_l (fun k ↦ h_pf k ω)
  have hγ_nn : ∀ ω : Ω, 0 ≤ γ ω := fun ω ↦ totalChaseSnr_nonneg hρ.le h_l _
  have haemeas_γ : AEMeasurable γ P := aemeasurable_totalChaseSnr hfam ρ h_l
  let γ₀ : Ω → ℝ := haemeas_γ.mk γ; have hγ_ae : γ =ᵐ[P] γ₀ := haemeas_γ.ae_eq_mk
  have hγ₀_meas : Measurable γ₀ := haemeas_γ.measurable_mk
  let Φ : ℝ × Ω → ℂ := fun p ↦ if γ₀ p.2 < p.1 then Complex.exp (-z * (p.1 : ℂ)) else 0
  have hΦ_meas : Measurable Φ :=
    Measurable.ite (measurableSet_lt (hγ₀_meas.comp measurable_snd) measurable_fst)
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp measurable_fst)
      measurable_const
  have hΦ_int : Integrable Φ ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hz) 0).mul_prod
      (integrable_const (1 : ℝ))).mono' hΦ_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Φ]
    split_ifs
    · rw [mul_one, Complex.norm_exp, show (-z * (p.1 : ℂ)).re = -z.re * p.1 by
        rw [mul_comm, Complex.re_ofReal_mul, Complex.neg_re]; ring]
    · rw [norm_zero, mul_one]; exact (Real.exp_pos _).le
  have hswap := MeasureTheory.integral_integral_swap (f := fun x ω ↦ Φ (x, ω)) hΦ_int
  have hlhs : (∫ x in Ioi (0 : ℝ), ∫ ω, Φ (x, ω) ∂P) =
      ∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (P.real {ω | γ ω < x} : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    let A : Set Ω := {ω | γ₀ ω < x}
    have hA_meas : MeasurableSet A := measurableSet_lt hγ₀_meas measurable_const
    have hA_eq : P A = P {ω | γ ω < x} := measure_congr (hγ_ae.mono fun ω hω ↦
      by change (γ₀ ω < x) ↔ (γ ω < x); simp [hω])
    rw [show (fun ω ↦ Φ (x, ω)) = A.indicator (fun _ ↦ Complex.exp (-z * (x : ℂ))) from
        funext fun ω ↦ by by_cases hω : γ₀ ω < x <;> simp [Φ, A, hω],
      integral_indicator hA_meas, setIntegral_const, Complex.real_smul,
      Measure.real_def, Measure.real_def, hA_eq, mul_comm]
  have hrhs : (∫ ω, ∫ x in Ioi (0 : ℝ), Φ (x, ω) ∂volume ∂P) =
      (1 / z) * (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l z) ^ M := by
    have h_inner_exp : ∀ a : ℝ,
        ∫ x in Ioi a, Complex.exp (-z * (x : ℂ)) = (1 / z) * Complex.exp (-z * (a : ℂ)) := by
      intro a
      let G : ℝ → ℂ := fun x ↦ -(1 / z) * Complex.exp (-z * (x : ℂ))
      have hderiv : ∀ x ∈ Ici a, HasDerivAt G (Complex.exp (-z * (x : ℂ))) x := fun x _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ -z * (y : ℂ)) (-z) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)
        refine (hlin.cexp.const_mul (-(1 / z))).congr_deriv ?_
        field_simp [hz_ne]
      have hint_exp : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) (Ioi a) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hz) a).mono'
          ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)))
            |>.continuousOn.aestronglyMeasurable measurableSet_Ioi)
          (Eventually.of_forall fun x ↦ by
            rw [Complex.norm_exp, show (-z * (x : ℂ)).re = -z.re * x by
              rw [mul_comm, Complex.re_ofReal_mul, Complex.neg_re]; ring])
      have hlim : Tendsto G atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h_exp0 : Tendsto (fun x : ℝ ↦ ‖-(1 / z)‖ * Real.exp (-z.re * x)) atTop (𝓝 0) := by
          simpa using ((Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hz))).const_mul ‖-(1 / z)‖)
        refine h_exp0.congr (fun x ↦ ?_)
        rw [norm_mul, Complex.norm_exp, show (-z * (x : ℂ)).re = -z.re * x by
          rw [mul_comm, Complex.re_ofReal_mul, Complex.neg_re]; ring]
      simpa [G] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_exp hlim
    have h_ae_eq : (fun ω ↦ ∫ x in Ioi (0 : ℝ), Φ (x, ω)) =ᵐ[P]
        fun ω ↦ (1 / z) * Complex.exp (-z * (γ ω : ℂ)) := by
      filter_upwards [hγ_ae] with ω hω
      have hγ₀_nn : 0 ≤ γ₀ ω := hω ▸ hγ_nn ω
      have h_ind : (fun x : ℝ ↦ Φ (x, ω)) =
          (Ioi (γ₀ ω)).indicator (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) := by
        ext x; by_cases hx : γ₀ ω < x <;> simp [Φ, hx]
      rw [h_ind, setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi hγ₀_nn), h_inner_exp (γ₀ ω), ← hω]
    rw [integral_congr_ae h_ae_eq, integral_const_mul,
      integral_cexp_neg_totalChaseSnr_eq_prod hfam hμ hϕ hS hh ρ h_l z]
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- **Exact HARQ-CC outage probability via Bromwich contour inversion and extended Fox's
$H$-function (`\eqref{eqn:lap}`, `\eqref{eqn:lapp}`, `\eqref{eqn:harq_ccc}`)**: for `M ≥ 1`
independent fast-fading rounds, positive parameters `α, μ, ϕ, S_0, h_hat, ρ`, `h_l ≠ 0`,
Bromwich abscissa `0 < σ`, Mellin–Barnes abscissa `0 < c < min ϕ (α * μ)`, and target rate
`0 < R`, `outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R` equals
the Bromwich inverse Laplace transform of `(1 / t) * ((ϕ / (2 * Γ(μ))) * harqCCFoxH ...) ^ M`
at `2 ^ R - 1`. -/
theorem chaseCombiningOutageProb_eq_bromwichFoxH {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} {h_pf : Fin M → Ω → ℝ}
    {α μ ϕ S_0 h_hat ρ h_l σ c R : ℝ}
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat)
    (hM : 1 ≤ M)
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (hσ : 0 < σ)
    (hc0 : 0 < c) (hc1 : c < min ϕ (α * μ)) (hR : 0 < R) :
    outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R =
      bromwichHalfPlaneReal σ
        (fun t : ℂ ↦
          (1 / t) *
            (((ϕ / (2 * Real.Gamma μ) : ℝ) : ℂ) *
              harqCCFoxH α μ ϕ c
                ((((ρ * h_l ^ 2 : ℝ) : ℂ) * t) ^ (1 / 2 : ℂ) *
                  (((μ / (h_hat ^ α * S_0 ^ α) : ℝ) : ℂ) ^ (-(1 / (α : ℂ)))))) ^ M)
        (2 ^ R - 1) := by
  have : IsProbabilityMeasure P := hfam.indep.isProbabilityMeasure
  let F : ℂ → ℂ := fun t ↦ (1 / t) * (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t) ^ M
  let cdf : ℝ → ℝ := fun x ↦ P.real {ω | totalChaseSnr ρ h_l (fun k ↦ h_pf k ω) < x}
  let g : ℝ → ℂ := fun x ↦ if 0 < x then ((Real.exp (-σ * x) * cdf x : ℝ) : ℂ) else 0
  have h_cdf_cont : ContinuousOn cdf (Ioi 0) :=
    continuousOn_totalChaseSnr_cdf hM hρ hhl hfam
  have hg_int : Integrable g volume := by
    have hg_ind : g = Set.indicator (Ioi 0)
        (fun x : ℝ ↦ ((Real.exp (-σ * x) * cdf x : ℝ) : ℂ)) := by
      ext x; by_cases hx : 0 < x <;> simp [g, hx]
    rw [hg_ind, integrable_indicator_iff measurableSet_Ioi]
    have h_meas : AEStronglyMeasurable (fun x : ℝ ↦ ((Real.exp (-σ * x) * cdf x : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) :=
      (Complex.continuous_ofReal.comp_continuousOn
        ((Continuous.continuousOn (by fun_prop)).mul h_cdf_cont)).aestronglyMeasurable
        measurableSet_Ioi
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hσ) 0).mono' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _)
      ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one)
  have hFg_eq : ∀ ξ : ℝ, 𝓕 g ξ = F ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
    intro ξ
    let z : ℂ := (σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hz : 0 < z.re := by simpa [z] using hσ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h_ind : (fun x : ℝ ↦
          Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • g x) =
        (Ioi (0 : ℝ)).indicator
          (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (cdf x : ℂ)) := by
      ext x
      by_cases hx : 0 < x
      · simp only [g, hx, ↓reduceIte, Set.indicator_of_mem (mem_Ioi.2 hx), smul_eq_mul,
          Complex.ofReal_mul, ← mul_assoc]
        congr 1
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; dsimp [z]; push_cast; ring
      · simp [g, hx]
    rw [h_ind, integral_indicator measurableSet_Ioi,
      integral_Ioi_cexp_neg_mul_totalChaseSnr_cdf hμ hϕ hS hh hρ hz hfam]
  have hFg_int : Integrable (𝓕 g) volume := by
    have hvert := verticalIntegrable_singleRoundSnrLaplace_pow_div
      hα hμ hϕ hS hh hρ hhl hσ hM
    rw [show 𝓕 g = fun ξ : ℝ ↦ F ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) from
      funext hFg_eq]
    exact hvert.comp_mul_left' Real.two_pi_pos.ne'
  let t₀ : ℝ := 2 ^ R - 1
  have ht₀ : 0 < t₀ := sub_pos.2 (Real.one_lt_rpow one_lt_two hR)
  have hg_cont : ContinuousAt g t₀ := by
    have h_on : ContinuousOn (fun x : ℝ ↦ ((Real.exp (-σ * x) * cdf x : ℝ) : ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((Continuous.continuousOn (by fun_prop)).mul h_cdf_cont)
    exact ((h_on t₀ ht₀).continuousAt (Ioi_mem_nhds ht₀)).congr
      (eventually_of_mem (Ioi_mem_nhds ht₀) fun x hx ↦
        (ite_eq_left (mem_Ioi.1 hx)).symm)
  have hinv := hg_int.fourierInv_fourier_eq hFg_int hg_cont
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have h_comp : (fun ξ : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * ξ * -t₀) * Complex.I) • (𝓕 g) ξ) =
      fun ξ : ℝ ↦
        (fun y : ℝ ↦ Complex.exp (↑(y * t₀) * Complex.I) * F ((σ : ℂ) + (y : ℂ) * Complex.I))
          (2 * Real.pi * ξ) := by
    ext ξ
    rw [hFg_eq ξ, smul_eq_mul]
    congr 2; push_cast; ring
  rw [h_comp, Measure.integral_comp_mul_left
      (fun y : ℝ ↦ Complex.exp (↑(y * t₀) * Complex.I) * F ((σ : ℂ) + (y : ℂ) * Complex.I))
      (2 * Real.pi),
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), Complex.real_smul] at hinv
  have hg_val : g t₀ = ((Real.exp (-σ * t₀) * cdf t₀ : ℝ) : ℂ) := by simp [g, ht₀]
  rw [hg_val] at hinv
  have h_re_eq : cdf t₀ = bromwichHalfPlaneReal σ F t₀ := by
    have h_mul := congrArg (fun w : ℂ ↦ ((Real.exp (σ * t₀) : ℝ) : ℂ) * w) hinv
    have h_lhs : ((Real.exp (σ * t₀) : ℝ) : ℂ) *
        ((2 * Real.pi)⁻¹ *
          ∫ y : ℝ, Complex.exp (↑(y * t₀) * Complex.I) * F ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        bromwichHalfPlane σ F t₀ := by
      rw [bromwichHalfPlane_def, verticalLineIntegral_def,
        mul_left_comm ((Real.exp (σ * t₀) : ℝ) : ℂ), ← integral_const_mul,
        show (1 / (2 * (Real.pi : ℂ))) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; ring]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    have h_rhs : ((Real.exp (σ * t₀) : ℝ) : ℂ) * ((Real.exp (-σ * t₀) * cdf t₀ : ℝ) : ℂ) =
        (cdf t₀ : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_assoc, ← Real.exp_add]
      simp
    rw [h_lhs, h_rhs] at h_mul
    simpa [bromwichHalfPlaneReal_def] using (congrArg Complex.re h_mul).symm
  rw [chaseCombiningOutageProb_eq_totalChaseSnr P hρ.le h_l h_pf R,
    show P.real {ω | totalChaseSnr ρ h_l (fun k ↦ h_pf k ω) < 2 ^ R - 1} = cdf t₀ from rfl,
    h_re_eq, bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def,
    bromwichHalfPlane_def, bromwichHalfPlane_def,
    verticalLineIntegral_def, verticalLineIntegral_def]
  congr 2; exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only [F]
    rw [singleRoundSnrLaplace_eq_harqCCFoxH hα hμ hϕ hS hh hρ hhl (by simp [hσ]) hc0 hc1])

end Papers.arxiv_2209_13638
