module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaoshen Cui, Haifan Yin, Li Tan, Marco Di
   Renzo, "A 3D Positioning-based Channel Estimation Method for RIS-aided mmWave
   Communications", arXiv:2203.14636 (v3), https://arxiv.org/abs/2203.14636v3. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14636.ChannelModel
public import Papers.arxiv_2203_14636.CoplanarLocalization
public import Papers.arxiv_2203_14636.DistanceEstimation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Compiled-Source Statement Discrepancy Counterexamples

This module provides compiling Lean 4 counterexamples on genuine intended-domain parameters for
each statement discrepancy recorded in `README.md#formalization-notes` for `arXiv:2203.14636v3`
(`bare_jrnl.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_14636.erratum_J_diff_z_counterexample`: counterexample showing the printed
  index set $m \in \{2, 4\}$ in `\label{eq:J_diff z}` disagrees with the true partial derivative
  $\frac{\partial J}{\partial z}$ (whose subtracted sum runs over $m \in \{3, 4\}$).
* `Papers.arxiv_2203_14636.erratum_ml_quartic_counterexample`: counterexample showing the printed
  middle term $-\frac{4 K_{13} d_1}{\hat{d}_1^3}$ in `\label{eq:d1}` fails on a noiseless point
  satisfying the exact quartic relation with $-\frac{4 K_{13} d_1^3}{\hat{d}_1}$.
* `Papers.arxiv_2203_14636.erratum_ml_negative_branch_counterexample`: witness on strictly
  positive measured distances where both roots $d_1^+, d_1^-$ are positive yet the negative branch
  $d_1^-$ produces strictly negative $d_2$ and $d_4$ in the post-Theorem 1 root-selection remark.
* `Papers.arxiv_2203_14636.erratum_second_partial_log_likelihood_diag_counterexample` and
  `Papers.arxiv_2203_14636.erratum_second_partial_log_likelihood_offdiag_counterexample`:
  diagonal and off-diagonal counterexamples to the printed second partial derivative formula in
  Appendix A.
* `Papers.arxiv_2203_14636.erratum_radiation_pattern_overlap_counterexample`: counterexample
  showing the two printed piecewise branches of `\label{eq:radiation-pattern}` overlap on
  $(0, \pi / 2]$ with incompatible values.
* `Papers.arxiv_2203_14636.erratum_wideband_snr_factor_K_counterexample`: counterexample on
  $K = 128$ sub-bands showing the factor-of-$K$ discrepancy in `\label{eq:SNR}` when total
  $K$-subband noise power $\sum_{k=1}^K \sigma_n^2 = \bar{\sigma}^2 K f_d$ is used in the
  denominator.

## Source correspondence

* Section III-C, Eq. (44): `erratum_J_diff_z_counterexample`.
* Section III-C, Eq. (47): `erratum_ml_quartic_counterexample`.
* Section III-C, post-Theorem 1 root-selection remark: `erratum_ml_negative_branch_counterexample`.
* Appendix A, Eq. (63):
  `erratum_second_partial_log_likelihood_diag_counterexample`,
  `erratum_second_partial_log_likelihood_offdiag_counterexample`.
* Section IV, Eq. (54):
  `erratum_radiation_pattern_overlap_counterexample`.
* Section IV, Eq. (55): `erratum_wideband_snr_factor_K_counterexample`.

## Formalization Notes

All six compiled-source discrepancies from `arXiv:2203.14636v3` are verified here and documented
in `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_14636

/-! ### 1. Printed $\partial J / \partial z$ index set ($m \in \{2, 4\}$ vs $m \in \{3, 4\}$) -/

/-- Counterexample showing that subtracting the index set $m \in \{2, 4\}$ instead of
$m \in \{3, 4\}$ in $\partial J / \partial z$ disagrees with the actual derivative: on
front-half-space parameters $a = 1$, $b = 1$, $(x, y, z) = (1, 0, 0)$ with strictly positive
measurements $\hat{d}_2 = d_2 / 2$ and $\hat{d}_m = d_m$ ($m \ne 2$), the true partial derivative
$\frac{\partial J}{\partial z}$ at $z = 0$ equals $0$, whereas the variant subtracting $m = 2, 4$
evaluates to $-1 \ne 0$. -/
theorem erratum_J_diff_z_counterexample :
    let a : ℝ := 1
    let b : ℝ := 1
    let x : ℝ := 1
    let y : ℝ := 0
    let z : ℝ := 0
    let d1 := coplanarDist1 x y z
    let d2 := coplanarDist2 a x y z
    let d3 := coplanarDist3 a b x y z
    let d4 := coplanarDist4 b x y z
    let dh1 := d1
    let dh2 := d2 / 2
    let dh3 := d3
    let dh4 := d4
    0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < dh1 ∧ 0 < dh2 ∧ 0 < dh3 ∧ 0 < dh4 ∧
      HasDerivAt (fun s ↦ coplanarMlObj a b dh1 dh2 dh3 dh4 x y s) 0 z ∧
      ((2 * z * (d1 - dh1) / d1 + 2 * z * (d2 - dh2) / d2 +
          2 * z * (d3 - dh3) / d3 + 2 * z * (d4 - dh4) / d4) -
        (2 * b * (d2 - dh2) / d2 + 2 * b * (d4 - dh4) / d4) ≠ 0) := by
  dsimp only
  have hd1 : 0 < coplanarDist1 1 0 0 := coplanarDist1_pos_of_x_ne_zero one_ne_zero 0 0
  have hd2 : 0 < coplanarDist2 1 1 0 0 := coplanarDist2_pos_of_x_ne_zero 1 one_ne_zero 0 0
  have hd3 : 0 < coplanarDist3 1 1 1 0 0 := coplanarDist3_pos_of_x_ne_zero 1 1 one_ne_zero 0 0
  have hd4 : 0 < coplanarDist4 1 1 0 0 := coplanarDist4_pos_of_x_ne_zero 1 one_ne_zero 0 0
  have hdz := hasDerivAt_coplanarMlObj_z 1 1 (coplanarDist1 1 0 0) (coplanarDist2 1 1 0 0 / 2)
    (coplanarDist3 1 1 1 0 0) (coplanarDist4 1 1 0 0) 1 0 0
    hd1.ne' hd2.ne' hd3.ne' hd4.ne'
  refine ⟨by norm_num, by norm_num, by norm_num, hd1, by positivity, hd3, hd4, ?_, ?_⟩
  · convert hdz using 1
    ring
  · have hd2_ne : coplanarDist2 1 1 0 0 ≠ 0 := hd2.ne'
    have hval :
        (2 * (0 : ℝ) * (coplanarDist1 1 0 0 - coplanarDist1 1 0 0) / coplanarDist1 1 0 0 +
            2 * 0 * (coplanarDist2 1 1 0 0 - coplanarDist2 1 1 0 0 / 2) / coplanarDist2 1 1 0 0 +
            2 * 0 * (coplanarDist3 1 1 1 0 0 - coplanarDist3 1 1 1 0 0) / coplanarDist3 1 1 1 0 0 +
            2 * 0 * (coplanarDist4 1 1 0 0 - coplanarDist4 1 1 0 0) / coplanarDist4 1 1 0 0) -
          (2 * 1 * (coplanarDist2 1 1 0 0 - coplanarDist2 1 1 0 0 / 2) / coplanarDist2 1 1 0 0 +
            2 * 1 * (coplanarDist4 1 1 0 0 - coplanarDist4 1 1 0 0) / coplanarDist4 1 1 0 0) =
          -1 := by
      field_simp [hd2_ne]
      ring
    rw [hval]
    norm_num

/-! ### 2. Printed quartic middle term ($d_1 / \hat{d}_1^3$ vs $d_1^3 / \hat{d}_1$) -/

/-- Counterexample distinguishing the middle term $-4 K_{13} d_1^3 / \hat{d}_1$ of the coplanar ML
quartic from $-4 K_{13} d_1 / \hat{d}_1^3$: at the exact noiseless front-half-space point
$(x, y, z) = (2, 0, 0)$ with anchor spacings $a = b = 1$ ($d_1 = \hat{d}_1 = 2$,
$K_{13} = K_{24} = 10$), the corrected quartic vanishes identically while the transposed-exponent
expression equals $150 \ne 0$. -/
theorem erratum_ml_quartic_counterexample :
    let a : ℝ := 1
    let b : ℝ := 1
    let x : ℝ := 2
    let y : ℝ := 0
    let z : ℝ := 0
    let d1 := coplanarDist1 x y z
    let d2 := coplanarDist2 a x y z
    let d3 := coplanarDist3 a b x y z
    let d4 := coplanarDist4 b x y z
    let K13 := d1 ^ 2 + d3 ^ 2
    let K24 := d2 ^ 2 + d4 ^ 2
    0 < d1 ∧ 0 < K13 ∧ 0 < K24 ∧
      (4 * K13 * d1 ^ 4 / d1 ^ 2 - 4 * K13 * d1 ^ 3 / d1 + (K13 - K24) * d1 ^ 2 = 0) ∧
      (4 * K13 * d1 ^ 4 / d1 ^ 2 - 4 * K13 * d1 / d1 ^ 3 + (K13 - K24) * d1 ^ 2 ≠ 0) := by
  dsimp only
  have hd1_eq : coplanarDist1 2 0 0 = 2 := by
    rw [coplanarDist1_def]
    have h4 : (2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hK13 : (coplanarDist1 2 0 0) ^ 2 + (coplanarDist3 1 1 2 0 0) ^ 2 = 10 := by
    rw [sq_coplanarDist1, sq_coplanarDist3]; norm_num
  have hK24 : (coplanarDist2 1 2 0 0) ^ 2 + (coplanarDist4 1 2 0 0) ^ 2 = 10 := by
    rw [sq_coplanarDist2, sq_coplanarDist4]; norm_num
  rw [hK13, hK24, hd1_eq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 3. Negative-branch root $d_1^-$ yielding negative distances $d_2, d_4$ -/

/-- Counterexample showing that even when both quadratic roots $d_1^+$ and $d_1^-$ are strictly
positive, the negative branch yields invalid negative distances $d_2^-, d_4^- < 0$: for strictly
positive measured distances $(\hat{d}_1, \hat{d}_2, \hat{d}_3, \hat{d}_4) = (2, 1, 2, 1)$
($K_{13} = 8 > 2 = K_{24}$), we have $d_1^+ = 3/2 > 0$ and $d_1^- = 1/2 > 0$, yet
$d_2^- = d_4^- = -1/2 < 0$. -/
theorem erratum_ml_negative_branch_counterexample :
    let d1Plus := mlDist1Plus 2 1 2 1
    let d1Minus := mlDist1Minus 2 1 2 1
    0 < d1Plus ∧ 0 < d1Minus ∧
      mlDist2 2 1 d1Minus < 0 ∧ mlDist4 2 1 d1Minus < 0 := by
  dsimp only
  have hsqrt : Real.sqrt (((2 : ℝ) ^ 2 + 2 ^ 2) * (1 ^ 2 + 1 ^ 2)) = 4 := by
    have h16 : ((2 : ℝ) ^ 2 + 2 ^ 2) * (1 ^ 2 + 1 ^ 2) = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have hplus : mlDist1Plus 2 1 2 1 = 3 / 2 := by
    rw [mlDist1Plus_def, hsqrt]; norm_num
  have hminus : mlDist1Minus 2 1 2 1 = 1 / 2 := by
    rw [mlDist1Minus_def, hsqrt]; norm_num
  have hm2 : mlDist2 2 1 (mlDist1Minus 2 1 2 1) = -1 / 2 := by
    rw [mlDist2_def, hminus]; norm_num
  have hm4 : mlDist4 2 1 (mlDist1Minus 2 1 2 1) = -1 / 2 := by
    rw [mlDist4_def, hminus]; norm_num
  rw [hplus, hm2, hm4, hminus]
  norm_num

/-! ### 4. Printed Appendix A second partial derivative of $\ln P(\hat{\bm{d}} \mid \bm{p})$ -/

/-- Candidate second partial derivative formula for the Gaussian distance log-likelihood obtained
by flipping the sign of the $d_m^{-3}$ term and omitting the diagonal Kronecker-delta term
$\delta_{ij} (\hat{d}_m - d_m) / d_m$. -/
noncomputable def printedSecondPartialLogLikelihood {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) (i j : Fin 3) : ℝ :=
  ∑ m : Fin M, (1 / σ_d ^ 2) *
    (-(p i - p_m m i) * (p j - p_m m j) / (euclidDist3 p (p_m m)) ^ 2 +
      (d_hat m - euclidDist3 p (p_m m)) * (p i - p_m m i) * (p j - p_m m j) /
        (euclidDist3 p (p_m m)) ^ 3)

theorem printedSecondPartialLogLikelihood_def {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) (i j : Fin 3) :
    printedSecondPartialLogLikelihood σ_d p p_m d_hat i j =
      ∑ m : Fin M, (1 / σ_d ^ 2) *
        (-(p i - p_m m i) * (p j - p_m m j) / (euclidDist3 p (p_m m)) ^ 2 +
          (d_hat m - euclidDist3 p (p_m m)) * (p i - p_m m i) * (p j - p_m m j) /
            (euclidDist3 p (p_m m)) ^ 3) := by rfl

/-- Diagonal counterexample ($i = j = 0$) showing that `printedSecondPartialLogLikelihood` differs
from the true second partial derivative of the log-likelihood: for $M = 1$, $\sigma_d = 1$, anchor
$\bm{p}_1 = (0, 0, 0)$, front-half-space UE position $\bm{p} = (1, 0, 0)$ ($d_1 = 1$), and positive
measurement $\hat{d}_1 = 2$, the actual derivative $\frac{\partial^2 \ln P}{\partial x^2}$ equals
$-1$, whereas `printedSecondPartialLogLikelihood` evaluates to $0 \ne -1$. -/
theorem erratum_second_partial_log_likelihood_diag_counterexample :
    let σ_d : ℝ := 1
    let p : Fin 3 → ℝ := ![1, 0, 0]
    let p_m : Fin 1 → (Fin 3 → ℝ) := fun _ ↦ ![0, 0, 0]
    let d_hat : Fin 1 → ℝ := fun _ ↦ 2
    HasDerivAt (fun t ↦ firstPartialLogLikelihood σ_d (Function.update p 0 t) p_m d_hat 0) (-1) 1 ∧
      printedSecondPartialLogLikelihood σ_d p p_m d_hat 0 0 ≠ -1 := by
  dsimp only
  have hd : ∀ m : Fin 1, euclidDist3 ![1, 0, 0] ((fun _ : Fin 1 ↦ ![0, 0, 0]) m) ≠ 0 := by
    intro m
    exact (euclidDist3_pos_of_coord_ne (i := 0) (by norm_num)).ne'
  have hdist : euclidDist3 ![1, 0, 0] ![0, 0, 0] = 1 := by
    rw [euclidDist3_def]; norm_num
  have hderiv := hasDerivAt_partial_estDistanceLogLikelihood_coord (M := 1) (σ_d := 1)
    one_ne_zero ![1, 0, 0] (fun _ ↦ ![0, 0, 0]) (fun _ ↦ 2) 0 0 hd
  refine ⟨?_, ?_⟩
  · convert hderiv using 1
    · rw [secondPartialLogLikelihood_def]
      simp only [Fin.sum_univ_one, hdist, Matrix.cons_val_zero, ↓reduceIte]
      norm_num
    · simp only [Matrix.cons_val_zero]
  · unfold printedSecondPartialLogLikelihood
    simp only [Fin.sum_univ_one, hdist, Matrix.cons_val_zero]
    norm_num

/-- Off-diagonal counterexample ($i = 0, j = 1$, where $\delta_{ij} = 0$, isolating the sign
reversal on the $d_m^{-3}$ term): for $M = 1$, $\sigma_d = 1$, anchor $\bm{p}_1 = (0, 0, 0)$,
front-half-space $\bm{p} = (3, 4, 0)$ ($d_1 = 5$), and $\hat{d}_1 = 10$, the actual second partial
derivative $\frac{\partial^2 \ln P}{\partial x \partial y}$ equals $-24 / 25$, whereas
`printedSecondPartialLogLikelihood` evaluates to $0 \ne -24 / 25$. -/
theorem erratum_second_partial_log_likelihood_offdiag_counterexample :
    let σ_d : ℝ := 1
    let p : Fin 3 → ℝ := ![3, 4, 0]
    let p_m : Fin 1 → (Fin 3 → ℝ) := fun _ ↦ ![0, 0, 0]
    let d_hat : Fin 1 → ℝ := fun _ ↦ 10
    HasDerivAt (fun t ↦ firstPartialLogLikelihood σ_d (Function.update p 1 t) p_m d_hat 0)
        (-(24 / 25 : ℝ)) 4 ∧
      printedSecondPartialLogLikelihood σ_d p p_m d_hat 0 1 ≠ -(24 / 25 : ℝ) := by
  dsimp only
  have hd : ∀ m : Fin 1, euclidDist3 ![3, 4, 0] ((fun _ : Fin 1 ↦ ![0, 0, 0]) m) ≠ 0 := by
    intro m
    exact (euclidDist3_pos_of_coord_ne (i := 0) (by norm_num)).ne'
  have hdist : euclidDist3 ![3, 4, 0] ![0, 0, 0] = 5 := by
    rw [euclidDist3_def]
    have h25 : ((3 : ℝ) - 0) ^ 2 + (4 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 := by norm_num
    have hsub : (![(3 : ℝ), 4, 0] 0 - ![0, 0, 0] 0) ^ 2 +
        (![(3 : ℝ), 4, 0] 1 - ![0, 0, 0] 1) ^ 2 +
        (![(3 : ℝ), 4, 0] 2 - ![0, 0, 0] 2) ^ 2 = 5 ^ 2 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      exact h25
    rw [hsub, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  have hderiv := hasDerivAt_partial_estDistanceLogLikelihood_coord (M := 1) (σ_d := 1)
    one_ne_zero ![3, 4, 0] (fun _ ↦ ![0, 0, 0]) (fun _ ↦ 10) 0 1 hd
  refine ⟨?_, ?_⟩
  · convert hderiv using 1
    · rw [secondPartialLogLikelihood_def]
      simp only [Fin.sum_univ_one, hdist, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_ne_one, ↓reduceIte]
      norm_num
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  · unfold printedSecondPartialLogLikelihood
    simp only [Fin.sum_univ_one, hdist, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-! ### 5. Overlapping piecewise domains in Eq. (54) -/

/-- Counterexample showing that the piecewise domains $\vartheta \in [0, \pi / 2]$ and
$\vartheta \in (0, \pi / 2]$ (with $\varphi \in [0, 2\pi]$) overlap with incompatible values: at
$\vartheta = \pi / 4$ and $\varphi = 0$, both domain conditions hold simultaneously while
$\cos^3(\pi / 4) > 0 \ne 0$. -/
theorem erratum_radiation_pattern_overlap_counterexample :
    let ϑ : ℝ := Real.pi / 4
    let φ : ℝ := 0
    ϑ ∈ Set.Icc 0 (Real.pi / 2) ∧ ϑ ∈ Set.Ioc 0 (Real.pi / 2) ∧
      φ ∈ Set.Icc 0 (2 * Real.pi) ∧ (Real.cos ϑ) ^ 3 ≠ 0 := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩,
    pow_ne_zero 3 hcos.ne'⟩

/-! ### 6. Factor-of-$K$ discrepancy in Eq. (55) -/

/-- Counterexample on $K = 128$ wideband sub-bands showing the factor-of-$K$ gap between total
wideband signal-to-noise ratio and `widebandSnr`: with equal per-subband transmit power
$\|s_k\|^2 = \sigma_t^2 = P_t / K$ and per-subband noise power $\sigma_n^2 = \bar{\sigma}^2 f_d$,
dividing total wideband signal energy $\|\bm{S}\tilde{\bm{w}}\|^2$ by total $K$-subband noise
energy $\sum_{k=1}^K \sigma_n^2$ yields $\frac{1}{128}$, whereas
$\frac{P_t \|\tilde{\bm{w}}\|^2}{\bar{\sigma}^2 K f_d}$ evaluates to $1 \ne \frac{1}{128}$. -/
theorem erratum_wideband_snr_factor_K_counterexample :
    let K : ℕ := 128
    let P_t : ℝ := 1
    let σ_bar_sq : ℝ := 1
    let f_d : ℝ := 1
    let s_m : Fin K → ℂ := fun _ ↦ (Real.sqrt (1 / 128) : ℂ)
    let w_m : Fin K → ℂ := fun _ ↦ 1
    (∀ k : Fin K, ‖s_m k‖ ^ 2 = subbandTransmitPower P_t K) ∧
      (∑ k : Fin K, ‖Matrix.mulVec (Matrix.diagonal s_m) w_m k‖ ^ 2) /
          (∑ _k : Fin K, subbandNoisePower σ_bar_sq f_d) ≠
        widebandSnr P_t (∑ k : Fin K, ‖w_m k‖ ^ 2) σ_bar_sq K f_d := by
  dsimp only
  have hs : ∀ k : Fin 128, ‖((Real.sqrt (1 / 128) : ℝ) : ℂ)‖ ^ 2 = subbandTransmitPower 1 128 := by
    intro _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 128), subbandTransmitPower_def]
    norm_num
  refine ⟨hs, ?_⟩
  rw [widebandTotalSnr_eq (fun _ : Fin 128 ↦ ((Real.sqrt (1 / 128) : ℝ) : ℂ))
      (fun _ : Fin 128 ↦ (1 : ℂ)) hs, widebandSnr_def]
  simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  norm_num

end Papers.arxiv_2203_14636

end
