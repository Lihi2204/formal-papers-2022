module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Sobolev.HDivSpace
public import Papers.arxiv_2206_07474.BarronSpace
public import Papers.arxiv_2206_07474.RademacherRules

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Rectified Quadratic Activations, Two-Layer Network Classes, and Sobolev Embeddings

Formalizes rectified power/quadratic/cubic activations (`repu`, `requ`, `recu`), the ReLU
finite-difference ReQU approximation remainder (`requReluErr`), $C^{1,1}$ activation regularity
bounds (`IsAdmissibleActivation`), scalar and vector two-layer neural network hypothesis classes
(`scalarNetClass`, `scalarReQUClass`, `vecNetClass`, `vecReQUClass`, `vecReQUScalarBoundClass`,
`vecReQUClassOp`), classical divergence (`classicalDiv`), separable measurability permanence, and
continuous embeddings into `TauCeti.W1p`, `TauCeti.PDE.SobolevH1Vec`, and `MeasureTheory.HDiv`.

## Main declarations

* Activations and finite-difference remainder: `repu`, `requ`, `recu`, `contDiff_one_requ`,
  `deriv_requ`, `abs_deriv_requ_sub_le`, `abs_requ_sub_le_two_mul_of_abs_le`,
  `requ_sub_requ_div_four_of_mem_Icc`, `requReluErr`, `requReluErr_eq_piecewise`,
  `abs_requReluErr_le`, `abs_deriv_requReluErr_le`, `not_differentiableAt_requReluErr_zero`,
  `abs_requReluErr_sub_le`.
* $C^{1,1}$ activation bounds: `IsAdmissibleActivation`, `isAdmissibleActivation_requ`.
* Scalar two-layer network classes: `ScalarTwoLayerWeights`, `evalScalarTwoLayer`,
  `scalarWeightBox`, `isCompact_scalarWeightBox`, `scalarNetClass`, `scalarReQUClass`,
  `contDiff_one_evalScalarTwoLayer`, `gradient_evalScalarTwoLayer`,
  `isSeparableMeasurableClass_scalarNetClass`, `isSeparableMeasurableClass_partial_scalarNetClass`.
* Vector two-layer network classes and divergence: `VecTwoLayerWeights`, `evalVecTwoLayer`,
  `vecWeightBox`, `isCompact_vecWeightBox`, `vecNetClass`, `vecReQUClass`,
  `vecReQUScalarBoundClass`, `vecReQUClass_gradient_subset_vecReQUScalarBoundClass`,
  `VecOpTwoLayerWeights`, `evalVecOpTwoLayer`, `vecOpWeightBox`, `vecNetClassOp`, `vecReQUClassOp`,
  `vecReQUClassOp_subset_vecReQUClass`, `classicalDiv`, `classicalDiv_evalVecTwoLayer`,
  `isSeparableMeasurableClass_coord_vecNetClass`,
  `isSeparableMeasurableClass_classicalDiv_vecNetClass`.
* Continuous Sobolev embeddings and compactness: `w1pOfContDiff1`, `sobolevH1VecOfContDiff1`,
  `sobolevDivL_sobolevH1VecOfContDiff1_ae`, `continuous_w1p_evalScalarTwoLayer`,
  `continuous_sobolevH1Vec_evalVecTwoLayer`, `w1pScalarNetClass`, `isCompact_w1pScalarNetClass`,
  `sobolevH1VecNetClass`, `isCompact_sobolevH1VecNetClass`.

## Source correspondence

Cites `arXiv:2206.07474v1` (`Error_MRM_SINUMv0.tex`):
* Activations (lines 232, 832--837, 848--851): `repu`, `requ`, `recu`,
  `isAdmissibleActivation_requ`.
* Two-layer ReQU classes (Section 2.3, lines 234--245, 547--558, 699, 724, 753):
  `scalarReQUClass`, `vecReQUClass`, `vecReQUScalarBoundClass`, `vecReQUClassOp`,
  `vecReQUClassOp_subset_vecReQUClass`, `vecReQUClass_gradient_subset_vecReQUScalarBoundClass`.
* $C^{1,1}$ activation hypotheses (lines 644--647): `IsAdmissibleActivation`.
* ReLU finite-difference remainder (Appendix A, lines 1100--1116): `requReluErr`,
  `requReluErr_eq_piecewise`, `abs_requReluErr_le`, `abs_deriv_requReluErr_le`,
  `not_differentiableAt_requReluErr_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_07474

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Activations `repu`, `requ`, `recu` and Finite-Difference Remainder -/

section Activations

/-- Rectified power unit activation $\mathrm{RePU}_p(x) := (\max\{0, x\})^p$. -/
def repu (p : ℕ) (x : ℝ) : ℝ := (Real.relu x) ^ p
theorem repu_def (p : ℕ) (x : ℝ) : repu p x = (Real.relu x) ^ p := by rfl
@[simp] theorem repu_zero_arg {p : ℕ} (hp : p ≠ 0) : repu p 0 = 0 := by simp [repu, zero_pow hp]
/-- `repu p` vanishes on $(-\infty, 0]$ for $p \ne 0$. -/
theorem repu_of_nonpos {p : ℕ} (hp : p ≠ 0) {x : ℝ} (hx : x ≤ 0) : repu p x = 0 := by
  rw [repu, Real.relu_of_nonpos hx, zero_pow hp]
/-- `repu p x = x ^ p` for $x \ge 0$. -/
theorem repu_of_nonneg (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : repu p x = x ^ p := by
  rw [repu, Real.relu_of_nonneg hx]
/-- `repu p` is nonnegative everywhere. -/
theorem repu_nonneg (p : ℕ) (x : ℝ) : 0 ≤ repu p x := pow_nonneg (Real.relu_nonneg x) p
/-- `repu p` is continuous on $\mathbb{R}$. -/
theorem continuous_repu (p : ℕ) : Continuous (repu p) := Real.continuous_relu.pow p

/-- Rectified quadratic unit activation $\mathrm{ReQU}(x) := (\max\{0, x\})^2$. -/
def requ (x : ℝ) : ℝ := (Real.relu x) ^ 2
theorem requ_def (x : ℝ) : requ x = (Real.relu x) ^ 2 := by rfl
theorem requ_eq_repu_two (x : ℝ) : requ x = repu 2 x := by rfl
@[simp] theorem requ_zero : requ 0 = 0 := by simp [requ]
/-- `requ` vanishes on $(-\infty, 0]$. -/
theorem requ_of_nonpos {x : ℝ} (hx : x ≤ 0) : requ x = 0 := by
  rw [requ, Real.relu_of_nonpos hx]; norm_num
/-- `requ x = x ^ 2` for $x \ge 0$. -/
theorem requ_of_nonneg {x : ℝ} (hx : 0 ≤ x) : requ x = x ^ 2 := by rw [requ, Real.relu_of_nonneg hx]
/-- `requ` is nonnegative everywhere. -/
theorem requ_nonneg (x : ℝ) : 0 ≤ requ x := sq_nonneg (Real.relu x)
/-- Nonnegative quadratic homogeneity $\mathrm{ReQU}(c x) = c^2 \mathrm{ReQU}(x)$ for $c \ge 0$. -/
theorem requ_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : requ (c * x) = c ^ 2 * requ x := by
  rw [requ, Real.relu_smul_of_nonneg hc, mul_pow, ← requ]
/-- Rectified cubic unit activation $\mathrm{ReCU}(x) := (\max\{0, x\})^3$. -/
abbrev recu (x : ℝ) : ℝ := repu 3 x

/-- Scalar derivative $\mathrm{ReQU}'(x) = 2\,\mathrm{ReLU}(x)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_requ (x : ℝ) : HasDerivAt requ (2 * Real.relu x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : requ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (isOpen_Iio.mem_nhds hx) fun y hy ↦ requ_of_nonpos (le_of_lt hy)
    simpa [Real.relu_of_nonpos hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [Real.relu_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (.of_forall fun t ↦ ?_) hlim
    simp only [zero_add, requ_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases ht : t = 0
    · simp [ht]
    · have hle : |requ t| ≤ |t| ^ 2 := (abs_of_nonneg (requ_nonneg t)).trans_le <|
        pow_le_pow_left₀ (Real.relu_nonneg t) (Real.relu_le_abs t) 2
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg t))).trans_eq
        (by rw [sq, inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)])
  · have heq : requ =ᶠ[𝓝 x] fun y ↦ y ^ 2 :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ requ_of_nonneg (le_of_lt hy)
    simpa [Real.relu_of_nonneg hx.le] using (hasDerivAt_pow 2 x).congr_of_eventuallyEq heq

@[simp] theorem deriv_requ (x : ℝ) : deriv requ x = 2 * Real.relu x := (hasDerivAt_requ x).deriv

/-- Global $C^1(\mathbb{R})$ smoothness of `requ`. -/
theorem contDiff_one_requ : ContDiff ℝ (1 : ℕ∞) requ := by
  change ContDiff ℝ 1 requ; rw [contDiff_one_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_requ x).differentiableAt,
    (funext deriv_requ) ▸ continuous_const.mul Real.continuous_relu⟩

/-- `requ` is continuous on $\mathbb{R}$. -/
theorem continuous_requ : Continuous requ := contDiff_one_requ.continuous

/-- Global $2$-Lipschitz continuity of `deriv requ` on $\mathbb{R}$. -/
theorem abs_deriv_requ_sub_le (x y : ℝ) : |deriv requ x - deriv requ y| ≤ 2 * |x - y| := by
  rw [deriv_requ, deriv_requ, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (Real.abs_relu_sub_relu_le x y) (by positivity)

/-- Pointwise quadratic growth bound $\mathrm{ReQU}(z) \le R^2$ for $|z| \le R$. -/
theorem requ_le_sq_of_abs_le {z R : ℝ} (hz : |z| ≤ R) : requ z ≤ R ^ 2 :=
  pow_le_pow_left₀ (Real.relu_nonneg z) ((Real.relu_le_abs z).trans hz) 2

/-- Absolute-value bound $|\mathrm{ReQU}(z)| \le R^2$ for $|z| \le R$. -/
theorem abs_requ_le_sq_of_abs_le {z R : ℝ} (hz : |z| ≤ R) : |requ z| ≤ R ^ 2 :=
  (abs_of_nonneg (requ_nonneg z)).trans_le (requ_le_sq_of_abs_le hz)

/-- Derivative bound $|\mathrm{ReQU}'(z)| \le 2 R$ for $|z| \le R$. -/
theorem abs_deriv_requ_le_two_mul_of_abs_le {z R : ℝ} (hz : |z| ≤ R) : |deriv requ z| ≤ 2 * R := by
  rw [deriv_requ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    abs_of_nonneg (Real.relu_nonneg z)]
  exact mul_le_mul_of_nonneg_left ((Real.relu_le_abs z).trans hz) (by positivity)

/-- Local Lipschitz bound $|\mathrm{ReQU}(z_1) - \mathrm{ReQU}(z_2)| \le 2 R |z_1 - z_2|$ on
$[-R, R]$. -/
theorem abs_requ_sub_le_two_mul_of_abs_le {z₁ z₂ R : ℝ} (hz₁ : |z₁| ≤ R) (hz₂ : |z₂| ≤ R) :
    |requ z₁ - requ z₂| ≤ 2 * R * |z₁ - z₂| := by
  have hfac : requ z₁ - requ z₂ =
      (Real.relu z₁ + Real.relu z₂) * (Real.relu z₁ - Real.relu z₂) := by rw [requ, requ]; ring
  have hsum : |Real.relu z₁ + Real.relu z₂| ≤ 2 * R := by
    rw [abs_of_nonneg (add_nonneg (Real.relu_nonneg z₁) (Real.relu_nonneg z₂))]
    linarith [Real.relu_le_abs z₁, Real.relu_le_abs z₂]
  rw [hfac, abs_mul]
  exact mul_le_mul hsum (Real.abs_relu_sub_relu_le z₁ z₂) (abs_nonneg _)
    ((abs_nonneg _).trans hsum)

/-- Euclidean pre-activation bound $|\langle \omega, x \rangle + b| \le \sqrt{d} + 1$ on $[-1,1]^d$
when $\|\omega\|_2 \le 1$ and $|b| \le 1$. -/
theorem abs_inner_add_le_sqrt_dim_add_one {d : ℕ} {x ω : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hx : ∀ j : Fin d, |x j| ≤ 1) (hω : ‖ω‖ ≤ 1) (hb : |b| ≤ 1) :
    |⟪ω, x⟫_ℝ + b| ≤ Real.sqrt d + 1 := by
  have hx_norm : ‖x‖ ≤ Real.sqrt d := le_of_sq_le_sq (by
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ j : Fin d, (x j) ^ 2 = ∑ j : Fin d, |x j| ^ 2 := by simp only [sq_abs]
      _ ≤ ∑ _j : Fin d, (1 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg (x j)) (hx j) 2
      _ = d := by simp) (Real.sqrt_nonneg d)
  exact (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm ω x).trans <|
    (mul_le_mul hω hx_norm (norm_nonneg x) zero_le_one).trans_eq (one_mul _)) hb)

/-- Neuron bound $|\mathrm{ReQU}(\langle \omega, x \rangle + b)| \le (\sqrt{d} + 1)^2$ on
$[-1, 1]^d$ when $\|\omega\|_2 \le 1$ and $|b| \le 1$. -/
theorem abs_requ_inner_add_le {d : ℕ} {x ω : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hx : ∀ j : Fin d, |x j| ≤ 1) (hω : ‖ω‖ ≤ 1) (hb : |b| ≤ 1) :
    |requ (⟪ω, x⟫_ℝ + b)| ≤ (Real.sqrt d + 1) ^ 2 :=
  abs_requ_le_sq_of_abs_le (abs_inner_add_le_sqrt_dim_add_one hx hω hb)

/-- Neuron derivative bound $|\mathrm{ReQU}'(\langle \omega, x \rangle + b)| \le 2(\sqrt{d} + 1)$ on
$[-1, 1]^d$ when $\|\omega\|_2 \le 1$ and $|b| \le 1$. -/
theorem abs_deriv_requ_inner_add_le {d : ℕ} {x ω : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hx : ∀ j : Fin d, |x j| ≤ 1) (hω : ‖ω‖ ≤ 1) (hb : |b| ≤ 1) :
    |deriv requ (⟪ω, x⟫_ℝ + b)| ≤ 2 * (Real.sqrt d + 1) :=
  abs_deriv_requ_le_two_mul_of_abs_le (abs_inner_add_le_sqrt_dim_add_one hx hω hb)

/-- Algebraic identity $\mathrm{ReQU}(z + 1) = (z + 1)^2$ for $z \in [-1, 1]$. -/
theorem requ_add_one_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    requ (z + 1) = (z + 1) ^ 2 := requ_of_nonneg (by linarith [hz.1])
/-- Algebraic identity $\mathrm{ReQU}(-z + 1) = (1 - z)^2$ for $z \in [-1, 1]$. -/
theorem requ_neg_add_one_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    requ (-z + 1) = (1 - z) ^ 2 := (requ_of_nonneg (by linarith [hz.2])).trans (by ring)
/-- Exact linear recovery $(\mathrm{ReQU}(z + 1) - \mathrm{ReQU}(-z + 1)) / 4 = z$ on $[-1, 1]$. -/
theorem requ_sub_requ_div_four_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (requ (z + 1) - requ (-z + 1)) / 4 = z := by
  rw [requ_add_one_of_mem_Icc hz, requ_neg_add_one_of_mem_Icc hz]; ring

/-- Remainder $e(z; \delta) := 4\delta\,\mathrm{ReLU}(z) - (\mathrm{ReQU}(z + \delta) -
\mathrm{ReQU}(z - \delta))$ in the ReLU finite-difference identity. -/
def requReluErr (δ z : ℝ) : ℝ := 4 * δ * Real.relu z - (requ (z + δ) - requ (z - δ))
theorem requReluErr_def (δ z : ℝ) :
    requReluErr δ z = 4 * δ * Real.relu z - (requ (z + δ) - requ (z - δ)) := by rfl
/-- Finite-difference decomposition $4\delta\,\mathrm{ReLU}(z) = \mathrm{ReQU}(z + \delta) -
\mathrm{ReQU}(z - \delta) + e(z; \delta)$. -/
theorem four_mul_relu_eq_requ_sub_requ_add (δ z : ℝ) :
    4 * δ * Real.relu z = (requ (z + δ) - requ (z - δ)) + requReluErr δ z := by
  rw [requReluErr]; ring

/-- Explicit four-branch piecewise formula for `requReluErr δ z` when $\delta \ge 0$. -/
theorem requReluErr_eq_piecewise {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) :
    requReluErr δ z =
      if z ≤ -δ then 0 else if z ≤ 0 then -(z + δ) ^ 2
      else if z ≤ δ then -(z - δ) ^ 2 else 0 := by
  rw [requReluErr]; split_ifs with h1 h2 h3
  · rw [Real.relu_of_nonpos (by linarith), requ_of_nonpos (by linarith),
      requ_of_nonpos (by linarith)]; ring
  · push Not at h1
    rw [Real.relu_of_nonpos h2, requ_of_nonneg (by linarith), requ_of_nonpos (by linarith)]; ring
  · push Not at h1 h2
    rw [Real.relu_of_nonneg h2.le, requ_of_nonneg (by linarith), requ_of_nonpos (by linarith)]; ring
  · push Not at h1 h2 h3
    rw [Real.relu_of_nonneg h2.le, requ_of_nonneg (by linarith), requ_of_nonneg (by linarith)]; ring

/-- `requReluErr δ` vanishes outside $(-\delta, \delta)$ whenever $\delta \ge 0$. -/
theorem requReluErr_of_abs_ge {δ z : ℝ} (hδ : 0 ≤ δ) (hz : δ ≤ |z|) : requReluErr δ z = 0 := by
  rw [requReluErr_eq_piecewise hδ]; rcases le_abs.mp hz with hpos | hneg
  · rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · rcases le_or_gt z 0 with hz0 | hz0
      · obtain rfl : z = 0 := le_antisymm hz0 hpos; simp
      · simp [not_le.mpr hz0]
    · have h1 : ¬ z ≤ -δ := not_le.mpr (by linarith)
      have h2 : ¬ z ≤ 0 := not_le.mpr (by linarith)
      rcases eq_or_lt_of_le hpos with rfl | hgt
      · simp [h1, h2]
      · simp [h1, h2, not_le.mpr hgt]
  · simp [show z ≤ -δ by linarith]

/-- Continuity of `requReluErr δ` on $\mathbb{R}$. -/
theorem continuous_requReluErr (δ : ℝ) : Continuous (requReluErr δ) :=
  (continuous_const.mul Real.continuous_relu).sub
    ((continuous_requ.comp (continuous_id.add continuous_const)).sub
      (continuous_requ.comp (continuous_id.sub continuous_const)))

/-- Global $C^1(\mathbb{R})$ smoothness of $z \mapsto \mathrm{ReQU}(z+\delta) -
\mathrm{ReQU}(z-\delta)$. -/
theorem contDiff_one_requ_sub_requ (δ : ℝ) :
    ContDiff ℝ (1 : ℕ∞) (fun z ↦ requ (z + δ) - requ (z - δ)) :=
  (contDiff_one_requ.comp (contDiff_id.add contDiff_const)).sub
    (contDiff_one_requ.comp (contDiff_id.sub contDiff_const))

/-- Local $C^1$ smoothness of `requReluErr δ` at every $z \ne 0$. -/
theorem contDiffAt_one_requReluErr (δ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ (1 : ℕ∞) (requReluErr δ) z := by
  have hrelu : ContDiffAt ℝ (1 : ℕ∞) (fun y ↦ 4 * δ * Real.relu y) z := by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy; simp [Real.relu_of_nonpos (le_of_lt hy)]
    · refine ((contDiff_const (c := 4 * δ)).mul contDiff_id).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy; simp [Real.relu_of_nonneg (le_of_lt hy)]
  exact hrelu.sub (contDiff_one_requ_sub_requ δ).contDiffAt

/-- `requReluErr δ` is $C^1$ on $\mathbb{R} \setminus \{0\}$. -/
theorem contDiffOn_one_requReluErr (δ : ℝ) : ContDiffOn ℝ (1 : ℕ∞) (requReluErr δ) ({0}ᶜ) :=
  fun _ hz ↦ (contDiffAt_one_requReluErr δ hz).contDiffWithinAt

private theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ Real.relu 0 := fun hd ↦ by
  have hpos : HasDerivWithinAt Real.relu 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun x hx ↦ Real.relu_of_nonneg hx) (by simp)
  have hneg : HasDerivWithinAt Real.relu 0 (Set.Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun x hx ↦ Real.relu_of_nonpos hx) (by simp)
  have e1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq hd.hasDerivAt.hasDerivWithinAt hpos)
  have e2 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Iic (0 : ℝ)).eq hd.hasDerivAt.hasDerivWithinAt hneg)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at e1 e2; linarith

/-- Uniform error bound $|e(z; \delta)| \le \delta^2$ for $\delta \ge 0$ and all $z \in \mathbb{R}$.
-/
theorem abs_requReluErr_le {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) : |requReluErr δ z| ≤ δ ^ 2 := by
  rw [requReluErr_eq_piecewise hδ]; split_ifs with h1 h2 h3
  · simp [sq_nonneg δ]
  · push Not at h1; rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; nlinarith
  · push Not at h1 h2; rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; nlinarith
  · simp [sq_nonneg δ]

/-- Uniform derivative bound $|e'(z; \delta)| \le 2\delta$ for $\delta \ge 0$ and all $z \ne 0$
(at $z = 0$ with $\delta > 0$, `requReluErr δ` is not differentiable; see
`not_differentiableAt_requReluErr_zero`). -/
theorem abs_deriv_requReluErr_le {δ : ℝ} (hδ : 0 ≤ δ) {z : ℝ} (hz : z ≠ 0) :
    |deriv (requReluErr δ) z| ≤ 2 * δ := by
  have h1 := (hasDerivAt_requ (z + δ)).comp z ((hasDerivAt_id z).add_const δ)
  have h2 := (hasDerivAt_requ (z - δ)).comp z ((hasDerivAt_id z).sub_const δ)
  have hsub := h1.sub h2
  rcases lt_or_gt_of_ne hz with hz | hz
  · have hd : HasDerivAt (requReluErr δ) _ z := hsub.neg.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Iio.mem_nhds hz] with y hy
      simp [requReluErr, Real.relu_of_nonpos (le_of_lt hy)])
    rw [hd.deriv]; simp only [mul_one, Real.relu_of_nonpos (by linarith : z - δ ≤ 0),
      mul_zero, sub_zero, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two (Real.relu_nonneg _))]
    rcases le_total (z + δ) 0 with h | h
    · rw [Real.relu_of_nonpos h, mul_zero]; positivity
    · rw [Real.relu_of_nonneg h]; linarith
  · have hlin := (hasDerivAt_id z).const_mul (4 * δ)
    have hd : HasDerivAt (requReluErr δ) _ z := (hlin.sub hsub).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy
      simp [requReluErr, Real.relu_of_nonneg (le_of_lt hy)])
    rw [hd.deriv]; simp only [mul_one, Real.relu_of_nonneg (by linarith : 0 ≤ z + δ)]
    rcases le_total (z - δ) 0 with h | h
    · rw [Real.relu_of_nonpos h, mul_zero, sub_zero,
        show 4 * δ - 2 * (z + δ) = 2 * (δ - z) by ring, abs_of_nonneg (by linarith)]
      linarith
    · rw [Real.relu_of_nonneg h, show 4 * δ - (2 * (z + δ) - 2 * (z - δ)) = 0 by ring, abs_zero]
      positivity

/-- Non-differentiability of `requReluErr δ` at the ReLU kink $z = 0$ for $\delta > 0$
(left and right derivatives at $0$ are $-2\delta$ and $+2\delta$, respectively). -/
theorem not_differentiableAt_requReluErr_zero {δ : ℝ} (hδ : 0 < δ) :
    ¬ DifferentiableAt ℝ (requReluErr δ) 0 := fun hd ↦ by
  have h3 := (contDiff_one_requ_sub_requ δ).differentiable one_ne_zero 0
  have hdiff := (hd.add h3).const_mul (4 * δ)⁻¹
  have heq : (fun y ↦ (4 * δ)⁻¹ * (requReluErr δ y + (requ (y + δ) - requ (y - δ)))) =
      Real.relu := funext fun y ↦ by rw [requReluErr]; field_simp [hδ.ne']; ring
  exact not_differentiableAt_relu_zero (heq ▸ hdiff)

/-- Global $(2\delta)$-Lipschitz continuity of `requReluErr δ` on $\mathbb{R}$ for $\delta \ge 0$.
-/
theorem abs_requReluErr_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (z₁ z₂ : ℝ) :
    |requReluErr δ z₁ - requReluErr δ z₂| ≤ 2 * δ * |z₁ - z₂| := by
  wlog hab : z₁ ≤ z₂ generalizing z₁ z₂
  · rw [abs_sub_comm, abs_sub_comm z₁ z₂]; exact this z₂ z₁ (le_of_not_ge hab)
  let f' : ℝ → ℝ := fun x ↦ if x = 0 then 2 * δ else deriv (requReluErr δ) x
  have hf' : ∀ x ∈ Set.Ico z₁ z₂, HasDerivWithinAt (requReluErr δ) (f' x) (Set.Ici x) x := by
    intro x _; dsimp only [f']; split_ifs with hx0
    · subst hx0
      have h1 := (hasDerivAt_requ (0 + δ)).comp (0 : ℝ) ((hasDerivAt_id 0).add_const δ)
      have h2 := (hasDerivAt_requ (0 - δ)).comp (0 : ℝ) ((hasDerivAt_id 0).sub_const δ)
      have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (4 * δ)).sub (h1.sub h2)).hasDerivWithinAt
        (s := Set.Ici 0)
      have hval : 4 * δ * 1 - (2 * Real.relu (id (0 : ℝ) + δ) * 1 -
          2 * Real.relu (id (0 : ℝ) - δ) * 1) = 2 * δ := by
        simp only [id_eq, zero_add, zero_sub, Real.relu_of_nonneg hδ,
          Real.relu_of_nonpos (neg_nonpos.mpr hδ)]
        ring
      exact (hval ▸ hd).congr (fun y hy ↦ by simp [requReluErr, Real.relu_of_nonneg hy])
        (by simp [requReluErr])
    · exact ((contDiffAt_one_requReluErr δ hx0).differentiableAt one_ne_zero)
        |>.hasDerivAt.hasDerivWithinAt
  have hbd : ∀ x ∈ Set.Ico z₁ z₂, ‖f' x‖ ≤ 2 * δ := fun x _ ↦ by
    dsimp only [f']; split_ifs with hx0
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · exact (Real.norm_eq_abs _).trans_le (abs_deriv_requReluErr_le hδ hx0)
  have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
    (continuous_requReluErr δ).continuousOn hf' hbd z₂ (right_mem_Icc.mpr hab)
  rwa [Real.norm_eq_abs, abs_sub_comm, ← abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm z₂ z₁]
    at hseg

end Activations

/-! ### Section 2: `C^{1,1}` Activation Assumptions (`IsAdmissibleActivation`) -/

section AdmissibleActivation

/-- Admissible $C^{1,1}$ activation predicate on dimension $d$: $\sigma \in C^1(\mathbb{R})$,
$\sigma(0) = \sigma'(0) = 0$, $|\sigma(z)| \le l_0$ and $|\sigma'(z)| \le l_1$ on
$[-(\sqrt{d} + 1), \sqrt{d} + 1]$, and $\sigma'$ is globally $l_2$-Lipschitz on $\mathbb{R}$. -/
def IsAdmissibleActivation (d : ℕ) (σ : ℝ → ℝ) (l₀ l₁ l₂ : ℝ) : Prop :=
  ContDiff ℝ (1 : ℕ∞) σ ∧ σ 0 = 0 ∧ deriv σ 0 = 0 ∧ 0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧
    (∀ z, |z| ≤ Real.sqrt d + 1 → |σ z| ≤ l₀) ∧
    (∀ z, |z| ≤ Real.sqrt d + 1 → |deriv σ z| ≤ l₁) ∧
    (∀ z₁ z₂, |deriv σ z₁ - deriv σ z₂| ≤ l₂ * |z₁ - z₂|)

theorem isAdmissibleActivation_def (d : ℕ) (σ : ℝ → ℝ) (l₀ l₁ l₂ : ℝ) :
    IsAdmissibleActivation d σ l₀ l₁ l₂ =
      (ContDiff ℝ (1 : ℕ∞) σ ∧ σ 0 = 0 ∧ deriv σ 0 = 0 ∧ 0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧
        (∀ z, |z| ≤ Real.sqrt d + 1 → |σ z| ≤ l₀) ∧
        (∀ z, |z| ≤ Real.sqrt d + 1 → |deriv σ z| ≤ l₁) ∧
        (∀ z₁ z₂, |deriv σ z₁ - deriv σ z₂| ≤ l₂ * |z₁ - z₂|)) := by rfl

theorem isAdmissibleActivation_iff {d : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ} :
    IsAdmissibleActivation d σ l₀ l₁ l₂ ↔
      ContDiff ℝ (1 : ℕ∞) σ ∧ σ 0 = 0 ∧ deriv σ 0 = 0 ∧ 0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧
        (∀ z, |z| ≤ Real.sqrt d + 1 → |σ z| ≤ l₀) ∧
        (∀ z, |z| ≤ Real.sqrt d + 1 → |deriv σ z| ≤ l₁) ∧
        (∀ z₁ z₂, |deriv σ z₁ - deriv σ z₂| ≤ l₂ * |z₁ - z₂|) := by rfl

/-- Extract $C^1(\mathbb{R})$ regularity from `IsAdmissibleActivation`. -/
theorem IsAdmissibleActivation.contDiff {d : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (h : IsAdmissibleActivation d σ l₀ l₁ l₂) : ContDiff ℝ (1 : ℕ∞) σ := h.1
/-- Extract $\sigma(0) = 0$ from `IsAdmissibleActivation`. -/
theorem IsAdmissibleActivation.map_zero {d : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (h : IsAdmissibleActivation d σ l₀ l₁ l₂) : σ 0 = 0 := h.2.1
/-- Extract $\sigma'(0) = 0$ from `IsAdmissibleActivation`. -/
theorem IsAdmissibleActivation.deriv_zero {d : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (h : IsAdmissibleActivation d σ l₀ l₁ l₂) : deriv σ 0 = 0 := h.2.2.1

/-- Mean-value Lipschitz bound $|\sigma(z_1) - \sigma(z_2)| \le l_1 |z_1 - z_2|$ on
$[-(\sqrt{d} + 1), \sqrt{d} + 1]$ from `IsAdmissibleActivation`. -/
theorem IsAdmissibleActivation.abs_sub_le_of_abs_le {d : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ}
    (h : IsAdmissibleActivation d σ l₀ l₁ l₂) {z₁ z₂ : ℝ}
    (hz₁ : |z₁| ≤ Real.sqrt d + 1) (hz₂ : |z₂| ≤ Real.sqrt d + 1) :
    |σ z₁ - σ z₂| ≤ l₁ * |z₁ - z₂| := by
  let R : ℝ := Real.sqrt d + 1
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (-R) R)
    (fun w _ ↦ h.contDiff.differentiable one_ne_zero w)
    (fun w hw ↦ (Real.norm_eq_abs _).trans_le (h.2.2.2.2.2.2.2.1 w (abs_le.mpr hw)))
    (convex_Icc (-R) R) (abs_le.mp hz₂) (abs_le.mp hz₁)

/-- `requ` satisfies `IsAdmissibleActivation` with $l_0 = (\sqrt{d} + 1)^2$,
$l_1 = 2(\sqrt{d} + 1)$, and $l_2 = 2$. -/
theorem isAdmissibleActivation_requ (d : ℕ) :
    IsAdmissibleActivation d requ ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 :=
  ⟨contDiff_one_requ, requ_zero, by simp, by positivity, by positivity, by positivity,
    fun _ hz ↦ abs_requ_le_sq_of_abs_le hz,
    fun _ hz ↦ abs_deriv_requ_le_two_mul_of_abs_le hz, abs_deriv_requ_sub_le⟩

end AdmissibleActivation

/-! ### Section 3: Scalar Two-Layer Network Class (`ScalarTwoLayerWeights`, `scalarNetClass`) -/

section ScalarNetworks

/-- Parameter tuple `(c, a, ω, b)` for a width-$m$ scalar two-layer neural network on
$\mathbb{R}^d$. -/
abbrev ScalarTwoLayerWeights (d m : ℕ) :=
  ℝ × (Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)

/-- Evaluation $x \mapsto c + \frac{1}{m}\sum_{i=1}^m a_i \sigma(\langle \omega_i, x \rangle + b_i)$
of a width-$m$ scalar two-layer neural network. -/
def evalScalarTwoLayer {d m : ℕ} (σ : ℝ → ℝ) (θ : ScalarTwoLayerWeights d m)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  θ.1 + (m : ℝ)⁻¹ * ∑ i : Fin m, θ.2.1 i * σ (⟪θ.2.2.1 i, x⟫_ℝ + θ.2.2.2 i)
theorem evalScalarTwoLayer_def {d m : ℕ} (σ : ℝ → ℝ) (θ : ScalarTwoLayerWeights d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalScalarTwoLayer σ θ x =
      θ.1 + (m : ℝ)⁻¹ * ∑ i : Fin m, θ.2.1 i * σ (⟪θ.2.2.1 i, x⟫_ℝ + θ.2.2.2 i) := by rfl
@[simp] theorem evalScalarTwoLayer_zero_weights {d m : ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalScalarTwoLayer σ (0 : ScalarTwoLayerWeights d m) x = 0 := by simp [evalScalarTwoLayer, hσ0]
@[simp] theorem evalScalarTwoLayer_zero_width {d : ℕ} (σ : ℝ → ℝ) (θ : ScalarTwoLayerWeights d 0)
    (x : EuclideanSpace ℝ (Fin d)) : evalScalarTwoLayer σ θ x = θ.1 := by simp [evalScalarTwoLayer]

/-- Compact weight box $|c| \le 2 B$, $|a_i| \le 8 B$, $\|\omega_i\|_2 \le 1$, $|b_i| \le 1$. -/
def scalarWeightBox (d m : ℕ) (B : ℝ) : Set (ScalarTwoLayerWeights d m) :=
  {θ | |θ.1| ≤ 2 * B ∧ (∀ i : Fin m, |θ.2.1 i| ≤ 8 * B) ∧
    (∀ i : Fin m, ‖θ.2.2.1 i‖ ≤ 1) ∧ (∀ i : Fin m, |θ.2.2.2 i| ≤ 1)}
theorem scalarWeightBox_def (d m : ℕ) (B : ℝ) :
    scalarWeightBox d m B =
      {θ | |θ.1| ≤ 2 * B ∧ (∀ i : Fin m, |θ.2.1 i| ≤ 8 * B) ∧
        (∀ i : Fin m, ‖θ.2.2.1 i‖ ≤ 1) ∧ (∀ i : Fin m, |θ.2.2.2 i| ≤ 1)} := by rfl
theorem mem_scalarWeightBox_iff {d m : ℕ} {B : ℝ} {θ : ScalarTwoLayerWeights d m} :
    θ ∈ scalarWeightBox d m B ↔
      |θ.1| ≤ 2 * B ∧ (∀ i : Fin m, |θ.2.1 i| ≤ 8 * B) ∧
        (∀ i : Fin m, ‖θ.2.2.1 i‖ ≤ 1) ∧ (∀ i : Fin m, |θ.2.2.2 i| ≤ 1) := by rfl

/-- Monotonicity of `scalarWeightBox` in the radius parameter $B$. -/
theorem scalarWeightBox_mono {d m : ℕ} {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    scalarWeightBox d m B₁ ⊆ scalarWeightBox d m B₂ := fun _ ⟨hc, ha, hω, hb⟩ ↦
  ⟨hc.trans (by linarith), fun i ↦ (ha i).trans (by linarith), hω, hb⟩
/-- The zero weight tuple belongs to `scalarWeightBox d m B` whenever $B \ge 0$. -/
theorem zero_mem_scalarWeightBox {d m : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (0 : ScalarTwoLayerWeights d m) ∈ scalarWeightBox d m B :=
  ⟨by simp; linarith, fun _ ↦ by simp; linarith, fun _ ↦ by simp, fun _ ↦ by simp⟩
/-- `scalarWeightBox d m B` is nonempty whenever $B \ge 0$. -/
theorem nonempty_scalarWeightBox {d m : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (scalarWeightBox d m B).Nonempty := ⟨0, zero_mem_scalarWeightBox hB⟩

/-- `scalarWeightBox d m B` is closed in `ScalarTwoLayerWeights d m`. -/
theorem isClosed_scalarWeightBox (d m : ℕ) (B : ℝ) : IsClosed (scalarWeightBox d m B) := by
  rw [scalarWeightBox_def]
  have h1 : IsClosed {θ : ScalarTwoLayerWeights d m | |θ.1| ≤ 2 * B} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {θ : ScalarTwoLayerWeights d m | ∀ i : Fin m, |θ.2.1 i| ≤ 8 * B} := by
    simpa [Set.ofPred_forall] using
      isClosed_iInter fun i : Fin m ↦ isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {θ : ScalarTwoLayerWeights d m | ∀ i : Fin m, ‖θ.2.2.1 i‖ ≤ 1} := by
    simpa [Set.ofPred_forall] using
      isClosed_iInter fun i : Fin m ↦ isClosed_le (by fun_prop) continuous_const
  have h4 : IsClosed {θ : ScalarTwoLayerWeights d m | ∀ i : Fin m, |θ.2.2.2 i| ≤ 1} := by
    simpa [Set.ofPred_forall] using
      isClosed_iInter fun i : Fin m ↦ isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- `scalarWeightBox d m B` is bounded in `ScalarTwoLayerWeights d m`. -/
theorem isBounded_scalarWeightBox (d m : ℕ) (B : ℝ) :
    Bornology.IsBounded (scalarWeightBox d m B) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨max (8 * B) 1, fun θ ⟨hc, ha, hω, hb⟩ ↦ ?_⟩
  have hB0 : 0 ≤ B := by linarith [abs_nonneg θ.1]
  have hM0 : 0 ≤ max (8 * B) 1 := zero_le_one.trans (le_max_right _ _)
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff,
    Prod.norm_def, max_le_iff]
  exact ⟨(Real.norm_eq_abs θ.1).trans_le (hc.trans ((by linarith : 2 * B ≤ 8 * B).trans
      (le_max_left _ _))),
    (pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦
      (Real.norm_eq_abs _).trans_le ((ha i).trans (le_max_left _ _)),
    (pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦ (hω i).trans (le_max_right _ _),
    (pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦
      (Real.norm_eq_abs _).trans_le ((hb i).trans (le_max_right _ _))⟩

/-- `scalarWeightBox d m B` is compact in `ScalarTwoLayerWeights d m`. -/
theorem isCompact_scalarWeightBox (d m : ℕ) (B : ℝ) : IsCompact (scalarWeightBox d m B) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_scalarWeightBox d m B)
    (isBounded_scalarWeightBox d m B)

/-- Width-$m$ scalar two-layer neural network function class with activation $\sigma$ and scale
$B$. -/
def scalarNetClass (d m : ℕ) (σ : ℝ → ℝ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  evalScalarTwoLayer σ '' scalarWeightBox d m B
theorem scalarNetClass_def (d m : ℕ) (σ : ℝ → ℝ) (B : ℝ) :
    scalarNetClass d m σ B = evalScalarTwoLayer σ '' scalarWeightBox d m B := by rfl
@[simp] theorem mem_scalarNetClass_iff {d m : ℕ} {σ : ℝ → ℝ} {B : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    φ ∈ scalarNetClass d m σ B ↔
      ∃ θ ∈ scalarWeightBox d m B, evalScalarTwoLayer σ θ = φ := by rfl
/-- Monotonicity of `scalarNetClass` in the weight scale $B$. -/
theorem scalarNetClass_mono {d m : ℕ} {σ : ℝ → ℝ} {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    scalarNetClass d m σ B₁ ⊆ scalarNetClass d m σ B₂ := image_mono (scalarWeightBox_mono hB)
/-- The zero function belongs to `scalarNetClass d m σ B` whenever $\sigma(0) = 0$ and $B \ge 0$. -/
theorem zero_mem_scalarNetClass {d m : ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) {B : ℝ} (hB : 0 ≤ B) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ scalarNetClass d m σ B :=
  ⟨0, zero_mem_scalarWeightBox hB, funext (evalScalarTwoLayer_zero_weights hσ0)⟩

/-- Scalar ReQU two-layer network class $V^m_u$ scaled by $\|u\|_{\mathcal{B}^3(\Omega)}$. -/
def scalarReQUClass {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  scalarNetClass d m requ (barronNorm3 Ω u)
theorem scalarReQUClass_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarReQUClass Ω m u = scalarNetClass d m requ (barronNorm3 Ω u) := by rfl
@[simp] theorem mem_scalarReQUClass_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {u φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    φ ∈ scalarReQUClass Ω m u ↔
      ∃ θ ∈ scalarWeightBox d m (barronNorm3 Ω u), evalScalarTwoLayer requ θ = φ := by rfl
/-- The zero function unconditionally belongs to `scalarReQUClass Ω m u`. -/
theorem zero_mem_scalarReQUClass {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ scalarReQUClass Ω m u :=
  zero_mem_scalarNetClass requ_zero (barronNorm_nonneg Ω 3 u)
/-- For $u \in \mathcal{B}^4(\Omega)$, $V^m_u \subseteq \mathrm{scalarNetClass}\,d\,m\,\mathrm{requ}
\,\|u\|_{\mathcal{B}^4(\Omega)}$. -/
theorem scalarReQUClass_subset_of_memBarron_four {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (m : ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBarron Ω 4 u) :
    scalarReQUClass Ω m u ⊆ scalarNetClass d m requ (barronNorm Ω 4 u) :=
  scalarNetClass_mono (barronNorm_mono (by norm_num) hu)

/-- Joint continuity of `(θ, x) ↦ evalScalarTwoLayer σ θ x` for continuous $\sigma$. -/
theorem continuous_evalScalarTwoLayer_uncurry {d m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (fun p : ScalarTwoLayerWeights d m × EuclideanSpace ℝ (Fin d) ↦
      evalScalarTwoLayer σ p.1 p.2) := by unfold evalScalarTwoLayer; fun_prop

/-- Global $C^1(\mathbb{R}^d)$ smoothness of `evalScalarTwoLayer σ θ` for $\sigma \in C^1$. -/
theorem contDiff_one_evalScalarTwoLayer {d m : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ)
    (θ : ScalarTwoLayerWeights d m) : ContDiff ℝ (1 : ℕ∞) (evalScalarTwoLayer σ θ) := by
  unfold evalScalarTwoLayer
  refine contDiff_const.add (contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_))
  exact contDiff_const.mul (hσ.comp (((innerSL ℝ (θ.2.2.1 i)).contDiff).add contDiff_const))

private theorem hasFDerivAt_finset_sum_real {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {x : E}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℝ) x
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Explicit classical gradient formula for a width-$m$ scalar two-layer network with $\sigma \in
C^1$. -/
theorem gradient_evalScalarTwoLayer {d m : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ)
    (θ : ScalarTwoLayerWeights d m) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (evalScalarTwoLayer σ θ) x =
      (m : ℝ)⁻¹ • ∑ i : Fin m,
        (θ.2.1 i * deriv σ (⟪θ.2.2.1 i, x⟫_ℝ + θ.2.2.2 i)) • θ.2.2.1 i := by
  have hsum := hasFDerivAt_finset_sum_real (Finset.univ : Finset (Fin m))
    (f := fun i y ↦ θ.2.1 i * σ (⟪θ.2.2.1 i, y⟫_ℝ + θ.2.2.2 i))
    (f' := fun i ↦ (θ.2.1 i * deriv σ (⟪θ.2.2.1 i, x⟫_ℝ + θ.2.2.2 i)) • innerSL ℝ (θ.2.2.1 i))
    fun i _ ↦ by
      have haff := (innerSL ℝ (θ.2.2.1 i)).hasFDerivAt.add_const (θ.2.2.2 i) (x := x)
      simpa [smul_smul, mul_assoc] using
        (((hσ.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x haff).const_mul (θ.2.1 i))
  have hfd : HasFDerivAt (evalScalarTwoLayer σ θ)
      ((m : ℝ)⁻¹ • ∑ i : Fin m,
        (θ.2.1 i * deriv σ (⟪θ.2.2.1 i, x⟫_ℝ + θ.2.2.2 i)) • innerSL ℝ (θ.2.2.1 i)) x :=
    (hsum.const_mul (m : ℝ)⁻¹).const_add θ.1
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd.fderiv]; simp [inner_smul_left, sum_inner, mul_assoc]

private theorem piLp_finset_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) : (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private theorem isSeparableMeasurableClass_image_of_uncurry {d : ℕ} {Θ : Type*}
    [TopologicalSpace Θ] [SecondCountableTopology Θ] (W : Set Θ)
    (S : Set (EuclideanSpace ℝ (Fin d))) {F : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous (fun p : Θ × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2)) :
    IsSeparableMeasurableClass S (F '' W) :=
  IsSeparableMeasurableClass.of_continuous_param W F
    (fun _ _ ↦ (hF.comp (continuous_const.prodMk continuous_id)).measurable)
    (fun _ _ ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousOn)

/-- Coordinate formula for the partial derivatives $\partial_{x_j} \phi(x)$ of a scalar network. -/
theorem gradient_evalScalarTwoLayer_apply {d m : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ)
    (θ : ScalarTwoLayerWeights d m) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∇ (evalScalarTwoLayer σ θ) x j =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        θ.2.1 i * θ.2.2.1 i j * deriv σ (⟪θ.2.2.1 i, x⟫_ℝ + θ.2.2.2 i) := by
  rw [gradient_evalScalarTwoLayer hσ, PiLp.smul_apply, smul_eq_mul, piLp_finset_sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul]; ring)

/-- Joint continuity of `(θ, x) ↦ ∇ (evalScalarTwoLayer σ θ) x` for $\sigma \in C^1$. -/
theorem continuous_gradient_evalScalarTwoLayer_uncurry {d m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) :
    Continuous (fun p : ScalarTwoLayerWeights d m × EuclideanSpace ℝ (Fin d) ↦
      ∇ (evalScalarTwoLayer σ p.1) p.2) := by
  have hderiv : Continuous (deriv σ) := hσ.continuous_deriv le_rfl
  simp_rw [gradient_evalScalarTwoLayer hσ]; fun_prop

private theorem inv_mul_sum_le_of_term_le {m : ℕ} {f : Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i : Fin m, f i ≤ C) : (m : ℝ)⁻¹ * ∑ i : Fin m, f i ≤ C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hC
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i)
      (inv_nonneg.mpr hm_pos.le)).trans_eq (by simp [inv_mul_cancel_left₀ hm_pos.ne'])

/-- Pointwise value bound $|\phi(x)| \le (2 + 8 l_0) B$ on $[-1, 1]^d$ under
`IsAdmissibleActivation`. -/
theorem abs_evalScalarTwoLayer_le {d m : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ B : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {θ : ScalarTwoLayerWeights d m}
    (hθ : θ ∈ scalarWeightBox d m B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ 1) :
    |evalScalarTwoLayer σ θ x| ≤ (2 + 8 * l₀) * B := by
  rcases hθ with ⟨hc, ha, hω, hb⟩
  have hB0 : 0 ≤ B := by linarith [abs_nonneg θ.1]
  have hl₀ : 0 ≤ l₀ := hσ.2.2.2.1
  rw [evalScalarTwoLayer]
  have hsum : |(m : ℝ)⁻¹ * ∑ i : Fin m, θ.2.1 i * σ (⟪θ.2.2.1 i, x⟫_ℝ + θ.2.2.2 i)| ≤
      8 * l₀ * B := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg m))).trans (inv_mul_sum_le_of_term_le (by positivity) ?_)
    intro i; rw [abs_mul]
    exact (mul_le_mul (ha i)
      (hσ.2.2.2.2.2.2.1 _ (abs_inner_add_le_sqrt_dim_add_one hx (hω i) (hb i)))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith)

/-- Euclidean gradient bound $\|\nabla \phi(x)\|_2 \le 8 l_1 B$ on $[-1, 1]^d$ under
`IsAdmissibleActivation`. -/
theorem norm_gradient_evalScalarTwoLayer_le {d m : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ B : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {θ : ScalarTwoLayerWeights d m}
    (hθ : θ ∈ scalarWeightBox d m B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ 1) :
    ‖∇ (evalScalarTwoLayer σ θ) x‖ ≤ 8 * l₁ * B := by
  rcases hθ with ⟨hc, ha, hω, hb⟩
  have hB0 : 0 ≤ B := by linarith [abs_nonneg θ.1]
  have hl₁ : 0 ≤ l₁ := hσ.2.2.2.2.1
  rw [gradient_evalScalarTwoLayer hσ.contDiff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg m))).trans
    (inv_mul_sum_le_of_term_le (by positivity) fun i ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (mul_le_mul (ha i)
    (hσ.2.2.2.2.2.2.2.1 _ (abs_inner_add_le_sqrt_dim_add_one hx (hω i) (hb i)))
    (abs_nonneg _) (by positivity)) (hω i) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Coordinate partial-derivative bound $|\partial_{x_j} \phi(x)| \le 8 l_1 B$ on $[-1, 1]^d$. -/
theorem abs_gradient_evalScalarTwoLayer_apply_le {d m : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ B : ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {θ : ScalarTwoLayerWeights d m}
    (hθ : θ ∈ scalarWeightBox d m B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ 1) (j : Fin d) :
    |∇ (evalScalarTwoLayer σ θ) x j| ≤ 8 * l₁ * B :=
  (PiLp.norm_apply_le (∇ (evalScalarTwoLayer σ θ) x) j).trans
    (norm_gradient_evalScalarTwoLayer_le hσ hθ hx)

/-- `scalarNetClass d m σ B` is a separable measurable function class on any $S$ when $\sigma$ is
continuous. -/
theorem isSeparableMeasurableClass_scalarNetClass {d m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (B : ℝ) :
    IsSeparableMeasurableClass S (scalarNetClass d m σ B) :=
  isSeparableMeasurableClass_image_of_uncurry (scalarWeightBox d m B) S
    (continuous_evalScalarTwoLayer_uncurry hσ)

/-- For $\sigma \in C^1$, the coordinate partial-derivative class of `scalarNetClass d m σ B` is a
separable measurable class on any $S$. -/
theorem isSeparableMeasurableClass_partial_scalarNetClass {d m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (S : Set (EuclideanSpace ℝ (Fin d))) (B : ℝ) (j : Fin d) :
    IsSeparableMeasurableClass S
      ((fun (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ↦ ∇ φ x j) '' scalarNetClass d m σ B) := by
  rw [scalarNetClass_def, ← image_comp]
  exact isSeparableMeasurableClass_image_of_uncurry (scalarWeightBox d m B) S <|
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (continuous_gradient_evalScalarTwoLayer_uncurry hσ)

end ScalarNetworks

/-! ### Section 4: Vector Two-Layer Network Classes and Classical Divergence -/

section VectorNetworks

/-- Coordinatewise weight family `Θ : Fin d → ScalarTwoLayerWeights d m` for width-$m$
$\mathbb{R}^d$-valued two-layer networks. -/
abbrev VecTwoLayerWeights (d m : ℕ) := Fin d → ScalarTwoLayerWeights d m

/-- Evaluation of a width-$m$ $\mathbb{R}^d$-valued two-layer neural network. -/
def evalVecTwoLayer {d m : ℕ} (σ : ℝ → ℝ) (Θ : VecTwoLayerWeights d m)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ evalScalarTwoLayer σ (Θ j) x)
theorem evalVecTwoLayer_def {d m : ℕ} (σ : ℝ → ℝ) (Θ : VecTwoLayerWeights d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalVecTwoLayer σ Θ x = WithLp.toLp 2 (fun j : Fin d ↦ evalScalarTwoLayer σ (Θ j) x) := by rfl
@[simp] theorem evalVecTwoLayer_apply {d m : ℕ} (σ : ℝ → ℝ) (Θ : VecTwoLayerWeights d m)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    evalVecTwoLayer σ Θ x j = evalScalarTwoLayer σ (Θ j) x := by rfl
@[simp] theorem evalVecTwoLayer_zero_weights {d m : ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalVecTwoLayer σ (0 : VecTwoLayerWeights d m) x = 0 := by ext j; simp [hσ0]

/-- Coordinatewise $C^1(\mathbb{R}^d)$ smoothness of `evalVecTwoLayer σ Θ` for $\sigma \in C^1$. -/
theorem contDiff_one_evalVecTwoLayer_coord {d m : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ)
    (Θ : VecTwoLayerWeights d m) (j : Fin d) :
    ContDiff ℝ (1 : ℕ∞) (fun x ↦ evalVecTwoLayer σ Θ x j) := by
  simpa only [evalVecTwoLayer_apply] using contDiff_one_evalScalarTwoLayer hσ (Θ j)

/-- Coordinatewise weight box $\prod_{j=1}^d \mathrm{scalarWeightBox}\,d\,m\,(B_j)$. -/
def vecWeightBox (d m : ℕ) (B : Fin d → ℝ) : Set (VecTwoLayerWeights d m) :=
  {Θ | ∀ j : Fin d, Θ j ∈ scalarWeightBox d m (B j)}
theorem vecWeightBox_def (d m : ℕ) (B : Fin d → ℝ) :
    vecWeightBox d m B = {Θ | ∀ j : Fin d, Θ j ∈ scalarWeightBox d m (B j)} := by rfl
@[simp] theorem mem_vecWeightBox_iff {d m : ℕ} {B : Fin d → ℝ} {Θ : VecTwoLayerWeights d m} :
    Θ ∈ vecWeightBox d m B ↔ ∀ j : Fin d, Θ j ∈ scalarWeightBox d m (B j) := by rfl
/-- Monotonicity of `vecWeightBox` under coordinatewise dominance $B_1 \le B_2$. -/
theorem vecWeightBox_mono {d m : ℕ} {B₁ B₂ : Fin d → ℝ} (hB : ∀ j : Fin d, B₁ j ≤ B₂ j) :
    vecWeightBox d m B₁ ⊆ vecWeightBox d m B₂ := fun _ hΘ j ↦ scalarWeightBox_mono (hB j) (hΘ j)
/-- The zero weight family belongs to `vecWeightBox d m B` whenever $\forall j,\,0 \le B_j$. -/
theorem zero_mem_vecWeightBox {d m : ℕ} {B : Fin d → ℝ} (hB : ∀ j : Fin d, 0 ≤ B j) :
    (0 : VecTwoLayerWeights d m) ∈ vecWeightBox d m B := fun j ↦ zero_mem_scalarWeightBox (hB j)
/-- `vecWeightBox d m B` is nonempty whenever $\forall j,\,0 \le B_j$. -/
theorem nonempty_vecWeightBox {d m : ℕ} {B : Fin d → ℝ} (hB : ∀ j : Fin d, 0 ≤ B j) :
    (vecWeightBox d m B).Nonempty := ⟨0, zero_mem_vecWeightBox hB⟩

/-- `vecWeightBox d m B` is compact in `VecTwoLayerWeights d m`. -/
theorem isCompact_vecWeightBox (d m : ℕ) (B : Fin d → ℝ) : IsCompact (vecWeightBox d m B) := by
  have heq : vecWeightBox d m B = Set.pi Set.univ (fun j : Fin d ↦ scalarWeightBox d m (B j)) := by
    ext Θ; simp
  exact heq ▸ isCompact_univ_pi fun j ↦ isCompact_scalarWeightBox d m (B j)

/-- `vecWeightBox d m B` is closed in `VecTwoLayerWeights d m`. -/
theorem isClosed_vecWeightBox (d m : ℕ) (B : Fin d → ℝ) : IsClosed (vecWeightBox d m B) :=
  (isCompact_vecWeightBox d m B).isClosed

/-- Width-$m$ $\mathbb{R}^d$-valued two-layer neural network class with coordinate scales $B$. -/
def vecNetClass (d m : ℕ) (σ : ℝ → ℝ) (B : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  evalVecTwoLayer σ '' vecWeightBox d m B
theorem vecNetClass_def (d m : ℕ) (σ : ℝ → ℝ) (B : Fin d → ℝ) :
    vecNetClass d m σ B = evalVecTwoLayer σ '' vecWeightBox d m B := by rfl
@[simp] theorem mem_vecNetClass_iff {d m : ℕ} {σ : ℝ → ℝ} {B : Fin d → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    ψ ∈ vecNetClass d m σ B ↔ ∃ Θ ∈ vecWeightBox d m B, evalVecTwoLayer σ Θ = ψ := by rfl
/-- Monotonicity of `vecNetClass` under coordinatewise dominance $B_1 \le B_2$. -/
theorem vecNetClass_mono {d m : ℕ} {σ : ℝ → ℝ} {B₁ B₂ : Fin d → ℝ}
    (hB : ∀ j : Fin d, B₁ j ≤ B₂ j) :
    vecNetClass d m σ B₁ ⊆ vecNetClass d m σ B₂ := image_mono (vecWeightBox_mono hB)

/-- Every coordinate $x \mapsto \psi(x)_j$ of $\psi \in \mathrm{vecNetClass}\,d\,m\,\sigma\,B$
belongs to `scalarNetClass d m σ (B j)`. -/
theorem coord_mem_scalarNetClass_of_mem_vecNetClass {d m : ℕ} {σ : ℝ → ℝ} {B : Fin d → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ψ ∈ vecNetClass d m σ B)
    (j : Fin d) : (fun x ↦ ψ x j) ∈ scalarNetClass d m σ (B j) := by
  rcases hψ with ⟨Θ, hΘ, rfl⟩; exact ⟨Θ j, hΘ j, rfl⟩

/-- When $\forall k,\,0 \le B_k$, projecting `vecNetClass d m σ B` to coordinate $j$ equals
`scalarNetClass d m σ (B j)`. -/
theorem image_coord_vecNetClass_eq {d m : ℕ} {σ : ℝ → ℝ} {B : Fin d → ℝ}
    (hB : ∀ k : Fin d, 0 ≤ B k) (j : Fin d) :
    (fun (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x ↦ ψ x j) ''
        vecNetClass d m σ B = scalarNetClass d m σ (B j) := by
  let _ := Classical.decEq (Fin d)
  refine Subset.antisymm (fun _ ⟨ψ, hψ, h⟩ ↦ h ▸ coord_mem_scalarNetClass_of_mem_vecNetClass hψ j)
    fun _ ⟨θ, hθ, h⟩ ↦ h ▸ ?_
  let Θ : VecTwoLayerWeights d m := fun k ↦ if k = j then θ else 0
  have hΘ : Θ ∈ vecWeightBox d m B := fun k ↦ by
    dsimp only [Θ]; split_ifs with hkj
    · exact hkj ▸ hθ
    · exact zero_mem_scalarWeightBox (hB k)
  exact ⟨evalVecTwoLayer σ Θ, ⟨Θ, hΘ, rfl⟩, funext fun x ↦ by simp [Θ]⟩

/-- Row-wise Euclidean ReQU vector network class $W^m_{\boldsymbol{u}}$ scaled coordinatewise by
$\|u_j\|_{\mathcal{B}^3(\Omega)}$. -/
def vecReQUClass {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  vecNetClass d m requ (fun j ↦ barronNorm3 Ω (fun x ↦ u x j))
theorem vecReQUClass_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    vecReQUClass Ω m u = vecNetClass d m requ (fun j ↦ barronNorm3 Ω (fun x ↦ u x j)) := by rfl
@[simp] theorem mem_vecReQUClass_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {u ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    ψ ∈ vecReQUClass Ω m u ↔
      ∃ Θ ∈ vecWeightBox d m (fun j ↦ barronNorm3 Ω (fun x ↦ u x j)),
        evalVecTwoLayer requ Θ = ψ := by rfl
/-- The zero vector field unconditionally belongs to `vecReQUClass Ω m u`. -/
theorem zero_mem_vecReQUClass {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∈ vecReQUClass Ω m u :=
  ⟨0, zero_mem_vecWeightBox fun j ↦ barronNorm_nonneg Ω 3 (fun x ↦ u x j),
    funext (evalVecTwoLayer_zero_weights requ_zero)⟩
/-- Coordinate projection identity $\{x \mapsto \psi(x)_j \mid \psi \in W^m_{\boldsymbol{u}}\} =
V^m_{u_j}$. -/
theorem image_coord_vecReQUClass_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (fun (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x ↦ ψ x j) ''
        vecReQUClass Ω m u = scalarReQUClass Ω m (fun x ↦ u x j) :=
  image_coord_vecNetClass_eq (fun k ↦ barronNorm_nonneg Ω 3 (fun x ↦ u x k)) j

/-- Uniform scalar-bound ReQU vector network class $W^m_u$ with coordinate scale
$\|u\|_{\mathcal{B}^4(\Omega)}$. -/
def vecReQUScalarBoundClass {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  vecNetClass d m requ (fun _ ↦ barronNorm Ω 4 u)
theorem vecReQUScalarBoundClass_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    vecReQUScalarBoundClass Ω m u = vecNetClass d m requ (fun _ ↦ barronNorm Ω 4 u) := by rfl
@[simp] theorem mem_vecReQUScalarBoundClass_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    ψ ∈ vecReQUScalarBoundClass Ω m u ↔
      ∃ Θ ∈ vecWeightBox d m (fun _ ↦ barronNorm Ω 4 u), evalVecTwoLayer requ Θ = ψ := by rfl

/-- On an open domain $\Omega$, if $u \in \mathcal{B}^4(\Omega)$, then $W^m_{\nabla u} \subseteq
\mathrm{vecReQUScalarBoundClass}\,\Omega\,m\,u$. -/
theorem vecReQUClass_gradient_subset_vecReQUScalarBoundClass {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (m : ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) 4 u) :
    vecReQUClass (Ω : Set (EuclideanSpace ℝ (Fin d))) m (∇ u) ⊆
      vecReQUScalarBoundClass (Ω : Set (EuclideanSpace ℝ (Fin d))) m u := by
  have hu31 : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) (3 + 1) u :=
    (by norm_num : (3 : ℝ) + 1 = 4).symm ▸ hu
  have hgrad : vecBarronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) 3 (∇ u) ≤
      barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) 4 u := by
    simpa [show (3 : ℝ) + 1 = 4 by norm_num] using
      (memVecBarron_gradient_of_memBarron_add_one (Ω := Ω) (s := 3) (by norm_num) hu31).2
  exact vecNetClass_mono fun j ↦
    (barronNorm_coord_le_vecBarronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) 3 (∇ u) j).trans hgrad

/-- Matrix operator-norm weight tuple `(c, a, W, b)` for width-$m$ $\mathbb{R}^d$-valued two-layer
networks. -/
abbrev VecOpTwoLayerWeights (d m : ℕ) :=
  EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
    (Fin m → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) ×
    (Fin m → EuclideanSpace ℝ (Fin d))

/-- Evaluation $x \mapsto c + \frac{1}{m}\sum_{i=1}^m a_i \circ \sigma(W_i x + b_i)$ of an
operator-norm parameterized $\mathbb{R}^d$-valued two-layer network. -/
def evalVecOpTwoLayer {d m : ℕ} (σ : ℝ → ℝ) (Θ : VecOpTwoLayerWeights d m)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Θ.1 + (m : ℝ)⁻¹ • ∑ i : Fin m,
    WithLp.toLp 2 (fun j : Fin d ↦ Θ.2.1 i j * σ (Θ.2.2.1 i x j + Θ.2.2.2 i j))
theorem evalVecOpTwoLayer_def {d m : ℕ} (σ : ℝ → ℝ) (Θ : VecOpTwoLayerWeights d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalVecOpTwoLayer σ Θ x =
      Θ.1 + (m : ℝ)⁻¹ • ∑ i : Fin m,
        WithLp.toLp 2 (fun j : Fin d ↦ Θ.2.1 i j * σ (Θ.2.2.1 i x j + Θ.2.2.2 i j)) := by rfl
@[simp] theorem evalVecOpTwoLayer_apply {d m : ℕ} (σ : ℝ → ℝ) (Θ : VecOpTwoLayerWeights d m)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    evalVecOpTwoLayer σ Θ x j =
      Θ.1 j + (m : ℝ)⁻¹ * ∑ i : Fin m, Θ.2.1 i j * σ (Θ.2.2.1 i x j + Θ.2.2.2 i j) := by
  rw [evalVecOpTwoLayer, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, piLp_finset_sum_apply]

/-- Spectral/operator-norm weight box $|c_j| \le 2 B_j$, $|(a_i)_j| \le 8 B_j$,
$\|W_i\|_{\mathrm{op}} \le 1$, and $|(b_i)_j| \le 1$. -/
def vecOpWeightBox (d m : ℕ) (B : Fin d → ℝ) : Set (VecOpTwoLayerWeights d m) :=
  {Θ | (∀ j : Fin d, |Θ.1 j| ≤ 2 * B j) ∧ (∀ (i : Fin m) (j : Fin d), |Θ.2.1 i j| ≤ 8 * B j) ∧
    (∀ i : Fin m, ‖Θ.2.2.1 i‖ ≤ 1) ∧ (∀ (i : Fin m) (j : Fin d), |Θ.2.2.2 i j| ≤ 1)}
theorem vecOpWeightBox_def (d m : ℕ) (B : Fin d → ℝ) :
    vecOpWeightBox d m B =
      {Θ | (∀ j : Fin d, |Θ.1 j| ≤ 2 * B j) ∧ (∀ (i : Fin m) (j : Fin d), |Θ.2.1 i j| ≤ 8 * B j) ∧
        (∀ i : Fin m, ‖Θ.2.2.1 i‖ ≤ 1) ∧ (∀ (i : Fin m) (j : Fin d), |Θ.2.2.2 i j| ≤ 1)} := by rfl
theorem mem_vecOpWeightBox_iff {d m : ℕ} {B : Fin d → ℝ} {Θ : VecOpTwoLayerWeights d m} :
    Θ ∈ vecOpWeightBox d m B ↔
      (∀ j : Fin d, |Θ.1 j| ≤ 2 * B j) ∧ (∀ (i : Fin m) (j : Fin d), |Θ.2.1 i j| ≤ 8 * B j) ∧
        (∀ i : Fin m, ‖Θ.2.2.1 i‖ ≤ 1) ∧ (∀ (i : Fin m) (j : Fin d), |Θ.2.2.2 i j| ≤ 1) := by rfl

/-- Operator-norm constrained $\mathbb{R}^d$-valued two-layer network class. -/
def vecNetClassOp (d m : ℕ) (σ : ℝ → ℝ) (B : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  evalVecOpTwoLayer σ '' vecOpWeightBox d m B
theorem vecNetClassOp_def (d m : ℕ) (σ : ℝ → ℝ) (B : Fin d → ℝ) :
    vecNetClassOp d m σ B = evalVecOpTwoLayer σ '' vecOpWeightBox d m B := by rfl
/-- Operator-norm constrained ReQU vector network class ($\|W_i\|_{\mathrm{op}} \le 1$). -/
def vecReQUClassOp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  vecNetClassOp d m requ (fun j ↦ barronNorm3 Ω (fun x ↦ u x j))
theorem vecReQUClassOp_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    vecReQUClassOp Ω m u = vecNetClassOp d m requ (fun j ↦ barronNorm3 Ω (fun x ↦ u x j)) := by
  rfl

/-- Every operator-norm bounded vector two-layer network ($\|W_i\|_{\mathrm{op}} \le 1$) belongs to
`vecNetClass` since every row functional $x \mapsto (W_i x)_j$ has Euclidean norm $\le 1$. -/
theorem vecNetClassOp_subset_vecNetClass (d m : ℕ) (σ : ℝ → ℝ) (B : Fin d → ℝ) :
    vecNetClassOp d m σ B ⊆ vecNetClass d m σ B := by
  rintro _ ⟨Θ, ⟨hc, ha, hW, hb⟩, rfl⟩
  let rowVec : Fin m → Fin d → EuclideanSpace ℝ (Fin d) := fun i j ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (Θ.2.2.1 i))
  have hrow_inner : ∀ i j x, ⟪rowVec i j, x⟫_ℝ = Θ.2.2.1 i x j := fun i j x ↦ by simp [rowVec]
  have hrow_norm : ∀ i j, ‖rowVec i j‖ ≤ 1 := fun i j ↦ by
    dsimp only [rowVec]; rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ContinuousLinearMap.comp_apply, PiLp.proj_apply, Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (Θ.2.2.1 i x) j).trans <| ((Θ.2.2.1 i).le_opNorm x).trans <|
      (mul_le_mul_of_nonneg_right (hW i) (norm_nonneg x)).trans_eq (one_mul _)
  let Φ : VecTwoLayerWeights d m := fun j ↦
    (Θ.1 j, fun i ↦ Θ.2.1 i j, fun i ↦ rowVec i j, fun i ↦ Θ.2.2.2 i j)
  refine ⟨Φ, fun j ↦ ⟨hc j, fun i ↦ ha i j, fun i ↦ hrow_norm i j, fun i ↦ hb i j⟩, ?_⟩
  funext x; exact PiLp.ext fun j ↦ by simp [Φ, evalScalarTwoLayer, hrow_inner]

/-- Inclusion `vecReQUClassOp Ω m u ⊆ vecReQUClass Ω m u` from spectral-norm to row-wise bounds. -/
theorem vecReQUClassOp_subset_vecReQUClass {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    vecReQUClassOp Ω m u ⊆ vecReQUClass Ω m u :=
  vecNetClassOp_subset_vecNetClass d m requ (fun j ↦ barronNorm3 Ω (fun x ↦ u x j))

/-- Classical divergence $\nabla \cdot \psi(x) := \sum_{j=1}^d \partial_{x_j} \psi_j(x)$. -/
def classicalDiv {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, ⟪∇ (fun y ↦ ψ y j) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ
theorem classicalDiv_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalDiv ψ x =
      ∑ j : Fin d, ⟪∇ (fun y ↦ ψ y j) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by rfl
/-- Coordinate sum representation $\nabla \cdot \psi(x) = \sum_{j=1}^d (\nabla \psi_j(x))_j$. -/
theorem classicalDiv_eq_sum_gradient_apply {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    classicalDiv ψ x = ∑ j : Fin d, ∇ (fun y ↦ ψ y j) x j :=
  Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]

/-- Explicit neuron-sum formula for `classicalDiv (evalVecTwoLayer σ Θ)` when $\sigma \in C^1$. -/
theorem classicalDiv_evalVecTwoLayer {d m : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ)
    (Θ : VecTwoLayerWeights d m) (x : EuclideanSpace ℝ (Fin d)) :
    classicalDiv (evalVecTwoLayer σ Θ) x =
      ∑ j : Fin d, (m : ℝ)⁻¹ * ∑ i : Fin m,
        (Θ j).2.1 i * (Θ j).2.2.1 i j * deriv σ (⟪(Θ j).2.2.1 i, x⟫_ℝ + (Θ j).2.2.2 i) :=
  (classicalDiv_eq_sum_gradient_apply _ x).trans <|
    Finset.sum_congr rfl fun j _ ↦ gradient_evalScalarTwoLayer_apply hσ (Θ j) x j

/-- Joint continuity of `(Θ, x) ↦ evalVecTwoLayer σ Θ x` for continuous $\sigma$. -/
theorem continuous_evalVecTwoLayer_uncurry {d m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (fun p : VecTwoLayerWeights d m × EuclideanSpace ℝ (Fin d) ↦
      evalVecTwoLayer σ p.1 p.2) := by
  have hc := continuous_evalScalarTwoLayer_uncurry (d := d) (m := m) hσ
  unfold evalVecTwoLayer; fun_prop

private theorem continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Joint continuity of `(Θ, x) ↦ classicalDiv (evalVecTwoLayer σ Θ) x` for $\sigma \in C^1$. -/
theorem continuous_classicalDiv_evalVecTwoLayer_uncurry {d m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) :
    Continuous (fun p : VecTwoLayerWeights d m × EuclideanSpace ℝ (Fin d) ↦
      classicalDiv (evalVecTwoLayer σ p.1) p.2) := by
  have hc : ∀ j : Fin d, Continuous (fun p : VecTwoLayerWeights d m × EuclideanSpace ℝ (Fin d) ↦
      ∇ (evalScalarTwoLayer σ (p.1 j)) p.2 j) := fun j ↦ by
    let g : VecTwoLayerWeights d m × EuclideanSpace ℝ (Fin d) →
        ScalarTwoLayerWeights d m × EuclideanSpace ℝ (Fin d) := fun p ↦ (p.1 j, p.2)
    have hg : Continuous g := ((continuous_apply j).comp continuous_fst).prodMk continuous_snd
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((continuous_gradient_evalScalarTwoLayer_uncurry (d := d) (m := m) hσ).comp hg)
  simp_rw [classicalDiv_eq_sum_gradient_apply, evalVecTwoLayer_apply]
  exact continuous_finset_sum_real Finset.univ fun j _ ↦ hc j

/-- Coordinate bound $|\psi(x)_j| \le (2 + 8 l_0) B_j$ on $[-1, 1]^d$ under
`IsAdmissibleActivation`. -/
theorem abs_evalVecTwoLayer_apply_le {d m : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ : ℝ} {B : Fin d → ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) {Θ : VecTwoLayerWeights d m}
    (hΘ : Θ ∈ vecWeightBox d m B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ 1) (j : Fin d) :
    |evalVecTwoLayer σ Θ x j| ≤ (2 + 8 * l₀) * B j := abs_evalScalarTwoLayer_le hσ (hΘ j) hx

/-- Euclidean norm bound $\|\psi(x)\|_2 \le \sqrt{d}\,(2 + 8 l_0)\,B_{\max}$ on $[-1, 1]^d$. -/
theorem norm_evalVecTwoLayer_le {d m : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ B_max : ℝ} {B : Fin d → ℝ}
    (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) (hBm0 : 0 ≤ B_max) (hBm : ∀ j : Fin d, B j ≤ B_max)
    {Θ : VecTwoLayerWeights d m} (hΘ : Θ ∈ vecWeightBox d m B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ 1) :
    ‖evalVecTwoLayer σ Θ x‖ ≤ Real.sqrt d * (2 + 8 * l₀) * B_max := by
  have hl₀ : 0 ≤ l₀ := hσ.2.2.2.1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ j : Fin d, (evalVecTwoLayer σ Θ x j) ^ 2
      = ∑ j : Fin d, |evalVecTwoLayer σ Θ x j| ^ 2 := by simp only [sq_abs]
    _ ≤ ∑ _j : Fin d, ((2 + 8 * l₀) * B_max) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _)
          ((abs_evalVecTwoLayer_apply_le hσ hΘ hx j).trans
            (mul_le_mul_of_nonneg_left (hBm j) (by positivity))) 2
    _ = (d : ℝ) * (2 + 8 * l₀) ^ 2 * B_max ^ 2 := by simp [mul_pow, mul_assoc]

/-- Divergence bound $|\nabla \cdot \psi(x)| \le 8 d l_1 B_{\max}$ on $[-1, 1]^d$. -/
theorem abs_classicalDiv_evalVecTwoLayer_le {d m : ℕ} {σ : ℝ → ℝ} {l₀ l₁ l₂ B_max : ℝ}
    {B : Fin d → ℝ} (hσ : IsAdmissibleActivation d σ l₀ l₁ l₂) (hBm : ∀ j : Fin d, B j ≤ B_max)
    {Θ : VecTwoLayerWeights d m} (hΘ : Θ ∈ vecWeightBox d m B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ 1) :
    |classicalDiv (evalVecTwoLayer σ Θ) x| ≤ 8 * (d : ℝ) * l₁ * B_max := by
  have hl₁ : 0 ≤ l₁ := hσ.2.2.2.2.1
  rw [classicalDiv_eq_sum_gradient_apply]
  calc |∑ j : Fin d, ∇ (fun y ↦ evalVecTwoLayer σ Θ y j) x j|
      ≤ ∑ j : Fin d, |∇ (evalScalarTwoLayer σ (Θ j)) x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, 8 * l₁ * B_max :=
        Finset.sum_le_sum fun j _ ↦ (abs_gradient_evalScalarTwoLayer_apply_le hσ (hΘ j) hx j).trans
          (mul_le_mul_of_nonneg_left (hBm j) (by positivity))
    _ = 8 * (d : ℝ) * l₁ * B_max := by simp; ring

/-- Coordinate projection of `vecNetClass d m σ B` is a separable measurable class on any $S$. -/
theorem isSeparableMeasurableClass_coord_vecNetClass {d m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (B : Fin d → ℝ) (j : Fin d) :
    IsSeparableMeasurableClass S
      ((fun (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x ↦ ψ x j) ''
        vecNetClass d m σ B) := by
  rw [vecNetClass_def, ← image_comp]
  exact isSeparableMeasurableClass_image_of_uncurry (vecWeightBox d m B) S <|
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_evalVecTwoLayer_uncurry hσ)

/-- Normal-pairing class $\{x \mapsto \langle \psi(x), \nu(x) \rangle \mid \psi \in
\mathrm{vecNetClass}\,d\,m\,\sigma\,B\}$ is a separable measurable class when $\nu$ is measurable.
-/
theorem isSeparableMeasurableClass_inner_vecNetClass {d m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (B : Fin d → ℝ)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hν : Measurable ν) :
    IsSeparableMeasurableClass S
      ((fun (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x ↦ ⟪ψ x, ν x⟫_ℝ) ''
        vecNetClass d m σ B) := by
  rw [vecNetClass_def, ← image_comp]
  have hc := continuous_evalVecTwoLayer_uncurry (d := d) (m := m) hσ
  refine IsSeparableMeasurableClass.of_continuous_param (vecWeightBox d m B)
    (fun Θ x ↦ ⟪evalVecTwoLayer σ Θ x, ν x⟫_ℝ) (fun Θ _ ↦ ?_)
    (fun _ _ ↦ ((hc.comp (continuous_id.prodMk continuous_const)).inner continuous_const)
      |>.continuousOn)
  have hsum : (fun x ↦ ⟪evalVecTwoLayer σ Θ x, ν x⟫_ℝ) =
      fun x ↦ ∑ j : Fin d, ν x j * evalScalarTwoLayer σ (Θ j) x :=
    funext fun x ↦ by simp [PiLp.inner_apply]
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hν).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (hc.comp (continuous_const.prodMk continuous_id))).measurable)

/-- Divergence class `classicalDiv '' vecNetClass d m σ B` is a separable measurable class on any
$S$ when $\sigma \in C^1(\mathbb{R})$. -/
theorem isSeparableMeasurableClass_classicalDiv_vecNetClass {d m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (S : Set (EuclideanSpace ℝ (Fin d))) (B : Fin d → ℝ) :
    IsSeparableMeasurableClass S (classicalDiv '' vecNetClass d m σ B) := by
  rw [vecNetClass_def, ← image_comp]
  exact isSeparableMeasurableClass_image_of_uncurry (vecWeightBox d m B) S
    (continuous_classicalDiv_evalVecTwoLayer_uncurry hσ)

end VectorNetworks

/-! ### Section 5: Canonical Continuous Sobolev Embeddings and Compactness -/

section SobolevEmbeddings

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Canonical $H^1(\Omega)$ embedding of a globally $C^1(\mathbb{R}^d)$ scalar function on bounded
open $\Omega$. -/
def w1pOfContDiff1 (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) : TauCeti.W1p volume Ω 2 :=
  TauCeti.Wkp.firstOrder 0 (ShallowNetwork.ofContDiffWkp hΩ 2 hφ)
theorem w1pOfContDiff1_def (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) :
    w1pOfContDiff1 hΩ hφ = TauCeti.Wkp.firstOrder 0 (ShallowNetwork.ofContDiffWkp hΩ 2 hφ) := by rfl
/-- The $L^2(\Omega)$ value of `w1pOfContDiff1 hΩ hφ` agrees a.e. on $\Omega$ with $\phi$. -/
theorem w1pOfContDiff1_value_ae (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) :
    (TauCeti.W1p.value (w1pOfContDiff1 hΩ hφ) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ := by
  rw [w1pOfContDiff1, TauCeti.Wkp.value_firstOrder 0]
  exact ShallowNetwork.ofContDiffWkp_value_ae (p := 2) hΩ hφ
/-- Uniqueness of `w1pOfContDiff1 hΩ hφ` from its a.e. value on $\Omega$. -/
theorem eq_w1pOfContDiff1_of_value_ae
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) {U : TauCeti.W1p volume Ω 2}
    (hU : (TauCeti.W1p.value U : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ) :
    U = w1pOfContDiff1 hΩ hφ :=
  TauCeti.W1p.ext_value (Lp.ext (hU.trans (w1pOfContDiff1_value_ae hΩ hφ).symm))
/-- Compatibility of `w1pOfContDiff1` with `w1pOfMemBarron` for $C^1$ Barron functions. -/
theorem w1pOfContDiff1_eq_w1pOfMemBarron
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℝ} (hs : 1 ≤ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cd : ContDiff ℝ (1 : ℕ∞) u)
    (hu : MemBarron (Ω : Set (EuclideanSpace ℝ (Fin d))) s u) :
    w1pOfContDiff1 hΩ hu_cd = w1pOfMemBarron hΩ hs hu :=
  eq_w1pOfMemBarron_of_value_ae hΩ hs hu (w1pOfContDiff1_value_ae hΩ hu_cd)
/-- The weak gradient of `w1pOfContDiff1 hΩ hφ` agrees a.e. on $\Omega$ with $\nabla \phi$. -/
theorem w1pOfContDiff1_gradient_ae (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) :
    (TauCeti.W1p.gradient (w1pOfContDiff1 hΩ hφ) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ∇ φ := by
  let w : TauCeti.Wkp volume Ω 2 1 := ShallowNetwork.ofContDiffWkp hΩ 2 hφ
  have hgw : (TauCeti.Wkp.iteratedGradient 0 w :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ∇ φ := by
    simpa only [TauCeti.iteratedGradientChain_zero] using
      TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 w hφ.contDiffOn
        (ShallowNetwork.ofContDiffWkp_value_ae (p := 2) hΩ hφ)
  have heq : TauCeti.W1p.gradient (w1pOfContDiff1 hΩ hφ) = TauCeti.Wkp.iteratedGradient 0 w := by
    dsimp only [w1pOfContDiff1, w]
    rw [TauCeti.Wkp.firstOrder_zero, TauCeti.Wkp.iteratedGradient_zero]
  rwa [heq]
/-- `w1pOfContDiff1` maps the zero function to `0`. -/
theorem w1pOfContDiff1_zero (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    w1pOfContDiff1 hΩ
      (contDiff_const : ContDiff ℝ (1 : ℕ∞) (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))) = 0 := by
  symm; refine eq_w1pOfContDiff1_of_value_ae hΩ _ ?_; rw [← TauCeti.W1p.valueL_apply, map_zero]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
/-- `w1pOfContDiff1` preserves addition of $C^1(\mathbb{R}^d)$ functions. -/
theorem w1pOfContDiff1_add (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : ContDiff ℝ (1 : ℕ∞) φ₁) (hφ₂ : ContDiff ℝ (1 : ℕ∞) φ₂) :
    w1pOfContDiff1 hΩ (hφ₁.add hφ₂) = w1pOfContDiff1 hΩ hφ₁ + w1pOfContDiff1 hΩ hφ₂ := by
  symm; refine eq_w1pOfContDiff1_of_value_ae hΩ (hφ₁.add hφ₂) ?_
  filter_upwards [TauCeti.W1p.value_add_ae (w1pOfContDiff1 hΩ hφ₁) (w1pOfContDiff1 hΩ hφ₂),
    w1pOfContDiff1_value_ae hΩ hφ₁, w1pOfContDiff1_value_ae hΩ hφ₂] with x ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]
/-- `w1pOfContDiff1` preserves subtraction of $C^1(\mathbb{R}^d)$ functions. -/
theorem w1pOfContDiff1_sub (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : ContDiff ℝ (1 : ℕ∞) φ₁) (hφ₂ : ContDiff ℝ (1 : ℕ∞) φ₂) :
    w1pOfContDiff1 hΩ (hφ₁.sub hφ₂) = w1pOfContDiff1 hΩ hφ₁ - w1pOfContDiff1 hΩ hφ₂ := by
  symm; refine eq_w1pOfContDiff1_of_value_ae hΩ (hφ₁.sub hφ₂) ?_
  filter_upwards [TauCeti.W1p.value_sub_ae (w1pOfContDiff1 hΩ hφ₁) (w1pOfContDiff1 hΩ hφ₂),
    w1pOfContDiff1_value_ae hΩ hφ₁, w1pOfContDiff1_value_ae hΩ hφ₂] with x hs h1 h2
  rw [hs, Pi.sub_apply, h1, h2]
/-- `w1pOfContDiff1` preserves scalar multiplication of $C^1(\mathbb{R}^d)$ functions. -/
theorem w1pOfContDiff1_smul (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (c : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) :
    w1pOfContDiff1 hΩ (contDiff_const.smul hφ : ContDiff ℝ (1 : ℕ∞) (c • φ)) =
      c • w1pOfContDiff1 hΩ hφ := by
  symm; refine eq_w1pOfContDiff1_of_value_ae hΩ _ ?_
  filter_upwards [TauCeti.W1p.value_smul_ae c (w1pOfContDiff1 hΩ hφ),
    w1pOfContDiff1_value_ae hΩ hφ] with x hs h1
  rw [hs, Pi.smul_apply, h1]; rfl
/-- Exact squared $H^1(\Omega)$ norm identity for `w1pOfContDiff1`. -/
theorem norm_w1pOfContDiff1_sq_eq (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) :
    ‖w1pOfContDiff1 hΩ hφ‖ ^ 2 =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ x) ^ 2) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖∇ φ x‖ ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  exact congrArg₂ _
    (integral_congr_ae ((w1pOfContDiff1_value_ae hΩ hφ).mono fun _ hx ↦ by dsimp only; rw [hx]))
    (integral_congr_ae ((w1pOfContDiff1_gradient_ae hΩ hφ).mono fun _ hx ↦ by dsimp only; rw [hx]))
/-- Quantitative $H^1(\Omega)$ squared-norm bound from supremum bounds on $\overline{\Omega}$. -/
theorem norm_w1pOfContDiff1_sq_le_of_sup_on_closure
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) {B₀ B₁ : ℝ}
    (hv : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), |φ x| ≤ B₀)
    (hg : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖∇ φ x‖ ≤ B₁) :
    ‖w1pOfContDiff1 hΩ hφ‖ ^ 2 ≤
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * (B₀ ^ 2 + B₁ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top⟩
  rw [norm_w1pOfContDiff1_sq_eq hΩ hφ]
  have hiv : Integrable (fun x ↦ (φ x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (TauCeti.W1p.value (w1pOfContDiff1 hΩ hφ))).integrable_sq).congr
      ((w1pOfContDiff1_value_ae hΩ hφ).mono fun _ hx ↦ by dsimp only; rw [hx])
  have hig : Integrable (fun x ↦ ‖∇ φ x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (TauCeti.W1p.gradient (w1pOfContDiff1 hΩ hφ))).norm.integrable_sq).congr
      ((w1pOfContDiff1_gradient_ae hΩ hφ).mono fun _ hx ↦ by dsimp only; rw [hx])
  have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ x) ^ 2) ≤
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * B₀ ^ 2 :=
    (integral_mono_ae hiv (integrable_const (B₀ ^ 2)) (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact (sq_abs (φ x)).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hv x (subset_closure hx)) 2))).trans_eq
      (by simp [Measure.real_def])
  have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖∇ φ x‖ ^ 2) ≤
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * B₁ ^ 2 :=
    (integral_mono_ae hig (integrable_const (B₁ ^ 2)) (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) (hg x (subset_closure hx)) 2)).trans_eq
      (by simp [Measure.real_def])
  linarith

/-- Canonical $H^1(\Omega; \mathbb{R}^d)$ embedding of a coordinatewise $C^1(\mathbb{R}^d)$ vector
field on bounded open $\Omega$. -/
def sobolevH1VecOfContDiff1 (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) : TauCeti.PDE.SobolevH1Vec Ω :=
  WithLp.toLp 2 (fun j : Fin d ↦ w1pOfContDiff1 hΩ (hψ j))
theorem sobolevH1VecOfContDiff1_def (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    sobolevH1VecOfContDiff1 hΩ hψ =
      WithLp.toLp 2 (fun j : Fin d ↦ w1pOfContDiff1 hΩ (hψ j)) := by rfl
@[simp] theorem sobolevH1VecOfContDiff1_apply
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) (j : Fin d) :
    sobolevH1VecOfContDiff1 hΩ hψ j = w1pOfContDiff1 hΩ (hψ j) := by rfl
/-- Each coordinate of `sobolevH1VecOfContDiff1 hΩ hψ` agrees a.e. on $\Omega$ with $\psi_j$. -/
theorem sobolevH1VecOfContDiff1_value_ae
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) (j : Fin d) :
    (TauCeti.W1p.value (sobolevH1VecOfContDiff1 hΩ hψ j) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ψ x j :=
  w1pOfContDiff1_value_ae hΩ (hψ j)
/-- Weak divergence compatibility: `TauCeti.PDE.sobolevDivL` agrees a.e. on $\Omega$ with
`classicalDiv ψ`. -/
theorem sobolevDivL_sobolevH1VecOfContDiff1_ae
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    (TauCeti.PDE.sobolevDivL (sobolevH1VecOfContDiff1 hΩ hψ) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] classicalDiv ψ := by
  let V := sobolevH1VecOfContDiff1 hΩ hψ; rw [TauCeti.PDE.sobolevDivL_apply]
  have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
    fun j ↦ TauCeti.PDE.w1pPartialDerivL j (V j)
  have hcoord_ae : ∀ j : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.PDE.w1pPartialDerivL j (V j) x =
        ⟪∇ (fun y ↦ ψ y j) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := fun j ↦ by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (V j),
      w1pOfContDiff1_gradient_ae hΩ (hψ j)] with x h1 h2
    rw [h1]; dsimp only [V]; rw [sobolevH1VecOfContDiff1_apply, h2]
  filter_upwards [hsum_ae, ae_all_iff.mpr hcoord_ae] with x hsum hx
  rw [hsum, classicalDiv_def]; exact Finset.sum_congr rfl fun j _ ↦ hx j
/-- Embedding `sobolevH1VecOfContDiff1` into `MeasureTheory.HDiv` preserves vector value a.e. -/
theorem hdivValue_ofSobolevH1VecL_sobolevH1VecOfContDiff1_ae
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    (MeasureTheory.HDiv.value (MeasureTheory.HDiv.ofSobolevH1VecL
        (sobolevH1VecOfContDiff1 hΩ hψ)) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ψ := by
  filter_upwards [MeasureTheory.HDiv.value_ofSobolevH1VecL_ae (sobolevH1VecOfContDiff1 hΩ hψ),
    ae_all_iff.mpr (sobolevH1VecOfContDiff1_value_ae hΩ hψ)] with x hv hc
  exact PiLp.ext fun j ↦ by rw [hv j, TauCeti.PDE.sobolevH1VecValueL_apply, hc j]
/-- Embedding `sobolevH1VecOfContDiff1` into `MeasureTheory.HDiv` realizes `classicalDiv ψ` a.e. -/
theorem hdivDivergence_ofSobolevH1VecL_sobolevH1VecOfContDiff1_ae
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    (MeasureTheory.HDiv.divergence (MeasureTheory.HDiv.ofSobolevH1VecL
        (sobolevH1VecOfContDiff1 hΩ hψ)) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] classicalDiv ψ := by
  rw [MeasureTheory.HDiv.divergence_ofSobolevH1VecL]
  exact sobolevDivL_sobolevH1VecOfContDiff1_ae hΩ hψ

private theorem continuous_w1pOfContDiff1_param {Θ : Type*} [TopologicalSpace Θ]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Φ : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ∀ θ, ContDiff ℝ (1 : ℕ∞) (Φ θ))
    (hc0 : Continuous (fun p : Θ × EuclideanSpace ℝ (Fin d) ↦ Φ p.1 p.2))
    (hc1 : Continuous (fun p : Θ × EuclideanSpace ℝ (Fin d) ↦ ∇ (Φ p.1) p.2)) :
    Continuous (fun θ : Θ ↦ w1pOfContDiff1 hΩ (hΦ θ)) := by
  let K : Type _ := ↥(closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  let F₀ : C(Θ, C(K, ℝ)) := ContinuousMap.curry
    ⟨fun p : Θ × K ↦ Φ p.1 p.2.1, hc0.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  let F₁ : C(Θ, C(K, EuclideanSpace ℝ (Fin d))) := ContinuousMap.curry
    ⟨fun p : Θ × K ↦ ∇ (Φ p.1) p.2.1, hc1.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  rw [continuous_iff_continuousAt]; intro θ₀; rw [Metric.continuousAt_iff']; intro ε hε
  let M : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  let r : ℝ := ε / (2 * Real.sqrt (M + 1))
  have hr : 0 < r := div_pos hε (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))
  have hev₀ : ∀ᶠ θ in 𝓝 θ₀, ‖F₀ θ - F₀ θ₀‖ < r := by
    simpa [dist_eq_norm] using Metric.continuousAt_iff'.mp F₀.continuous.continuousAt r hr
  have hev₁ : ∀ᶠ θ in 𝓝 θ₀, ‖F₁ θ - F₁ θ₀‖ < r := by
    simpa [dist_eq_norm] using Metric.continuousAt_iff'.mp F₁.continuous.continuousAt r hr
  filter_upwards [hev₀, hev₁] with θ h0 h1
  rw [dist_eq_norm, ← w1pOfContDiff1_sub hΩ (hΦ θ) (hΦ θ₀)]
  have hgrad_sub : ∀ x : EuclideanSpace ℝ (Fin d),
      ∇ (Φ θ - Φ θ₀) x = ∇ (Φ θ) x - ∇ (Φ θ₀) x := fun x ↦ ext_inner_right ℝ fun v ↦ by
    rw [inner_gradient_left, fderiv_sub ((hΦ θ).differentiable one_ne_zero x)
      ((hΦ θ₀).differentiable one_ne_zero x), sub_apply,
      inner_sub_left, inner_gradient_left, inner_gradient_left]
  have hsq := norm_w1pOfContDiff1_sq_le_of_sup_on_closure hΩ ((hΦ θ).sub (hΦ θ₀))
    (fun x hx ↦ (Real.norm_eq_abs _).symm.trans_le
      (ContinuousMap.norm_coe_le_norm (F₀ θ - F₀ θ₀) ⟨x, hx⟩))
    (fun x hx ↦ by
      rw [show (fun y ↦ Φ θ y - Φ θ₀ y) = Φ θ - Φ θ₀ from rfl, hgrad_sub x]
      exact ContinuousMap.norm_coe_le_norm (F₁ θ - F₁ θ₀) ⟨x, hx⟩)
  have hbound : M * (‖F₀ θ - F₀ θ₀‖ ^ 2 + ‖F₁ θ - F₁ θ₀‖ ^ 2) < ε ^ 2 := by
    have hsum_sq : ‖F₀ θ - F₀ θ₀‖ ^ 2 + ‖F₁ θ - F₁ θ₀‖ ^ 2 ≤ 2 * r ^ 2 := by
      nlinarith [norm_nonneg (F₀ θ - F₀ θ₀), norm_nonneg (F₁ θ - F₁ θ₀)]
    calc M * (‖F₀ θ - F₀ θ₀‖ ^ 2 + ‖F₁ θ - F₁ θ₀‖ ^ 2)
        ≤ (M + 1) * (2 * r ^ 2) := by nlinarith [sq_nonneg r]
      _ = ε ^ 2 / 2 := by
          dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
          field_simp [show M + 1 ≠ 0 by linarith]
      _ < ε ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt hbound)

/-- Continuity of the scalar network parameter-to-Sobolev map into $H^1(\Omega)$. -/
theorem continuous_w1p_evalScalarTwoLayer
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) :
    Continuous (fun θ : ScalarTwoLayerWeights d m ↦
      w1pOfContDiff1 hΩ (contDiff_one_evalScalarTwoLayer hσ θ)) :=
  continuous_w1pOfContDiff1_param hΩ (contDiff_one_evalScalarTwoLayer hσ)
    (continuous_evalScalarTwoLayer_uncurry hσ.continuous)
    (continuous_gradient_evalScalarTwoLayer_uncurry hσ)

/-- Continuity of the vector network parameter-to-Sobolev map into $H^1(\Omega; \mathbb{R}^d)$. -/
theorem continuous_sobolevH1Vec_evalVecTwoLayer
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) :
    Continuous (fun Θ : VecTwoLayerWeights d m ↦
      sobolevH1VecOfContDiff1 hΩ (contDiff_one_evalVecTwoLayer_coord hσ Θ)) := by
  have heq : (fun Θ : VecTwoLayerWeights d m ↦
      sobolevH1VecOfContDiff1 hΩ (contDiff_one_evalVecTwoLayer_coord hσ Θ)) =
      fun Θ ↦ WithLp.toLp 2 (fun j : Fin d ↦
        w1pOfContDiff1 hΩ (contDiff_one_evalScalarTwoLayer hσ (Θ j))) :=
    funext fun Θ ↦ PiLp.ext fun j ↦
      eq_w1pOfContDiff1_of_value_ae hΩ _ (w1pOfContDiff1_value_ae hΩ _)
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
    (continuous_w1p_evalScalarTwoLayer hΩ hσ).comp (continuous_apply j)

/-- Image of `scalarNetClass d m σ B` in `TauCeti.W1p volume Ω 2`. -/
def w1pScalarNetClass (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ) (B : ℝ) : Set (TauCeti.W1p volume Ω 2) :=
  (fun θ : ScalarTwoLayerWeights d m ↦
    w1pOfContDiff1 hΩ (contDiff_one_evalScalarTwoLayer hσ θ)) '' scalarWeightBox d m B
theorem w1pScalarNetClass_def (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ) (B : ℝ) :
    w1pScalarNetClass hΩ m hσ B =
      (fun θ : ScalarTwoLayerWeights d m ↦
        w1pOfContDiff1 hΩ (contDiff_one_evalScalarTwoLayer hσ θ)) ''
        scalarWeightBox d m B := by rfl
/-- Every function in `scalarNetClass d m σ B` embeds into `w1pScalarNetClass hΩ m hσ B`. -/
theorem w1pOfContDiff1_mem_w1pScalarNetClass
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ) {B : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_mem : φ ∈ scalarNetClass d m σ B)
    (hφ : ContDiff ℝ (1 : ℕ∞) φ) :
    w1pOfContDiff1 hΩ hφ ∈ w1pScalarNetClass hΩ m hσ B := by
  rcases hφ_mem with ⟨θ, hθ, rfl⟩
  exact ⟨θ, hθ, eq_w1pOfContDiff1_of_value_ae hΩ hφ (w1pOfContDiff1_value_ae hΩ _)⟩
/-- Compactness of `w1pScalarNetClass hΩ m hσ B` in `TauCeti.W1p volume Ω 2`. -/
theorem isCompact_w1pScalarNetClass
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ) (B : ℝ) :
    IsCompact (w1pScalarNetClass hΩ m hσ B) :=
  (isCompact_scalarWeightBox d m B).image (continuous_w1p_evalScalarTwoLayer hΩ hσ)

/-- Image of `vecNetClass d m σ B` in `TauCeti.PDE.SobolevH1Vec Ω`. -/
def sobolevH1VecNetClass (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ) (B : Fin d → ℝ) :
    Set (TauCeti.PDE.SobolevH1Vec Ω) :=
  (fun Θ : VecTwoLayerWeights d m ↦
    sobolevH1VecOfContDiff1 hΩ (contDiff_one_evalVecTwoLayer_coord hσ Θ)) '' vecWeightBox d m B
theorem sobolevH1VecNetClass_def
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ) (B : Fin d → ℝ) :
    sobolevH1VecNetClass hΩ m hσ B =
      (fun Θ : VecTwoLayerWeights d m ↦
        sobolevH1VecOfContDiff1 hΩ (contDiff_one_evalVecTwoLayer_coord hσ Θ)) ''
        vecWeightBox d m B := by rfl
/-- Every vector field in `vecNetClass d m σ B` embeds into `sobolevH1VecNetClass hΩ m hσ B`. -/
theorem sobolevH1VecOfContDiff1_mem_sobolevH1VecNetClass
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ) {B : Fin d → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ_mem : ψ ∈ vecNetClass d m σ B)
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    sobolevH1VecOfContDiff1 hΩ hψ ∈ sobolevH1VecNetClass hΩ m hσ B := by
  rcases hψ_mem with ⟨Θ, hΘ, rfl⟩
  exact ⟨Θ, hΘ, PiLp.ext fun j ↦
    eq_w1pOfContDiff1_of_value_ae hΩ (hψ j) (w1pOfContDiff1_value_ae hΩ _)⟩
/-- Compactness of `sobolevH1VecNetClass hΩ m hσ B` in `TauCeti.PDE.SobolevH1Vec Ω`. -/
theorem isCompact_sobolevH1VecNetClass
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ) (B : Fin d → ℝ) :
    IsCompact (sobolevH1VecNetClass hΩ m hσ B) :=
  (isCompact_vecWeightBox d m B).image (continuous_sobolevH1Vec_evalVecTwoLayer hΩ hσ)
/-- Compactness of the $H(\mathrm{div}; \Omega)$ image of `sobolevH1VecNetClass hΩ m hσ B`. -/
theorem isCompact_hdivVecNetClass
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (1 : ℕ∞) σ) (B : Fin d → ℝ) :
    IsCompact (MeasureTheory.HDiv.ofSobolevH1VecL '' sobolevH1VecNetClass hΩ m hσ B) :=
  (isCompact_sobolevH1VecNetClass hΩ m hσ B).image MeasureTheory.HDiv.ofSobolevH1VecL.continuous

end SobolevEmbeddings

/-! ### Section 6: Intended-Domain Non-Vacuity on the Planar Unit Square -/

section NonVacuity

/-- Intended-domain sanity check on $\Omega = (0, 1)^2 \subseteq \mathbb{R}^2$: for
$u(x) = \cos(\pi x_0) \in \mathcal{B}^4((0, 1)^2)$, `scalarReQUClass Ω 2 u` contains a smooth
network with strictly nonzero gradient on $(0, 1)^2$. -/
theorem exists_nonconst_mem_scalarReQUClass_unitSquare :
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.Ioo 0 e1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (Real.pi * x 0)
    ∃ φ ∈ scalarReQUClass Ω 2 u, ∃ x ∈ Ω, ∇ φ x ≠ 0 := by
  intro e1 Ω u
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ))
  have hx₀ : x₀ ∈ Ω := by
    refine ⟨⟨fun i ↦ ?_, fun hle ↦ ?_⟩, ⟨fun i ↦ ?_, fun hge ↦ ?_⟩⟩
    · fin_cases i <;> simp [x₀]
    · have := hle 0; simp [x₀] at this; linarith
    · fin_cases i <;> simp [x₀, e1] <;> norm_num
    · have := hge 0; simp [x₀, e1] at this; linarith
  have hpos : 0 < barronNorm3 Ω u := by
    have hle := abs_apply_le_barronNorm (s := 3) (by norm_num)
      (witness_cos_memBarron_Ioo.1.mono (by norm_num)) hx₀
    have hcos : 0 < |u x₀| := abs_pos.mpr <| ne_of_gt <| by
      dsimp only [u, x₀]; simp only [ite_true]
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]; positivity
    exact hcos.trans_le hle
  let B : ℝ := barronNorm3 Ω u
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let θ : ScalarTwoLayerWeights 2 2 := (0, fun _ ↦ B, fun _ ↦ e0, fun _ ↦ 0)
  have hθ : θ ∈ scalarWeightBox 2 2 B :=
    ⟨by simp [θ]; linarith, fun _ ↦ by dsimp only [θ]; rw [abs_of_pos hpos]; linarith,
     fun _ ↦ by simp [θ, e0], fun _ ↦ by simp [θ]⟩
  refine ⟨evalScalarTwoLayer requ θ, ⟨θ, hθ, rfl⟩, x₀, hx₀, fun hgrad ↦ ?_⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgrad
  rw [gradient_evalScalarTwoLayer_apply contDiff_one_requ θ x₀ 0, PiLp.zero_apply] at hcoord
  have hval : ⟪e0, x₀⟫_ℝ + 0 = 1 / 4 := by simp [e0, x₀, EuclideanSpace.inner_single_left]
  simp only [θ, Fin.sum_univ_two, hval, deriv_requ,
    Real.relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), e0, PiLp.single_apply, ite_true] at hcoord
  linarith

end NonVacuity

end Papers.arxiv_2206_07474
