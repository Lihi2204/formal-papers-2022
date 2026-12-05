module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v3, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.MaximalAzuma
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Martingale Foundations, Scaling Constants, and Roundoff Sequence Models

This module formalizes under standard Lean axioms the probabilistic foundations, concentration
scaling constants, binomial-sum exponential bounds, and mean-independent roundoff sequence models
for floating-point summation:

1. **Azuma–Hoeffding scaling constants**:
   - `azumaFactor`: quantile factor $\sqrt{2 \ln(2 / \delta)}$.
   - `lambdaParam`: union-bound scaling parameter $\lambda_{m,\eta} = \sqrt{2 \ln(2m / \eta)}$.
   - `phiWeighted` and `phiTree`: higher-order closed-form amplification factors
     $\phi_{m,\tilde{h},\eta} = \lambda_{m,\eta} \sqrt{2\tilde{h}} \exp(\lambda_{m,\eta}^2
     \tilde{h})$ and $\phi_{m,h,u,\eta} = \lambda_{m,\eta} \sqrt{2h}\, u \exp(\lambda_{m,\eta}^2 h
     u^2)$.
2. **Geometric Cauchy–Schwarz and binomial-sum exponential bounds**:
   - `sq_sum_Icc_le_sum_two_pow_mul_sq`: $(\sum_{j=1}^h x_j)^2 \le \sum_{j=1}^h 2^j x_j^2$.
   - `exp_sub_one_le_mul_exp`, `sum_pow_mul_sqrt_choose_le`, and
     `sum_range_pow_mul_sqrt_choose_le`: closed-form upper bound
     $\sum_{j=1}^m a^j \sqrt{\binom{m}{j}} \le a \sqrt{2m} \exp(a^2 m)$ and its $j = 0$ extension.
3. **1-indexed sequence martingales and Azuma–Hoeffding concentration**:
   - `seqFiltration` and `IsSeqMartingale`: 1-indexed sequence martingales $Z_1, \dots, Z_n$ with
     respect to $X_1, \dots, X_n$, together with stopped-and-shifted embedding into
     `MeasureTheory.Martingale`.
   - `azuma_hoeffding_seq`: two-sided Azuma–Hoeffding inequality for sequence martingales.
   - `exists_counterexample_relaxed_azuma_without_predictable`: concrete finite probability-space
     counterexample showing that simultaneous adapted increment bounds with probability at least
     $1 - \eta$ do not suffice without predictability of the conditioning envelope.
   - `measureReal_good_inter_abs_sub_gt_le` and `relaxed_azuma_hoeffding_seq`: sharp predictable
     envelope formulation of the relaxed Azuma–Hoeffding inequality.
4. **Mean-independent and mixed-precision roundoff sequence models**:
   - `extendRoundoff`, `roundoffFiltration`, `IsMixedPrecisionRoundoffSeq`, and
     `IsMeanIndepRoundoffSeq`, together with zero-expectation consequences, mutual-independence
     sufficiency (`IsMixedPrecisionRoundoffSeq.of_iIndepFun`), predictable weighted-sum
     concentration (`IsMixedPrecisionRoundoffSeq.measureReal_good_inter_abs_sum_gt_le`,
     `IsMixedPrecisionRoundoffSeq.measureReal_abs_sum_le_of_good`), and non-vacuity constructors on
     product Bernoulli spaces.

## Main declarations

* `Papers.arxiv_2203_15928.azumaFactor`, `Papers.arxiv_2203_15928.lambdaParam`,
  `Papers.arxiv_2203_15928.phiWeighted`, `Papers.arxiv_2203_15928.phiTree`
* `Papers.arxiv_2203_15928.sq_sum_Icc_le_sum_two_pow_mul_sq`,
  `Papers.arxiv_2203_15928.sum_pow_mul_sqrt_choose_le`,
  `Papers.arxiv_2203_15928.sum_range_pow_mul_sqrt_choose_le`
* `Papers.arxiv_2203_15928.seqFiltration`, `Papers.arxiv_2203_15928.IsSeqMartingale`,
  `Papers.arxiv_2203_15928.azuma_hoeffding_seq`,
  `Papers.arxiv_2203_15928.exists_counterexample_relaxed_azuma_without_predictable`,
  `Papers.arxiv_2203_15928.measureReal_good_inter_abs_sub_gt_le`,
  `Papers.arxiv_2203_15928.relaxed_azuma_hoeffding_seq`
* `Papers.arxiv_2203_15928.extendRoundoff`, `Papers.arxiv_2203_15928.roundoffFiltration`,
  `Papers.arxiv_2203_15928.IsMixedPrecisionRoundoffSeq`,
  `Papers.arxiv_2203_15928.IsMeanIndepRoundoffSeq`,
  `Papers.arxiv_2203_15928.IsMixedPrecisionRoundoffSeq.measureReal_good_inter_abs_sum_gt_le`,
  `Papers.arxiv_2203_15928.IsMixedPrecisionRoundoffSeq.measureReal_abs_sum_le_of_good`,
  `Papers.arxiv_2203_15928.exists_nontrivial_mixedPrecisionRoundoffSeq`,
  `Papers.arxiv_2203_15928.exists_nontrivial_meanIndepRoundoffSeq`

## Source correspondence

*  (`main.tex:312-315`) and `mixedPrec.tex:17-24`:
  `extendRoundoff`, `roundoffFiltration`, `IsMixedPrecisionRoundoffSeq`, `IsMeanIndepRoundoffSeq`,
  `IsMixedPrecisionRoundoffSeq.integral_eq_zero`, `IsMixedPrecisionRoundoffSeq.of_iIndepFun`.
* Definition 1.1 (`main.tex:327-333`): `seqFiltration`, `IsSeqMartingale`,
  `IsSeqMartingale.martingale_stoppedShiftedSeq`.
*  /  (`main.tex:335-345`): `azumaFactor`,
  `azuma_hoeffding_seq_gt`, `azuma_hoeffding_seq`.
*  (`main.tex:352-366`):
  `exists_counterexample_relaxed_azuma_without_predictable`,
  `measureReal_good_inter_abs_sub_gt_le`, `relaxed_azuma_hoeffding_seq`.
*  (`main.tex:659, 790-792`) and  (`mixedPrec.tex:52-55, 88`):
  `lambdaParam`, `phiTree`, `phiWeighted`, `phiTree_eq_phiWeighted`.
*  (`main.tex:815-828`) and
  (`Compensated.tex:317-320`): `sq_sum_Icc_le_sum_two_pow_mul_sq`, `exp_sub_one_le_mul_exp`,
  `sum_pow_mul_sqrt_choose_le`, `sum_range_pow_mul_sqrt_choose_le`.

## Formalization Notes

* In  (`main.tex:352-366`, `arXiv:2203.15928v3`), the statement assumes only that
  $|Z_k - Z_{k-1}| \le c_k$ ($2 \le k \le n$) holds simultaneously with probability at least
  $1 - \eta$. Because $|Z_k - Z_{k-1}|$ is $\mathcal{F}_k$-measurable rather than predictable
  ($\mathcal{F}_{k-1}$-measurable), conditioning on the event
  $\{\forall j \le k,\, |Z_j - Z_{j-1}| \le c_j\}$ need not preserve martingale centering;
  `exists_counterexample_relaxed_azuma_without_predictable` exhibits an i.i.d. centered martingale
  on `Fin 6 → Bool` with $\eta = \delta = 1/4$ where all hypotheses hold and the bound fails. Every
  application in the paper bounds $|Z_k - Z_{k-1}| = |A_k \delta_k|$ via a predictable envelope
  $M_k = u_k |A_k|$, for which `relaxed_azuma_hoeffding_seq` and
  `IsMixedPrecisionRoundoffSeq.measureReal_abs_sum_le_of_good` prove the $1 - (\delta + \eta)$
  bound.
* In  (`mixedPrec.tex:52-53`, `arXiv:2203.15928v3`), display (5.4) retains a stray
  scalar $u$ alongside $\tilde{h}$, whereas the proof (`mixedPrec.tex:88`) derives and uses
  $\lambda_{n,\eta}\sqrt{2\tilde{h}}\exp(\lambda_{n,\eta}^2\tilde{h})$ because individual precisions
  $u_\ell^2$ are absorbed into $\tilde{h}$; `phiWeighted` formalizes the exact proof expression,
  with `phiTree_eq_phiWeighted` recovering $\tilde{h} = h u^2$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2203_15928

/-! ### 1. Azuma–Hoeffding scaling constants -/

/-- Two-sided Azuma–Hoeffding quantile scaling factor $\sqrt{2 \ln(2 / \delta)}$. -/
def azumaFactor (δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (2 / δ))

theorem azumaFactor_def (δ : ℝ) :
    azumaFactor δ = Real.sqrt (2 * Real.log (2 / δ)) := by
  rfl

/-- `azumaFactor δ` is nonnegative for every real `δ`. -/
theorem azumaFactor_nonneg (δ : ℝ) : 0 ≤ azumaFactor δ :=
  Real.sqrt_nonneg _

/-- `azumaFactor δ` is strictly positive whenever `0 < δ` and `δ < 2`. -/
theorem azumaFactor_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) : 0 < azumaFactor δ :=
  Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos ((one_lt_div hδ0).mpr hδ2)))

/-- Square of `azumaFactor δ` for `0 < δ ≤ 2`. -/
theorem azumaFactor_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    azumaFactor δ ^ 2 = 2 * Real.log (2 / δ) :=
  Real.sq_sqrt (mul_nonneg two_pos.le (Real.log_nonneg ((one_le_div hδ0).mpr hδ2)))

/-- `azumaFactor` is antitone on `(0, ∞)`. -/
theorem azumaFactor_anti {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    azumaFactor δ₂ ≤ azumaFactor δ₁ :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos two_pos (hδ₁.trans_le hle))
      (div_le_div_of_nonneg_left two_pos.le hδ₁ hle)) two_pos.le)

/-- Union-bound Azuma–Hoeffding scaling factor $\lambda_{m,\eta} = \sqrt{2 \ln(2m / \eta)}$. -/
def lambdaParam (m : ℕ) (η : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (2 * (m : ℝ) / η))

theorem lambdaParam_def (m : ℕ) (η : ℝ) :
    lambdaParam m η = Real.sqrt (2 * Real.log (2 * (m : ℝ) / η)) := by
  rfl

/-- `lambdaParam m η` is nonnegative for all `m` and `η`. -/
theorem lambdaParam_nonneg (m : ℕ) (η : ℝ) : 0 ≤ lambdaParam m η :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem lambdaParam_zero (η : ℝ) : lambdaParam 0 η = 0 := by
  simp [lambdaParam]

/-- At `m = 1`, `lambdaParam 1 η` coincides with `azumaFactor η`. -/
@[simp, grind =]
theorem lambdaParam_one_eq_azumaFactor (η : ℝ) : lambdaParam 1 η = azumaFactor η := by
  simp [lambdaParam, azumaFactor]

/-- `lambdaParam m η` is strictly positive when `1 ≤ m` and `0 < η < 2`. -/
theorem lambdaParam_pos {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2) :
    0 < lambdaParam m η := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  exact Real.sqrt_pos.mpr (mul_pos two_pos
    (Real.log_pos ((one_lt_div hη0).mpr (by linarith))))

/-- Monotonicity of `lambdaParam m η` in `m` for `1 ≤ m₁ ≤ m₂` and `0 < η`. -/
theorem lambdaParam_mono_left {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) {η : ℝ} (hη0 : 0 < η) :
    lambdaParam m₁ η ≤ lambdaParam m₂ η := by
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm₁)
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  refine Real.log_le_log (div_pos (mul_pos two_pos hm₁_pos) hη0) ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) two_pos.le) hη0.le

/-- Square of `lambdaParam m η` when `1 ≤ m` and `0 < η ≤ 2`. -/
theorem lambdaParam_sq {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 2) :
    lambdaParam m η ^ 2 = 2 * Real.log (2 * (m : ℝ) / η) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  exact Real.sq_sqrt (mul_nonneg two_pos.le
    (Real.log_nonneg ((one_le_div hη0).mpr (by linarith))))

/-- Weighted-height higher-order amplification factor
$\phi_{m,\tilde{h},\eta} = \lambda_{m,\eta}\sqrt{2\tilde{h}}\exp(\lambda_{m,\eta}^2 \tilde{h})$. -/
def phiWeighted (m : ℕ) (hTilde η : ℝ) : ℝ :=
  lambdaParam m η * Real.sqrt (2 * hTilde) * Real.exp (lambdaParam m η ^ 2 * hTilde)

theorem phiWeighted_def (m : ℕ) (hTilde η : ℝ) :
    phiWeighted m hTilde η =
      lambdaParam m η * Real.sqrt (2 * hTilde) * Real.exp (lambdaParam m η ^ 2 * hTilde) := by
  rfl

/-- `phiWeighted m hTilde η` is nonnegative for all arguments. -/
theorem phiWeighted_nonneg (m : ℕ) (hTilde η : ℝ) : 0 ≤ phiWeighted m hTilde η :=
  mul_nonneg (mul_nonneg (lambdaParam_nonneg m η) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)

@[simp, grind =]
theorem phiWeighted_zero_middle (m : ℕ) (η : ℝ) : phiWeighted m 0 η = 0 := by
  simp [phiWeighted]

@[simp, grind =]
theorem phiWeighted_zero_left (hTilde η : ℝ) : phiWeighted 0 hTilde η = 0 := by
  simp [phiWeighted]

/-- Monotonicity of `phiWeighted m hTilde η` in `m` for `1 ≤ m₁ ≤ m₂`, `0 ≤ hTilde`, and
`0 < η`. -/
theorem phiWeighted_mono_left {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂)
    {hTilde η : ℝ} (hh : 0 ≤ hTilde) (hη0 : 0 < η) :
    phiWeighted m₁ hTilde η ≤ phiWeighted m₂ hTilde η := by
  have hlam := lambdaParam_mono_left hm₁ hm hη0
  have hexp : Real.exp (lambdaParam m₁ η ^ 2 * hTilde) ≤
      Real.exp (lambdaParam m₂ η ^ 2 * hTilde) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (lambdaParam_nonneg m₁ η) hlam 2) hh)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hlam (Real.sqrt_nonneg _)) hexp
    (Real.exp_nonneg _) (mul_nonneg (lambdaParam_nonneg m₂ η) (Real.sqrt_nonneg _))

/-- Monotonicity of `phiWeighted m hTilde η` in the weighted height `hTilde`. -/
theorem phiWeighted_mono_middle (m : ℕ) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) (η : ℝ) :
    phiWeighted m h₁ η ≤ phiWeighted m h₂ η := by
  have hsqrt : Real.sqrt (2 * h₁) ≤ Real.sqrt (2 * h₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh two_pos.le)
  have hexp : Real.exp (lambdaParam m η ^ 2 * h₁) ≤ Real.exp (lambdaParam m η ^ 2 * h₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (lambdaParam_nonneg m η)) hexp
    (Real.exp_nonneg _) (mul_nonneg (lambdaParam_nonneg m η) (Real.sqrt_nonneg _))

/-- Uniform-precision tree amplification factor
$\phi_{m,h,u,\eta} = \lambda_{m,\eta}\sqrt{2h}\, u \exp(\lambda_{m,\eta}^2 h u^2)$. -/
def phiTree (m h : ℕ) (u η : ℝ) : ℝ :=
  lambdaParam m η * Real.sqrt (2 * (h : ℝ)) * u *
    Real.exp (lambdaParam m η ^ 2 * (h : ℝ) * u ^ 2)

theorem phiTree_def (m h : ℕ) (u η : ℝ) :
    phiTree m h u η =
      lambdaParam m η * Real.sqrt (2 * (h : ℝ)) * u *
        Real.exp (lambdaParam m η ^ 2 * (h : ℝ) * u ^ 2) := by
  rfl

/-- For `0 ≤ u`, `phiTree m h u η` equals `phiWeighted m (h * u ^ 2) η`. -/
theorem phiTree_eq_phiWeighted (m h : ℕ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    phiTree m h u η = phiWeighted m ((h : ℝ) * u ^ 2) η := by
  have hsqrt : Real.sqrt (2 * ((h : ℝ) * u ^ 2)) = Real.sqrt (2 * (h : ℝ)) * u := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hu]
  rw [phiTree_def, phiWeighted_def, hsqrt]
  ring_nf

/-- For `0 ≤ u`, `phiTree m h u η` is nonnegative. -/
theorem phiTree_nonneg (m h : ℕ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) : 0 ≤ phiTree m h u η := by
  rw [phiTree_eq_phiWeighted m h hu η]
  exact phiWeighted_nonneg m _ η

@[simp, grind =]
theorem phiTree_zero_height (m : ℕ) (u η : ℝ) : phiTree m 0 u η = 0 := by
  simp [phiTree]

@[simp, grind =]
theorem phiTree_zero_roundoff (m h : ℕ) (η : ℝ) : phiTree m h 0 η = 0 := by
  simp [phiTree]

/-- Monotonicity of `phiTree m h u η` in `m` for `1 ≤ m₁ ≤ m₂`, `0 ≤ u`, and `0 < η`. -/
theorem phiTree_mono_left {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) (h : ℕ)
    {u η : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) :
    phiTree m₁ h u η ≤ phiTree m₂ h u η := by
  rw [phiTree_eq_phiWeighted m₁ h hu η, phiTree_eq_phiWeighted m₂ h hu η]
  exact phiWeighted_mono_left hm₁ hm (by positivity) hη0

/-! ### 2. Geometric Cauchy–Schwarz and binomial-sum exponential bounds -/

private lemma sum_Icc_half_pow_le_one (h : ℕ) :
    ∑ j ∈ Finset.Icc 1 h, ((1 / 2 : ℝ) ^ j) ≤ 1 := by
  suffices heq : ∑ j ∈ Finset.Icc 1 h, ((1 / 2 : ℝ) ^ j) = 1 - (1 / 2 : ℝ) ^ h by
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ h by positivity]
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih]
    ring

/-- **Geometric-weight Cauchy–Schwarz inequality**: for any real sequence `x` and horizon `h`,
$(\sum_{j=1}^h x_j)^2 \le \sum_{j=1}^h 2^j x_j^2$. -/
theorem sq_sum_Icc_le_sum_two_pow_mul_sq (x : ℕ → ℝ) (h : ℕ) :
    (∑ j ∈ Finset.Icc 1 h, x j) ^ 2 ≤ ∑ j ∈ Finset.Icc 1 h, (2 : ℝ) ^ j * x j ^ 2 := by
  have hrew : ∑ j ∈ Finset.Icc 1 h, x j =
      ∑ j ∈ Finset.Icc 1 h,
        (Real.sqrt ((2 : ℝ) ^ j))⁻¹ * (Real.sqrt ((2 : ℝ) ^ j) * x j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : 0 < Real.sqrt ((2 : ℝ) ^ j) := Real.sqrt_pos.mpr (by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 h)
    (fun j ↦ (Real.sqrt ((2 : ℝ) ^ j))⁻¹) (fun j ↦ Real.sqrt ((2 : ℝ) ^ j) * x j)
  have hfirst : ∑ j ∈ Finset.Icc 1 h, ((Real.sqrt ((2 : ℝ) ^ j))⁻¹) ^ 2 ≤ 1 := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (sum_Icc_half_pow_le_one h)
    rw [inv_pow, Real.sq_sqrt (by positivity), ← inv_pow, one_div]
  have hsecond : ∑ j ∈ Finset.Icc 1 h, (Real.sqrt ((2 : ℝ) ^ j) * x j) ^ 2 =
      ∑ j ∈ Finset.Icc 1 h, (2 : ℝ) ^ j * x j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsecond_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 h, (2 : ℝ) ^ j * x j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  rw [hsecond] at hcs
  exact hcs.trans ((mul_le_mul_of_nonneg_right hfirst hsecond_nn).trans_eq (one_mul _))

/-- Elementary exponential bound $e^z - 1 \le z e^z$, valid for every $z \in \mathbb{R}$. -/
theorem exp_sub_one_le_mul_exp (z : ℝ) : Real.exp z - 1 ≤ z * Real.exp z := by
  have hmul := mul_le_mul_of_nonneg_right
    (show 1 - Real.exp (-z) ≤ z by linarith [Real.add_one_le_exp (-z)]) (Real.exp_nonneg z)
  have hprod : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith [show (1 - Real.exp (-z)) * Real.exp z = Real.exp z - Real.exp (-z) * Real.exp z
    by ring]

private lemma sum_Icc_pow_mul_choose_eq (t : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, t ^ j * (Nat.choose m j : ℝ) = (1 + t) ^ m - 1 := by
  have hbinom : (t + 1) ^ m = ∑ j ∈ Finset.range (m + 1), t ^ j * (Nat.choose m j : ℝ) := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hsplit : ∑ j ∈ Finset.range (m + 1), t ^ j * (Nat.choose m j : ℝ) =
      1 + ∑ j ∈ Finset.Icc 1 m, t ^ j * (Nat.choose m j : ℝ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := rfl
    rw [hIco]
    simp
  linarith [show (t + 1) ^ m = (1 + t) ^ m by ring]

/-- **Binomial-sum exponential inequality**: for $a \ge 0$ and $m \in \mathbb{N}$,
$\sum_{j=1}^m a^j \sqrt{\binom{m}{j}} \le a \sqrt{2m} \exp(a^2 m)$. -/
theorem sum_pow_mul_sqrt_choose_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, a ^ j * Real.sqrt (Nat.choose m j : ℝ) ≤
      a * Real.sqrt (2 * (m : ℝ)) * Real.exp (a ^ 2 * (m : ℝ)) := by
  let S : ℝ := ∑ j ∈ Finset.Icc 1 m, a ^ j * Real.sqrt (Nat.choose m j : ℝ)
  let R : ℝ := a * Real.sqrt (2 * (m : ℝ)) * Real.exp (a ^ 2 * (m : ℝ))
  suffices hsq : S ^ 2 ≤ R ^ 2 from le_of_sq_le_sq hsq (by positivity)
  have hcs : S ^ 2 ≤ ∑ j ∈ Finset.Icc 1 m, (2 * a ^ 2) ^ j * (Nat.choose m j : ℝ) := by
    refine (sq_sum_Icc_le_sum_two_pow_mul_sq _ m).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]
    ring
  rw [sum_Icc_pow_mul_choose_eq (2 * a ^ 2) m] at hcs
  have h1 : (1 + 2 * a ^ 2) ^ m ≤ Real.exp (2 * a ^ 2 * (m : ℝ)) := by
    calc
      (1 + 2 * a ^ 2) ^ m ≤ (Real.exp (2 * a ^ 2)) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * a ^ 2)]) m
      _ = Real.exp ((m : ℝ) * (2 * a ^ 2)) := (Real.exp_nat_mul (2 * a ^ 2) m).symm
      _ = Real.exp (2 * a ^ 2 * (m : ℝ)) := by ring_nf
  have h2 := exp_sub_one_le_mul_exp (2 * a ^ 2 * (m : ℝ))
  have hR_sq : R ^ 2 = 2 * a ^ 2 * (m : ℝ) * Real.exp (2 * a ^ 2 * (m : ℝ)) := by
    dsimp only [R]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add]
    ring_nf
  linarith

/-- Full-range ($0 \le j \le m$) binomial-sum exponential inequality:
$\sum_{j=0}^m a^j \sqrt{\binom{m}{j}} \le 1 + a \sqrt{2m} \exp(a^2 m)$ for $a \ge 0$. -/
theorem sum_range_pow_mul_sqrt_choose_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), a ^ j * Real.sqrt (Nat.choose m j : ℝ) ≤
      1 + a * Real.sqrt (2 * (m : ℝ)) * Real.exp (a ^ 2 * (m : ℝ)) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := rfl
  rw [hIco]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, one_mul]
  linarith [sum_pow_mul_sqrt_choose_le ha m]

/-- Specialization of `sum_pow_mul_sqrt_choose_le` to $a = \lambda_{m,\eta} u$, yielding
`phiTree m h u η`. -/
theorem sum_lambdaParam_mul_pow_sqrt_choose_le_phiTree (m h : ℕ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    ∑ j ∈ Finset.Icc 1 h, (lambdaParam m η * u) ^ j * Real.sqrt (Nat.choose h j : ℝ) ≤
      phiTree m h u η :=
  (sum_pow_mul_sqrt_choose_le (mul_nonneg (lambdaParam_nonneg m η) hu) h).trans_eq
    (by rw [phiTree_def]; ring_nf)

/-- Specialization of `sum_range_pow_mul_sqrt_choose_le` to $a = \lambda_{m,\eta} u$, yielding
`1 + phiTree m h u η`. -/
theorem sum_range_lambdaParam_mul_pow_sqrt_choose_le_one_add_phiTree
    (m h : ℕ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    ∑ j ∈ Finset.range (h + 1), (lambdaParam m η * u) ^ j * Real.sqrt (Nat.choose h j : ℝ) ≤
      1 + phiTree m h u η :=
  (sum_range_pow_mul_sqrt_choose_le (mul_nonneg (lambdaParam_nonneg m η) hu) h).trans_eq
    (by rw [phiTree_def]; ring_nf)

/-! ### 3. 1-indexed sequence martingales and Azuma–Hoeffding bounds -/

private lemma comap_const_zero_eq_bot {Ω : Type*} :
    MeasurableSpace.comap (0 : Ω → ℝ) (inferInstance : MeasurableSpace ℝ) = ⊥ := by
  ext s
  simp only [MeasurableSpace.measurableSet_bot_iff]
  constructor
  · rintro ⟨t, _, rfl⟩
    by_cases h0 : (0 : ℝ) ∈ t
    · exact Or.inr (by ext ω; simp [h0])
    · exact Or.inl (by ext ω; simp [h0])
  · rintro (rfl | rfl)
    · exact ⟨∅, MeasurableSet.empty, rfl⟩
    · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩

/-- Natural filtration of a 1-indexed real random sequence $X_1, X_2, \dots$: level `0` is the
trivial $\sigma$-algebra `⊥`, and level `k ≥ 1` is generated by $X_1, \dots, X_k$. -/
def seqFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ k, StronglyMeasurable (X k)) : Filtration ℕ mΩ :=
  Filtration.natural (fun j ↦ if j = 0 then 0 else X j) fun j ↦ by
    split_ifs
    · exact stronglyMeasurable_zero
    · exact hX j

theorem seqFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ k, StronglyMeasurable (X k)) :
    seqFiltration X hX = Filtration.natural (fun j ↦ if j = 0 then 0 else X j)
      (fun j ↦ by split_ifs; exacts [stronglyMeasurable_zero, hX j]) := by
  rfl

/-- Level `k` of `seqFiltration X hX` equals the supremum of pullbacks of `X j` over
`j ∈ Finset.Icc 1 k` (which reduces to `⊥` when `k = 0`). -/
theorem seqFiltration_eq_biSup_Icc {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ k, StronglyMeasurable (X k)) (k : ℕ) :
    seqFiltration X hX k =
      ⨆ j ∈ Finset.Icc 1 k, MeasurableSpace.comap (X j) inferInstance := by
  change (⨆ j ≤ k, MeasurableSpace.comap (if j = 0 then (0 : Ω → ℝ) else X j) inferInstance) = _
  refine le_antisymm (iSup₂_le fun j hjk ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
  · by_cases hj0 : j = 0
    · subst hj0
      simp [comap_const_zero_eq_bot]
    · have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, hjk⟩
      simp only [hj0, ↓reduceIte]
      exact le_iSup₂_of_le j hj_mem le_rfl
  · have hj_bounds := Finset.mem_Icc.mp hj
    have hj0 : j ≠ 0 := by omega
    refine le_iSup₂_of_le j hj_bounds.2 ?_
    simp only [hj0, ↓reduceIte, le_rfl]

@[simp, grind =]
theorem seqFiltration_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ k, StronglyMeasurable (X k)) :
    seqFiltration X hX 0 = ⊥ := by
  rw [seqFiltration_eq_biSup_Icc]
  simp

/-- Each `X j` with `1 ≤ j ≤ k` is strongly measurable with respect to `seqFiltration X hX k`. -/
theorem stronglyMeasurable_seqFiltration_self {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, StronglyMeasurable (X k)) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    StronglyMeasurable[seqFiltration X hX k] (X j) := by
  rw [seqFiltration_eq_biSup_Icc]
  exact (Measurable.stronglyMeasurable (comap_measurable (X j))).mono
    (le_iSup₂_of_le j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) le_rfl)

/-- A 1-indexed sequence $Z_1, \dots, Z_n$ is a martingale with respect to $X_1, \dots, X_n$ on
$(\Omega, P)$ when each $Z_k$ ($1 \le k \le n$) is integrable and measurable with respect to the
natural $\sigma$-algebra generated by $X_1, \dots, X_k$, and
$\mathbb{E}[Z_{k+1} \mid X_1, \dots, X_k] = Z_k$ almost surely for $1 \le k < n$. -/
structure IsSeqMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X Z : ℕ → Ω → ℝ) (n : ℕ) : Prop where
  /-- Strong measurability of the underlying sequence `X`. -/
  hX_meas : ∀ k, StronglyMeasurable (X k)
  /-- Adaptedness of `Z k` to the natural filtration of `X_1, ..., X_k` for `1 ≤ k ≤ n`. -/
  adapted : ∀ k, 1 ≤ k → k ≤ n → StronglyMeasurable[seqFiltration X hX_meas k] (Z k)
  /-- Integrability of `Z k` under `P` for `1 ≤ k ≤ n`. -/
  integrable : ∀ k, 1 ≤ k → k ≤ n → Integrable (Z k) P
  /-- One-step martingale conditional expectation identity for `1 ≤ k` and `k + 1 ≤ n`. -/
  condExp_eq : ∀ k, 1 ≤ k → k + 1 ≤ n → P[Z (k + 1) | seqFiltration X hX_meas k] =ᵐ[P] Z k

theorem isSeqMartingale_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X Z : ℕ → Ω → ℝ) (n : ℕ) :
    IsSeqMartingale P X Z n ↔
      ∃ hX : ∀ k, StronglyMeasurable (X k),
        (∀ k, 1 ≤ k → k ≤ n → StronglyMeasurable[seqFiltration X hX k] (Z k)) ∧
        (∀ k, 1 ≤ k → k ≤ n → Integrable (Z k) P) ∧
        (∀ k, 1 ≤ k → k + 1 ≤ n → P[Z (k + 1) | seqFiltration X hX k] =ᵐ[P] Z k) :=
  ⟨fun h ↦ ⟨h.hX_meas, h.adapted, h.integrable, h.condExp_eq⟩,
   fun ⟨hX, hadp, hint, hce⟩ ↦ ⟨hX, hadp, hint, hce⟩⟩

theorem isSeqMartingale_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X Z : ℕ → Ω → ℝ) (n : ℕ) :
    IsSeqMartingale P X Z n ↔
      ∃ hX : ∀ k, StronglyMeasurable (X k),
        (∀ k, 1 ≤ k → k ≤ n → StronglyMeasurable[seqFiltration X hX k] (Z k)) ∧
        (∀ k, 1 ≤ k → k ≤ n → Integrable (Z k) P) ∧
        (∀ k, 1 ≤ k → k + 1 ≤ n → P[Z (k + 1) | seqFiltration X hX k] =ᵐ[P] Z k) :=
  isSeqMartingale_iff P X Z n

/-- Shifted 0-indexed filtration `m ↦ seqFiltration X hX (m + 1)` aligning 1-indexed sequence
martingales with `MeasureTheory.Martingale` on `ℕ`. -/
def shiftedSeqFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ k, StronglyMeasurable (X k)) : Filtration ℕ mΩ where
  seq m := seqFiltration X hX (m + 1)
  mono' _ _ hij := (seqFiltration X hX).mono (Nat.add_le_add_right hij 1)
  le' m := (seqFiltration X hX).le (m + 1)

/-- Stopped and 1-shifted process `m ↦ Z (min (m + 1) n)` associated to a 1-indexed sequence
`Z_1, ..., Z_n`. -/
def stoppedShiftedSeq {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (m : ℕ) : Ω → ℝ :=
  Z (min (m + 1) n)

@[simp, grind =]
theorem stoppedShiftedSeq_zero {Ω : Type*} (Z : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    stoppedShiftedSeq Z n 0 = Z 1 := by
  simp [stoppedShiftedSeq, Nat.min_eq_left hn]

@[simp, grind =]
theorem stoppedShiftedSeq_pred {Ω : Type*} (Z : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    stoppedShiftedSeq Z n (n - 1) = Z n := by
  have hadd : n - 1 + 1 = n := by omega
  simp [stoppedShiftedSeq, hadd]

/-- Embedding of a 1-indexed `IsSeqMartingale P X Z n` (`1 ≤ n`) into a genuine 0-indexed
`MeasureTheory.Martingale` on `ℕ` via `stoppedShiftedSeq Z n` and `shiftedSeqFiltration`. -/
theorem IsSeqMartingale.martingale_stoppedShiftedSeq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Z : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hZ : IsSeqMartingale P X Z n) :
    Martingale (stoppedShiftedSeq Z n) (shiftedSeqFiltration X hZ.hX_meas) P := by
  have hadp : StronglyAdapted (shiftedSeqFiltration X hZ.hX_meas) (stoppedShiftedSeq Z n) :=
    fun m ↦ (hZ.adapted (min (m + 1) n) (by omega) (min_le_right _ _)).mono
      ((seqFiltration X hZ.hX_meas).mono (min_le_left _ _))
  have hint : ∀ m, Integrable (stoppedShiftedSeq Z n m) P := fun m ↦
    hZ.integrable (min (m + 1) n) (by omega) (min_le_right _ _)
  refine martingale_nat hadp hint fun m ↦ ?_
  by_cases hlt : m + 1 < n
  · have hmin1 : min (m + 1) n = m + 1 := min_eq_left hlt.le
    have hmin2 : min (m + 1 + 1) n = m + 2 := min_eq_left (by omega)
    dsimp only [stoppedShiftedSeq, shiftedSeqFiltration]
    rw [hmin1, hmin2]
    exact (hZ.condExp_eq (m + 1) (by omega) (by omega)).symm
  · have hmin1 : min (m + 1) n = n := min_eq_right (by omega)
    have hmin2 : min (m + 1 + 1) n = n := min_eq_right (by omega)
    have hsm : StronglyMeasurable[shiftedSeqFiltration X hZ.hX_meas m] (Z n) :=
      (hZ.adapted n hn le_rfl).mono ((seqFiltration X hZ.hX_meas).mono (by omega))
    dsimp only [stoppedShiftedSeq]
    rw [hmin1, hmin2, condExp_of_stronglyMeasurable
      ((shiftedSeqFiltration X hZ.hX_meas).le m) hsm (hZ.integrable n hn le_rfl)]

private lemma sum_range_shift_two_eq_sum_Icc (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n - 1), f (k + 2) = ∑ j ∈ Finset.Icc 2 n, f j := by
  have hIco : Finset.Icc 2 n = Finset.Ico 2 (n + 1) := rfl
  rw [hIco, Finset.sum_Ico_eq_sum_range]
  have hlen : n + 1 - 2 = n - 1 := by omega
  rw [hlen]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 2 k]

/-- Upper tail form of the two-sided Azuma–Hoeffding inequality for 1-indexed sequence
martingales. -/
theorem azuma_hoeffding_seq_gt {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hZ : IsSeqMartingale P X Z n) {c : ℕ → ℝ}
    (hc : ∀ k ∈ Finset.Icc 2 n, ∀ᵐ ω ∂P, |Z k ω - Z (k - 1) ω| ≤ c k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | Real.sqrt (∑ k ∈ Finset.Icc 2 n, c k ^ 2) * azumaFactor δ <
      |Z n ω - Z 1 ω|} ≤ δ := by
  have hM := hZ.martingale_stoppedShiftedSeq hn
  let N : ℕ := n - 1
  have hbound : ∀ k < N, ∀ᵐ ω ∂P,
      stoppedShiftedSeq Z n (k + 1) ω - stoppedShiftedSeq Z n k ω ∈
        Set.Icc (-c (k + 2)) (c (k + 2)) := by
    intro k hk
    have hmin1 : min (k + 1) n = k + 1 := min_eq_left (by omega)
    have hmin2 : min (k + 1 + 1) n = k + 2 := min_eq_left (by omega)
    filter_upwards [hc (k + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)] with ω hω
    dsimp only [stoppedShiftedSeq]
    rw [hmin1, hmin2]
    exact abs_le.mp hω
  have htail := hM.measureReal_abs_sub_gt_lambda_le_of_predictable_Icc N (fun k ↦ c (k + 2))
    hδ0 hδ1 (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    hbound (fun _ _ ↦ ae_of_all _ fun _ ↦ by linarith)
  refine (measureReal_mono ?_).trans htail
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [stoppedShiftedSeq_pred Z hn, stoppedShiftedSeq_zero Z hn,
    sum_range_shift_two_eq_sum_Icc (fun k ↦ c k ^ 2) hn]
  rwa [azumaFactor_def, mul_comm] at hω

/-- **Azuma–Hoeffding inequality for 1-indexed sequence martingales**: if $Z_1, \dots, Z_n$ is a
martingale with respect to $X_1, \dots, X_n$ (`1 ≤ n`) satisfying $|Z_k - Z_{k-1}| \le c_k$ almost
surely for $2 \le k \le n$, then for every $\delta \in (0, 1)$,
$|Z_n - Z_1| \le (\sum_{k=2}^n c_k^2)^{1/2} \sqrt{2 \ln(2/\delta)}$ holds with probability at
least $1 - \delta$. -/
theorem azuma_hoeffding_seq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hZ : IsSeqMartingale P X Z n) {c : ℕ → ℝ}
    (hc : ∀ k ∈ Finset.Icc 2 n, ∀ᵐ ω ∂P, |Z k ω - Z (k - 1) ω| ≤ c k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | |Z n ω - Z 1 ω| ≤
      Real.sqrt (∑ k ∈ Finset.Icc 2 n, c k ^ 2) * azumaFactor δ} := by
  let B : ℝ := Real.sqrt (∑ k ∈ Finset.Icc 2 n, c k ^ 2) * azumaFactor δ
  let S : Set Ω := {ω | |Z n ω - Z 1 ω| ≤ B}
  have hZn : StronglyMeasurable (Z n) :=
    (hZ.adapted n hn le_rfl).mono ((seqFiltration X hZ.hX_meas).le n)
  have hZ1 : StronglyMeasurable (Z 1) :=
    (hZ.adapted 1 le_rfl hn).mono ((seqFiltration X hZ.hX_meas).le 1)
  have hS_meas : MeasurableSet S :=
    measurableSet_le ((hZn.sub hZ1).norm).measurable measurable_const
  have hcompl : Sᶜ = {ω | B < |Z n ω - Z 1 ω|} := by ext ω; simp [S, not_le]
  have htail : P.real Sᶜ ≤ δ := by
    rw [hcompl]
    exact azuma_hoeffding_seq_gt hn hZ hc hδ0 hδ1
  linarith [probReal_compl_eq_one_sub (μ := P) hS_meas]

private def seqMaskIndicator {Ω : Type*} (M : ℕ → Ω → ℝ) (c : ℕ → ℝ) (n : ℕ) : ℕ → Ω → ℝ
  | 0 => 0
  | j + 1 => ({ω | ∀ r ∈ Finset.Icc 2 (min (j + 2) n), M r ω ≤ c r}).indicator fun _ ↦ 1

private lemma seqMaskIndicator_stronglyMeasurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X M : ℕ → Ω → ℝ} (hX : ∀ k, StronglyMeasurable (X k)) {n : ℕ}
    (hM : ∀ k ∈ Finset.Icc 2 n, StronglyMeasurable[seqFiltration X hX (k - 1)] (M k))
    (c : ℕ → ℝ) (j : ℕ) :
    StronglyMeasurable[shiftedSeqFiltration X hX j] (seqMaskIndicator M c n (j + 1)) := by
  let s : Finset ℕ := Finset.Icc 2 (min (j + 2) n)
  have hG_m : MeasurableSet[shiftedSeqFiltration X hX j]
      {ω | ∀ r ∈ s, M r ω ≤ c r} := by
    have heq : {ω | ∀ r ∈ s, M r ω ≤ c r} = ⋂ r ∈ (s : Set ℕ), {ω | M r ω ≤ c r} := by
      ext ω; simp
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet s) fun r hr ↦ ?_
    have hr_bounds := Finset.mem_Icc.mp (Finset.mem_coe.mp hr)
    have hr_Icc : r ∈ Finset.Icc 2 n :=
      Finset.mem_Icc.mpr ⟨hr_bounds.1, hr_bounds.2.trans (min_le_right _ _)⟩
    have hr_le : r - 1 ≤ j + 1 := by
      have : r ≤ j + 2 := hr_bounds.2.trans (min_le_left _ _)
      omega
    exact measurableSet_le
      (((hM r hr_Icc).mono ((seqFiltration X hX).mono hr_le)).measurable) measurable_const
  exact stronglyMeasurable_const.indicator hG_m

/-- **Joint good-event tail bound under predictable increment envelopes**: if $Z_1, \dots, Z_n$ is
a sequence martingale (`1 ≤ n`) whose increments satisfy $|Z_k - Z_{k-1}| \le M_k$ almost surely
for predictable ($\mathcal{F}_{k-1}$-measurable) envelopes $M_k$, then for deterministic constants
$c_k \ge 0$ and $\delta \in (0, 1)$, the joint probability that $M_k \le c_k$ for all $2 \le k \le
n$ and $|Z_n - Z_1| > (\sum_{k=2}^n c_k^2)^{1/2} \sqrt{2 \ln(2/\delta)}$ is at most $\delta$. -/
theorem measureReal_good_inter_abs_sub_gt_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hZ : IsSeqMartingale P X Z n) {M : ℕ → Ω → ℝ}
    (hM_meas : ∀ k ∈ Finset.Icc 2 n,
      StronglyMeasurable[seqFiltration X hZ.hX_meas (k - 1)] (M k))
    (hM_bound : ∀ k ∈ Finset.Icc 2 n, ∀ᵐ ω ∂P, |Z k ω - Z (k - 1) ω| ≤ M k ω)
    {c : ℕ → ℝ} (hc : ∀ k ∈ Finset.Icc 2 n, 0 ≤ c k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | (∀ k ∈ Finset.Icc 2 n, M k ω ≤ c k) ∧
      Real.sqrt (∑ k ∈ Finset.Icc 2 n, c k ^ 2) * azumaFactor δ < |Z n ω - Z 1 ω|} ≤ δ := by
  let S_proc := stoppedShiftedSeq Z n
  let ℱ' := shiftedSeqFiltration X hZ.hX_meas
  let H := seqMaskIndicator M c n
  have hS_mg : Martingale S_proc ℱ' P := hZ.martingale_stoppedShiftedSeq hn
  have hH_meas : ∀ j, StronglyMeasurable[ℱ' j] (H (j + 1)) :=
    seqMaskIndicator_stronglyMeasurable hZ.hX_meas hM_meas c
  have hH_bdd : ∀ j, ∀ᵐ ω ∂P, |H (j + 1) ω| ≤ (1 : ℝ) := fun j ↦
    ae_of_all _ fun ω ↦ by
      dsimp only [H, seqMaskIndicator]
      by_cases hω : ω ∈ {ω' | ∀ r ∈ Finset.Icc 2 (min (j + 2) n), M r ω' ≤ c r}
      · rw [Set.indicator_of_mem hω, abs_one]
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact zero_le_one
  let W : ℕ → Ω → ℝ := (fun _ ω ↦ S_proc 0 ω) + martingaleTransform H S_proc
  have hW_mg : Martingale W ℱ' P :=
    (martingale_const_fun ℱ' P (hS_mg.stronglyMeasurable 0) (hS_mg.integrable 0)).add
      (hS_mg.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH_meas hH_bdd)
  let N : ℕ := n - 1
  have hbound : ∀ j < N, ∀ᵐ ω ∂P,
      W (j + 1) ω - W j ω ∈ Set.Icc (-c (j + 2)) (c (j + 2)) := by
    intro j hj
    have hj_mem : j + 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmin1 : min (j + 1) n = j + 1 := min_eq_left (by omega)
    have hmin2 : min (j + 1 + 1) n = j + 2 := min_eq_left (by omega)
    have hcj : 0 ≤ c (j + 2) := hc (j + 2) hj_mem
    filter_upwards [hM_bound (j + 2) hj_mem] with ω hω
    have hinc : W (j + 1) ω - W j ω = H (j + 1) ω * (Z (j + 2) ω - Z (j + 1) ω) := by
      have hmt : W (j + 1) ω - W j ω = H (j + 1) ω * (S_proc (j + 1) ω - S_proc j ω) := by
        dsimp only [W]
        simp only [Pi.add_apply, martingaleTransform_succ, smul_eq_mul]
        ring
      rw [hmt]
      dsimp only [S_proc, stoppedShiftedSeq]
      rw [hmin1, hmin2]
    rw [hinc]
    refine abs_le.mp ?_
    dsimp only [H, seqMaskIndicator]
    by_cases hgood_j : ω ∈ {ω' | ∀ r ∈ Finset.Icc 2 (min (j + 2) n), M r ω' ≤ c r}
    · rw [Set.indicator_of_mem hgood_j, one_mul]
      have hmin_j : min (j + 2) n = j + 2 := min_eq_left (by omega)
      have hj_in : j + 2 ∈ Finset.Icc 2 (min (j + 2) n) := by
        rw [hmin_j]
        exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      exact hω.trans (hgood_j (j + 2) hj_in)
    · rw [Set.indicator_of_notMem hgood_j, zero_mul, abs_zero]
      exact hcj
  have htail := hW_mg.measureReal_abs_sub_gt_lambda_le_of_predictable_Icc N (fun j ↦ c (j + 2))
    hδ0 hδ1 (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    hbound (fun _ _ ↦ ae_of_all _ fun _ ↦ by linarith)
  refine (measureReal_mono ?_).trans htail
  rintro ω ⟨hgood_ω, hgt⟩
  simp only [Set.mem_ofPred_eq]
  have hWS : ∀ m ≤ N, W m ω = S_proc m ω := by
    intro m hmN
    induction m with
    | zero => simp [W]
    | succ j ih =>
      have hmem_j : ω ∈ {ω' | ∀ r ∈ Finset.Icc 2 (min (j + 2) n), M r ω' ≤ c r} := fun r hr ↦ by
        have hr_bounds := Finset.mem_Icc.mp hr
        exact hgood_ω r (Finset.mem_Icc.mpr ⟨hr_bounds.1, hr_bounds.2.trans (min_le_right _ _)⟩)
      have hj1 : H (j + 1) ω = 1 := by
        dsimp only [H, seqMaskIndicator]
        rw [Set.indicator_of_mem hmem_j]
      have hstep : W (j + 1) ω = W j ω + H (j + 1) ω * (S_proc (j + 1) ω - S_proc j ω) := by
        dsimp only [W]
        simp only [Pi.add_apply, martingaleTransform_succ, smul_eq_mul]
        ring
      rw [hstep, ih (Nat.le_of_succ_le hmN), hj1, one_mul]
      ring
  have hW0 : W 0 ω = Z 1 ω :=
    (hWS 0 (Nat.zero_le N)).trans (congrFun (stoppedShiftedSeq_zero Z hn) ω)
  have hWN : W N ω = Z n ω :=
    (hWS N le_rfl).trans (congrFun (stoppedShiftedSeq_pred Z hn) ω)
  rw [hWN, hW0, sum_range_shift_two_eq_sum_Icc (fun k ↦ c k ^ 2) hn]
  rwa [azumaFactor_def, mul_comm] at hgt

/-- **Relaxed Azuma–Hoeffding inequality with predictable envelopes**: if $Z_1, \dots, Z_n$ is a
sequence martingale (`1 ≤ n`) with $|Z_k - Z_{k-1}| \le M_k$ almost surely for predictable
($\mathcal{F}_{k-1}$-measurable) envelopes $M_k$, and $M_k \le c_k$ ($c_k \ge 0$) holds
simultaneously for $2 \le k \le n$ with probability at least $1 - \eta$, then for every
$\delta \in (0, 1)$, $|Z_n - Z_1| \le (\sum_{k=2}^n c_k^2)^{1/2} \sqrt{2 \ln(2/\delta)}$ holds
with probability at least $1 - (\delta + \eta)$. -/
theorem relaxed_azuma_hoeffding_seq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hZ : IsSeqMartingale P X Z n) {M : ℕ → Ω → ℝ}
    (hM_meas : ∀ k ∈ Finset.Icc 2 n,
      StronglyMeasurable[seqFiltration X hZ.hX_meas (k - 1)] (M k))
    (hM_bound : ∀ k ∈ Finset.Icc 2 n, ∀ᵐ ω ∂P, |Z k ω - Z (k - 1) ω| ≤ M k ω)
    {c : ℕ → ℝ} (hc : ∀ k ∈ Finset.Icc 2 n, 0 ≤ c k)
    {η δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgood : 1 - η ≤ P.real {ω | ∀ k ∈ Finset.Icc 2 n, M k ω ≤ c k}) :
    1 - (δ + η) ≤ P.real {ω | |Z n ω - Z 1 ω| ≤
      Real.sqrt (∑ k ∈ Finset.Icc 2 n, c k ^ 2) * azumaFactor δ} := by
  let B : ℝ := Real.sqrt (∑ k ∈ Finset.Icc 2 n, c k ^ 2) * azumaFactor δ
  let G : Set Ω := {ω | ∀ k ∈ Finset.Icc 2 n, M k ω ≤ c k}
  let S : Set Ω := {ω | |Z n ω - Z 1 ω| ≤ B}
  have hG_meas : MeasurableSet G := by
    have hG_eq : G = ⋂ k ∈ (Finset.Icc 2 n : Set ℕ), {ω | M k ω ≤ c k} := by ext ω; simp [G]
    rw [hG_eq]
    refine MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 2 n)) fun k hk ↦ ?_
    have hk_mem := Finset.mem_coe.mp hk
    exact measurableSet_le
      (((hM_meas k hk_mem).mono ((seqFiltration X hZ.hX_meas).le (k - 1))).measurable)
      measurable_const
  have hZn : StronglyMeasurable (Z n) :=
    (hZ.adapted n hn le_rfl).mono ((seqFiltration X hZ.hX_meas).le n)
  have hZ1 : StronglyMeasurable (Z 1) :=
    (hZ.adapted 1 le_rfl hn).mono ((seqFiltration X hZ.hX_meas).le 1)
  have hS_meas : MeasurableSet S :=
    measurableSet_le ((hZn.sub hZ1).norm).measurable measurable_const
  have hsub : Sᶜ ⊆ {ω | (∀ k ∈ Finset.Icc 2 n, M k ω ≤ c k) ∧ B < |Z n ω - Z 1 ω|} ∪ Gᶜ :=
    fun ω hω ↦ if hωG : ω ∈ G then Or.inl ⟨hωG, not_le.mp hω⟩ else Or.inr hωG
  have hjoint := measureReal_good_inter_abs_sub_gt_le hn hZ hM_meas hM_bound hc hδ0 hδ1
  have hSc_le : P.real Sᶜ ≤ δ + P.real Gᶜ :=
    ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add hjoint le_rfl)
  linarith [probReal_compl_eq_one_sub (μ := P) hS_meas,
    probReal_compl_eq_one_sub (μ := P) hG_meas]

/-! ### 4. Mean-independent and mixed-precision roundoff sequence models -/

section RoundoffSeq

variable {Ω : Type*} {m : ℕ}

/-- Zero-padded extension of a finite roundoff vector `d : Fin m → Ω → ℝ` to `ℕ → Ω → ℝ` with
`extendRoundoff d 0 = 0` and `extendRoundoff d (k + 1) = d ⟨k, hk⟩` for `k < m`. -/
def extendRoundoff (d : Fin m → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => 0
  | k + 1 => if hk : k < m then d ⟨k, hk⟩ else 0

@[simp, grind =]
theorem extendRoundoff_zero (d : Fin m → Ω → ℝ) : extendRoundoff d 0 = 0 := by rfl

@[simp, grind =]
theorem extendRoundoff_succ_of_lt (d : Fin m → Ω → ℝ) {k : ℕ} (hk : k < m) :
    extendRoundoff d (k + 1) = d ⟨k, hk⟩ := by simp [extendRoundoff, hk]

@[simp, grind =]
theorem extendRoundoff_succ_of_ge (d : Fin m → Ω → ℝ) {k : ℕ} (hk : m ≤ k) :
    extendRoundoff d (k + 1) = 0 := by
  have hnot : ¬ k < m := not_lt.mpr hk
  simp [extendRoundoff, hnot]

variable [mΩ : MeasurableSpace Ω]

/-- Strong measurability of `extendRoundoff d k` for all `k : ℕ`. -/
theorem stronglyMeasurable_extendRoundoff {d : Fin m → Ω → ℝ}
    (hd : ∀ i, StronglyMeasurable (d i)) (k : ℕ) :
    StronglyMeasurable (extendRoundoff d k) := by
  cases k with
  | zero => exact stronglyMeasurable_zero
  | succ j =>
    by_cases hj : j < m
    · rw [extendRoundoff_succ_of_lt d hj]; exact hd ⟨j, hj⟩
    · rw [extendRoundoff_succ_of_ge d (not_lt.mp hj)]; exact stronglyMeasurable_zero

/-- Natural filtration generated by `extendRoundoff d`: level `0` is `⊥`, and level `k` is
generated by $\{d_i : i < \min(k, m)\}$. -/
def roundoffFiltration (d : Fin m → Ω → ℝ) (hd : ∀ i, StronglyMeasurable (d i)) :
    Filtration ℕ mΩ :=
  Filtration.natural (extendRoundoff d) (stronglyMeasurable_extendRoundoff hd)

theorem roundoffFiltration_def (d : Fin m → Ω → ℝ) (hd : ∀ i, StronglyMeasurable (d i)) :
    roundoffFiltration d hd =
      Filtration.natural (extendRoundoff d) (stronglyMeasurable_extendRoundoff hd) := by rfl

/-- Explicit description of `roundoffFiltration d hd k` as the supremum of pullbacks of `d i` over
indices `i : Fin m` with `i.val < k`. -/
theorem roundoffFiltration_eq_biSup (d : Fin m → Ω → ℝ) (hd : ∀ i, StronglyMeasurable (d i))
    (k : ℕ) :
    roundoffFiltration d hd k =
      ⨆ (i : Fin m) (_ : i.val < k), MeasurableSpace.comap (d i) inferInstance := by
  change (⨆ r ≤ k, MeasurableSpace.comap (extendRoundoff d r) inferInstance) = _
  refine le_antisymm (iSup₂_le fun r hrk ↦ ?_) (iSup₂_le fun i hik ↦ ?_)
  · cases r with
    | zero => simp [comap_const_zero_eq_bot]
    | succ j =>
      by_cases hj : j < m
      · rw [extendRoundoff_succ_of_lt d hj]
        exact le_iSup₂_of_le ⟨j, hj⟩ (Nat.lt_of_succ_le hrk) le_rfl
      · rw [extendRoundoff_succ_of_ge d (not_lt.mp hj), comap_const_zero_eq_bot]
        exact bot_le
  · refine le_iSup₂_of_le (i.val + 1) (Nat.succ_le_of_lt hik) ?_
    rw [extendRoundoff_succ_of_lt d i.isLt]

@[simp, grind =]
theorem roundoffFiltration_zero (d : Fin m → Ω → ℝ) (hd : ∀ i, StronglyMeasurable (d i)) :
    roundoffFiltration d hd 0 = ⊥ := by rw [roundoffFiltration_eq_biSup]; simp

/-- Each roundoff `d i` with `i.val < k` is strongly measurable with respect to
`roundoffFiltration d hd k`. -/
theorem stronglyMeasurable_roundoffFiltration_of_lt {d : Fin m → Ω → ℝ}
    (hd : ∀ i, StronglyMeasurable (d i)) {i : Fin m} {k : ℕ} (hik : i.val < k) :
    StronglyMeasurable[roundoffFiltration d hd k] (d i) := by
  rw [roundoffFiltration_eq_biSup]
  exact (Measurable.stronglyMeasurable (comap_measurable (d i))).mono
    (le_iSup₂_of_le i hik le_rfl)

/-- `d i` is strongly measurable at filtration level `i.val + 1`. -/
theorem stronglyMeasurable_roundoffFiltration_succ {d : Fin m → Ω → ℝ}
    (hd : ∀ i, StronglyMeasurable (d i)) (i : Fin m) :
    StronglyMeasurable[roundoffFiltration d hd (i.val + 1)] (d i) :=
  stronglyMeasurable_roundoffFiltration_of_lt hd (Nat.lt_succ_self i.val)

/-- **Mixed-precision mean-independent roundoff sequence**: a finite sequence of $m$ roundoff
random variables $d_0, \dots, d_{m-1}$ on $(\Omega, P)$ satisfying $|d_i| \le u_i$ almost surely
and $\mathbb{E}[d_i \mid d_0, \dots, d_{i-1}] = 0$ almost surely for every $i \in \mathrm{Fin}\, m$.
-/
structure IsMixedPrecisionRoundoffSeq (P : Measure Ω) (d : Fin m → Ω → ℝ) (u : Fin m → ℝ) :
    Prop where
  /-- Strong measurability of each roundoff random variable `d i`. -/
  stronglyMeasurable : ∀ i : Fin m, StronglyMeasurable (d i)
  /-- Almost-sure individual roundoff bound `|d i ω| ≤ u i`. -/
  abs_le : ∀ i : Fin m, ∀ᵐ ω ∂P, |d i ω| ≤ u i
  /-- Mean-independence centering condition conditioned on preceding roundoffs. -/
  condExp_eq_zero :
    ∀ i : Fin m, P[d i | roundoffFiltration d stronglyMeasurable i.val] =ᵐ[P] 0

theorem isMixedPrecisionRoundoffSeq_iff (P : Measure Ω) (d : Fin m → Ω → ℝ) (u : Fin m → ℝ) :
    IsMixedPrecisionRoundoffSeq P d u ↔
      ∃ hd : ∀ i : Fin m, StronglyMeasurable (d i),
        (∀ i : Fin m, ∀ᵐ ω ∂P, |d i ω| ≤ u i) ∧
        (∀ i : Fin m, P[d i | roundoffFiltration d hd i.val] =ᵐ[P] 0) :=
  ⟨fun h ↦ ⟨h.stronglyMeasurable, h.abs_le, h.condExp_eq_zero⟩,
   fun ⟨hd, hab, hce⟩ ↦ ⟨hd, hab, hce⟩⟩

theorem isMixedPrecisionRoundoffSeq_def (P : Measure Ω) (d : Fin m → Ω → ℝ) (u : Fin m → ℝ) :
    IsMixedPrecisionRoundoffSeq P d u ↔
      ∃ hd : ∀ i : Fin m, StronglyMeasurable (d i),
        (∀ i : Fin m, ∀ᵐ ω ∂P, |d i ω| ≤ u i) ∧
        (∀ i : Fin m, P[d i | roundoffFiltration d hd i.val] =ᵐ[P] 0) :=
  isMixedPrecisionRoundoffSeq_iff P d u

/-- Every roundoff variable in an `IsMixedPrecisionRoundoffSeq` on a finite measure space is
integrable. -/
theorem IsMixedPrecisionRoundoffSeq.integrable {P : Measure Ω} [IsFiniteMeasure P]
    {d : Fin m → Ω → ℝ} {u : Fin m → ℝ} (hd : IsMixedPrecisionRoundoffSeq P d u) (i : Fin m) :
    Integrable (d i) P := by
  refine Integrable.of_bound (hd.stronglyMeasurable i).aestronglyMeasurable (max (u i) 0) ?_
  filter_upwards [hd.abs_le i] with ω hω
  rw [Real.norm_eq_abs]
  exact hω.trans (le_max_left _ _)

/-- Mean-independence implies unconditional zero expectation $\mathbb{E}[d_i] = 0$ on any finite
measure space. -/
theorem IsMixedPrecisionRoundoffSeq.integral_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {d : Fin m → Ω → ℝ} {u : Fin m → ℝ} (hd : IsMixedPrecisionRoundoffSeq P d u) (i : Fin m) :
    ∫ ω, d i ω ∂P = 0 := by
  rw [← integral_condExp ((roundoffFiltration d hd.stronglyMeasurable).le i.val),
    integral_congr_ae (hd.condExp_eq_zero i)]
  simp

/-- Monotonicity of `IsMixedPrecisionRoundoffSeq` in the precision bounds `u`. -/
theorem IsMixedPrecisionRoundoffSeq.mono_precision {P : Measure Ω} {d : Fin m → Ω → ℝ}
    {u u' : Fin m → ℝ} (hd : IsMixedPrecisionRoundoffSeq P d u) (hle : ∀ i, u i ≤ u' i) :
    IsMixedPrecisionRoundoffSeq P d u' where
  stronglyMeasurable := hd.stronglyMeasurable
  abs_le i := by filter_upwards [hd.abs_le i] with ω hω using hω.trans (hle i)
  condExp_eq_zero := hd.condExp_eq_zero

/-- Mutually independent, centered, almost-surely bounded roundoffs form a mixed-precision
mean-independent roundoff sequence. -/
theorem IsMixedPrecisionRoundoffSeq.of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Fin m → Ω → ℝ} {u : Fin m → ℝ} (hd : ∀ i : Fin m, StronglyMeasurable (d i))
    (hab : ∀ i : Fin m, ∀ᵐ ω ∂P, |d i ω| ≤ u i) (hindep : ProbabilityTheory.iIndepFun d P)
    (hmean : ∀ i : Fin m, ∫ ω, d i ω ∂P = 0) :
    IsMixedPrecisionRoundoffSeq P d u where
  stronglyMeasurable := hd
  abs_le := hab
  condExp_eq_zero i := by
    let m_d : Fin m → MeasurableSpace Ω := fun j ↦ MeasurableSpace.comap (d j) inferInstance
    have hdisj : Disjoint ({i} : Set (Fin m)) {j : Fin m | j.val < i.val} := by
      rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq]; exact lt_irrefl _
    have hind : ProbabilityTheory.Indep (m_d i) (roundoffFiltration d hd i.val) P := by
      have hsup := ProbabilityTheory.indep_iSup_of_disjoint
        (m := m_d) (fun j ↦ (hd j).measurable.comap_le) hindep hdisj
      have hleft : (⨆ j ∈ ({i} : Set (Fin m)), m_d j) = m_d i := _root_.iSup_singleton
      have hright : (⨆ j ∈ {j : Fin m | j.val < i.val}, m_d j) =
          roundoffFiltration d hd i.val := by rw [roundoffFiltration_eq_biSup]; rfl
      rwa [hleft, hright] at hsup
    refine (condExp_indep_eq (hd i).measurable.comap_le
      ((roundoffFiltration d hd).le i.val) (comap_measurable (d i)).stronglyMeasurable hind).trans
      ?_
    rw [hmean i]; rfl

/-- **Uniform-precision mean-independent roundoff sequence**: specialization of
`IsMixedPrecisionRoundoffSeq` to a common unit roundoff bound `u`. -/
def IsMeanIndepRoundoffSeq (P : Measure Ω) (d : Fin m → Ω → ℝ) (u : ℝ) : Prop :=
  IsMixedPrecisionRoundoffSeq P d (fun _ ↦ u)

theorem isMeanIndepRoundoffSeq_def (P : Measure Ω) (d : Fin m → Ω → ℝ) (u : ℝ) :
    IsMeanIndepRoundoffSeq P d u ↔ IsMixedPrecisionRoundoffSeq P d (fun _ ↦ u) := Iff.rfl

theorem isMeanIndepRoundoffSeq_iff (P : Measure Ω) (d : Fin m → Ω → ℝ) (u : ℝ) :
    IsMeanIndepRoundoffSeq P d u ↔
      ∃ hd : ∀ i : Fin m, StronglyMeasurable (d i),
        (∀ i : Fin m, ∀ᵐ ω ∂P, |d i ω| ≤ u) ∧
        (∀ i : Fin m, P[d i | roundoffFiltration d hd i.val] =ᵐ[P] 0) :=
  isMixedPrecisionRoundoffSeq_iff P d (fun _ ↦ u)

/-- View an `IsMeanIndepRoundoffSeq` as an `IsMixedPrecisionRoundoffSeq` with constant bound `u`. -/
theorem IsMeanIndepRoundoffSeq.toMixed {P : Measure Ω} {d : Fin m → Ω → ℝ} {u : ℝ}
    (hd : IsMeanIndepRoundoffSeq P d u) : IsMixedPrecisionRoundoffSeq P d (fun _ ↦ u) := hd

/-- Strong measurability of each roundoff variable in an `IsMeanIndepRoundoffSeq`. -/
theorem IsMeanIndepRoundoffSeq.stronglyMeasurable {P : Measure Ω} {d : Fin m → Ω → ℝ} {u : ℝ}
    (hd : IsMeanIndepRoundoffSeq P d u) : ∀ i : Fin m, StronglyMeasurable (d i) :=
  hd.toMixed.stronglyMeasurable

/-- Almost-sure bound `|d i ω| ≤ u` for an `IsMeanIndepRoundoffSeq`. -/
theorem IsMeanIndepRoundoffSeq.abs_le {P : Measure Ω} {d : Fin m → Ω → ℝ} {u : ℝ}
    (hd : IsMeanIndepRoundoffSeq P d u) (i : Fin m) : ∀ᵐ ω ∂P, |d i ω| ≤ u :=
  hd.toMixed.abs_le i

/-- Conditional centering for an `IsMeanIndepRoundoffSeq`. -/
theorem IsMeanIndepRoundoffSeq.condExp_eq_zero {P : Measure Ω} {d : Fin m → Ω → ℝ} {u : ℝ}
    (hd : IsMeanIndepRoundoffSeq P d u) (i : Fin m) :
    P[d i | roundoffFiltration d hd.stronglyMeasurable i.val] =ᵐ[P] 0 :=
  hd.toMixed.condExp_eq_zero i

/-- Unconditional zero expectation for an `IsMeanIndepRoundoffSeq` on a finite measure space. -/
theorem IsMeanIndepRoundoffSeq.integral_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {d : Fin m → Ω → ℝ} {u : ℝ} (hd : IsMeanIndepRoundoffSeq P d u) (i : Fin m) :
    ∫ ω, d i ω ∂P = 0 := hd.toMixed.integral_eq_zero i

/-- Mutually independent, centered, `u`-bounded roundoffs satisfy `IsMeanIndepRoundoffSeq`. -/
theorem IsMeanIndepRoundoffSeq.of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Fin m → Ω → ℝ} {u : ℝ} (hd : ∀ i : Fin m, StronglyMeasurable (d i))
    (hab : ∀ i : Fin m, ∀ᵐ ω ∂P, |d i ω| ≤ u) (hindep : ProbabilityTheory.iIndepFun d P)
    (hmean : ∀ i : Fin m, ∫ ω, d i ω ∂P = 0) : IsMeanIndepRoundoffSeq P d u :=
  IsMixedPrecisionRoundoffSeq.of_iIndepFun hd hab hindep hmean

end RoundoffSeq

/-! #### Weighted-sum sequence martingale builder & predictable linear-form concentration -/

/-- 1-indexed input sequence `k ↦ extendRoundoff d (k - 1)` with dummy initial variable `X 1 = 0`
and `X (i.val + 2) = d i`, matching `seqFiltration` level `k` (`1 ≤ k`) to
`roundoffFiltration d hd (k - 1)`. -/
def roundoffSeqInput {Ω : Type*} {m : ℕ} (d : Fin m → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  extendRoundoff d (k - 1)

theorem stronglyMeasurable_roundoffSeqInput {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {d : Fin m → Ω → ℝ} (hd : ∀ i, StronglyMeasurable (d i)) (k : ℕ) :
    StronglyMeasurable (roundoffSeqInput d k) :=
  stronglyMeasurable_extendRoundoff hd (k - 1)

/-- For `1 ≤ k`, level `k` of `seqFiltration` on `roundoffSeqInput d` coincides with level `k - 1`
of `roundoffFiltration d hd`. -/
theorem seqFiltration_roundoffSeqInput_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : ℕ}
    {d : Fin m → Ω → ℝ} (hd : ∀ i, StronglyMeasurable (d i)) {k : ℕ} (hk : 1 ≤ k) :
    seqFiltration (roundoffSeqInput d) (stronglyMeasurable_roundoffSeqInput hd) k =
      roundoffFiltration d hd (k - 1) := by
  rw [seqFiltration_eq_biSup_Icc, roundoffFiltration_eq_biSup]
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · have hj_bounds := Finset.mem_Icc.mp hj
    rcases eq_or_lt_of_le hj_bounds.1 with rfl | hj2
    · change MeasurableSpace.comap (extendRoundoff d 0) _ ≤ _
      simp [comap_const_zero_eq_bot]
    · have hj_pred : j - 1 = (j - 2) + 1 := by omega
      change MeasurableSpace.comap (extendRoundoff d (j - 1)) _ ≤ _
      rw [hj_pred]
      by_cases hlt : j - 2 < m
      · rw [extendRoundoff_succ_of_lt d hlt]
        have hlt_k : (⟨j - 2, hlt⟩ : Fin m).val < k - 1 := by dsimp; omega
        exact le_iSup₂_of_le ⟨j - 2, hlt⟩ hlt_k le_rfl
      · rw [extendRoundoff_succ_of_ge d (not_lt.mp hlt), comap_const_zero_eq_bot]
        exact bot_le
  · have hj_mem : i.val + 2 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine le_iSup₂_of_le (i.val + 2) hj_mem ?_
    change _ ≤ MeasurableSpace.comap (extendRoundoff d (i.val + 1)) _
    rw [extendRoundoff_succ_of_lt d i.isLt]

/-- 1-indexed partial sums $Z_k(\omega) = \sum_{i : i + 1 < k} A_i(\omega) d_i(\omega)$
(`Z 1 = 0`, `Z (m + 1) = ∑ i, A i * d i`). -/
def roundoffWeightedPartialSum {Ω : Type*} {m : ℕ}
    (d A : Fin m → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val + 1 < k), A i ω * d i ω

@[simp, grind =]
theorem roundoffWeightedPartialSum_one {Ω : Type*} {m : ℕ}
    (d A : Fin m → Ω → ℝ) (ω : Ω) :
    roundoffWeightedPartialSum d A 1 ω = 0 := by
  simp [roundoffWeightedPartialSum]

@[simp, grind =]
theorem roundoffWeightedPartialSum_top {Ω : Type*} {m : ℕ}
    (d A : Fin m → Ω → ℝ) (ω : Ω) :
    roundoffWeightedPartialSum d A (m + 1) ω = ∑ i : Fin m, A i ω * d i ω := by
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.val + 1 < m + 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.add_lt_add_right i.isLt 1
  dsimp only [roundoffWeightedPartialSum]
  rw [hfilt]

theorem roundoffWeightedPartialSum_succ_sub {Ω : Type*} {m : ℕ}
    (d A : Fin m → Ω → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k - 1 < m) (ω : Ω) :
    roundoffWeightedPartialSum d A (k + 1) ω - roundoffWeightedPartialSum d A k ω =
      A ⟨k - 1, hkm⟩ ω * d ⟨k - 1, hkm⟩ ω := by
  let i₀ : Fin m := ⟨k - 1, hkm⟩
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.val + 1 < k + 1) =
      insert i₀ (Finset.univ.filter (fun i : Fin m ↦ i.val + 1 < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]
    omega
  have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin m ↦ i.val + 1 < k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀]
    omega
  dsimp only [roundoffWeightedPartialSum]
  rw [hfilt, Finset.sum_insert hnot]
  ring

private lemma integrable_weighted_term {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {d : Fin m → Ω → ℝ} {u : Fin m → ℝ}
    (hd : IsMixedPrecisionRoundoffSeq P d u) {A : Fin m → Ω → ℝ}
    (hA_meas : ∀ i : Fin m, StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable i.val]
      (A i))
    {C : Fin m → ℝ} (hA_bdd : ∀ i : Fin m, ∀ᵐ ω ∂P, |A i ω| ≤ C i) (i : Fin m) :
    Integrable (fun ω ↦ A i ω * d i ω) P := by
  have hAi_sm : StronglyMeasurable (A i) :=
    (hA_meas i).mono ((roundoffFiltration d hd.stronglyMeasurable).le i.val)
  refine Integrable.of_bound (hAi_sm.mul (hd.stronglyMeasurable i)).aestronglyMeasurable
    (max (C i) 0 * max (u i) 0) ?_
  filter_upwards [hA_bdd i, hd.abs_le i] with ω hAω hdω
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hAω.trans (le_max_left _ _)) (hdω.trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

/-- For almost-surely bounded predictable coefficients `A`, `roundoffWeightedPartialSum d A` forms
a 1-indexed sequence martingale of length `m + 1` with respect to `roundoffSeqInput d`. -/
theorem IsMixedPrecisionRoundoffSeq.isSeqMartingale_weightedPartialSum
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {d : Fin m → Ω → ℝ} {u : Fin m → ℝ}
    (hd : IsMixedPrecisionRoundoffSeq P d u)
    {A : Fin m → Ω → ℝ}
    (hA_meas : ∀ i : Fin m, StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable i.val]
      (A i))
    {C : Fin m → ℝ} (hA_bdd : ∀ i : Fin m, ∀ᵐ ω ∂P, |A i ω| ≤ C i) :
    IsSeqMartingale P (roundoffSeqInput d) (roundoffWeightedPartialSum d A) (m + 1) := by
  have hadp : ∀ k, 1 ≤ k →
      StronglyMeasurable[seqFiltration (roundoffSeqInput d)
        (stronglyMeasurable_roundoffSeqInput hd.stronglyMeasurable) k]
        (roundoffWeightedPartialSum d A k) := by
    intro k hk1
    rw [seqFiltration_roundoffSeqInput_eq hd.stronglyMeasurable hk1]
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
    have hik : i.val + 1 < k := (Finset.mem_filter.mp hi).2
    exact ((hA_meas i).mono ((roundoffFiltration d hd.stronglyMeasurable).mono (by omega))).mul
      (stronglyMeasurable_roundoffFiltration_of_lt hd.stronglyMeasurable (by omega))
  have hint : ∀ k, Integrable (roundoffWeightedPartialSum d A k) P := fun k ↦
    integrable_finsetSum _ fun i _ ↦ integrable_weighted_term hd hA_meas hA_bdd i
  refine ⟨stronglyMeasurable_roundoffSeqInput hd.stronglyMeasurable,
    fun k hk1 _ ↦ hadp k hk1, fun k _ _ ↦ hint k, fun k hk1 hk_le ↦ ?_⟩
  have hkm : k - 1 < m := by omega
  let i₀ : Fin m := ⟨k - 1, hkm⟩
  have hZ_eq : roundoffWeightedPartialSum d A (k + 1) =
      roundoffWeightedPartialSum d A k + fun ω ↦ A i₀ ω * d i₀ ω := by
    ext ω
    simp only [Pi.add_apply]
    linarith [roundoffWeightedPartialSum_succ_sub d A hk1 hkm ω]
  have hterm_int := integrable_weighted_term hd hA_meas hA_bdd i₀
  rw [hZ_eq]
  refine (condExp_add (hint k) hterm_int _).trans ?_
  have hZk_ce :
      P[roundoffWeightedPartialSum d A k |
        seqFiltration (roundoffSeqInput d)
          (stronglyMeasurable_roundoffSeqInput hd.stronglyMeasurable) k] =
        roundoffWeightedPartialSum d A k :=
    condExp_of_stronglyMeasurable
      ((seqFiltration (roundoffSeqInput d)
        (stronglyMeasurable_roundoffSeqInput hd.stronglyMeasurable)).le k)
      (hadp k hk1) (hint k)
  have hpull :
      P[fun ω ↦ A i₀ ω * d i₀ ω |
        seqFiltration (roundoffSeqInput d)
          (stronglyMeasurable_roundoffSeqInput hd.stronglyMeasurable) k] =ᵐ[P] 0 := by
    rw [seqFiltration_roundoffSeqInput_eq hd.stronglyMeasurable hk1]
    refine (condExp_mul_of_stronglyMeasurable_left (hA_meas i₀) hterm_int
      (hd.integrable i₀)).trans ?_
    filter_upwards [hd.condExp_eq_zero i₀] with ω hω
    simp [hω]
  filter_upwards [hpull] with ω hω
  simp [hZk_ce, hω]

/-- **Joint good-event concentration for predictable linear forms in mixed-precision roundoffs**:
for predictable coefficients $A_i$ (`roundoffFiltration`-measurable at level $i$), deterministic
bounds $C_i \ge 0$, precisions $u_i \ge 0$, and $\delta \in (0, 1)$,
$P(\forall i,\, |A_i| \le C_i \text{ and } |\sum_i A_i d_i| > (\sum_i (C_i u_i)^2)^{1/2}
\sqrt{2 \ln(2/\delta)}) \le \delta$. -/
theorem IsMixedPrecisionRoundoffSeq.measureReal_good_inter_abs_sum_gt_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {d : Fin m → Ω → ℝ} {u : Fin m → ℝ}
    (hd : IsMixedPrecisionRoundoffSeq P d u) (hu : ∀ i : Fin m, 0 ≤ u i)
    {A : Fin m → Ω → ℝ}
    (hA : ∀ i : Fin m, StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable i.val] (A i))
    {C : Fin m → ℝ} (hC : ∀ i : Fin m, 0 ≤ C i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | (∀ i : Fin m, |A i ω| ≤ C i) ∧
      Real.sqrt (∑ i : Fin m, (C i * u i) ^ 2) * azumaFactor δ <
        |∑ i : Fin m, A i ω * d i ω|} ≤ δ := by
  let A' : Fin m → Ω → ℝ := fun i ↦ ({ω | |A i ω| ≤ C i}).indicator (A i)
  have hA'_meas : ∀ i : Fin m,
      StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable i.val] (A' i) := fun i ↦
    (hA i).indicator (measurableSet_le ((hA i).norm).measurable measurable_const)
  have hA'_bdd : ∀ i : Fin m, ∀ᵐ ω ∂P, |A' i ω| ≤ C i := fun i ↦
    ae_of_all _ fun ω ↦ by
      by_cases hω : ω ∈ {ω' | |A i ω'| ≤ C i}
      · simpa [A', Set.indicator_of_mem hω] using hω
      · simp [A', Set.indicator_of_notMem hω, hC i]
  have hmg := hd.isSeqMartingale_weightedPartialSum hA'_meas hA'_bdd
  let c : ℕ → ℝ := fun k ↦ if hk : k - 2 < m then C ⟨k - 2, hk⟩ * u ⟨k - 2, hk⟩ else 0
  have hc_bound : ∀ k ∈ Finset.Icc 2 (m + 1), ∀ᵐ ω ∂P,
      |roundoffWeightedPartialSum d A' k ω - roundoffWeightedPartialSum d A' (k - 1) ω| ≤ c k := by
    intro k hk
    have hk_bounds := Finset.mem_Icc.mp hk
    have hkm : k - 2 < m := by omega
    let i₀ : Fin m := ⟨k - 2, hkm⟩
    have hk_eq : (k - 1) + 1 = k := by omega
    have hkm' : (k - 1) - 1 < m := by omega
    filter_upwards [hd.abs_le i₀] with ω hdω
    have hsub := roundoffWeightedPartialSum_succ_sub d A' (k := k - 1) (by omega) hkm' ω
    have hi_eq : (⟨(k - 1) - 1, hkm'⟩ : Fin m) = i₀ := by ext; dsimp [i₀]; omega
    rw [hk_eq, hi_eq] at hsub
    rw [hsub, abs_mul]
    have hck : c k = C i₀ * u i₀ := by simp [c, hkm, i₀]
    rw [hck, ← abs_of_nonneg (hu i₀)]
    have hA'ω : |A' i₀ ω| ≤ C i₀ := by
      by_cases hω : ω ∈ {ω' | |A i₀ ω'| ≤ C i₀}
      · simpa [A', Set.indicator_of_mem hω] using hω
      · simp [A', Set.indicator_of_notMem hω, hC i₀]
    exact mul_le_mul hA'ω (hdω.trans (le_abs_self _)) (abs_nonneg _) (hC i₀)
  have htail := azuma_hoeffding_seq_gt (Nat.le_add_left 1 m) hmg hc_bound hδ0 hδ1
  have hsum_eq : ∑ k ∈ Finset.Icc 2 (m + 1), c k ^ 2 = ∑ i : Fin m, (C i * u i) ^ 2 := by
    rw [← sum_range_shift_two_eq_sum_Icc (fun k ↦ c k ^ 2) (Nat.le_add_left 1 m),
      Nat.add_sub_cancel m 1, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [c, Nat.add_sub_cancel i.val 2, i.isLt]
  refine (measureReal_mono ?_).trans htail
  rintro ω ⟨hgood_ω, hgt⟩
  simp only [Set.mem_ofPred_eq, roundoffWeightedPartialSum_top, roundoffWeightedPartialSum_one,
    sub_zero, hsum_eq]
  have heq_sum : ∑ i : Fin m, A' i ω * d i ω = ∑ i : Fin m, A i ω * d i ω :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hmem : ω ∈ {ω' | |A i ω'| ≤ C i} := hgood_ω i
      simp [A', Set.indicator_of_mem hmem]
  rwa [heq_sum]

/-- **High-probability linear-form bound for mixed-precision roundoffs**: if predictable
coefficients $A_i$ satisfy $|A_i| \le C_i$ ($C_i \ge 0$) simultaneously with probability at least
$1 - \eta$, then for every $\delta \in (0, 1)$,
$|\sum_{i=0}^{m-1} A_i d_i| \le (\sum_{i=0}^{m-1} (C_i u_i)^2)^{1/2} \sqrt{2 \ln(2/\delta)}$
holds with probability at least $1 - (\delta + \eta)$. -/
theorem IsMixedPrecisionRoundoffSeq.measureReal_abs_sum_le_of_good
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {d : Fin m → Ω → ℝ} {u : Fin m → ℝ}
    (hd : IsMixedPrecisionRoundoffSeq P d u) (hu : ∀ i : Fin m, 0 ≤ u i)
    {A : Fin m → Ω → ℝ}
    (hA : ∀ i : Fin m, StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable i.val] (A i))
    {C : Fin m → ℝ} (hC : ∀ i : Fin m, 0 ≤ C i)
    {η δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgood : 1 - η ≤ P.real {ω | ∀ i : Fin m, |A i ω| ≤ C i}) :
    1 - (δ + η) ≤ P.real {ω | |∑ i : Fin m, A i ω * d i ω| ≤
      Real.sqrt (∑ i : Fin m, (C i * u i) ^ 2) * azumaFactor δ} := by
  let B : ℝ := Real.sqrt (∑ i : Fin m, (C i * u i) ^ 2) * azumaFactor δ
  let G : Set Ω := {ω | ∀ i : Fin m, |A i ω| ≤ C i}
  let S : Set Ω := {ω | |∑ i : Fin m, A i ω * d i ω| ≤ B}
  have hG_meas : MeasurableSet G := by
    have hG_eq : G = ⋂ i : Fin m, {ω | |A i ω| ≤ C i} := by ext ω; simp [G]
    rw [hG_eq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (((hA i).mono ((roundoffFiltration d hd.stronglyMeasurable).le i.val)).norm.measurable)
      measurable_const
  have hsum_sm : StronglyMeasurable (fun ω ↦ ∑ i : Fin m, A i ω * d i ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      ((hA i).mono ((roundoffFiltration d hd.stronglyMeasurable).le i.val)).mul
        (hd.stronglyMeasurable i)
  have hS_meas : MeasurableSet S :=
    measurableSet_le (hsum_sm.norm).measurable measurable_const
  have hsub : Sᶜ ⊆ {ω | (∀ i : Fin m, |A i ω| ≤ C i) ∧ B < |∑ i : Fin m, A i ω * d i ω|} ∪ Gᶜ :=
    fun ω hω ↦ if hωG : ω ∈ G then Or.inl ⟨hωG, not_le.mp hω⟩ else Or.inr hωG
  have hjoint := hd.measureReal_good_inter_abs_sum_gt_le hu hA hC hδ0 hδ1
  have hSc_le : P.real Sᶜ ≤ δ + P.real Gᶜ :=
    ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add hjoint le_rfl)
  linarith [probReal_compl_eq_one_sub (μ := P) hS_meas,
    probReal_compl_eq_one_sub (μ := P) hG_meas]

/-- Uniform-precision specialization of
`IsMixedPrecisionRoundoffSeq.measureReal_good_inter_abs_sum_gt_le`. -/
theorem IsMeanIndepRoundoffSeq.measureReal_good_inter_abs_sum_gt_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {d : Fin m → Ω → ℝ} {u : ℝ}
    (hd : IsMeanIndepRoundoffSeq P d u) (hu : 0 ≤ u)
    {A : Fin m → Ω → ℝ}
    (hA : ∀ i : Fin m, StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable i.val] (A i))
    {C : Fin m → ℝ} (hC : ∀ i : Fin m, 0 ≤ C i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | (∀ i : Fin m, |A i ω| ≤ C i) ∧
      u * Real.sqrt (∑ i : Fin m, C i ^ 2) * azumaFactor δ <
        |∑ i : Fin m, A i ω * d i ω|} ≤ δ := by
  have hfactor : u * Real.sqrt (∑ i : Fin m, C i ^ 2) =
      Real.sqrt (∑ i : Fin m, (C i * u) ^ 2) := by
    have hsum : ∑ i : Fin m, (C i * u) ^ 2 = u ^ 2 * ∑ i : Fin m, C i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
  rw [hfactor]
  exact hd.toMixed.measureReal_good_inter_abs_sum_gt_le (fun _ ↦ hu) hA hC hδ0 hδ1

/-- Uniform-precision specialization of
`IsMixedPrecisionRoundoffSeq.measureReal_abs_sum_le_of_good`. -/
theorem IsMeanIndepRoundoffSeq.measureReal_abs_sum_le_of_good
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {d : Fin m → Ω → ℝ} {u : ℝ}
    (hd : IsMeanIndepRoundoffSeq P d u) (hu : 0 ≤ u)
    {A : Fin m → Ω → ℝ}
    (hA : ∀ i : Fin m, StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable i.val] (A i))
    {C : Fin m → ℝ} (hC : ∀ i : Fin m, 0 ≤ C i)
    {η δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgood : 1 - η ≤ P.real {ω | ∀ i : Fin m, |A i ω| ≤ C i}) :
    1 - (δ + η) ≤ P.real {ω | |∑ i : Fin m, A i ω * d i ω| ≤
      u * Real.sqrt (∑ i : Fin m, C i ^ 2) * azumaFactor δ} := by
  have hfactor : u * Real.sqrt (∑ i : Fin m, C i ^ 2) =
      Real.sqrt (∑ i : Fin m, (C i * u) ^ 2) := by
    have hsum : ∑ i : Fin m, (C i * u) ^ 2 = u ^ 2 * ∑ i : Fin m, C i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
  rw [hfactor]
  exact hd.toMixed.measureReal_abs_sum_le_of_good (fun _ ↦ hu) hA hC hδ0 hδ1 hgood

/-! ### 5. Counterexample without predictability and non-vacuity constructors -/

private def skewedBernoulliMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨23 / 24, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure skewedBernoulliMeasure := by
  dsimp only [skewedBernoulliMeasure]; infer_instance

private def fairBernoulliMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure fairBernoulliMeasure := by
  dsimp only [fairBernoulliMeasure]; infer_instance

/-- **Counterexample to the unconditioned relaxed Azuma–Hoeffding statement**: on the finite
product probability space `Fin 6 → Bool` with centered independent skewed increments taking `+1`
with probability `23 / 24` and `-23` with probability `1 / 24`, there exist $\eta = \delta = 1/4$
($0 < \eta < 1$, $0 < \delta < 1 - \eta$) and a sequence martingale $Z_1, \dots, Z_7$ with
deterministic step bound $c_k = 1$ such that $|Z_k - Z_{k-1}| \le c_k$ holds simultaneously for
$2 \le k \le 7$ with probability $(23/24)^6 \ge 1 - \eta$, yet
$|Z_7 - Z_1| \le (\sum_{k=2}^7 c_k^2)^{1/2} \sqrt{2 \ln(2/\delta)}$ holds with probability `0 < 1
- (\delta + \eta)`. -/
theorem exists_counterexample_relaxed_azuma_without_predictable :
    ∃ (P : Measure (Fin 6 → Bool)) (_ : IsProbabilityMeasure P)
      (X Z : ℕ → (Fin 6 → Bool) → ℝ) (c : ℕ → ℝ) (η δ : ℝ),
      0 < η ∧ η < 1 ∧ 0 < δ ∧ δ < 1 - η ∧
      IsSeqMartingale P X Z 7 ∧
      (∀ k ∈ Finset.Icc 2 7, 0 < c k) ∧
      1 - η ≤ P.real {ω | ∀ k ∈ Finset.Icc 2 7, |Z k ω - Z (k - 1) ω| ≤ c k} ∧
      P.real {ω | |Z 7 ω - Z 1 ω| ≤
        Real.sqrt (∑ k ∈ Finset.Icc 2 7, c k ^ 2) * azumaFactor δ} < 1 - (δ + η) := by
  let μ : Fin 6 → Measure Bool := fun _ ↦ skewedBernoulliMeasure
  let P : Measure (Fin 6 → Bool) := Measure.pi μ
  let g : Bool → ℝ := fun b ↦ if b then 1 else -23
  let d : Fin 6 → (Fin 6 → Bool) → ℝ := fun i ω ↦ g (ω i)
  have hd_sm : ∀ i : Fin 6, StronglyMeasurable (d i) := fun i ↦
    Measurable.stronglyMeasurable ((measurable_of_countable g).comp (measurable_pi_apply i))
  have hd_bdd : ∀ i : Fin 6, ∀ᵐ ω ∂P, |d i ω| ≤ (23 : ℝ) := fun i ↦
    ae_of_all _ fun ω ↦ by dsimp only [d, g]; cases ω i <;> norm_num
  have hd_indep : ProbabilityTheory.iIndepFun d P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_countable g).aemeasurable
  have hd_mean : ∀ i : Fin 6, ∫ ω, d i ω ∂P = 0 := fun i ↦ by
    have hsm : StronglyMeasurable g := Measurable.stronglyMeasurable (measurable_of_countable g)
    have heval : ∫ ω : Fin 6 → Bool, g (ω i) ∂Measure.pi μ = ∫ b, g b ∂μ i :=
      integral_comp_eval hsm.aestronglyMeasurable
    dsimp only [d, P]
    rw [heval]
    dsimp only [μ, skewedBernoulliMeasure]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp [g]; norm_num
  have hd_seq : IsMixedPrecisionRoundoffSeq P d (fun _ ↦ 23) :=
    IsMixedPrecisionRoundoffSeq.of_iIndepFun hd_sm hd_bdd hd_indep hd_mean
  let A1 : Fin 6 → (Fin 6 → Bool) → ℝ := fun _ _ ↦ 1
  let X : ℕ → (Fin 6 → Bool) → ℝ := roundoffSeqInput d
  let Z : ℕ → (Fin 6 → Bool) → ℝ := roundoffWeightedPartialSum d A1
  have hZ_mg : IsSeqMartingale P X Z 7 :=
    hd_seq.isSeqMartingale_weightedPartialSum (fun _ ↦ stronglyMeasurable_const)
      (C := fun _ ↦ 1) (fun _ ↦ ae_of_all _ fun _ ↦ by norm_num [A1])
  let c : ℕ → ℝ := fun _ ↦ 1
  refine ⟨P, inferInstance, X, Z, c, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num,
    by norm_num, hZ_mg, fun _ _ ↦ by norm_num [c], ?_, ?_⟩
  · have hgood_eq : {ω : Fin 6 → Bool | ∀ k ∈ Finset.Icc 2 7, |Z k ω - Z (k - 1) ω| ≤ c k} =
        Set.univ.pi (fun _ : Fin 6 ↦ ({true} : Set Bool)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff]
      constructor
      · intro hω i
        have hstep := hω (i.val + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hsub := roundoffWeightedPartialSum_succ_sub d A1
          (k := i.val + 1) (by omega) (by omega) ω
        have hi_eq : (⟨i.val + 1 - 1, by omega⟩ : Fin 6) = i := by ext; simp
        have hadd : i.val + 1 + 1 = i.val + 2 := by omega
        have hsub_idx : i.val + 2 - 1 = i.val + 1 := by omega
        rw [hadd, hi_eq] at hsub
        rw [hsub_idx, hsub] at hstep
        dsimp only [A1, d, g, c] at hstep
        cases hbi : ω i
        · rw [hbi] at hstep; norm_num at hstep
        · rfl
      · intro hω k hk
        have hk_bounds := Finset.mem_Icc.mp hk
        have hsub := roundoffWeightedPartialSum_succ_sub d A1
          (k := k - 1) (by omega) (by omega) ω
        have hadd : k - 1 + 1 = k := by omega
        rw [hadd] at hsub
        rw [hsub]
        dsimp only [A1, d, g, c]
        rw [hω ⟨k - 1 - 1, by omega⟩]
        norm_num
    have hsingle_real : skewedBernoulliMeasure.real ({true} : Set Bool) = 23 / 24 := by
      dsimp only [skewedBernoulliMeasure]
      exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton true) rfl (by simp)
    have hP_pi : P (Set.univ.pi (fun _ : Fin 6 ↦ ({true} : Set Bool))) =
        (skewedBernoulliMeasure ({true} : Set Bool)) ^ 6 := by
      dsimp only [P, μ]
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hgood_eq, measureReal_def, hP_pi, ENNReal.toReal_pow, ← measureReal_def, hsingle_real]
    norm_num
  · have hB_lt_six : Real.sqrt (∑ k ∈ Finset.Icc 2 7, c k ^ 2) * azumaFactor (1 / 4) < 6 := by
      have hsum6 : ∑ k ∈ Finset.Icc 2 7, c k ^ 2 = 6 := by norm_num [c]
      have hdiv8 : (2 : ℝ) / (1 / 4) = (2 : ℝ) ^ 3 := by norm_num
      have hlog2_lt_one : Real.log 2 < 1 :=
        (Real.log_lt_iff_lt_exp two_pos).mpr
          (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
      have hlog8 : Real.log ((2 : ℝ) ^ 3) = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
      rw [hsum6, azumaFactor_def, hdiv8, hlog8, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hempty : {ω : Fin 6 → Bool | |Z 7 ω - Z 1 ω| ≤
        Real.sqrt (∑ k ∈ Finset.Icc 2 7, c k ^ 2) * azumaFactor (1 / 4)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      refine hB_lt_six.trans_le ?_
      have hZdiff : Z 7 ω - Z 1 ω = ∑ i : Fin 6, g (ω i) := by
        dsimp only [Z]
        rw [show (7 : ℕ) = 6 + 1 from rfl, roundoffWeightedPartialSum_top,
          roundoffWeightedPartialSum_one, sub_zero]
        simp [A1, d]
      rw [hZdiff]
      by_cases hall : ∀ i : Fin 6, ω i = true
      · have hsum_all : ∑ i : Fin 6, g (ω i) = 6 := by simp [hall, g]
        rw [hsum_all]
        norm_num
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hi₀_false : ω i₀ = false := Bool.eq_false_iff.mpr hi₀
        have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ g (ω i))
          (Finset.mem_univ i₀)).symm
        have herase_le : ∑ i ∈ Finset.univ.erase i₀, g (ω i) ≤ 5 := by
          calc
            ∑ i ∈ Finset.univ.erase i₀, g (ω i) ≤ ∑ _ ∈ Finset.univ.erase i₀, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by dsimp only [g]; cases ω i <;> norm_num
            _ = 5 := by simp
        have hg_false : g (ω i₀) = -23 := by simp [g, hi₀_false]
        have hsum_le : ∑ i : Fin 6, g (ω i) ≤ -18 := by linarith
        exact (by norm_num : (6 : ℝ) ≤ 18).trans (le_abs.mpr (Or.inr (by linarith)))
    rw [hempty, measureReal_empty]
    norm_num

/-- **Non-vacuity constructor for `IsMixedPrecisionRoundoffSeq`**: for any dimension `m` and
nonnegative precisions `u : Fin m → ℝ`, the Rademacher product space on `Fin m → Bool` realizes a
genuine probability space and mixed-precision mean-independent roundoff sequence attaining `± u i`
at every coordinate. -/
theorem exists_nontrivial_mixedPrecisionRoundoffSeq {m : ℕ} {u : Fin m → ℝ}
    (hu : ∀ i : Fin m, 0 ≤ u i) :
    ∃ (P : Measure (Fin m → Bool)) (_ : IsProbabilityMeasure P)
      (d : Fin m → (Fin m → Bool) → ℝ),
      IsMixedPrecisionRoundoffSeq P d u ∧
      ∀ i : Fin m, d i (fun _ ↦ true) = u i ∧ d i (fun _ ↦ false) = -u i := by
  let μ : Fin m → Measure Bool := fun _ ↦ fairBernoulliMeasure
  let P : Measure (Fin m → Bool) := Measure.pi μ
  let g : Fin m → Bool → ℝ := fun i b ↦ if b then u i else -u i
  let d : Fin m → (Fin m → Bool) → ℝ := fun i ω ↦ g i (ω i)
  have hd_sm : ∀ i : Fin m, StronglyMeasurable (d i) := fun i ↦
    Measurable.stronglyMeasurable ((measurable_of_countable (g i)).comp (measurable_pi_apply i))
  have hd_bdd : ∀ i : Fin m, ∀ᵐ ω ∂P, |d i ω| ≤ u i := fun i ↦
    ae_of_all _ fun ω ↦ by
      dsimp only [d, g]
      cases ω i <;> simp [abs_of_nonneg (hu i)]
  have hd_indep : ProbabilityTheory.iIndepFun d P :=
    ProbabilityTheory.iIndepFun_pi fun i ↦ (measurable_of_countable (g i)).aemeasurable
  have hd_mean : ∀ i : Fin m, ∫ ω, d i ω ∂P = 0 := by
    intro i
    have heval : ∫ ω : Fin m → Bool, g i (ω i) ∂Measure.pi μ = ∫ b, g i b ∂μ i :=
      integral_comp_eval
        (Measurable.stronglyMeasurable (measurable_of_countable (g i))).aestronglyMeasurable
    dsimp only [d, P]
    rw [heval]
    dsimp only [μ, fairBernoulliMeasure]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp [g]
    ring
  refine ⟨P, inferInstance, d,
    IsMixedPrecisionRoundoffSeq.of_iIndepFun hd_sm hd_bdd hd_indep hd_mean, fun i ↦ ?_⟩
  simp [d, g]

/-- **Non-vacuity constructor for `IsMeanIndepRoundoffSeq`**: for any `1 ≤ m` and `0 < u`, there
exist a probability measure on `Fin m → Bool` and a non-constant uniform-precision mean-independent
roundoff sequence with bound `u`. -/
theorem exists_nontrivial_meanIndepRoundoffSeq {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 < u) :
    ∃ (P : Measure (Fin m → Bool)) (_ : IsProbabilityMeasure P)
      (d : Fin m → (Fin m → Bool) → ℝ),
      IsMeanIndepRoundoffSeq P d u ∧
      ∃ ω₁ ω₂ : Fin m → Bool, d ⟨0, hm⟩ ω₁ ≠ d ⟨0, hm⟩ ω₂ := by
  obtain ⟨P, hP, d, hd, hvals⟩ :=
    exists_nontrivial_mixedPrecisionRoundoffSeq (m := m) (u := fun _ ↦ u) (fun _ ↦ hu.le)
  refine ⟨P, hP, d, hd, fun _ ↦ true, fun _ ↦ false, ?_⟩
  obtain ⟨ht, hf⟩ := hvals ⟨0, hm⟩
  rw [ht, hf]
  linarith

end Papers.arxiv_2203_15928

end
