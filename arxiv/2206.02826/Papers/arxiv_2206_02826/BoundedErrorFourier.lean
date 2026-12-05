module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thais de Lima Silva, Lucas Borges, Leandro
   Aolita, "Fourier-based quantum signal processing", arXiv:2206.02826,
   https://arxiv.org/abs/2206.02826. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02826.OperatorQSP

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bounded-Error Fourier Series (Section 3.3, Lemma 3 `tayfou`)

This module formalizes Section 3.3 (`sec:boundedError`, `main.tex:290-334`) of de Lima Silva,
Borges, and Aolita, *"Fourier-based quantum signal processing"* (`arXiv:2206.02826`):

- **Lemma 3** (`tayfou`, `main.tex:306-315`; Lemma 37 of van Apeldoorn et al. 2020):
  unconditional proof under standard Lean axioms that any function $\varepsilon/4$-approximated
  on $[-\frac{\pi}{2} + \delta, \frac{\pi}{2} - \delta]$ by a degree-$L$ power series in
  $\frac{2}{\pi} x$ admits a Fourier series $\tilde{g}_q(x) = \sum_{|m| \le \lfloor q/2 \rfloor}
  c_m e^{imx}$ with $q = \max(\lceil \frac{2\pi}{\delta}\ln(\frac{4\|d\|_1}{\varepsilon}) \rceil,
  0)$, $|g(x) - \tilde{g}_q(x)| \le \varepsilon$, and $\|\mathbf{c}\|_1 \le \|\mathbf{d}\|_1$.
- **Sub-normalization bound** (Eq. `eq:sub_norm`, `main.tex:327`) and combined operator
  $(\varepsilon, \alpha)$-block-encoding corollary via Theorem 2 (`operator_fourier_synthesis`).
-/

public section

namespace Papers.arxiv_2206_02826

open scoped BigOperators Topology Matrix.Norms.L2Operator
open Filter

/-! ### Part 1: Maclaurin series of $\frac{2}{\pi}\arcsin(y)$ and its Cauchy powers -/

/-- Taylor coefficient $\gamma_k = \frac{2}{\pi}\frac{\binom{2k}{k}}{4^k(2k+1)}$ of
$\frac{2}{\pi}\arcsin(y) = \sum_{k=0}^\infty \gamma_k y^{2k+1}$. -/
noncomputable def arcsinScaledCoeff (k : ℕ) : ℝ :=
  (2 / Real.pi) * ((Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) + 1)))

/-- Indexed power-series coefficients of $\frac{2}{\pi}\arcsin(y) = \sum_{j=0}^\infty \beta_j y^j$
(supported on odd indices $j = 2k + 1$). -/
noncomputable def arcsinSeriesCoeff (j : ℕ) : ℝ :=
  if j % 2 = 1 then arcsinScaledCoeff (j / 2) else 0

/-- Cauchy-power coefficients $b_{l,j}$ of
$\left(\frac{2}{\pi}\arcsin(y)\right)^l = \sum_{j=0}^\infty b_{l,j} y^j$. -/
noncomputable def arcsinPowCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | l + 1, j => ∑ k ∈ Finset.range (j + 1), arcsinPowCoeff l k * arcsinSeriesCoeff (j - k)

private lemma choose_half_sub_one (k : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k = (Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := Ring.choose_add_smul_choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k 1
    rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one] at hrec
    have hadd : (1 / 2 : ℝ) + (k : ℝ) - 1 + 1 = (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    rw [hadd] at hrec
    have hcb : ((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ) * Ring.choose ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1) =
        ((k + 1 : ℕ) : ℝ) * ((Nat.centralBinom (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1)) := by
      calc ((k + 1 : ℕ) : ℝ) * Ring.choose ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1)
          = ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) *
              Ring.choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k := hrec
        _ = ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) *
              ((Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k) := by rw [ih]
        _ = (2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ)) / (4 : ℝ) ^ (k + 1) := by
              rw [pow_succ]; push_cast; field_simp [h4]; ring
        _ = (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) / (4 : ℝ) ^ (k + 1) := by
              rw [← hcb]
        _ = ((k + 1 : ℕ) : ℝ) * ((Nat.centralBinom (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1)) := by
              ring
    exact mul_left_cancel₀ hk1 hstep

private lemma hasSum_inv_sqrt_one_sub_sq {y : ℝ} (hy : |y| < 1) :
    HasSum (fun k : ℕ ↦ ((Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k) * y ^ (2 * k))
      (1 / Real.sqrt (1 - y ^ 2)) := by
  have hy2 : y ^ 2 < 1 := by
    have h1 : |y| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg y]) hy
    simpa [sq_abs] using h1
  have hball : y ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    have hnn : (‖y ^ 2‖₊ : ℝ) < 1 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)] using hy2
    exact_mod_cast hnn
  have hfps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum_sub hball
  have hrhs : 1 / (1 - y ^ 2) ^ (1 / 2 : ℝ) = 1 / Real.sqrt (1 - y ^ 2) := by
    rw [Real.sqrt_eq_rpow]
  rw [hrhs] at hfps
  refine hfps.congr_fun fun k ↦ ?_
  rw [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, choose_half_sub_one,
    ← pow_mul]

private lemma arcsinScaledCoeff_pos (k : ℕ) : 0 < arcsinScaledCoeff k := by
  unfold arcsinScaledCoeff
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcb : (0 : ℝ) < (Nat.centralBinom k : ℝ) := by exact_mod_cast Nat.centralBinom_pos k
  positivity

private lemma arcsinScaledCoeff_le_one (k : ℕ) : arcsinScaledCoeff k ≤ 1 := by
  unfold arcsinScaledCoeff
  have hcb : (Nat.centralBinom k : ℝ) ≤ (4 : ℝ) ^ k := by
    exact_mod_cast Nat.centralBinom_le_four_pow k
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h1 : (2 / Real.pi) ≤ 1 := (div_le_one Real.pi_pos).mpr hpi
  have h2 : (Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hge : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos,
    div_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.centralBinom k))
      (show (0 : ℝ) ≤ (4 : ℝ) ^ k * (2 * (k : ℝ) + 1) by positivity)]

private lemma hasSum_two_div_pi_mul_arcsin {y : ℝ} (hy : |y| < 1) :
    HasSum (fun k : ℕ ↦ arcsinScaledCoeff k * y ^ (2 * k + 1)) ((2 / Real.pi) * Real.arcsin y) := by
  let r : ℝ := (|y| + 1) / 2
  have hr_def : r = (|y| + 1) / 2 := rfl
  have hr_pos : 0 < r := by linarith [hr_def, abs_nonneg y]
  have hr_lt : r < 1 := by linarith [hr_def, hy]
  have hy_mem : y ∈ Set.Ioo (-r) r := by
    rw [Set.mem_Ioo]
    constructor <;> linarith [hr_def, hy, neg_abs_le y, le_abs_self y]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr_pos⟩
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hu : Summable (fun k : ℕ ↦ (r ^ 2) ^ k) :=
    summable_geometric_of_lt_one (sq_nonneg r) hr2_lt
  let g : ℕ → ℝ → ℝ := fun k z ↦ arcsinScaledCoeff k * z ^ (2 * k + 1)
  let g' : ℕ → ℝ → ℝ := fun k z ↦
    (2 / Real.pi) * (((Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k) * z ^ (2 * k))
  have hg_deriv : ∀ (k : ℕ) (z : ℝ), z ∈ Set.Ioo (-r) r → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    have hp := (hasDerivAt_pow (2 * k + 1) z).const_mul (arcsinScaledCoeff k)
    have hval : arcsinScaledCoeff k * (((2 * k + 1 : ℕ) : ℝ) * z ^ (2 * k)) = g' k z := by
      dsimp only [g', arcsinScaledCoeff]
      have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    rw [Nat.add_sub_cancel, hval] at hp
    exact hp
  have hg'_bound : ∀ (k : ℕ) (z : ℝ), z ∈ Set.Ioo (-r) r → ‖g' k z‖ ≤ (r ^ 2) ^ k := by
    intro k z hz
    rw [Real.norm_eq_abs]
    have hz_abs : |z| ≤ r := abs_le.mpr ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    have hz2 : z ^ 2 ≤ r ^ 2 := by
      have : |z| ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [abs_nonneg z]) hz_abs
      simpa [sq_abs] using this
    have hcb : (Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.centralBinom_le_four_pow k
    have h2pi : (2 / Real.pi) ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hpow : z ^ (2 * k) = (z ^ 2) ^ k := by rw [pow_mul]
    have hnonneg : 0 ≤ g' k z := by
      dsimp only [g']
      rw [hpow]
      have hpi := Real.pi_pos
      positivity
    rw [abs_of_nonneg hnonneg]
    dsimp only [g']
    rw [hpow]
    have hzpow : (z ^ 2) ^ k ≤ (r ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg z) hz2 k
    have hprod : (2 / Real.pi) * ((Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k) ≤ 1 := by
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos,
        div_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.centralBinom k))
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k)]
    have h1 : (2 / Real.pi) * (((Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k) * (z ^ 2) ^ k) =
        ((2 / Real.pi) * ((Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k)) * (z ^ 2) ^ k := by ring
    rw [h1]
    nlinarith [pow_nonneg (sq_nonneg z) k]
  have hg0 : Summable (fun k ↦ g k 0) := by
    have hzero : (fun k ↦ g k 0) = fun _ ↦ 0 := by
      ext k; simp [g]
    rw [hzero]; exact summable_zero
  let F : ℝ → ℝ := fun z ↦ (∑' k, g k z) - (2 / Real.pi) * Real.arcsin z
  have hF_deriv : ∀ z ∈ Set.Ioo (-r) r, HasDerivAt F 0 z := by
    intro z hz
    have hS := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound h0_mem hg0 hz
    have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hz_ne1 : z ≠ 1 := by linarith [hz.2]
    have hz_neneg1 : z ≠ -1 := by linarith [hz.1]
    have harc := (Real.hasDerivAt_arcsin hz_neneg1 hz_ne1).const_mul (2 / Real.pi)
    have htsum : (∑' k, g' k z) = (2 / Real.pi) * (1 / Real.sqrt (1 - z ^ 2)) := by
      exact ((hasSum_inv_sqrt_one_sub_sq hz_abs).mul_left (2 / Real.pi)).tsum_eq
    have hsub := hS.sub harc
    rw [htsum, sub_self] at hsub
    exact hsub
  have hF_const : F y = F 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz ↦ (hF_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hF_deriv z hz).deriv) hy_mem h0_mem
  have hF0 : F 0 = 0 := by
    simp [F, g, Real.arcsin_zero]
  have hFy : (∑' k, g k y) = (2 / Real.pi) * Real.arcsin y := sub_eq_zero.mp (hF_const.trans hF0)
  have hsumm : Summable (fun k ↦ g k y) := by
    refine Summable.of_norm_bounded (g := fun k ↦ (r ^ 2) ^ k) hu fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (arcsinScaledCoeff_pos k), abs_pow]
    have hpow_le : |y| ^ (2 * k + 1) ≤ (r ^ 2) ^ k := by
      have hy_le : |y| ≤ r := by linarith [hr_def, hy]
      have h1 : |y| ^ (2 * k + 1) ≤ r ^ (2 * k + 1) := pow_le_pow_left₀ (abs_nonneg y) hy_le _
      have h2 : r ^ (2 * k + 1) = (r ^ 2) ^ k * r := by rw [pow_succ, pow_mul]
      have h3 : (r ^ 2) ^ k * r ≤ (r ^ 2) ^ k * 1 := by
        nlinarith [pow_nonneg (sq_nonneg r) k]
      linarith
    have hc_le : arcsinScaledCoeff k ≤ 1 := arcsinScaledCoeff_le_one k
    nlinarith [pow_nonneg (abs_nonneg y) (2 * k + 1)]
  rw [← hFy]
  exact hsumm.hasSum

private lemma sum_range_arcsinScaledCoeff_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, arcsinScaledCoeff k ≤ 1 := by
  have hle : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ∑ k ∈ Finset.range N, arcsinScaledCoeff k * y ^ (2 * k + 1) ≤ 1 := by
    intro y hy
    have hy_abs : |y| < 1 := by rw [abs_of_pos hy.1]; exact hy.2
    have hsum := hasSum_two_div_pi_mul_arcsin hy_abs
    have hpart : ∑ k ∈ Finset.range N, arcsinScaledCoeff k * y ^ (2 * k + 1) ≤
        (2 / Real.pi) * Real.arcsin y := by
      refine hsum.summable.sum_le_tsum (Finset.range N) (fun k _ ↦ ?_) |>.trans_eq hsum.tsum_eq
      exact mul_nonneg (le_of_lt (arcsinScaledCoeff_pos k)) (pow_nonneg (le_of_lt hy.1) _)
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2 : (2 / Real.pi) * Real.arcsin y ≤ (2 / Real.pi) * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two y) (by positivity)
    have h3 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [ne_of_gt hpi]
    linarith
  have hcont : Continuous (fun y : ℝ ↦
      ∑ k ∈ Finset.range N, arcsinScaledCoeff k * y ^ (2 * k + 1)) := by
    fun_prop
  have htend : Tendsto (fun y : ℝ ↦
      ∑ k ∈ Finset.range N, arcsinScaledCoeff k * y ^ (2 * k + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ Finset.range N, arcsinScaledCoeff k)) := by
    simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  have hev : ∀ᶠ y in 𝓝[<] (1 : ℝ),
      ∑ k ∈ Finset.range N, arcsinScaledCoeff k * y ^ (2 * k + 1) ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with y hy using hle y hy
  exact le_of_tendsto htend hev

private lemma summable_arcsinScaledCoeff : Summable arcsinScaledCoeff :=
  summable_of_sum_range_le (c := 1) (fun k ↦ le_of_lt (arcsinScaledCoeff_pos k))
    sum_range_arcsinScaledCoeff_le_one

private lemma tsum_arcsinScaledCoeff_le_one : (∑' k : ℕ, arcsinScaledCoeff k) ≤ 1 :=
  summable_arcsinScaledCoeff.tsum_le_of_sum_range_le sum_range_arcsinScaledCoeff_le_one

private lemma arcsinSeriesCoeff_nonneg (j : ℕ) : 0 ≤ arcsinSeriesCoeff j := by
  unfold arcsinSeriesCoeff
  split_ifs
  · exact le_of_lt (arcsinScaledCoeff_pos _)
  · exact le_rfl

private lemma hasSum_arcsinSeriesCoeff :
    HasSum arcsinSeriesCoeff (∑' k : ℕ, arcsinScaledCoeff k) := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by dsimp at h; omega
  have hcomp : HasSum ((arcsinSeriesCoeff ∘ Subtype.val) ∘
      Equiv.ofInjective (fun k : ℕ ↦ 2 * k + 1) hinj) (∑' k, arcsinScaledCoeff k) := by
    have heq : ((arcsinSeriesCoeff ∘ Subtype.val) ∘
        Equiv.ofInjective (fun k : ℕ ↦ 2 * k + 1) hinj) = arcsinScaledCoeff := by
      ext k
      simp [arcsinSeriesCoeff, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    rw [heq]
    exact summable_arcsinScaledCoeff.hasSum
  have hsupp : ∀ j ∉ Set.range (fun k : ℕ ↦ 2 * k + 1), arcsinSeriesCoeff j = 0 := by
    intro j hj
    unfold arcsinSeriesCoeff
    have hmod : j % 2 ≠ 1 := fun h1 ↦ hj ⟨j / 2, by dsimp; omega⟩
    simp [hmod]
  exact (hasSum_subtype_iff_of_support_subset (s := Set.range (fun k : ℕ ↦ 2 * k + 1))
    (fun j hj ↦ by by_contra hnot; exact hj (hsupp j hnot))).mp
      ((Equiv.ofInjective (fun k : ℕ ↦ 2 * k + 1) hinj).hasSum_iff.mp hcomp)

private lemma hasSum_arcsinSeriesCoeff_mul_pow {y : ℝ} (hy : |y| < 1) :
    HasSum (fun j : ℕ ↦ arcsinSeriesCoeff j * y ^ j) ((2 / Real.pi) * Real.arcsin y) := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by dsimp at h; omega
  have hcomp : HasSum (((fun j ↦ arcsinSeriesCoeff j * y ^ j) ∘ Subtype.val) ∘
      Equiv.ofInjective (fun k : ℕ ↦ 2 * k + 1) hinj)
      ((2 / Real.pi) * Real.arcsin y) := by
    have heq : (((fun j ↦ arcsinSeriesCoeff j * y ^ j) ∘ Subtype.val) ∘
        Equiv.ofInjective (fun k : ℕ ↦ 2 * k + 1) hinj) =
        fun k ↦ arcsinScaledCoeff k * y ^ (2 * k + 1) := by
      ext k
      simp [arcsinSeriesCoeff, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    rw [heq]
    exact hasSum_two_div_pi_mul_arcsin hy
  have hsupp : ∀ j ∉ Set.range (fun k : ℕ ↦ 2 * k + 1), arcsinSeriesCoeff j * y ^ j = 0 := by
    intro j hj
    unfold arcsinSeriesCoeff
    have hmod : j % 2 ≠ 1 := fun h1 ↦ hj ⟨j / 2, by dsimp; omega⟩
    simp [hmod]
  exact (hasSum_subtype_iff_of_support_subset (s := Set.range (fun k : ℕ ↦ 2 * k + 1))
    (fun j hj ↦ by by_contra hnot; exact hj (hsupp j hnot))).mp
      ((Equiv.ofInjective (fun k : ℕ ↦ 2 * k + 1) hinj).hasSum_iff.mp hcomp)

private lemma arcsinPowCoeff_nonneg (l j : ℕ) : 0 ≤ arcsinPowCoeff l j := by
  induction l generalizing j with
  | zero =>
    cases j with
    | zero => exact zero_le_one
    | succ _ => exact le_rfl
  | succ l ih =>
    simp only [arcsinPowCoeff]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih k) (arcsinSeriesCoeff_nonneg _)

private lemma summable_arcsinPowCoeff_and_le_one (l : ℕ) :
    Summable (arcsinPowCoeff l) ∧ (∑' j : ℕ, arcsinPowCoeff l j) ≤ 1 := by
  induction l with
  | zero =>
    have h0 : HasSum (arcsinPowCoeff 0) 1 := by
      refine hasSum_single 0 fun j hj ↦ ?_
      cases j with
      | zero => exact (hj rfl).elim
      | succ _ => rfl
    exact ⟨h0.summable, le_of_eq h0.tsum_eq⟩
  | succ l ih =>
    have hnorm1 : Summable (fun k ↦ ‖arcsinPowCoeff l k‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (arcsinPowCoeff_nonneg l _)] using ih.1
    have hnorm2 : Summable (fun k ↦ ‖arcsinSeriesCoeff k‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (arcsinSeriesCoeff_nonneg _)] using
        hasSum_arcsinSeriesCoeff.summable
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    have hsum : HasSum (arcsinPowCoeff (l + 1))
        ((∑' j, arcsinPowCoeff l j) * (∑' j, arcsinSeriesCoeff j)) := hprod
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq, hasSum_arcsinSeriesCoeff.tsum_eq]
    have h1 : 0 ≤ ∑' j, arcsinPowCoeff l j := tsum_nonneg (arcsinPowCoeff_nonneg l)
    have h2 : 0 ≤ ∑' k, arcsinScaledCoeff k :=
      tsum_nonneg (fun k ↦ le_of_lt (arcsinScaledCoeff_pos k))
    nlinarith [ih.2, tsum_arcsinScaledCoeff_le_one]

private lemma hasSum_arcsinPowCoeff_mul_pow (l : ℕ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun j : ℕ ↦ arcsinPowCoeff l j * y ^ j) (((2 / Real.pi) * Real.arcsin y) ^ l) := by
  induction l with
  | zero =>
    simp only [pow_zero]
    have h0 : HasSum (fun j : ℕ ↦ arcsinPowCoeff 0 j * y ^ j) (arcsinPowCoeff 0 0 * y ^ 0) :=
      hasSum_single 0 fun j hj ↦ by
        cases j with
        | zero => exact (hj rfl).elim
        | succ _ => simp [arcsinPowCoeff]
    simpa [arcsinPowCoeff] using h0
  | succ l ih =>
    have hnorm1 : Summable (fun j ↦ ‖arcsinPowCoeff l j * y ^ j‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (summable_arcsinPowCoeff_and_le_one l).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (arcsinPowCoeff_nonneg l j), abs_pow]
      have hpow : |y| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg y) (le_of_lt hy)
      nlinarith [arcsinPowCoeff_nonneg l j]
    have hnorm2 : Summable (fun j ↦ ‖arcsinSeriesCoeff j * y ^ j‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        hasSum_arcsinSeriesCoeff.summable
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (arcsinSeriesCoeff_nonneg j), abs_pow]
      have hpow : |y| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg y) (le_of_lt hy)
      nlinarith [arcsinSeriesCoeff_nonneg j]
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    rw [ih.tsum_eq, (hasSum_arcsinSeriesCoeff_mul_pow hy).tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun j ↦ ?_
    simp only [arcsinPowCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    symm
    calc arcsinPowCoeff l k * y ^ k * (arcsinSeriesCoeff (j - k) * y ^ (j - k))
        = arcsinPowCoeff l k * arcsinSeriesCoeff (j - k) * (y ^ k * y ^ (j - k)) := by ring
      _ = arcsinPowCoeff l k * arcsinSeriesCoeff (j - k) * y ^ j := by
            rw [← pow_add, Nat.add_sub_of_le hk_le]

/-! ### Part 2: Elementary cosine and Hoeffding tail bounds -/

private lemma cos_le_exp_neg_sq_div_two {δ : ℝ} (h0 : 0 ≤ δ) (hπ : δ ≤ Real.pi / 2) :
    Real.cos δ ≤ Real.exp (-(δ ^ 2 / 2)) := by
  let f : ℝ → ℝ := fun t ↦ Real.cos t * Real.exp (t ^ 2 / 2)
  have hderiv :
      ∀ t : ℝ, HasDerivAt f ((-Real.sin t + t * Real.cos t) * Real.exp (t ^ 2 / 2)) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      simpa [mul_comm] using hp.exp
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  have hnonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) (Real.pi / 2)), deriv f t ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
    have hsin_ge : t * Real.cos t ≤ Real.sin t := by
      let g : ℝ → ℝ := fun s ↦ Real.sin s - s * Real.cos s
      have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sin s) s := by
        intro s
        have h1 := Real.hasDerivAt_sin s
        have h2 := (hasDerivAt_id' s).mul (Real.hasDerivAt_cos s)
        refine (h1.sub h2).congr_deriv ?_
        ring
      have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
        rw [interior_Icc] at hs
        rw [(hg_deriv s).deriv]
        have hsin_nonneg : 0 ≤ Real.sin s :=
          Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hs.1) (by linarith [hs.2, ht.2])
        exact mul_nonneg (le_of_lt hs.1) hsin_nonneg
      have hg0 : g 0 ≤ g t :=
        hg_mono ⟨le_rfl, le_of_lt ht.1⟩ ⟨le_of_lt ht.1, le_rfl⟩ (le_of_lt ht.1)
      simp only [g, Real.sin_zero, zero_mul, sub_zero] at hg0
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
  have hanti : AntitoneOn f (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) hnonpos
  have hf_le : f δ ≤ f 0 := hanti ⟨le_rfl, le_trans h0 hπ⟩ ⟨h0, hπ⟩ h0
  simp only [f, Real.cos_zero, sq, zero_mul, zero_div, Real.exp_zero, mul_one] at hf_le
  have hexp_pos : 0 < Real.exp (δ ^ 2 / 2) := Real.exp_pos _
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hexp_pos]
  simpa [sq] using hf_le

private lemma hoeffding_binom_tail (j M : ℕ) (hj : 1 ≤ j) :
    (∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ (M : ℤ) < |2 * (r : ℤ) - (j : ℤ)|),
        (Nat.choose j r : ℝ) / (2 : ℝ) ^ j) ≤
      2 * Real.exp (-((M : ℝ) ^ 2 / (2 * (j : ℝ)))) := by
  set t : ℝ := (M : ℝ) / (j : ℝ)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have ht_nonneg : 0 ≤ t := by positivity
  have hmgf : ∀ s : ℝ,
      (∑ r ∈ Finset.range (j + 1),
        ((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) * Real.exp (s * (2 * (r : ℝ) - (j : ℝ)))) ≤
      Real.exp ((j : ℝ) * s ^ 2 / 2) := by
    intro s
    have hsum : (∑ r ∈ Finset.range (j + 1),
        ((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) * Real.exp (s * (2 * (r : ℝ) - (j : ℝ)))) =
        (Real.cosh s) ^ j := by
      rw [Real.cosh_eq, add_div, add_pow]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [div_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have h2j : (2 : ℝ) ^ r * (2 : ℝ) ^ (j - r) = (2 : ℝ) ^ j := by
        rw [← pow_add, Nat.add_sub_of_le hr_le]
      have hexp : Real.exp ((r : ℝ) * s) * Real.exp (((j - r : ℕ) : ℝ) * (-s)) =
          Real.exp (s * (2 * (r : ℝ) - (j : ℝ))) := by
        rw [← Real.exp_add, Nat.cast_sub hr_le]
        congr 1; ring
      calc ((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) * Real.exp (s * (2 * (r : ℝ) - (j : ℝ)))
          = ((Nat.choose j r : ℝ) / ((2 : ℝ) ^ r * (2 : ℝ) ^ (j - r))) *
              (Real.exp ((r : ℝ) * s) * Real.exp (((j - r : ℕ) : ℝ) * (-s))) := by
              rw [h2j, hexp]
        _ = (Real.exp ((r : ℝ) * s) / (2 : ℝ) ^ r) *
              (Real.exp (((j - r : ℕ) : ℝ) * (-s)) / (2 : ℝ) ^ (j - r)) *
              (Nat.choose j r : ℝ) := by ring
    rw [hsum]
    calc (Real.cosh s) ^ j ≤ (Real.exp (s ^ 2 / 2)) ^ j :=
          pow_le_pow_left₀ (le_of_lt (Real.cosh_pos s)) (Real.cosh_le_exp_half_sq s) j
      _ = Real.exp ((j : ℝ) * (s ^ 2 / 2)) := (Real.exp_nat_mul (s ^ 2 / 2) j).symm
      _ = Real.exp ((j : ℝ) * s ^ 2 / 2) := by congr 1; ring
  have hpoint : ∀ r ∈ (Finset.range (j + 1)).filter
      (fun r : ℕ ↦ (M : ℤ) < |2 * (r : ℤ) - (j : ℤ)|),
      (Nat.choose j r : ℝ) / (2 : ℝ) ^ j ≤
        Real.exp (-(t * (M : ℝ))) *
          (((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) *
            (Real.exp (t * (2 * (r : ℝ) - (j : ℝ))) +
              Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ))))) := by
    intro r hr
    have hgt : (M : ℤ) < |2 * (r : ℤ) - (j : ℤ)| := (Finset.mem_filter.mp hr).2
    have hgtR : (M : ℝ) ≤ |2 * (r : ℝ) - (j : ℝ)| := by exact_mod_cast le_of_lt hgt
    have hineq : Real.exp (t * (M : ℝ)) ≤
        Real.exp (t * (2 * (r : ℝ) - (j : ℝ))) + Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ))) := by
      rcases le_or_gt 0 (2 * (r : ℝ) - (j : ℝ)) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hgtR
        have h1 : Real.exp (t * (M : ℝ)) ≤ Real.exp (t * (2 * (r : ℝ) - (j : ℝ))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgtR ht_nonneg)
        linarith [Real.exp_pos ((-t) * (2 * (r : ℝ) - (j : ℝ)))]
      · rw [abs_of_neg hneg] at hgtR
        have h1 : Real.exp (t * (M : ℝ)) ≤ Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have : (-t) * (2 * (r : ℝ) - (j : ℝ)) = t * (-(2 * (r : ℝ) - (j : ℝ))) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hgtR ht_nonneg
        linarith [Real.exp_pos (t * (2 * (r : ℝ) - (j : ℝ)))]
    have h1 : 1 ≤ Real.exp (-(t * (M : ℝ))) *
        (Real.exp (t * (2 * (r : ℝ) - (j : ℝ))) + Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ)))) := by
      rw [Real.exp_neg]
      exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr (by simpa using hineq)
    have hcoeff : 0 ≤ (Nat.choose j r : ℝ) / (2 : ℝ) ^ j := by positivity
    calc (Nat.choose j r : ℝ) / (2 : ℝ) ^ j
        = ((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) * 1 := (mul_one _).symm
      _ ≤ ((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) *
            (Real.exp (-(t * (M : ℝ))) *
              (Real.exp (t * (2 * (r : ℝ) - (j : ℝ))) +
                Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ))))) :=
          mul_le_mul_of_nonneg_left h1 hcoeff
      _ = Real.exp (-(t * (M : ℝ))) *
            (((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) *
              (Real.exp (t * (2 * (r : ℝ) - (j : ℝ))) +
                Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ))))) := by ring
  calc (∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ (M : ℤ) < |2 * (r : ℤ) - (j : ℤ)|),
          (Nat.choose j r : ℝ) / (2 : ℝ) ^ j)
      ≤ ∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ (M : ℤ) < |2 * (r : ℤ) - (j : ℤ)|),
          Real.exp (-(t * (M : ℝ))) *
            (((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) *
              (Real.exp (t * (2 * (r : ℝ) - (j : ℝ))) +
                Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ))))) :=
        Finset.sum_le_sum hpoint
    _ ≤ ∑ r ∈ Finset.range (j + 1),
          Real.exp (-(t * (M : ℝ))) *
            (((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) *
              (Real.exp (t * (2 * (r : ℝ) - (j : ℝ))) +
                Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ))))) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ ↦ ?_
        have : 0 ≤ (Nat.choose j r : ℝ) / (2 : ℝ) ^ j := by positivity
        have : 0 ≤ Real.exp (-(t * (M : ℝ))) := le_of_lt (Real.exp_pos _)
        have : 0 ≤ Real.exp (t * (2 * (r : ℝ) - (j : ℝ))) +
            Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ))) := by positivity
        positivity
    _ = Real.exp (-(t * (M : ℝ))) *
          ((∑ r ∈ Finset.range (j + 1),
              ((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) * Real.exp (t * (2 * (r : ℝ) - (j : ℝ)))) +
            (∑ r ∈ Finset.range (j + 1),
              ((Nat.choose j r : ℝ) / (2 : ℝ) ^ j) *
                Real.exp ((-t) * (2 * (r : ℝ) - (j : ℝ))))) := by
        rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ Real.exp (-(t * (M : ℝ))) *
          (Real.exp ((j : ℝ) * t ^ 2 / 2) + Real.exp ((j : ℝ) * (-t) ^ 2 / 2)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hmgf t) (hmgf (-t)))
          (le_of_lt (Real.exp_pos _))
    _ = 2 * Real.exp (-(t * (M : ℝ)) + (j : ℝ) * t ^ 2 / 2) := by
        rw [neg_sq, ← two_mul, ← mul_assoc, mul_comm (Real.exp (-(t * (M : ℝ)))) 2, mul_assoc,
          ← Real.exp_add]
    _ = 2 * Real.exp (-((M : ℝ) ^ 2 / (2 * (j : ℝ)))) := by
        congr 2
        dsimp only [t]
        field_simp [ne_of_gt hj_pos]
        ring

private lemma sin_pow_eq_fourier (j : ℕ) (x : ℝ) :
    ((Real.sin x : ℂ) ^ j) =
      ∑ r ∈ Finset.range (j + 1),
        (((Nat.choose j r : ℂ) * (-1 : ℂ) ^ (j - r)) / (2 * Complex.I) ^ j) *
          Complex.exp (Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
  have hsin : (Real.sin x : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) + (-Complex.exp (-(Complex.I * (x : ℂ))))) /
        (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hpos : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := mul_comm _ _
    have hneg : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
    rw [hpos, hneg]
    field_simp [Complex.I_ne_zero]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Complex.exp (-(Complex.I * ↑x)) - Complex.exp (Complex.I * ↑x)) * hI2
  rw [hsin, div_pow, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp : Complex.exp ((r : ℂ) * (Complex.I * (x : ℂ))) *
      Complex.exp (((j - r : ℕ) : ℂ) * -(Complex.I * (x : ℂ))) =
      Complex.exp (Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add, Nat.cast_sub hr_le]
    congr 1; push_cast; ring
  calc Complex.exp ((r : ℂ) * (Complex.I * (x : ℂ))) *
          ((-1 : ℂ) ^ (j - r) * Complex.exp (((j - r : ℕ) : ℂ) * -(Complex.I * (x : ℂ)))) *
          (Nat.choose j r : ℂ) / (2 * Complex.I) ^ j
      = (((Nat.choose j r : ℂ) * (-1 : ℂ) ^ (j - r)) / (2 * Complex.I) ^ j) *
          (Complex.exp ((r : ℂ) * (Complex.I * (x : ℂ))) *
            Complex.exp (((j - r : ℕ) : ℂ) * -(Complex.I * (x : ℂ)))) := by ring
    _ = (((Nat.choose j r : ℂ) * (-1 : ℂ) ^ (j - r)) / (2 * Complex.I) ^ j) *
          Complex.exp (Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by rw [hexp]

/-! ### Part 3: Lemma 3 (`tayfou`, `main.tex:306-315`) and sub-normalization (Eq. `eq:sub_norm`) -/

/-- Exact truncation order
$q = \max\left(\left\lceil\frac{2\pi}{\delta}\ln\left(\frac{4\|d\|_1}{\varepsilon}\right)
\right\rceil, 0\right)$ from Lemma 3 (`tayfou`, `main.tex:313`). -/
noncomputable def boundedFourierOrder (δ ε dNorm : ℝ) : ℕ :=
  Nat.ceil ((2 * Real.pi / δ) * Real.log (4 * dNorm / ε))

/-- **Lemma 3** (`tayfou`, `main.tex:306-315`; Lemma 37 of van Apeldoorn et al. 2020):
Let $\delta \in (0, \pi/2)$, $\varepsilon \in (0, 1)$, and $g : \mathbb{R} \to \mathbb{C}$ satisfy
$\left|g(x) - \sum_{l=0}^{L} d_l \left(\frac{2}{\pi}x\right)^l\right| \le \varepsilon/4$
for all $x \in [-\frac{\pi}{2} + \delta, \frac{\pi}{2} - \delta]$.
Then with $q = \max\left[\left\lceil\frac{2\pi}{\delta}\ln\left(\frac{4\|d\|_1}{\varepsilon}
\right)\right\rceil, 0\right]$, there exist Fourier coefficients $c_m$ ($|m| \le \lfloor q/2
\rfloor$) such that
$$\left|g(x) - \sum_{m=-\lfloor q/2 \rfloor}^{\lfloor q/2 \rfloor} c_m e^{imx}\right|
  \le \varepsilon$$
for all $x \in [-\frac{\pi}{2} + \delta, \frac{\pi}{2} - \delta]$, and
$\sum_{m=-\lfloor q/2 \rfloor}^{\lfloor q/2 \rfloor} |c_m| \le \|d\|_1$. -/
theorem boundedError_fourier_series {δ ε : ℝ} (hδ0 : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hε0 : 0 < ε) (_hε1 : ε < 1) {L : ℕ} (d : Fin (L + 1) → ℂ) (g : ℝ → ℂ)
    (happrox : ∀ x ∈ Set.Icc (-(Real.pi / 2) + δ) (Real.pi / 2 - δ),
      ‖g x - ∑ l : Fin (L + 1), d l * (((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ))‖ ≤ ε / 4) :
    let dNorm : ℝ := ∑ l : Fin (L + 1), ‖d l‖
    let q : ℕ := boundedFourierOrder δ ε dNorm
    ∃ c : ℤ → ℂ,
      (∀ x ∈ Set.Icc (-(Real.pi / 2) + δ) (Real.pi / 2 - δ),
        ‖g x - fourierSeries (q / 2) c x‖ ≤ ε) ∧
      (∑ m ∈ Finset.Icc (-((q / 2 : ℕ) : ℤ)) ((q / 2 : ℕ) : ℤ), ‖c m‖) ≤ dNorm := by
  intro dNorm q
  have hdNorm_nonneg : 0 ≤ dNorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set A : ℝ := 4 * dNorm / ε
  by_cases hA : A ≤ 3
  · refine ⟨0, fun x hx ↦ ?_, by simp [hdNorm_nonneg]⟩
    have hfour0 : fourierSeries (q / 2) 0 x = 0 := by
      rw [fourierSeries_eq]
      simp
    rw [hfour0, sub_zero]
    have hx_abs : |x| ≤ Real.pi / 2 - δ := by
      rw [abs_le]
      exact ⟨by linarith [hx.1], hx.2⟩
    have hscaled : |2 / Real.pi * x| ≤ 1 := by
      rw [abs_mul, abs_of_pos (div_pos (by norm_num) Real.pi_pos)]
      have h1 : 2 / Real.pi * |x| ≤ 2 / Real.pi * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [ne_of_gt Real.pi_pos]
      linarith
    have hpoly : ‖∑ l : Fin (L + 1), d l * (((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ))‖ ≤ dNorm := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hpow : |2 / Real.pi * x| ^ (l : ℕ) ≤ 1 := pow_le_one₀ (abs_nonneg _) hscaled
      nlinarith [norm_nonneg (d l)]
    have hd_le : dNorm ≤ 3 * ε / 4 := by
      have hmul : 4 * dNorm ≤ 3 * ε := (div_le_iff₀ hε0).mp hA
      linarith
    have htri := norm_sub_le_norm_sub_add_norm_sub (g x)
      (∑ l : Fin (L + 1), d l * (((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ))) 0
    simp only [sub_zero] at htri
    linarith [happrox x hx]
  · push Not at hA
    have hdNorm_pos : 0 < dNorm := by
      have : 3 * ε < 4 * dNorm := (lt_div_iff₀ hε0).mp hA
      linarith
    have hA_pos : 0 < A := by positivity
    set u : ℝ := Real.log A
    have hu_gt_one : 1 < u := by
      have he : Real.exp 1 < A := lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) hA
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) he
    have hu_pos : 0 < u := by linarith
    set M : ℕ := q / 2
    set J : ℕ := Nat.floor ((2 / δ ^ 2) * u)
    have hR_le_q : (2 * Real.pi / δ) * u ≤ (q : ℝ) := Nat.le_ceil _
    have hq_le_2M1 : (q : ℝ) ≤ 2 * (M : ℝ) + 1 := by
      have : q ≤ 2 * M + 1 := by omega
      exact_mod_cast this
    have hM_gt : 2 * u / δ < (M : ℝ) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hmul : 2 * u + δ / 2 < Real.pi * u := by nlinarith
      have hdiv : (2 * u + δ / 2) / δ < (Real.pi * u) / δ := div_lt_div_of_pos_right hmul hδ0
      have h1 : (2 * u + δ / 2) / δ = 2 * u / δ + 1 / 2 := by field_simp [ne_of_gt hδ0]
      have h2 : (Real.pi * u) / δ = ((2 * Real.pi / δ) * u) / 2 := by field_simp [ne_of_gt hδ0]
      linarith
    have hcos_nonneg : 0 ≤ Real.cos δ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], le_of_lt hδπ⟩
    have hcos_lt_one : Real.cos δ < 1 := by
      have hle := cos_le_exp_neg_sq_div_two (le_of_lt hδ0) (le_of_lt hδπ)
      have hneg : -(δ ^ 2 / 2) < 0 := by nlinarith
      exact lt_of_le_of_lt hle (Real.exp_lt_one_iff.mpr hneg)
    have htail1_strict : (Real.cos δ) ^ (J + 1) < ε / (4 * dNorm) := by
      have hJ_gt : (2 / δ ^ 2) * u < ((J + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have hexp_lt : -(u) > -(((J + 1 : ℕ) : ℝ) * (δ ^ 2 / 2)) := by
        have hmul := mul_lt_mul_of_pos_right hJ_gt (show 0 < δ ^ 2 / 2 by positivity)
        have hsimp : (2 / δ ^ 2) * u * (δ ^ 2 / 2) = u := by field_simp [ne_of_gt hδ0]
        linarith
      calc (Real.cos δ) ^ (J + 1)
          ≤ (Real.exp (-(δ ^ 2 / 2))) ^ (J + 1) :=
            pow_le_pow_left₀ hcos_nonneg
              (cos_le_exp_neg_sq_div_two (le_of_lt hδ0) (le_of_lt hδπ)) (J + 1)
        _ = Real.exp (((J + 1 : ℕ) : ℝ) * (-(δ ^ 2 / 2))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(((J + 1 : ℕ) : ℝ) * (δ ^ 2 / 2))) := by congr 1; ring
        _ < Real.exp (-u) := Real.exp_lt_exp.mpr hexp_lt
        _ = A⁻¹ := by rw [Real.exp_neg, Real.exp_log hA_pos]
        _ = ε / (4 * dNorm) := by simp [A, inv_div]
    let sCoeff : ℕ → ℤ → ℂ := fun j m ↦
      ∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) = m),
        ((Nat.choose j r : ℂ) * (-1 : ℂ) ^ (j - r)) / (2 * Complex.I) ^ j
    let c : ℤ → ℂ := fun m ↦
      ∑ l : Fin (L + 1), d l *
        (∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) * sCoeff j m)
    have hsCoeff_l1 : ∀ j : ℕ,
        (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖sCoeff j m‖) ≤ 1 := by
      intro j
      have hterm : ∀ m : ℤ,
          ‖sCoeff j m‖ ≤
            ∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) = m),
              (Nat.choose j r : ℝ) / (2 : ℝ) ^ j := by
        intro m
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [norm_div, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast,
          norm_neg, norm_one, one_pow, mul_one, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have hsum_le : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖sCoeff j m‖) ≤
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) = m),
              (Nat.choose j r : ℝ) / (2 : ℝ) ^ j :=
        Finset.sum_le_sum fun m _ ↦ hterm m
      have hfiber : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) = m),
              (Nat.choose j r : ℝ) / (2 : ℝ) ^ j) =
          ∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) ∈
              Finset.Icc (-(M : ℤ)) (M : ℤ)),
            (Nat.choose j r : ℝ) / (2 : ℝ) ^ j := by
        symm
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := (Finset.range (j + 1)).filter
            (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)))
          (t := Finset.Icc (-(M : ℤ)) (M : ℤ))
          (g := fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ))
          (fun r hr ↦ (Finset.mem_filter.mp hr).2)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        congr 1
        ext r
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hr, _⟩, heq⟩ ↦ ⟨hr, heq⟩, fun ⟨hr, heq⟩ ↦ ⟨⟨hr, heq ▸ hm⟩, heq⟩⟩
      have hsub : (∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) ∈
              Finset.Icc (-(M : ℤ)) (M : ℤ)),
            (Nat.choose j r : ℝ) / (2 : ℝ) ^ j) ≤
          ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) / (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      have htot : (∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) / (2 : ℝ) ^ j) = 1 := by
        rw [← Finset.sum_div]
        have hnat : (∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ)) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hnat, div_self (by positivity)]
      linarith
    have hsin_trunc : ∀ j ∈ Finset.range (J + 1), ∀ x : ℝ,
        ‖((Real.sin x : ℂ) ^ j) -
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            sCoeff j m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))‖ ≤
          ε / (2 * dNorm) := by
      intro j hj x
      have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hinner : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            sCoeff j m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
          ∑ r ∈ (Finset.range (j + 1)).filter
              (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)),
            (((Nat.choose j r : ℂ) * (-1 : ℂ) ^ (j - r)) / (2 * Complex.I) ^ j) *
              Complex.exp (Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
        symm
        rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range (j + 1)).filter
            (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)))
            (t := Finset.Icc (-(M : ℤ)) (M : ℤ))
            (g := fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ))
            (fun r hr ↦ (Finset.mem_filter.mp hr).2)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [sCoeff, Finset.sum_mul]
        have hfilt : ((Finset.range (j + 1)).filter
              (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ))).filter
              (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) = m) =
            (Finset.range (j + 1)).filter (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) = m) := by
          ext r
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨hr, _⟩, heq⟩ ↦ ⟨hr, heq⟩, fun ⟨hr, heq⟩ ↦ ⟨⟨hr, heq ▸ hm⟩, heq⟩⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [(Finset.mem_filter.mp hr).2]
      rw [sin_pow_eq_fourier j x, hinner]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1))
        (fun r : ℕ ↦ 2 * (r : ℤ) - (j : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ))
        (fun r : ℕ ↦ (((Nat.choose j r : ℂ) * (-1 : ℂ) ^ (j - r)) / (2 * Complex.I) ^ j) *
          Complex.exp (Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (x : ℂ)))).symm
      rw [hsplit, add_sub_cancel_left]
      have hfilt_eq : (Finset.range (j + 1)).filter
            (fun r : ℕ ↦ ¬(2 * (r : ℤ) - (j : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ))) =
          (Finset.range (j + 1)).filter (fun r : ℕ ↦ (M : ℤ) < |2 * (r : ℤ) - (j : ℤ)|) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc, ← abs_le, not_le]
      rw [hfilt_eq]
      have hnorm_sum :
          ‖∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ (M : ℤ) < |2 * (r : ℤ) - (j : ℤ)|),
            (((Nat.choose j r : ℂ) * (-1 : ℂ) ^ (j - r)) / (2 * Complex.I) ^ j) *
              Complex.exp (Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (x : ℂ))‖ ≤
          ∑ r ∈ (Finset.range (j + 1)).filter (fun r : ℕ ↦ (M : ℤ) < |2 * (r : ℤ) - (j : ℤ)|),
            (Nat.choose j r : ℝ) / (2 : ℝ) ^ j := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast,
          norm_neg, norm_one, one_pow, mul_one, Complex.norm_ofNat, Complex.norm_I, mul_one,
          show Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (x : ℂ) =
              ((((2 * (r : ℤ) - (j : ℤ) : ℤ) * x : ℝ) : ℂ) * Complex.I) by
            rw [Complex.ofReal_mul, Complex.ofReal_intCast]; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine hnorm_sum.trans ?_
      by_cases hj0 : j = 0
      · subst hj0
        have hempty : (Finset.range (0 + 1)).filter
            (fun r : ℕ ↦ (M : ℤ) < |2 * (r : ℤ) - ((0 : ℕ) : ℤ)|) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
          intro hr
          have hr0 : r = 0 := by omega
          subst hr0
          simp only [Nat.cast_zero, mul_zero, sub_zero, abs_zero, not_lt]
          exact Nat.cast_nonneg M
        rw [hempty, Finset.sum_empty]
        positivity
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        refine (hoeffding_binom_tail j M hj1).trans ?_
        have hj_le_J : (j : ℝ) ≤ (2 / δ ^ 2) * u := by
          have hJ_le : (J : ℝ) ≤ (2 / δ ^ 2) * u := Nat.floor_le (by positivity)
          exact le_trans (by exact_mod_cast hj_le) hJ_le
        have hM2 : (2 * u / δ) ^ 2 < (M : ℝ) ^ 2 := by
          have hpos : 0 < 2 * u / δ := by positivity
          nlinarith
        have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
        have hexp_ge : u < (M : ℝ) ^ 2 / (2 * (j : ℝ)) := by
          rw [lt_div_iff₀ h2j_pos]
          have h1 : u * (2 * (j : ℝ)) ≤ u * (2 * ((2 / δ ^ 2) * u)) := by nlinarith
          have h2 : u * (2 * ((2 / δ ^ 2) * u)) = (2 * u / δ) ^ 2 := by
            field_simp [ne_of_gt hδ0]
          linarith
        have hbound : Real.exp (-((M : ℝ) ^ 2 / (2 * (j : ℝ)))) ≤ Real.exp (-u) :=
          Real.exp_le_exp.mpr (by linarith)
        have hexp_u : Real.exp (-u) = ε / (4 * dNorm) := by
          rw [Real.exp_neg, Real.exp_log hA_pos]
          simp [A, inv_div]
        have h24 : 2 * (ε / (4 * dNorm)) = ε / (2 * dNorm) := by
          field_simp [ne_of_gt hdNorm_pos]; ring
        linarith only [hbound, hexp_u, h24]
    refine ⟨c, fun x hx ↦ ?_, ?_⟩
    · have hx_lo : -(Real.pi / 2) ≤ x := by linarith [hx.1]
      have hx_hi : x ≤ Real.pi / 2 := by linarith [hx.2]
      have hsin_abs : |Real.sin x| ≤ Real.cos δ := by
        rw [abs_le]
        have hx_abs : |x| ≤ Real.pi / 2 - δ := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        have hsin_le : Real.sin |x| ≤ Real.sin (Real.pi / 2 - δ) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [abs_nonneg x, Real.pi_pos]) (by linarith) hx_abs
        rw [Real.sin_pi_div_two_sub] at hsin_le
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hsin_le
          exact ⟨by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])],
            hsin_le⟩
        · rw [abs_of_neg hx0, Real.sin_neg] at hsin_le
          have hsn : Real.sin x ≤ 0 := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt (neg_pos.mpr hx0))
              (by linarith [Real.pi_pos])
            rw [Real.sin_neg] at this; linarith
          exact ⟨by linarith, by linarith⟩
      have hsin_lt_one : |Real.sin x| < 1 := lt_of_le_of_lt hsin_abs hcos_lt_one
      have harc_eq : (2 / Real.pi) * Real.arcsin (Real.sin x) = 2 / Real.pi * x := by
        rw [Real.arcsin_sin hx_lo hx_hi]
      have hpow_err : ∀ l : Fin (L + 1),
          ‖(((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ)) -
            ∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) * ((Real.sin x : ℂ) ^ j)‖ ≤
            (Real.cos δ) ^ (J + 1) := by
        intro l
        have hhsR := hasSum_arcsinPowCoeff_mul_pow (l : ℕ) hsin_lt_one
        rw [harc_eq] at hhsR
        have hhs_tail : HasSum (fun j : ℕ ↦ arcsinPowCoeff l (j + (J + 1)) *
            Real.sin x ^ (j + (J + 1)))
            ((2 / Real.pi * x) ^ (l : ℕ) -
              ∑ j ∈ Finset.range (J + 1), arcsinPowCoeff l j * Real.sin x ^ j) :=
          (hasSum_nat_add_iff' (J + 1)).mpr hhsR
        have hcast : (((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ)) -
            ∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) * ((Real.sin x : ℂ) ^ j) =
            ((((2 / Real.pi * x) ^ (l : ℕ) -
              ∑ j ∈ Finset.range (J + 1), arcsinPowCoeff l j * Real.sin x ^ j : ℝ) : ℂ)) := by
          push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, ← hhs_tail.tsum_eq]
        have hnorm_tail_summ : Summable (fun j : ℕ ↦
            arcsinPowCoeff l (j + (J + 1)) * (Real.cos δ) ^ (J + 1)) :=
          ((summable_arcsinPowCoeff_and_le_one l).1.comp_injective
            (add_left_injective (J + 1))).mul_right _
        have hbound_j : ∀ j : ℕ, ‖arcsinPowCoeff l (j + (J + 1)) * Real.sin x ^ (j + (J + 1))‖ ≤
            arcsinPowCoeff l (j + (J + 1)) * (Real.cos δ) ^ (J + 1) := by
          intro j
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (arcsinPowCoeff_nonneg l _), abs_pow]
          have h1 : |Real.sin x| ^ (j + (J + 1)) ≤ (Real.cos δ) ^ (j + (J + 1)) :=
            pow_le_pow_left₀ (abs_nonneg _) hsin_abs _
          have h2 : (Real.cos δ) ^ (j + (J + 1)) ≤ (Real.cos δ) ^ (J + 1) := by
            rw [pow_add]
            have hcj : (Real.cos δ) ^ j ≤ 1 := pow_le_one₀ hcos_nonneg (le_of_lt hcos_lt_one)
            nlinarith [pow_nonneg hcos_nonneg (J + 1)]
          exact mul_le_mul_of_nonneg_left (h1.trans h2) (arcsinPowCoeff_nonneg l _)
        have htsum_norm : |∑' j : ℕ, arcsinPowCoeff l (j + (J + 1)) * Real.sin x ^ (j + (J + 1))| ≤
            ∑' j : ℕ, arcsinPowCoeff l (j + (J + 1)) * (Real.cos δ) ^ (J + 1) := by
          have hle1 : ‖∑' j : ℕ, arcsinPowCoeff l (j + (J + 1)) * Real.sin x ^ (j + (J + 1))‖ ≤
              ∑' j : ℕ, ‖arcsinPowCoeff l (j + (J + 1)) * Real.sin x ^ (j + (J + 1))‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_j
              hnorm_tail_summ)
          rw [Real.norm_eq_abs] at hle1
          exact hle1.trans (Summable.tsum_le_tsum hbound_j
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_j hnorm_tail_summ)
            hnorm_tail_summ)
        refine htsum_norm.trans ?_
        rw [tsum_mul_right]
        have htail_le_one : (∑' j : ℕ, arcsinPowCoeff l (j + (J + 1))) ≤ 1 := by
          have h1 := (summable_arcsinPowCoeff_and_le_one l).1
          have h2 := (summable_arcsinPowCoeff_and_le_one l).2
          have hsplit := h1.sum_add_tsum_nat_add (J + 1)
          have hpart_nn : 0 ≤ ∑ j ∈ Finset.range (J + 1), arcsinPowCoeff l j :=
            Finset.sum_nonneg fun _ _ ↦ arcsinPowCoeff_nonneg l _
          linarith
        nlinarith [pow_nonneg hcos_nonneg (J + 1)]
      have hfour_eq : fourierSeries M c x =
          ∑ l : Fin (L + 1), d l *
            (∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) *
              (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                sCoeff j m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) := by
        rw [fourierSeries_eq]
        simp only [c, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      set P1 : ℂ := ∑ l : Fin (L + 1), d l * (((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ))
      set P2 : ℂ := ∑ l : Fin (L + 1), d l *
        (∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) * ((Real.sin x : ℂ) ^ j))
      have herr1 : ‖g x - P1‖ ≤ ε / 4 := happrox x hx
      have herr2 : ‖P1 - P2‖ ≤ ε / 4 := by
        have hdiff : P1 - P2 = ∑ l : Fin (L + 1), d l *
            ((((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ)) -
              ∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) * ((Real.sin x : ℂ) ^ j)) := by
          simp only [P1, P2, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [hdiff]
        have h1 : ‖∑ l : Fin (L + 1), d l *
              ((((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ)) -
                ∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) * ((Real.sin x : ℂ) ^ j))‖ ≤
            ∑ l : Fin (L + 1), ‖d l‖ * (Real.cos δ) ^ (J + 1) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hpow_err l) (norm_nonneg _)
        rw [← Finset.sum_mul] at h1
        have h2 : dNorm * (Real.cos δ) ^ (J + 1) ≤ dNorm * (ε / (4 * dNorm)) :=
          mul_le_mul_of_nonneg_left (le_of_lt htail1_strict) hdNorm_nonneg
        have h3 : dNorm * (ε / (4 * dNorm)) = ε / 4 := by field_simp [ne_of_gt hdNorm_pos]
        linarith
      have herr3 : ‖P2 - fourierSeries M c x‖ ≤ ε / 2 := by
        have hdiff : P2 - fourierSeries M c x = ∑ l : Fin (L + 1), d l *
            (∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) *
              (((Real.sin x : ℂ) ^ j) -
                ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                  sCoeff j m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) := by
          rw [hfour_eq]
          simp only [P2, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [hdiff]
        have h1 : ‖∑ l : Fin (L + 1), d l *
              (∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) *
                (((Real.sin x : ℂ) ^ j) -
                  ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                    sCoeff j m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))))‖ ≤
            ∑ l : Fin (L + 1), ‖d l‖ * (ε / (2 * dNorm)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hinner : ‖∑ j ∈ Finset.range (J + 1), (arcsinPowCoeff l j : ℂ) *
                (((Real.sin x : ℂ) ^ j) -
                  ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                    sCoeff j m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))‖ ≤
              ∑ j ∈ Finset.range (J + 1), arcsinPowCoeff l j * (ε / (2 * dNorm)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (arcsinPowCoeff_nonneg l j)]
            exact mul_le_mul_of_nonneg_left (hsin_trunc j hj x) (arcsinPowCoeff_nonneg l j)
          rw [← Finset.sum_mul] at hinner
          have hsum_le_one : (∑ j ∈ Finset.range (J + 1), arcsinPowCoeff l j) ≤ 1 := by
            have h1 := (summable_arcsinPowCoeff_and_le_one l).1
            have h2 := (summable_arcsinPowCoeff_and_le_one l).2
            exact (h1.sum_le_tsum (Finset.range (J + 1)) fun _ _ ↦
              arcsinPowCoeff_nonneg l _).trans h2
          have hpos_eps : (0 : ℝ) < ε / (2 * dNorm) := by positivity
          exact hinner.trans (by nlinarith [hsum_le_one, hpos_eps])
        rw [← Finset.sum_mul] at h1
        have h2 : dNorm * (ε / (2 * dNorm)) = ε / 2 := by field_simp [ne_of_gt hdNorm_pos]
        linarith
      have htri1 := norm_sub_le_norm_sub_add_norm_sub (g x) P1 (fourierSeries M c x)
      have htri2 := norm_sub_le_norm_sub_add_norm_sub P1 P2 (fourierSeries M c x)
      linarith
    · have hterm : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ‖c m‖ ≤ ∑ l : Fin (L + 1), ‖d l‖ *
            (∑ j ∈ Finset.range (J + 1), arcsinPowCoeff l j * ‖sCoeff j m‖) := by
        intro m _
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (arcsinPowCoeff_nonneg l j)]
      calc (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖c m‖)
          ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              ∑ l : Fin (L + 1), ‖d l‖ *
                (∑ j ∈ Finset.range (J + 1), arcsinPowCoeff l j * ‖sCoeff j m‖) :=
            Finset.sum_le_sum hterm
        _ = ∑ l : Fin (L + 1), ‖d l‖ *
              (∑ j ∈ Finset.range (J + 1), arcsinPowCoeff l j *
                (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖sCoeff j m‖)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum]
        _ ≤ ∑ l : Fin (L + 1), ‖d l‖ * (∑ j ∈ Finset.range (J + 1), arcsinPowCoeff l j * 1) := by
            refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hsCoeff_l1 j) (arcsinPowCoeff_nonneg l j)
        _ ≤ ∑ l : Fin (L + 1), ‖d l‖ * 1 := by
            refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            simp only [mul_one]
            exact ((summable_arcsinPowCoeff_and_le_one l).1.sum_le_tsum (Finset.range (J + 1))
              fun _ _ ↦ arcsinPowCoeff_nonneg l _).trans (summable_arcsinPowCoeff_and_le_one l).2
        _ = dNorm := by simp [dNorm]

/-- **Sub-normalization bound** (Eq. `eq:sub_norm`, `main.tex:327`) combined with Lemma 3 (`tayfou`)
and Theorem 2 (`operator_fourier_synthesis`): if $\tilde{f}_L(\lambda) = \sum_{l=0}^L a_l \lambda^l$
approximates $f(\lambda)$ within $\varepsilon / (4\alpha)$ on $[-1, 1]$ and
$\sum_{l=0}^L |a_l / (1 - 2\delta/\pi)^l| \le \alpha^{-1}$, then there exists a pulse sequence
$\boldsymbol{\Phi}$ implementing an $(\varepsilon, \alpha)$-block-encoding of $f[H]$ for every
Hermitian $H$ with $\|H\| \le 1$, using evolution time $t = \frac{\pi}{2} - \delta$ and
$q = 2 \lfloor q_{\mathrm{Lemma\,3}} / 2 \rfloor$ oracle queries. -/
theorem operator_boundedError_blockEncoding {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hnormH : ‖H‖ ≤ 1)
    {δ ε αSub : ℝ} (hδ0 : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα0 : 0 < αSub) (hα1 : αSub ≤ 1)
    {L : ℕ} (a : Fin (L + 1) → ℂ) (f : ℝ → ℂ)
    (htaylor : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ‖f lam - ∑ l : Fin (L + 1), a l * ((lam : ℂ) ^ (l : ℕ))‖ ≤ ε / (4 * αSub))
    (hsubnorm : (∑ l : Fin (L + 1), ‖a l‖ / (1 - 2 * δ / Real.pi) ^ (l : ℕ)) ≤ αSub⁻¹) :
    let t : ℝ := Real.pi / 2 - δ
    let d : Fin (L + 1) → ℂ := fun l ↦
      (αSub : ℂ) * a l / (((1 - 2 * δ / Real.pi : ℝ) : ℂ) ^ (l : ℕ))
    let q : ℕ := boundedFourierOrder δ ε (∑ l : Fin (L + 1), ‖d l‖)
    ∃ Φ : Fin (2 * (q / 2) + 1) → PulseParams,
      IsBlockEncodingAt (operatorQSPUnit H t (q / 2) Φ) 0 ε αSub (hermitianFunc hH f) := by
  intro t d q
  have ht_def : t = Real.pi / 2 - δ := rfl
  have ht_pos : 0 < t := by linarith [ht_def]
  have h1m_pos : 0 < 1 - 2 * δ / Real.pi := by
    have h1 : 2 * δ / Real.pi < 1 := by
      rw [div_lt_one Real.pi_pos]; linarith
    linarith
  have h1m_eq : 2 * t / Real.pi = 1 - 2 * δ / Real.pi := by
    rw [ht_def]; field_simp [ne_of_gt Real.pi_pos]
  let g : ℝ → ℂ := fun x ↦ (αSub : ℂ) * f (x / t)
  have hg_approx : ∀ x ∈ Set.Icc (-(Real.pi / 2) + δ) (Real.pi / 2 - δ),
      ‖g x - ∑ l : Fin (L + 1), d l * (((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ))‖ ≤ ε / 4 := by
    intro x hx
    have hlam_mem : x / t ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, le_div_iff₀ ht_pos, div_le_iff₀ ht_pos]
      exact ⟨by linarith [ht_def, hx.1], by linarith [ht_def, hx.2]⟩
    have hsum_eq : (∑ l : Fin (L + 1), d l * (((2 / Real.pi * x : ℝ) : ℂ) ^ (l : ℕ))) =
        (αSub : ℂ) * (∑ l : Fin (L + 1), a l * (((x / t : ℝ) : ℂ) ^ (l : ℕ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [d]
      have hratio : ((2 / Real.pi * x : ℝ) : ℂ) / ((1 - 2 * δ / Real.pi : ℝ) : ℂ) =
          ((x / t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_div]
        congr 1
        rw [← h1m_eq]
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt ht_pos]
      rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc, mul_div_assoc, ← div_pow, hratio]
    rw [hsum_eq]
    dsimp only [g]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0]
    have h1 := htaylor (x / t) hlam_mem
    have h2 : αSub * (ε / (4 * αSub)) = ε / 4 := by field_simp [ne_of_gt hα0]
    nlinarith
  obtain ⟨c, hcerr, hcl1⟩ := boundedError_fourier_series hδ0 hδπ hε0 hε1 d g hg_approx
  have hd_norm_le_one : (∑ l : Fin (L + 1), ‖d l‖) ≤ 1 := by
    have heq : (∑ l : Fin (L + 1), ‖d l‖) =
        αSub * (∑ l : Fin (L + 1), ‖a l‖ / (1 - 2 * δ / Real.pi) ^ (l : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [d]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα0, abs_of_pos h1m_pos]
      ring
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hsubnorm (le_of_lt hα0)
    rw [mul_inv_cancel₀ (ne_of_gt hα0)] at h1
    exact h1
  have hbound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖fourierSeries (q / 2) c x‖ ≤ 1 := by
    intro x _
    rw [fourierSeries_eq]
    have h1 : ‖∑ m ∈ Finset.Icc (-((q / 2 : ℕ) : ℤ)) ((q / 2 : ℕ) : ℤ),
          c m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))‖ ≤
        ∑ m ∈ Finset.Icc (-((q / 2 : ℕ) : ℤ)) ((q / 2 : ℕ) : ℤ), ‖c m‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul,
        show Complex.I * (m : ℂ) * (x : ℂ) = (((m * x : ℝ) : ℂ) * Complex.I) by
          rw [Complex.ofReal_mul, Complex.ofReal_intCast]; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact h1.trans (hcl1.trans hd_norm_le_one)
  refine operator_approx_blockEncoding hH hnormH (f := f) (g := g) (d := q / 2) (c := c)
    (t := t) (x₀ := t) (αSub := αSub) (ε₀ := ε) (ε₁ := 0) (ε := ε)
    rfl (le_of_lt ht_pos) (le_of_lt hα0) hα1 (le_of_lt hε0) (by linarith) hbound
    (fun x hx ↦ hcerr x ⟨by linarith [ht_def, hx.1], by linarith [ht_def, hx.2]⟩)
    (fun lam _ ↦ ?_)
  dsimp only [g]
  rw [mul_div_cancel_right₀ _ (ne_of_gt ht_pos), sub_self, norm_zero]

end Papers.arxiv_2206_02826
