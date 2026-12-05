module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Hutter, Thomas Allard, Helmut
   Bölcskei, "Metric entropy of causal, discrete-time LTI systems", arXiv:2211.15466,
   https://arxiv.org/abs/2211.15466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# One-Sided Z-Transform and Hardy Spaces $\mathcal{H}^2, \mathcal{H}^\infty$

This module formalizes the signal-processing and Hardy-space foundations of Section 2 and
Appendix B of Clemens Hutter, Thomas Allard, and Helmut Bölcskei,
*Metric entropy of causal, discrete-time LTI systems* (`arXiv:2211.15466`).

## Main declarations

* `Papers.«arxiv-2211.15466».causalConv`, `Papers.«arxiv-2211.15466».causalConvReal`: causal
  discrete-time convolution $(k * x)[t]$ for one-sided sequences indexed by $\mathbb{N}$.
* `Papers.«arxiv-2211.15466».zTransform`: one-sided $\mathcal{Z}$-transform
  $X(z) = \sum_{t=0}^{\infty} x[t] z^t$ on the open unit disk `Metric.ball (0 : ℂ) 1`.
* `Papers.«arxiv-2211.15466».SetOfTransferFunctions`,
  `Papers.«arxiv-2211.15466».hardyTwoNormSq`, `Papers.«arxiv-2211.15466».hardyTwoNorm`,
  `Papers.«arxiv-2211.15466».IsInHardyTwo`, `Papers.«arxiv-2211.15466».hardyInftyNorm`,
  `Papers.«arxiv-2211.15466».IsInHardyInfty`: Hardy norms and spaces $\mathcal{H}^2$ and
  $\mathcal{H}^\infty$.
* `Papers.«arxiv-2211.15466».hardyTwoNorm_zTransform_eq_norm_lp`: isometric identity
  $\|X\|_{\mathcal{H}^2} = \|x\|_{\ell^2}$ for one-sided $x \in \ell^2$.
* `Papers.«arxiv-2211.15466».hardyInftyNorm_sub_le_tsum_norm`,
  `Papers.«arxiv-2211.15466».ennreal_hardyInftyNorm_sub_le_tsum_norm`: $\ell^1$ upper bound
  $\|K - \widetilde{K}\|_{\mathcal{H}^\infty} \le \sum_{t=0}^{\infty} \|k[t] - \widetilde{k}[t]\|$
  (both finite-sum real form and unconditional $[0, \infty]$ form).

## Source correspondence

* `main.tex` (`arXiv:2211.15466`):
  - `\eqref{eq:sys_is_conv}`: `causalConv`, `causalConvReal`.
  - `\eqref{eq:z_def}`, `\eqref{eq:conv_is_multiplication}`: `zTransform`, `zTransform_causalConv`.
  - `\label{def:hardy}`: `SetOfTransferFunctions`, `hardyTwoNorm`, `IsInHardyTwo`,
    `hardyInftyNorm`, `IsInHardyInfty`.
  - `\label{lem:hard_diff_l1_bound}`: `hardyInftyNorm_sub_le_tsum_norm`,
    `ennreal_hardyInftyNorm_sub_le_tsum_norm`.
  - `\label{thm:z_isometry}`: `hardyTwoNorm_zTransform_eq_norm_lp`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_15466

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Causal Convolution and One-Sided Z-Transform -/

section ZTransform

/-- Causal discrete-time convolution $(k * x)[t] = \sum_{\tau=0}^{t} k[\tau] x[t - \tau]$
for one-sided signals indexed by $\mathbb{N}$. -/
def causalConv (k x : ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ τ ∈ Finset.range (t + 1), k τ * x (t - τ)

/-- Explicit formula for `causalConv`. -/
lemma causalConv_def (k x : ℕ → ℂ) (t : ℕ) :
    causalConv k x t = ∑ τ ∈ Finset.range (t + 1), k τ * x (t - τ) :=
  rfl

/-- Causal discrete-time convolution for real-valued one-sided signals. -/
def causalConvReal (k x : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ τ ∈ Finset.range (t + 1), k τ * x (t - τ)

/-- Explicit formula for `causalConvReal`. -/
lemma causalConvReal_def (k x : ℕ → ℝ) (t : ℕ) :
    causalConvReal k x t = ∑ τ ∈ Finset.range (t + 1), k τ * x (t - τ) :=
  rfl

@[simp, grind =]
lemma ofReal_causalConvReal (k x : ℕ → ℝ) (t : ℕ) :
    (causalConvReal k x t : ℂ) = causalConv (fun n ↦ (k n : ℂ)) (fun n ↦ (x n : ℂ)) t := by
  simp [causalConvReal_def, causalConv_def]

@[simp, grind =]
lemma causalConv_zero_left (x : ℕ → ℂ) (t : ℕ) : causalConv 0 x t = 0 := by
  simp [causalConv_def]

@[simp, grind =]
lemma causalConv_zero_right (k : ℕ → ℂ) (t : ℕ) : causalConv k 0 t = 0 := by
  simp [causalConv_def]

lemma causalConv_sub_left (k k' x : ℕ → ℂ) (t : ℕ) :
    causalConv (k - k') x t = causalConv k x t - causalConv k' x t := by
  simp only [causalConv_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma causalConv_add_right (k x y : ℕ → ℂ) (t : ℕ) :
    causalConv k (x + y) t = causalConv k x t + causalConv k y t := by
  simp only [causalConv_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma causalConv_smul_right (k x : ℕ → ℂ) (c : ℂ) (t : ℕ) :
    causalConv k (c • x) t = c * causalConv k x t := by
  simp only [causalConv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  ring

/-- Unit impulse sequence $\delta_0[t] = \mathbb{1}_{\{t = 0\}}$ on $\mathbb{N}$. -/
def deltaZero : ℕ → ℂ := fun t ↦ if t = 0 then 1 else 0

lemma deltaZero_apply (t : ℕ) : deltaZero t = if t = 0 then 1 else 0 := rfl

@[simp, grind =]
lemma deltaZero_zero : deltaZero 0 = 1 := rfl

@[simp, grind =]
lemma deltaZero_succ (t : ℕ) : deltaZero (t + 1) = 0 := rfl

lemma memℓp_deltaZero (p : ℝ≥0∞) : Memℓp deltaZero p := by
  refine Memℓp.of_exponent_ge (q := 0) ?_ bot_le
  refine memℓp_zero (Set.Finite.subset (Set.finite_singleton 0) fun t ht ↦ ?_)
  rw [Set.mem_ofPred_eq] at ht
  by_cases ht0 : t = 0
  · simp [ht0]
  · simp [deltaZero, ht0] at ht

@[simp, grind =]
lemma causalConv_deltaZero_right (k : ℕ → ℂ) (t : ℕ) :
    causalConv k deltaZero t = k t := by
  rw [causalConv_def, Finset.sum_eq_single t]
  · simp [deltaZero]
  · intro τ hτ hne
    have hlt : τ < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)) hne
    have hsub : t - τ ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [deltaZero, hsub]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) hnot

/-- One-sided $\mathcal{Z}$-transform $X(z) = \sum_{t=0}^{\infty} x[t] z^t$
for $z \in \mathbb{C}$. -/
def zTransform (x : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' t : ℕ, x t * z ^ t

/-- Explicit formula for `zTransform`. -/
lemma zTransform_def (x : ℕ → ℂ) (z : ℂ) :
    zTransform x z = ∑' t : ℕ, x t * z ^ t :=
  rfl

@[simp, grind =]
lemma zTransform_zero (z : ℂ) : zTransform 0 z = 0 := by
  simp [zTransform_def]

@[simp, grind =]
lemma zTransform_deltaZero (z : ℂ) : zTransform deltaZero z = 1 := by
  rw [zTransform_def, tsum_eq_single 0]
  · simp [deltaZero]
  · intro t ht
    cases t with
    | zero => exact absurd rfl ht
    | succ n => simp [deltaZero]

lemma summable_norm_mul_pow_of_memℓp_infty {x : ℕ → ℂ} (hx : Memℓp x ⊤) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun t : ℕ ↦ ‖x t * z ^ t‖ := by
  rw [mem_ball_zero_iff] at hz
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hx
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC ⟨t, rfl⟩) (pow_nonneg (norm_nonneg z) t)

lemma summable_mul_pow_of_memℓp_infty {x : ℕ → ℂ} (hx : Memℓp x ⊤) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun t : ℕ ↦ x t * z ^ t :=
  (summable_norm_mul_pow_of_memℓp_infty hx hz).of_norm

lemma zTransform_add {x y : ℕ → ℂ} (hx : Memℓp x ⊤) (hy : Memℓp y ⊤) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zTransform (x + y) z = zTransform x z + zTransform y z := by
  simp only [zTransform_def, Pi.add_apply, add_mul]
  exact (summable_mul_pow_of_memℓp_infty hx hz).tsum_add (summable_mul_pow_of_memℓp_infty hy hz)

lemma zTransform_sub {x y : ℕ → ℂ} (hx : Memℓp x ⊤) (hy : Memℓp y ⊤) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zTransform (x - y) z = zTransform x z - zTransform y z := by
  simp only [zTransform_def, Pi.sub_apply, sub_mul]
  exact (summable_mul_pow_of_memℓp_infty hx hz).tsum_sub (summable_mul_pow_of_memℓp_infty hy hz)

lemma zTransform_smul (c : ℂ) (x : ℕ → ℂ) (z : ℂ) :
    zTransform (c • x) z = c * zTransform x z := by
  simp only [zTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Convolution theorem for the one-sided $\mathcal{Z}$-transform
(`\eqref{eq:conv_is_multiplication}`): for $k, x \in \ell_\infty$ and $|z| < 1$,
$(\mathcal{Z}\{k * x\})(z) = K(z) X(z)$. -/
theorem zTransform_causalConv {k x : ℕ → ℂ} (hk : Memℓp k ⊤) (hx : Memℓp x ⊤) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zTransform (causalConv k x) z = zTransform k z * zTransform x z := by
  rw [zTransform_def, zTransform_def, zTransform_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_mul_pow_of_memℓp_infty hk hz)
      (summable_norm_mul_pow_of_memℓp_infty hx hz)]
  refine tsum_congr fun t ↦ ?_
  rw [causalConv_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hle : τ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
  calc k τ * x (t - τ) * z ^ t
      = k τ * x (t - τ) * z ^ (τ + (t - τ)) := by rw [Nat.add_sub_of_le hle]
    _ = (k τ * z ^ τ) * (x (t - τ) * z ^ (t - τ)) := by rw [pow_add]; ring

/-- Continuity of `zTransform x` on `Metric.ball (0 : ℂ) 1` for $x \in \ell_\infty$. -/
theorem continuousOn_zTransform {x : ℕ → ℂ} (hx : Memℓp x ⊤) :
    ContinuousOn (zTransform x) (Metric.ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rw [mem_ball_zero_iff] at hz₀
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hx
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC ⟨0, rfl⟩)
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hsum : Summable (fun t : ℕ ↦ C * r ^ t) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat (ε / 3) (by positivity)
  have htail : ∑' t : ℕ, C * r ^ (t + N) < ε / 3 := by
    have hsplit := hsum.sum_add_tsum_nat_add N
    have hdist : dist (∑ t ∈ Finset.range N, C * r ^ t) (∑' t : ℕ, C * r ^ t) < ε / 3 :=
      hN N le_rfl
    rw [Real.dist_eq, ← hsplit, abs_sub_comm,
      add_sub_cancel_left, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hdist
    exact hdist
  have hcontS : Continuous (fun z : ℂ ↦ ∑ t ∈ Finset.range N, x t * z ^ t) := by
    fun_prop
  obtain ⟨δ₁, hδ₁, hSδ⟩ := Metric.continuousAt_iff.mp hcontS.continuousAt (ε / 3) (by positivity)
  refine ⟨min δ₁ (r - ‖z₀‖), lt_min hδ₁ (by dsimp [r]; linarith), fun z hzball hdist ↦ ?_⟩
  have hz_r : ‖z‖ ≤ r := by
    have hdist' : ‖z - z₀‖ < min δ₁ (r - ‖z₀‖) := by simpa [dist_eq_norm] using hdist
    have h1 : ‖z - z₀‖ < r - ‖z₀‖ := lt_of_lt_of_le hdist' (min_le_right _ _)
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ r := by linarith
  have hz₀_r : ‖z₀‖ ≤ r := by dsimp [r]; linarith
  have hbound_rem : ∀ w : ℂ, ‖w‖ ≤ r → w ∈ Metric.ball (0 : ℂ) 1 →
      ‖zTransform x w - ∑ t ∈ Finset.range N, x t * w ^ t‖ ≤ ∑' t : ℕ, C * r ^ (t + N) := by
    intro w hwr hwball
    have hsw := summable_mul_pow_of_memℓp_infty hx hwball
    rw [zTransform_def, ← hsw.sum_add_tsum_nat_add N, add_sub_cancel_left]
    calc ‖∑' t : ℕ, x (t + N) * w ^ (t + N)‖
        ≤ ∑' t : ℕ, ‖x (t + N) * w ^ (t + N)‖ :=
          norm_tsum_le_tsum_norm ((summable_norm_mul_pow_of_memℓp_infty hx hwball).comp_injective
            (add_left_injective N))
      _ ≤ ∑' t : ℕ, C * r ^ (t + N) := by
          refine Summable.tsum_le_tsum (fun t ↦ ?_)
            ((summable_norm_mul_pow_of_memℓp_infty hx hwball).comp_injective
              (add_left_injective N))
            (hsum.comp_injective (add_left_injective N))
          rw [norm_mul, norm_pow]
          exact mul_le_mul (hC ⟨t + N, rfl⟩) (pow_le_pow_left₀ (norm_nonneg w) hwr _)
            (pow_nonneg (norm_nonneg w) _) hC0
  have h1 := hbound_rem z hz_r hzball
  have h2 := hbound_rem z₀ hz₀_r (mem_ball_zero_iff.mpr hz₀)
  have h3 : ‖(∑ t ∈ Finset.range N, x t * z ^ t) - ∑ t ∈ Finset.range N, x t * z₀ ^ t‖ <
      ε / 3 := by
    simpa [dist_eq_norm] using hSδ (lt_of_lt_of_le hdist (min_le_left _ _))
  set a₁ : ℂ := zTransform x z - ∑ t ∈ Finset.range N, x t * z ^ t
  set a₂ : ℂ := (∑ t ∈ Finset.range N, x t * z ^ t) - ∑ t ∈ Finset.range N, x t * z₀ ^ t
  set a₃ : ℂ := zTransform x z₀ - ∑ t ∈ Finset.range N, x t * z₀ ^ t
  have hsplit_eq : zTransform x z - zTransform x z₀ = a₁ + a₂ - a₃ := by
    dsimp [a₁, a₂, a₃]; abel_nf
  rw [dist_eq_norm, hsplit_eq]
  calc ‖a₁ + a₂ - a₃‖
      ≤ ‖a₁ + a₂‖ + ‖a₃‖ := norm_sub_le _ _
    _ ≤ (‖a₁‖ + ‖a₂‖) + ‖a₃‖ := add_le_add_left (norm_add_le _ _) _
    _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
    _ = ε := by ring

/-- Uniqueness of coefficients for the one-sided $\mathcal{Z}$-transform on
`Metric.ball (0 : ℂ) 1`. -/
theorem eq_of_zTransform_eqOn_ball {x y : ℕ → ℂ} (hx : Memℓp x ⊤) (hy : Memℓp y ⊤)
    (heq : EqOn (zTransform x) (zTransform y) (Metric.ball (0 : ℂ) 1)) :
    x = y := by
  have hd_mem : Memℓp (x - y) ⊤ := hx.sub hy
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hd_mem
  have hC0 : 0 ≤ C := (norm_nonneg ((x - y) 0)).trans (hC ⟨0, rfl⟩)
  have hd_zero : ∀ t : ℕ, (x - y) t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_contra hne
      have hpos : 0 < ‖(x - y) t‖ := norm_pos_iff.mpr hne
      set r : ℝ := min (1 / 2) (‖(x - y) t‖ / (2 * (C + 1)))
      have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
      have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hzball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
      have hz0 : zTransform (x - y) (r : ℂ) = 0 := by
        rw [zTransform_sub hx hy hzball, heq hzball, sub_self]
      have hsum := summable_mul_pow_of_memℓp_infty hd_mem hzball
      rw [zTransform_def, ← hsum.sum_add_tsum_nat_add t] at hz0
      have hhead : ∑ s ∈ Finset.range t, (x - y) s * (r : ℂ) ^ s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by rw [ih s (Finset.mem_range.mp hs), zero_mul]
      rw [hhead, zero_add] at hz0
      have hfactor : ∑' m : ℕ, (x - y) (m + t) * (r : ℂ) ^ (m + t) =
          (r : ℂ) ^ t * ∑' m : ℕ, (x - y) (t + m) * (r : ℂ) ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [add_comm m t, pow_add]; ring
      rw [hfactor, mul_eq_zero, pow_eq_zero_iff', ofReal_eq_zero] at hz0
      have hrem : ∑' m : ℕ, (x - y) (t + m) * (r : ℂ) ^ m = 0 := by
        rcases hz0 with ⟨h0, _⟩ | h0
        · exact absurd h0 hr0.ne'
        · exact h0
      have hsum2 : Summable (fun m : ℕ ↦ (x - y) (t + m) * (r : ℂ) ^ m) := by
        have h1 := (summable_norm_mul_pow_of_memℓp_infty hd_mem hzball).comp_injective
          (add_left_injective t)
        rw [Function.comp_def] at h1
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (h1.mul_left (r ^ t)⁻¹))
        have hrt_pos : 0 < r ^ t := pow_pos hr0 t
        simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr0.le, pow_add] at h1 ⊢
        calc ‖(x - y) (t + m)‖ * r ^ m
            = (r ^ t)⁻¹ * (‖(x - y) (t + m)‖ * (r ^ t * r ^ m)) := by field_simp [hrt_pos.ne']
          _ ≤ (r ^ t)⁻¹ * (‖(x - y) (m + t)‖ * (r ^ m * r ^ t)) := by
              rw [add_comm t m, mul_comm (r ^ t)]
      rw [← hsum2.sum_add_tsum_nat_add 1, Finset.sum_range_one, add_zero, pow_zero, mul_one] at hrem
      have hdt : (x - y) t = -∑' m : ℕ, (x - y) (t + (m + 1)) * (r : ℂ) ^ (m + 1) :=
        eq_neg_of_add_eq_zero_left hrem
      have hnorm_le : ‖(x - y) t‖ ≤ C * r / (1 - r) := by
        rw [hdt, norm_neg]
        have hcomp := hsum2.norm.comp_injective (add_left_injective 1)
        calc ‖∑' m : ℕ, (x - y) (t + (m + 1)) * (r : ℂ) ^ (m + 1)‖
            ≤ ∑' m : ℕ, ‖(x - y) (t + (m + 1)) * (r : ℂ) ^ (m + 1)‖ := norm_tsum_le_tsum_norm hcomp
          _ ≤ ∑' m : ℕ, (C * r) * r ^ m := by
              refine Summable.tsum_le_tsum (fun m ↦ ?_) hcomp
                ((summable_geometric_of_lt_one hr0.le hr1).mul_left (C * r))
              rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr0.le, pow_succ']
              calc ‖(x - y) (t + (m + 1))‖ * (r * r ^ m)
                  ≤ C * (r * r ^ m) :=
                    mul_le_mul_of_nonneg_right (hC ⟨t + (m + 1), rfl⟩) (by positivity)
                _ = (C * r) * r ^ m := by ring
          _ = (C * r) * (1 - r)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
          _ = C * r / (1 - r) := div_eq_mul_inv _ _
      have hr_half : 1 / 2 ≤ 1 - r := by
        have : r ≤ 1 / 2 := min_le_left _ _
        linarith
      have hr_bound : r ≤ ‖(x - y) t‖ / (2 * (C + 1)) := min_le_right _ _
      have hfinal : C * r / (1 - r) < ‖(x - y) t‖ := by
        calc C * r / (1 - r)
            ≤ C * r / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hr_half
          _ = 2 * C * r := by ring
          _ ≤ 2 * C * (‖(x - y) t‖ / (2 * (C + 1))) :=
              mul_le_mul_of_nonneg_left hr_bound (by positivity)
          _ = (2 * C / (2 * (C + 1))) * ‖(x - y) t‖ := by ring
          _ = (C / (C + 1)) * ‖(x - y) t‖ := by rw [mul_div_mul_left _ _ two_ne_zero]
          _ < 1 * ‖(x - y) t‖ := by
              refine mul_lt_mul_of_pos_right ?_ hpos
              rw [div_lt_one (by positivity)]
              linarith
          _ = ‖(x - y) t‖ := one_mul _
      linarith
  ext t
  exact sub_eq_zero.mp (hd_zero t)

end ZTransform

/-! ### Hardy Norms and Spaces $\mathcal{H}^2, \mathcal{H}^\infty$ (`\label{def:hardy}`) -/

section HardySpaces

/-- The set $\mathcal{K}$ of functions on $\mathbb{C}$ agreeing on the open unit disk with the
one-sided $\mathcal{Z}$-transform of a bounded causal sequence (`Definition 2.1`). -/
def SetOfTransferFunctions : Set (ℂ → ℂ) :=
  { X | ∃ x : ℕ → ℂ, Memℓp x ⊤ ∧ EqOn X (zTransform x) (Metric.ball (0 : ℂ) 1) }

/-- Squared $\mathcal{H}^2$ norm $\sup_{r \in (0, 1)} \frac{1}{2\pi}
\int_0^{2\pi} |X(r e^{i\theta})|^2 \, d\theta$. -/
def hardyTwoNormSq (X : ℂ → ℂ) : ℝ :=
  sSup ((fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) ''
    Set.Ioo (0 : ℝ) 1)

/-- $\mathcal{H}^2$ Hardy norm $\|X\|_{\mathcal{H}^2}$ (`Definition 2.1`). -/
def hardyTwoNorm (X : ℂ → ℂ) : ℝ :=
  Real.sqrt (hardyTwoNormSq X)

lemma hardyTwoNorm_def (X : ℂ → ℂ) :
    hardyTwoNorm X = Real.sqrt (hardyTwoNormSq X) :=
  rfl

/-- Membership in the Hardy space $\mathcal{H}^2$ (`Definition 2.1`). -/
def IsInHardyTwo (X : ℂ → ℂ) : Prop :=
  X ∈ SetOfTransferFunctions ∧
    BddAbove ((fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) ''
      Set.Ioo (0 : ℝ) 1)

/-- $\mathcal{H}^\infty$ Hardy norm $\|X\|_{\mathcal{H}^\infty} = \sup_{|z| < 1} |X(z)|$
(`Definition 2.1`). -/
def hardyInftyNorm (X : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖X z‖) '' Metric.ball (0 : ℂ) 1)

lemma hardyInftyNorm_def (X : ℂ → ℂ) :
    hardyInftyNorm X = sSup ((fun z : ℂ ↦ ‖X z‖) '' Metric.ball (0 : ℂ) 1) :=
  rfl

/-- Membership in the Hardy space $\mathcal{H}^\infty$ (`Definition 2.1`). -/
def IsInHardyInfty (X : ℂ → ℂ) : Prop :=
  X ∈ SetOfTransferFunctions ∧ BddAbove ((fun z : ℂ ↦ ‖X z‖) '' Metric.ball (0 : ℂ) 1)

lemma hardyTwoNormSq_nonneg (X : ℂ → ℂ) : 0 ≤ hardyTwoNormSq X := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨r, _, rfl⟩
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _

lemma hardyTwoNorm_nonneg (X : ℂ → ℂ) : 0 ≤ hardyTwoNorm X :=
  Real.sqrt_nonneg _

lemma hardyInftyNorm_nonneg (X : ℂ → ℂ) : 0 ≤ hardyInftyNorm X := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

lemma hardyTwoNormSq_congr_ball {X Y : ℂ → ℂ} (h : EqOn X Y (Metric.ball (0 : ℂ) 1)) :
    hardyTwoNormSq X = hardyTwoNormSq Y := by
  simp only [hardyTwoNormSq]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Ioo]
  refine exists_congr fun r ↦ and_congr_right fun ⟨hr0, hr1⟩ ↦ ?_
  have hcongr : ∀ θ : ℝ, X ((r : ℂ) * Complex.exp (Complex.I * θ)) =
      Y ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
    intro θ
    refine h ?_
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  simp only [hcongr]

lemma hardyTwoNorm_congr_ball {X Y : ℂ → ℂ} (h : EqOn X Y (Metric.ball (0 : ℂ) 1)) :
    hardyTwoNorm X = hardyTwoNorm Y := by
  rw [hardyTwoNorm, hardyTwoNorm, hardyTwoNormSq_congr_ball h]

lemma hardyInftyNorm_congr_ball {X Y : ℂ → ℂ} (h : EqOn X Y (Metric.ball (0 : ℂ) 1)) :
    hardyInftyNorm X = hardyInftyNorm Y := by
  simp only [hardyInftyNorm]
  congr 1
  ext y
  simp only [Set.mem_image]
  exact exists_congr fun z ↦ and_congr_right fun hz ↦ by rw [h hz]

lemma norm_apply_le_hardyInftyNorm {K : ℂ → ℂ} (hK : IsInHardyInfty K) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖K z‖ ≤ hardyInftyNorm K :=
  le_csSup hK.2 ⟨z, hz, rfl⟩

lemma hardyInftyNorm_le {K : ℂ → ℂ} {M : ℝ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖K z‖ ≤ M) :
    hardyInftyNorm K ≤ M := by
  refine csSup_le ⟨‖K 0‖, ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

@[simp, grind =]
lemma hardyInftyNorm_zero : hardyInftyNorm 0 = 0 := by
  refine le_antisymm (hardyInftyNorm_le fun _ _ ↦ by simp) (hardyInftyNorm_nonneg _)

@[simp, grind =]
lemma hardyTwoNormSq_zero : hardyTwoNormSq 0 = 0 := by
  refine le_antisymm (csSup_le ⟨0, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp⟩⟩ ?_)
    (hardyTwoNormSq_nonneg _)
  rintro _ ⟨r, _, rfl⟩
  simp

@[simp, grind =]
lemma hardyTwoNorm_zero : hardyTwoNorm 0 = 0 := by
  simp [hardyTwoNorm]

lemma isInHardyInfty_zero : IsInHardyInfty 0 := by
  refine ⟨⟨0, zero_memℓp, fun _ _ ↦ by simp⟩, ⟨0, ?_⟩⟩
  rintro _ ⟨z, _, rfl⟩
  simp

lemma isInHardyTwo_zero : IsInHardyTwo 0 := by
  refine ⟨⟨0, zero_memℓp, fun _ _ ↦ by simp⟩, ⟨0, ?_⟩⟩
  rintro _ ⟨r, _, rfl⟩
  simp

lemma IsInHardyInfty.continuousOn_ball {K : ℂ → ℂ} (hK : IsInHardyInfty K) :
    ContinuousOn K (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨⟨k, hk, heq⟩, _⟩ := hK
  exact (continuousOn_zTransform hk).congr heq

lemma IsInHardyInfty.sub {K K' : ℂ → ℂ} (hK : IsInHardyInfty K) (hK' : IsInHardyInfty K') :
    IsInHardyInfty (K - K') := by
  obtain ⟨⟨k, hk_mem, heqK⟩, hK_bdd⟩ := hK
  obtain ⟨⟨k', hk'_mem, heqK'⟩, hK'_bdd⟩ := hK'
  refine ⟨⟨k - k', hk_mem.sub hk'_mem, fun z hz ↦ ?_⟩,
    ⟨hardyInftyNorm K + hardyInftyNorm K', ?_⟩⟩
  · simp only [Pi.sub_apply, heqK hz, heqK' hz, zTransform_sub hk_mem hk'_mem hz]
  · rintro _ ⟨z, hz, rfl⟩
    simp only [Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_apply_le_hardyInftyNorm ⟨⟨k, hk_mem, heqK⟩, hK_bdd⟩ hz)
      (norm_apply_le_hardyInftyNorm ⟨⟨k', hk'_mem, heqK'⟩, hK'_bdd⟩ hz))

/-! ### Fourier Orthogonality and Isometric Z-Transform (`\label{thm:z_isometry}`) -/

private lemma integral_exp_I_mul_int_mul (n : ℤ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * n * θ) =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ofReal_inv]
    exact inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.two_pi_pos.ne')
  · have hnC : (Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ (Complex.I * (n : ℂ))⁻¹ * Complex.exp (Complex.I * n * t))
          (Complex.exp (Complex.I * n * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (n : ℂ) * (t : ℂ))
          (Complex.I * (n : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (n : ℂ))
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (Complex.I * (n : ℂ))) θ :=
        (Complex.hasDerivAt_exp (Complex.I * (n : ℂ) * (θ : ℂ))).comp θ h1
      have h3 := h2.const_mul (Complex.I * (n : ℂ))⁻¹
      convert h3 using 1
      field_simp [hnC]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ))
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp2pi : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp2pi]
    simp

private lemma intervalIntegrable_finset_sum_zero_two_pi {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume 0 (2 * Real.pi) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_zero_two_pi {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, f i θ) =
      ∑ i ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add
        (hf a (Finset.mem_insert_self a s))
        (intervalIntegrable_finset_sum_zero_two_pi s f
          fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma partialSum_circle_parseval (x : ℕ → ℂ) (r : ℝ) (N : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ t ∈ Finset.range N, x t * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ t‖ ^ 2 =
      ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t) := by
  let g : ℕ → ℕ → ℝ → ℂ := fun t t' θ ↦
    (x t * star (x t') * (r : ℂ) ^ (t + t')) *
      Complex.exp (Complex.I * ((t : ℤ) - (t' : ℤ)) * θ)
  have hpoint : ∀ θ : ℝ,
      ((‖∑ t ∈ Finset.range N, x t * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ t‖ ^ 2 : ℝ) : ℂ) =
        ∑ t ∈ Finset.range N, ∑ t' ∈ Finset.range N, g t t' θ := by
    intro θ
    rw [ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
    dsimp [g]
    have hconj : (starRingEnd ℂ) (x t * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ t) =
        star (x t) * (r : ℂ) ^ t * Complex.exp (-(Complex.I * (t : ℂ) * (θ : ℂ))) := by
      rw [map_mul, map_pow, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, mul_pow, ← Complex.exp_nat_mul,
        ← Complex.star_def]
      have hexp_c : Complex.exp ((t : ℂ) * (-Complex.I * (θ : ℂ))) =
          Complex.exp (-(Complex.I * (t : ℂ) * (θ : ℂ))) := by
        congr 1; ring
      rw [hexp_c]
      ring
    have hexp_t : ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ t' =
        (r : ℂ) ^ t' * Complex.exp (Complex.I * (t' : ℂ) * (θ : ℂ)) := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp_c : Complex.exp ((t' : ℂ) * (Complex.I * (θ : ℂ))) =
          Complex.exp (Complex.I * (t' : ℂ) * (θ : ℂ)) := by
        congr 1; ring
      rw [hexp_c]
    rw [hconj, hexp_t]
    calc (star (x t) * (r : ℂ) ^ t * Complex.exp (-(Complex.I * (t : ℂ) * (θ : ℂ)))) *
          (x t' * ((r : ℂ) ^ t' * Complex.exp (Complex.I * (t' : ℂ) * (θ : ℂ))))
        = (x t' * star (x t) * ((r : ℂ) ^ t' * (r : ℂ) ^ t)) *
            (Complex.exp (Complex.I * (t' : ℂ) * (θ : ℂ)) *
              Complex.exp (-(Complex.I * (t : ℂ) * (θ : ℂ)))) := by ring
      _ = (x t' * star (x t) * (r : ℂ) ^ (t' + t)) *
            Complex.exp (Complex.I * ((t' : ℤ) - (t : ℤ)) * θ) := by
          rw [← pow_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hint_g : ∀ t t', IntervalIntegrable (g t t') volume 0 (2 * Real.pi) := fun _ _ ↦ by
    dsimp [g]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hcast : (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ t ∈ Finset.range N, x t * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ t‖ ^ 2 : ℝ) : ℂ) =
      ((∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t) : ℝ) : ℂ) := by
    rw [ofReal_mul, ← intervalIntegral.integral_ofReal]
    simp_rw [hpoint]
    rw [integral_finset_sum_zero_two_pi (Finset.range N) _ fun t _ ↦
      intervalIntegrable_finset_sum_zero_two_pi _ _ fun t' _ ↦ hint_g t t']
    simp_rw [integral_finset_sum_zero_two_pi (Finset.range N) _ fun t' _ ↦ hint_g _ t']
    rw [Finset.mul_sum, ofReal_sum]
    refine Finset.sum_congr rfl fun t ht_mem ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single t]
    · dsimp [g]
      have hint0 : (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((t : ℤ) : ℂ) - ((t : ℤ) : ℂ)) * (x : ℂ)) = 1 := by
        simpa using integral_exp_I_mul_int_mul ((t : ℤ) - (t : ℤ))
      rw [intervalIntegral.integral_const_mul, ← mul_assoc,
        mul_comm (((2 * Real.pi)⁻¹ : ℝ) : ℂ), mul_assoc, hint0,
        mul_one, Complex.mul_conj', ← two_mul]
      push_cast
      rfl
    · intro t' _ hne
      dsimp [g]
      have hneZ : ((t : ℤ) - (t' : ℤ)) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hne.symm)
      have hint_ne : (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((t : ℤ) : ℂ) - ((t' : ℤ) : ℂ)) * (x : ℂ)) = 0 := by
        simpa [hneZ] using integral_exp_I_mul_int_mul ((t : ℤ) - (t' : ℤ))
      rw [intervalIntegral.integral_const_mul, ← mul_assoc,
        mul_comm (((2 * Real.pi)⁻¹ : ℝ) : ℂ), mul_assoc, hint_ne, mul_zero]
    · intro hnot
      exact absurd ht_mem hnot
  exact ofReal_injective hcast

private lemma circle_parseval_of_summable_majorant {y : ℕ → ℂ} {r : ℝ} (hr0 : 0 < r)
    {a : ℕ → ℝ} (ha_nonneg : ∀ t, 0 ≤ a t) (ha_sum : Summable a)
    (hya : ∀ t, ‖y t‖ * r ^ t ≤ a t)
    (hF_cont : Continuous (fun θ : ℝ ↦ zTransform y ((r : ℂ) * Complex.exp (Complex.I * θ)))) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖zTransform y ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 =
      ∑' t : ℕ, ‖y t‖ ^ 2 * r ^ (2 * t) := by
  have hsum_sq : Summable (fun t : ℕ ↦ ‖y t‖ ^ 2 * r ^ (2 * t)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
      (ha_sum.mul_left (∑' s : ℕ, a s))
    have h1 : ‖y t‖ * r ^ t ≤ ∑' s : ℕ, a s :=
      (hya t).trans (ha_sum.le_tsum t fun _ _ ↦ ha_nonneg _)
    calc ‖y t‖ ^ 2 * r ^ (2 * t)
        = (‖y t‖ * r ^ t) * (‖y t‖ * r ^ t) := by rw [two_mul, pow_add]; ring
      _ ≤ (∑' s : ℕ, a s) * a t :=
          mul_le_mul h1 (hya t) (by positivity) (tsum_nonneg ha_nonneg)
  let M : ℝ := ∑' t : ℕ, a t
  have hM0 : 0 ≤ M := tsum_nonneg ha_nonneg
  let S : ℕ → ℝ → ℂ := fun N θ ↦
    ∑ t ∈ Finset.range N, y t * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ t
  let F : ℝ → ℂ := fun θ ↦ zTransform y ((r : ℂ) * Complex.exp (Complex.I * θ))
  have hsum_theta : ∀ θ : ℝ,
      Summable fun t : ℕ ↦ y t * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ t := by
    intro θ
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ha_sum)
    rw [norm_mul, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hya t
  have hS_bound : ∀ N θ, ‖S N θ‖ ≤ M := by
    intro N θ
    calc ‖S N θ‖
        ≤ ∑ t ∈ Finset.range N, ‖y t * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t ∈ Finset.range N, a t := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [norm_mul, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hya t
      _ ≤ M := ha_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ ha_nonneg _
  have hF_bound : ∀ θ, ‖F θ‖ ≤ M := by
    intro θ
    calc ‖F θ‖
        ≤ ∑' t : ℕ, ‖y t * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ t‖ :=
          norm_tsum_le_tsum_norm (hsum_theta θ).norm
      _ ≤ M := by
          refine Summable.tsum_le_tsum (fun t ↦ ?_) (hsum_theta θ).norm ha_sum
          rw [norm_mul, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hya t
  have hdiff_bound : ∀ N θ, ‖F θ - S N θ‖ ≤ ∑' t : ℕ, a (t + N) := by
    intro N θ
    dsimp [F, S]
    rw [zTransform_def, ← (hsum_theta θ).sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hcomp := (hsum_theta θ).norm.comp_injective (add_left_injective N)
    calc ‖∑' t : ℕ, y (t + N) * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (t + N)‖
        ≤ ∑' t : ℕ, ‖y (t + N) * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (t + N)‖ :=
          norm_tsum_le_tsum_norm hcomp
      _ ≤ ∑' t : ℕ, a (t + N) := by
          refine Summable.tsum_le_tsum (fun t ↦ ?_) hcomp
            (ha_sum.comp_injective (add_left_injective N))
          rw [norm_mul, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hya (t + N)
  have htail_tendsto : Tendsto (fun N : ℕ ↦ ∑' t : ℕ, a (t + N)) atTop (𝓝 0) := by
    have h1 : ∀ N : ℕ, ∑' t : ℕ, a (t + N) = M - ∑ t ∈ Finset.range N, a t := fun N ↦
      eq_sub_of_add_eq' (ha_sum.sum_add_tsum_nat_add N)
    simp_rw [h1]
    simpa [M] using tendsto_const_nhds (x := M).sub ha_sum.hasSum.tendsto_sum_nat
  have htendsto_int : Tendsto (fun N : ℕ ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2)) := by
    refine Tendsto.const_mul _ ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hscale : 0 < (2 * M + 1) * (2 * Real.pi) := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail_tendsto (ε / ((2 * M + 1) * (2 * Real.pi)))
      (div_pos hε hscale)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have htail_nonneg : 0 ≤ ∑' t : ℕ, a (t + N) := tsum_nonneg fun _ ↦ ha_nonneg _
    have htail_N : ∑' t : ℕ, a (t + N) < ε / ((2 * M + 1) * (2 * Real.pi)) := by
      have := hN₀ N hN
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg htail_nonneg] at this
    have hS_cont : Continuous (fun θ : ℝ ↦ ‖S N θ‖ ^ 2) := by
      dsimp [S]; fun_prop
    have hF_sq_cont : Continuous (fun θ : ℝ ↦ ‖F θ‖ ^ 2) := hF_cont.norm.pow 2
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hS_cont.intervalIntegrable 0 (2 * Real.pi))
      (hF_sq_cont.intervalIntegrable 0 (2 * Real.pi))]
    have hbound_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (‖S N θ‖ ^ 2 - ‖F θ‖ ^ 2)‖ ≤
        ((2 * M) * ∑' t : ℕ, a (t + N)) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      have h1 : |‖S N θ‖ - ‖F θ‖| ≤ ∑' t : ℕ, a (t + N) :=
        (abs_norm_sub_norm_le _ _).trans (by rw [norm_sub_rev]; exact hdiff_bound N θ)
      have h2 : ‖S N θ‖ + ‖F θ‖ ≤ 2 * M := by linarith [hS_bound N θ, hF_bound θ]
      calc |‖S N θ‖ - ‖F θ‖| * (‖S N θ‖ + ‖F θ‖)
          ≤ (∑' t : ℕ, a (t + N)) * (2 * M) :=
            mul_le_mul h1 h2 (by positivity) htail_nonneg
        _ = (2 * M) * ∑' t : ℕ, a (t + N) := by ring
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hbound_int
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi), (‖S N θ‖ ^ 2 - ‖F θ‖ ^ 2)|
        ≤ ((2 * M) * ∑' t : ℕ, a (t + N)) * (2 * Real.pi) := hbound_int
      _ ≤ ((2 * M + 1) * ∑' t : ℕ, a (t + N)) * (2 * Real.pi) := by gcongr; linarith
      _ = ((2 * M + 1) * (2 * Real.pi)) * ∑' t : ℕ, a (t + N) := by ring
      _ < ((2 * M + 1) * (2 * Real.pi)) * (ε / ((2 * M + 1) * (2 * Real.pi))) :=
          mul_lt_mul_of_pos_left htail_N hscale
      _ = ε := mul_div_cancel₀ _ hscale.ne'
  have htendsto_sum : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, ‖y t‖ ^ 2 * r ^ (2 * t)) atTop
      (𝓝 (∑' t : ℕ, ‖y t‖ ^ 2 * r ^ (2 * t))) :=
    hsum_sq.hasSum.tendsto_sum_nat
  have heq_fn : (fun N : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2) =
      (fun N : ℕ ↦ ∑ t ∈ Finset.range N, ‖y t‖ ^ 2 * r ^ (2 * t)) := by
    ext N
    exact partialSum_circle_parseval y r N
  rw [heq_fn] at htendsto_int
  exact tendsto_nhds_unique htendsto_int htendsto_sum

/-- Concentric-circle Parseval identity for the one-sided $\mathcal{Z}$-transform of any
bounded sequence $x \in \ell_\infty$. -/
theorem circle_parseval_zTransform {x : ℕ → ℂ} (hx : Memℓp x ⊤) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖zTransform x ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 =
      ∑' t : ℕ, ‖x t‖ ^ 2 * r ^ (2 * t) := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hx
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC ⟨0, rfl⟩)
  refine circle_parseval_of_summable_majorant hr0 (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left C)
    (fun t ↦ mul_le_mul_of_nonneg_right (hC ⟨t, rfl⟩) (pow_nonneg hr0.le t)) ?_
  refine (continuousOn_zTransform hx).comp_continuous
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))) fun θ ↦ ?_
  rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

/-- Characterization of $\mathcal{H}^2$ membership for one-sided $\mathcal{Z}$-transforms:
`IsInHardyTwo (zTransform x) ↔ Memℓp x 2`. -/
theorem isInHardyTwo_zTransform_iff_memℓp {x : ℕ → ℂ} (hx : Memℓp x ⊤) :
    IsInHardyTwo (zTransform x) ↔ Memℓp x 2 := by
  constructor
  · rintro ⟨_, M, hM⟩
    refine memℓp_gen' (C := M) fun s ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    have hfin_le : ∀ r : ℝ, 0 < r → r < 1 →
        ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t) ≤ M := by
      intro r hr0 hr1
      obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hx
      have hsum_sq : Summable (fun t : ℕ ↦ ‖x t‖ ^ 2 * r ^ (2 * t)) := by
        have hr2 : r ^ 2 < 1 := by nlinarith
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
          ((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (C ^ 2))
        rw [pow_mul]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC ⟨t, rfl⟩) 2)
          le_rfl (pow_nonneg (sq_nonneg r) t) (sq_nonneg C)
      calc ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t)
          ≤ ∑' t : ℕ, ‖x t‖ ^ 2 * r ^ (2 * t) :=
            hsum_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
        _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖zTransform x ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 :=
            (circle_parseval_zTransform hx hr0 hr1).symm
        _ ≤ M := hM ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have htendsto : Tendsto (fun r : ℝ ↦ ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t))
        (𝓝[<] 1) (𝓝 (∑ t ∈ Finset.range N, ‖x t‖ ^ 2)) := by
      have hcont : Continuous (fun r : ℝ ↦ ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t)) := by
        fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t) ≤ M := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hfin_le r hr.1 hr.2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ sq_nonneg _).trans
      (le_of_tendsto htendsto hev)
  · intro hx2
    refine ⟨⟨x, hx, fun _ _ ↦ rfl⟩, ⟨∑' t : ℕ, ‖x t‖ ^ 2, ?_⟩⟩
    rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    dsimp only
    rw [circle_parseval_zTransform hx hr0 hr1]
    have hsum2 : Summable (fun t : ℕ ↦ ‖x t‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hx2.summable (by norm_num)
    refine Summable.tsum_le_tsum (fun t ↦ mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ hr0.le hr1.le)) ?_ hsum2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_) hsum2
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0.le hr1.le)

/-- **Theorem B.1** (`\label{thm:z_isometry}`): for every one-sided $x \in \ell^2$,
$\|\mathcal{Z}\{x\}\|_{\mathcal{H}^2} = \|x\|_{\ell^2}$. -/
theorem hardyTwoNorm_zTransform_eq_norm_lp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    hardyTwoNorm (zTransform x) = ‖x‖ := by
  have hx_inf : Memℓp (x : ℕ → ℂ) ⊤ := x.2.of_exponent_ge le_top
  have hsum2 : Summable (fun t : ℕ ↦ ‖x t‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using x.2.summable (by norm_num)
  have hsq_eq : hardyTwoNormSq (zTransform x) = ∑' t : ℕ, ‖x t‖ ^ 2 := by
    refine le_antisymm ?_ ?_
    · have h12 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖zTransform x (((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 =
          ∑' t : ℕ, ‖x t‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * t) :=
        circle_parseval_zTransform hx_inf (by norm_num) (by norm_num)
      refine csSup_le ⟨∑' t : ℕ, ‖x t‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * t),
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, h12⟩⟩ ?_
      rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
      dsimp only
      rw [circle_parseval_zTransform hx_inf hr0 hr1]
      refine Summable.tsum_le_tsum (fun t ↦ mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ hr0.le hr1.le)) ?_ hsum2
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_) hsum2
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0.le hr1.le)
    · refine hasSum_le_of_sum_le hsum2.hasSum fun s ↦ ?_
      obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
      have hfin_le : ∀ r : ℝ, 0 < r → r < 1 →
          ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t) ≤ hardyTwoNormSq (zTransform x) := by
        intro r hr0 hr1
        have hsum_r : Summable (fun t : ℕ ↦ ‖x t‖ ^ 2 * r ^ (2 * t)) :=
          Summable.of_nonneg_of_le (fun _ ↦ by positivity)
            (fun t ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0.le hr1.le)) hsum2
        calc ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t)
            ≤ ∑' t : ℕ, ‖x t‖ ^ 2 * r ^ (2 * t) :=
              hsum_r.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
          _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ‖zTransform x ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 :=
              (circle_parseval_zTransform hx_inf hr0 hr1).symm
          _ ≤ hardyTwoNormSq (zTransform x) :=
              le_csSup ((isInHardyTwo_zTransform_iff_memℓp hx_inf).mpr x.2).2 ⟨r, ⟨hr0, hr1⟩, rfl⟩
      have htendsto : Tendsto (fun r : ℝ ↦ ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t))
          (𝓝[<] 1) (𝓝 (∑ t ∈ Finset.range N, ‖x t‖ ^ 2)) := by
        have hcont : Continuous (fun r : ℝ ↦ ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t)) := by
          fun_prop
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
          ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 * r ^ (2 * t) ≤ hardyTwoNormSq (zTransform x) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact hfin_le r hr.1 hr.2
      exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ sq_nonneg _).trans
        (le_of_tendsto htendsto hev)
  rw [hardyTwoNorm, hsq_eq, lp.norm_eq_tsum_rpow (by norm_num)]
  simp [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

/-- **Lemma 3.2** (`\label{lem:hard_diff_l1_bound}`): for causal systems with impulse
responses $k, \widetilde{k} \in \ell_\infty$ whose difference is $\ell^1$-summable,
$$\|K - \widetilde{K}\|_{\mathcal{H}^\infty}
  \le \sum_{t=0}^{\infty} \|k[t] - \widetilde{k}[t]\|.$$ -/
theorem hardyInftyNorm_sub_le_tsum_norm {k k' : ℕ → ℂ} (hk : Memℓp k ⊤) (hk' : Memℓp k' ⊤)
    (hl1 : Summable fun t : ℕ ↦ ‖k t - k' t‖) :
    hardyInftyNorm (zTransform k - zTransform k') ≤ ∑' t : ℕ, ‖k t - k' t‖ := by
  refine hardyInftyNorm_le fun z hz ↦ ?_
  rw [Pi.sub_apply, ← zTransform_sub hk hk' hz, zTransform_def]
  rw [mem_ball_zero_iff] at hz
  have hcomp := summable_norm_mul_pow_of_memℓp_infty (hk.sub hk') (mem_ball_zero_iff.mpr hz)
  calc ‖∑' t : ℕ, (k t - k' t) * z ^ t‖
      ≤ ∑' t : ℕ, ‖(k t - k' t) * z ^ t‖ := norm_tsum_le_tsum_norm hcomp
    _ ≤ ∑' t : ℕ, ‖k t - k' t‖ := by
        refine Summable.tsum_le_tsum (fun t ↦ ?_) hcomp hl1
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz.le)

/-- **Lemma 3.2** (`\label{lem:hard_diff_l1_bound}`, unconditional $\mathbb{R}_{\ge 0}^\infty$
form): for causal systems with impulse responses $k, \widetilde{k} \in \ell_\infty$,
$$\|K - \widetilde{K}\|_{\mathcal{H}^\infty} \le \sum_{t=0}^{\infty} \|k[t] - \widetilde{k}[t]\|$$
holds in $[0, \infty]$ without assuming $\ell^1$-summability of $k - \widetilde{k}$. -/
theorem ennreal_hardyInftyNorm_sub_le_tsum_norm {k k' : ℕ → ℂ} (hk : Memℓp k ⊤)
    (hk' : Memℓp k' ⊤) :
    ENNReal.ofReal (hardyInftyNorm (zTransform k - zTransform k')) ≤
      ∑' t : ℕ, ENNReal.ofReal ‖k t - k' t‖ := by
  by_cases h : Summable fun t : ℕ ↦ ‖k t - k' t‖
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h]
    exact ENNReal.ofReal_le_ofReal (hardyInftyNorm_sub_le_tsum_norm hk hk' h)
  · have htop : (∑' t : ℕ, ENNReal.ofReal ‖k t - k' t‖) = ⊤ := by
      by_contra hne
      have hs : Summable fun t : ℕ ↦ (ENNReal.ofReal ‖k t - k' t‖).toReal :=
        ENNReal.summable_toReal hne
      refine h ?_
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hs
    rw [htop]
    exact le_top

end HardySpaces

end Papers.arxiv_2211_15466
