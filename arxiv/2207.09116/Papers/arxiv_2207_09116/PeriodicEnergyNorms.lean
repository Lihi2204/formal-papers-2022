module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.PeriodicSobolev

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Periodic Sobolev $H^1$ and $H^2$ Energy Norms, Interpolation, Fatou & Strong Convergence

Exact periodic $H^1(0, P)$ and $H^2(0, P)$ squared energy norms on `TauCeti.CircleSobolev`, norm
equivalence with the weighted $\ell^2$ Fourier norms, Fourier interpolation, Fatou lower
semicontinuity, and strong $H^2$ convergence from $H^0$ convergence plus energy limsup for
`arXiv:2207.09116v1`.

## Main declarations

- `Papers.arxiv_2207_09116.periodicH1EnergySq`,
  `Papers.arxiv_2207_09116.exists_periodicH1EnergySq_equiv`: exact $H^1(0, P)$ squared energy.
- `Papers.arxiv_2207_09116.periodicH2EnergySq`, `Papers.arxiv_2207_09116.periodicH2Inner`,
  `Papers.arxiv_2207_09116.periodicH2EnergySq_le`,
  `Papers.arxiv_2207_09116.exists_periodicH2EnergySq_equiv`: exact $H^2(0, P)$ squared energy
  and inner product.
- `Papers.arxiv_2207_09116.norm_inclusion_le_of_h0_h2`: Fourier interpolation on
  `CircleSobolev 2 ℂ`.
- `Papers.arxiv_2207_09116.exists_h2_of_tendsto_h0_and_energy_le`: Fatou / weak lower
  semicontinuity in `CircleSobolev 2 ℂ`.
- `Papers.arxiv_2207_09116.tendsto_h2_of_tendsto_h0_and_limsup_energy_le`: strong $H^2$
  convergence from $H^0$ convergence, uniform energy bound, and energy limsup.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex Filter TauCeti
open scoped Real Topology

/-! ### Exact Periodic $H^1$/$H^2$ Energy Norms, Interpolation, Fatou & Strong Convergence -/

section PeriodicEnergyNorms

private theorem realInner_sub_left (a b c : CircleSobolev 0 ℂ) :
    realInner (a - b) c = realInner a c - realInner b c := by
  rw [sub_eq_add_neg, realInner_add_left, ← neg_one_smul ℝ b, realInner_smul_left]; ring

private theorem realInner_sub_right (a b c : CircleSobolev 0 ℂ) :
    realInner a (b - c) = realInner a b - realInner a c := by
  rw [realInner_symm, realInner_sub_left, realInner_symm b a, realInner_symm c a]

/-- Exact squared $H^1(0, P)$ energy norm `P * (‖a‖_{H⁰}^2 + ‖a'‖_{H⁰}^2)`. -/
def periodicH1EnergySq (P : ℝ) [Fact (0 < P)] (a : CircleSobolev 1 ℂ) : ℝ :=
  P * (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a‖ ^ 2 +
    ‖CircleSobolev.derivative P (s := 0) (by norm_num) a‖ ^ 2)

theorem periodicH1EnergySq_def (P : ℝ) [Fact (0 < P)] (a : CircleSobolev 1 ℂ) :
    periodicH1EnergySq P a =
      P * (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a‖ ^ 2 +
        ‖CircleSobolev.derivative P (s := 0) (by norm_num) a‖ ^ 2) := rfl

theorem periodicH1EnergySq_nonneg (P : ℝ) [hP : Fact (0 < P)] (a : CircleSobolev 1 ℂ) :
    0 ≤ periodicH1EnergySq P a := mul_nonneg hP.out.le (by positivity)

@[simp]
theorem periodicH1EnergySq_zero (P : ℝ) [Fact (0 < P)] : periodicH1EnergySq P 0 = 0 := by
  simp [periodicH1EnergySq_def]

theorem periodicH1EnergySq_projN_le (P : ℝ) [hP : Fact (0 < P)] (N : ℕ) (a : CircleSobolev 1 ℂ) :
    periodicH1EnergySq P (projN 1 N a) ≤ periodicH1EnergySq P a := by
  simp only [periodicH1EnergySq_def, inclusion_projN, derivative_projN]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projN_le 0 N _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projN_le 0 N _) 2)) hP.out.le

theorem exists_periodicH1EnergySq_equiv (P : ℝ) [hP : Fact (0 < P)] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : CircleSobolev 1 ℂ,
      c * ‖a‖ ^ 2 ≤ periodicH1EnergySq P a ∧ periodicH1EnergySq P a ≤ C * ‖a‖ ^ 2 := by
  have hP0 := hP.out; let d : ℝ := 2 + 2 * (P / (2 * π)) ^ 2; have hd : 0 < d := by positivity
  refine ⟨P / d, P * (1 + (2 * π / P) ^ 2), div_pos hP0 hd, by positivity, fun a ↦ ⟨?_, ?_⟩⟩
  · have hns := CircleSobolev.norm_sq_le_of_derivative P (show (0 : ℝ) + 1 = 1 by norm_num) a
    have hsum : ‖a‖ ^ 2 ≤ d * (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a‖ ^ 2 +
        ‖CircleSobolev.derivative P (s := 0) (by norm_num) a‖ ^ 2) := by
      dsimp only [d]; nlinarith [sq_nonneg (P / (2 * π)),
        sq_nonneg ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a‖,
        sq_nonneg ‖CircleSobolev.derivative P (s := 0) (by norm_num) a‖]
    rw [periodicH1EnergySq_def, div_mul_eq_mul_div, div_le_iff₀ hd]; nlinarith
  · have h0 := pow_le_pow_left₀ (norm_nonneg _)
      (CircleSobolev.norm_inclusion_le (by norm_num : (0 : ℝ) ≤ 1) a) 2
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (CircleSobolev.norm_derivative_le P (show (0 : ℝ) + 1 ≤ 1 by norm_num) a) 2
    rw [mul_pow] at h1; rw [periodicH1EnergySq_def]; nlinarith

/-- Exact squared $H^2(0, P)$ energy norm `P * (‖a‖_{H⁰}^2 + ‖a'‖_{H⁰}^2 + ‖a''‖_{H⁰}^2)`. -/
def periodicH2EnergySq (P : ℝ) [Fact (0 < P)] (a : CircleSobolev 2 ℂ) : ℝ :=
  P * (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a‖ ^ 2 +
    ‖CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a)‖ ^ 2 +
    ‖CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.derivative P (s := 1) (by norm_num) a)‖ ^ 2)

theorem periodicH2EnergySq_def (P : ℝ) [Fact (0 < P)] (a : CircleSobolev 2 ℂ) :
    periodicH2EnergySq P a =
      P * (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a‖ ^ 2 +
        ‖CircleSobolev.derivative P (s := 0) (by norm_num)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a)‖ ^ 2 +
        ‖CircleSobolev.derivative P (s := 0) (by norm_num)
          (CircleSobolev.derivative P (s := 1) (by norm_num) a)‖ ^ 2) := rfl

theorem periodicH2EnergySq_nonneg (P : ℝ) [hP : Fact (0 < P)] (a : CircleSobolev 2 ℂ) :
    0 ≤ periodicH2EnergySq P a := mul_nonneg hP.out.le (by positivity)

@[simp]
theorem periodicH2EnergySq_zero (P : ℝ) [Fact (0 < P)] : periodicH2EnergySq P 0 = 0 := by
  simp [periodicH2EnergySq_def]

theorem periodicH2EnergySq_projN_le (P : ℝ) [hP : Fact (0 < P)] (N : ℕ) (a : CircleSobolev 2 ℂ) :
    periodicH2EnergySq P (projN 2 N a) ≤ periodicH2EnergySq P a := by
  simp only [periodicH2EnergySq_def, inclusion_projN, derivative_projN]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projN_le 0 N _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projN_le 0 N _) 2))
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projN_le 0 N _) 2)) hP.out.le

/-- Real bilinear $H^2(0, P)$ inner product inducing `periodicH2EnergySq`. -/
def periodicH2Inner (P : ℝ) [Fact (0 < P)] (a b : CircleSobolev 2 ℂ) : ℝ :=
  P * (realInner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b) +
    realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a))
      (CircleSobolev.derivative P (s := 0) (by norm_num)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) b)) +
    realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
        (CircleSobolev.derivative P (s := 1) (by norm_num) a))
      (CircleSobolev.derivative P (s := 0) (by norm_num)
        (CircleSobolev.derivative P (s := 1) (by norm_num) b)))

theorem periodicH2Inner_self (P : ℝ) [Fact (0 < P)] (a : CircleSobolev 2 ℂ) :
    periodicH2Inner P a a = periodicH2EnergySq P a := by
  simp [periodicH2Inner, periodicH2EnergySq_def, realInner_self]

theorem periodicH2Inner_symm (P : ℝ) [Fact (0 < P)] (a b : CircleSobolev 2 ℂ) :
    periodicH2Inner P a b = periodicH2Inner P b a := by
  simp only [periodicH2Inner, realInner_symm]

theorem periodicH2EnergySq_sub (P : ℝ) [Fact (0 < P)] (a b : CircleSobolev 2 ℂ) :
    periodicH2EnergySq P (a - b) =
      periodicH2EnergySq P a - 2 * periodicH2Inner P a b + periodicH2EnergySq P b := by
  have hsub : ∀ u v : CircleSobolev 0 ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * realInner u v + ‖v‖ ^ 2 :=
    fun u v ↦ by
      rw [← realInner_self (u - v), realInner_sub_left, realInner_sub_right, realInner_sub_right,
        realInner_self, realInner_self, realInner_symm v u]; ring
  simp only [periodicH2EnergySq_def, periodicH2Inner, map_sub, hsub]; ring

private def h2Weight (P : ℝ) (n : ℤ) : ℝ :=
  P * (1 + (2 * π * (n : ℝ) / P) ^ 2 + (2 * π * (n : ℝ) / P) ^ 4)

private theorem h2Weight_bounds {P : ℝ} (hP : 0 < P) (n : ℤ) :
    (P * min 1 ((2 * π / P) ^ 4) / 8) * CircleSobolev.weight 4 n ≤ h2Weight P n ∧
      h2Weight P n ≤ P * (1 + (2 * π / P) ^ 2 + (2 * π / P) ^ 4) * CircleSobolev.weight 4 n := by
  set α : ℝ := 2 * π / P; set x : ℝ := |(n : ℝ)|; have hx : 0 ≤ x := abs_nonneg _
  have hw4 : CircleSobolev.weight 4 n = (1 + x) ^ 4 := by
    rw [CircleSobolev.weight_def, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hhw : h2Weight P n = P * (1 + α ^ 2 * x ^ 2 + α ^ 4 * x ^ 4) := by
    have h1 : (2 * π * (n : ℝ) / P) ^ 2 = α ^ 2 * x ^ 2 := by
      rw [show 2 * π * (n : ℝ) / P = α * (n : ℝ) by dsimp only [α]; ring, mul_pow, sq_abs]
    rw [h2Weight, show (2 * π * (n : ℝ) / P) ^ 4 = ((2 * π * (n : ℝ) / P) ^ 2) ^ 2 by ring, h1]
    ring
  rw [hw4, hhw]; constructor
  · have hpoly : (1 + x) ^ 4 ≤ 8 * (1 + x ^ 4) := by
      nlinarith [sq_nonneg (1 - x), sq_nonneg (1 - x ^ 2), sq_nonneg (1 + x), sq_nonneg (1 + x ^ 2)]
    have hstep : min 1 (α ^ 4) * (1 + x ^ 4) ≤ 1 + α ^ 2 * x ^ 2 + α ^ 4 * x ^ 4 := by
      nlinarith [min_le_left 1 (α ^ 4), min_le_right 1 (α ^ 4),
        sq_nonneg (α * x), sq_nonneg (x ^ 2)]
    have h8 := mul_le_mul_of_nonneg_left (show (1 + x) ^ 4 / 8 ≤ 1 + x ^ 4 by linarith)
      (le_min zero_le_one (by positivity : 0 ≤ α ^ 4))
    nlinarith
  · have hx1 : 1 ≤ (1 + x) ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg (1 + x)]
    have hx2 : x ^ 2 ≤ (1 + x) ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg (1 + x)]
    have hx4 : x ^ 4 ≤ (1 + x) ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg (1 + x)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg α, sq_nonneg (α ^ 2)]) hP.le

private theorem hasSum_periodicH2EnergySq (P : ℝ) [hP : Fact (0 < P)] (a : CircleSobolev 2 ℂ) :
    HasSum (fun n : ℤ ↦ h2Weight P n * ‖a.coeff n‖ ^ 2) (periodicH2EnergySq P a) := by
  have hsum := (((CircleSobolev.hasSum_norm_sq (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
      a)).add (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a)))).add
      (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.derivative P (s := 1) (by norm_num) a)))).mul_left P
  rw [periodicH2EnergySq_def]; refine hsum.congr_fun fun n ↦ ?_
  simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative, mul_zero,
    CircleSobolev.weight_zero_left, one_mul, norm_smul]
  have hnorm : ‖(2 * (π : ℂ) * I * (n : ℂ) / (P : ℂ))‖ = 2 * π / P * |(n : ℝ)| := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hP.out]; ring
  rw [hnorm]
  have hn : (2 * π / P * |(n : ℝ)|) ^ 2 = (2 * π * (n : ℝ) / P) ^ 2 := by rw [mul_pow, sq_abs]; ring
  rw [h2Weight, show (2 * π * (n : ℝ) / P) ^ 4 = ((2 * π * (n : ℝ) / P) ^ 2) ^ 2 by ring, ← hn]
  ring

/-- Explicit upper bound on `periodicH2EnergySq P a` in terms of `‖a‖ ^ 2`. -/
theorem periodicH2EnergySq_le (P : ℝ) [hP : Fact (0 < P)] (a : CircleSobolev 2 ℂ) :
    periodicH2EnergySq P a ≤ P * (1 + (2 * π / P) ^ 2 + (2 * π / P) ^ 4) * ‖a‖ ^ 2 := by
  refine hasSum_le (fun n ↦ ?_) (hasSum_periodicH2EnergySq P a)
    ((CircleSobolev.hasSum_norm_sq a).mul_left _)
  rw [show (2 : ℝ) * 2 = 4 by norm_num, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h2Weight_bounds hP.out n).2 (sq_nonneg _)

theorem exists_periodicH2EnergySq_equiv (P : ℝ) [hP : Fact (0 < P)] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : CircleSobolev 2 ℂ,
      c * ‖a‖ ^ 2 ≤ periodicH2EnergySq P a ∧ periodicH2EnergySq P a ≤ C * ‖a‖ ^ 2 := by
  have hP0 := hP.out
  refine ⟨P * min 1 ((2 * π / P) ^ 4) / 8, P * (1 + (2 * π / P) ^ 2 + (2 * π / P) ^ 4),
    div_pos (mul_pos hP0 (lt_min one_pos (by positivity))) (by norm_num), by positivity,
    fun a ↦ ⟨?_, periodicH2EnergySq_le P a⟩⟩
  refine hasSum_le (fun n ↦ ?_) ((CircleSobolev.hasSum_norm_sq a).mul_left _)
    (hasSum_periodicH2EnergySq P a)
  rw [show (2 : ℝ) * 2 = 4 by norm_num, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h2Weight_bounds hP0 n).1 (sq_nonneg _)

/-- Fourier interpolation on `CircleSobolev 2 ℂ`: for `0 ≤ s < 2` and `η > 0`, `‖a‖_{H^s}` is
controlled by `η * ‖a‖_{H²} + C * ‖a‖_{H⁰}`. -/
theorem norm_inclusion_le_of_h0_h2 {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ a : CircleSobolev 2 ℂ,
      ‖CircleSobolev.inclusion (show s ≤ 2 by linarith) a‖ ≤
        η * ‖a‖ + C * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a‖ := by
  obtain ⟨C, _, hC⟩ := CircleSobolev.exists_norm_inclusion_le (E := ℂ) hs0 hs2 hη
  exact ⟨max C 1, by positivity, fun a ↦ (hC a).trans (by
    nlinarith [le_max_left C 1,
      norm_nonneg (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)])⟩

/-- Fatou / weak lower semicontinuity in `CircleSobolev 2 ℂ`. -/
theorem exists_h2_of_tendsto_h0_and_energy_le (P : ℝ) [hP : Fact (0 < P)]
    {u : ℕ → CircleSobolev 2 ℂ} {u0 : CircleSobolev 0 ℂ} {B : ℝ}
    (hreal : ∀ n, IsRealValued (u n)) (hB : ∀ n, periodicH2EnergySq P (u n) ≤ B)
    (htend : Tendsto (fun n ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u n))
      atTop (𝓝 u0)) :
    ∃ a : CircleSobolev 2 ℂ, IsRealValued a ∧
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a = u0 ∧
      periodicH2EnergySq P a ≤ B := by
  have hP0 := hP.out
  have hcoeff : ∀ k : ℤ, Tendsto (fun n ↦ (u n).coeff k) atTop (𝓝 (u0.coeff k)) := fun k ↦ by
    simpa [Function.comp_def, CircleSobolev.coeffCLM_apply] using
      ((CircleSobolev.coeffCLM (s := 0) (E := ℂ) k).continuous.tendsto u0).comp htend
  have hfin : ∀ S : Finset ℤ, ∑ k ∈ S, h2Weight P k * ‖u0.coeff k‖ ^ 2 ≤ B := fun S ↦ by
    refine le_of_tendsto (tendsto_finsetSum S fun k _ ↦
      (((hcoeff k).norm.pow 2).const_mul (h2Weight P k))) (Eventually.of_forall fun n ↦ ?_)
    refine (sum_le_hasSum S (fun k _ ↦ ?_) (hasSum_periodicH2EnergySq P (u n))).trans (hB n)
    unfold h2Weight; positivity
  let c : ℝ := P * min 1 ((2 * π / P) ^ 4) / 8
  have hc : 0 < c := div_pos (mul_pos hP0 (lt_min one_pos (by positivity))) (by norm_num)
  have hsumm : Summable fun k : ℤ ↦ (CircleSobolev.weight 2 k * ‖u0.coeff k‖) ^ 2 := by
    refine summable_of_sum_le (c := B / c) (fun _ ↦ sq_nonneg _) fun S ↦ ?_
    rw [le_div_iff₀' hc, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hfin S)
    rw [mul_pow, sq, ← CircleSobolev.weight_add, show (2 : ℝ) + 2 = 4 by norm_num, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h2Weight_bounds hP0 k).1 (sq_nonneg _)
  let a : CircleSobolev 2 ℂ := ⟨u0.coeff, (CircleSobolev.memℓp_weight_smul_iff _).2 hsumm⟩
  refine ⟨a, fun k ↦ ?_, CircleSobolev.ext (by simp [a]),
    le_of_tendsto (hasSum_periodicH2EnergySq P a) (Eventually.of_forall hfin)⟩
  exact tendsto_nhds_unique ((hcoeff (-k)).congr fun n ↦ hreal n k)
    ((continuous_star.tendsto _).comp (hcoeff k))

private theorem abs_periodicH2Inner_le (P : ℝ) [hP : Fact (0 < P)] (a b : CircleSobolev 2 ℂ) :
    |periodicH2Inner P a b| ≤
      Real.sqrt (periodicH2EnergySq P a) * Real.sqrt (periodicH2EnergySq P b) := by
  let a0 := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a
  let b0 := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b
  let a1 := CircleSobolev.derivative P (s := 0) (by norm_num)
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a)
  let b1 := CircleSobolev.derivative P (s := 0) (by norm_num)
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) b)
  let a2 := CircleSobolev.derivative P (s := 0) (by norm_num)
    (CircleSobolev.derivative P (s := 1) (by norm_num) a)
  let b2 := CircleSobolev.derivative P (s := 0) (by norm_num)
    (CircleSobolev.derivative P (s := 1) (by norm_num) b)
  have htri : |periodicH2Inner P a b| ≤
      P * (‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ + ‖a2‖ * ‖b2‖) := by
    rw [periodicH2Inner, abs_mul, abs_of_pos hP.out]
    refine mul_le_mul_of_nonneg_left ?_ hP.out.le
    change |realInner a0 b0 + realInner a1 b1 + realInner a2 b2| ≤ _
    linarith [abs_add_le (realInner a0 b0 + realInner a1 b1) (realInner a2 b2),
      abs_add_le (realInner a0 b0) (realInner a1 b1),
      abs_realInner_le a0 b0, abs_realInner_le a1 b1, abs_realInner_le a2 b2]
  have hcs : (P * (‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ + ‖a2‖ * ‖b2‖)) ^ 2 ≤
      periodicH2EnergySq P a * periodicH2EnergySq P b := by
    rw [periodicH2EnergySq_def, periodicH2EnergySq_def]
    change (P * (‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ + ‖a2‖ * ‖b2‖)) ^ 2 ≤
      (P * (‖a0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2)) * (P * (‖b0‖ ^ 2 + ‖b1‖ ^ 2 + ‖b2‖ ^ 2))
    have h3 : (‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ + ‖a2‖ * ‖b2‖) ^ 2 ≤
        (‖a0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2) * (‖b0‖ ^ 2 + ‖b1‖ ^ 2 + ‖b2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a0‖ * ‖b1‖ - ‖a1‖ * ‖b0‖),
        sq_nonneg (‖a0‖ * ‖b2‖ - ‖a2‖ * ‖b0‖),
        sq_nonneg (‖a1‖ * ‖b2‖ - ‖a2‖ * ‖b1‖)]
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg P); linarith
  rw [← Real.sqrt_mul (periodicH2EnergySq_nonneg P a)]
  exact htri.trans (Real.le_sqrt_of_sq_le hcs)

/-- Strong $H^2$ convergence from $H^0$ convergence, uniform energy bound, and energy limsup. -/
theorem tendsto_h2_of_tendsto_h0_and_limsup_energy_le (P : ℝ) [Fact (0 < P)]
    {α : Type*} {l : Filter α} {u : α → CircleSobolev 2 ℂ} {a : CircleSobolev 2 ℂ}
    (hbd : ∃ M, ∀ᶠ x in l, periodicH2EnergySq P (u x) ≤ M)
    (htend : Tendsto (fun x ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u x)) l
      (𝓝 (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)))
    (hlim : ∀ ε > 0, ∀ᶠ x in l, periodicH2EnergySq P (u x) ≤ periodicH2EnergySq P a + ε) :
    Tendsto u l (𝓝 a) := by
  obtain ⟨c, C, hc, hC, hequiv⟩ := exists_periodicH2EnergySq_equiv P
  obtain ⟨M, hM⟩ := hbd
  set B : ℝ := 2 * periodicH2EnergySq P a + 2 * max M 1
  have hB_pos : 0 < B := by linarith [periodicH2EnergySq_nonneg P a, le_max_right M 1]
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := c * (ε / 2) ^ 2; have hδ : 0 < δ := mul_pos hc (by positivity)
  have htail_lim : Tendsto (fun K : ℕ ↦ periodicH2EnergySq P (a - projN 2 K a)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ periodicH2EnergySq_nonneg P _) (fun _ ↦ (hequiv _).2) (by
      have hsub : Tendsto (fun K : ℕ ↦ ‖a - projN 2 K a‖) atTop (𝓝 0) := by
        simpa [tendsto_iff_norm_sub_tendsto_zero, norm_sub_rev] using tendsto_projN 2 a
      simpa using (hsub.pow 2).const_mul C)
  obtain ⟨K, hK⟩ := (htail_lim.eventually (ge_mem_nhds
    (show (0 : ℝ) < (δ / (8 * Real.sqrt B)) ^ 2 by positivity))).exists
  have hsqrtK : Real.sqrt B * Real.sqrt (periodicH2EnergySq P (a - projN 2 K a)) ≤ δ / 8 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, hK⟩)
      (Real.sqrt_nonneg _)).trans_eq (by field_simp [(Real.sqrt_pos.mpr hB_pos).ne'])
  have hproj_in : ∀ v : CircleSobolev 2 ℂ,
      periodicH2Inner P v (projN 2 K a) = periodicH2Inner P (projN 2 K v) (projN 2 K a) := by
    have hidem : ∀ w : CircleSobolev 0 ℂ, projN 0 K (projN 0 K w) = projN 0 K w := fun w ↦
      CircleSobolev.ext (funext fun n ↦ by simp only [coeff_projN]; split_ifs <;> rfl)
    intro v; simp only [periodicH2Inner, inclusion_projN, derivative_projN]
    conv_rhs => rw [realInner_projN_left, realInner_projN_left, realInner_projN_left,
      hidem, hidem, hidem]
  have hproj_norm : ∀ v : CircleSobolev 2 ℂ, ‖projN 2 K v‖ ≤
      (1 + (K : ℝ)) ^ 2 * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) v‖ := fun v ↦ by
    refine CircleSobolev.norm_le_of_forall_le fun n ↦ ?_
    simp only [coeff_projN, CircleSobolev.coeff_inclusion, CircleSobolev.weight_zero_left, one_mul]
    split_ifs with hn
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [CircleSobolev.weight_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hna : |(n : ℝ)| ≤ (K : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast hn
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · rw [norm_zero, mul_zero]; positivity
  set L : ℝ := Real.sqrt C * (1 + (K : ℝ)) ^ 2 * Real.sqrt (periodicH2EnergySq P a) + 1
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hfin_ev : ∀ᶠ x in l, |periodicH2Inner P (a - u x) (projN 2 K a)| ≤ δ / 8 := by
    have h0 : Tendsto (fun x ↦ ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (a - u x)‖)
        l (𝓝 0) := by
      simpa only [map_sub, norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp htend
    filter_upwards [h0.eventually (ge_mem_nhds (show (0 : ℝ) < δ / (8 * L) by positivity))]
      with x hx
    have h1 := (abs_periodicH2Inner_le P (projN 2 K (a - u x)) (projN 2 K a)).trans
      (mul_le_mul (Real.sqrt_le_sqrt (hequiv _).2)
        (Real.sqrt_le_sqrt (periodicH2EnergySq_projN_le P K a)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
    rw [← hproj_in, Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)] at h1
    have h2 : Real.sqrt C * ‖projN 2 K (a - u x)‖ * Real.sqrt (periodicH2EnergySq P a) ≤
        L * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (a - u x)‖ := by
      have := mul_le_mul_of_nonneg_left (hproj_norm (a - u x))
        (show 0 ≤ Real.sqrt C * Real.sqrt (periodicH2EnergySq P a) by positivity)
      dsimp only [L]
      nlinarith [norm_nonneg (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (a - u x))]
    exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left hx hL0.le).trans_eq
      (by field_simp [hL0.ne']))
  filter_upwards [hM, hlim (δ / 4) (by positivity), hfin_ev] with x hxM hxlim hxfin
  have hsub_bd : periodicH2EnergySq P (a - u x) ≤ B := by
    have hsq := sq_nonneg (Real.sqrt (periodicH2EnergySq P a) -
      Real.sqrt (periodicH2EnergySq P (u x)))
    rw [sub_sq, Real.sq_sqrt (periodicH2EnergySq_nonneg P a),
      Real.sq_sqrt (periodicH2EnergySq_nonneg P (u x))] at hsq
    linarith [periodicH2EnergySq_sub P a (u x), abs_periodicH2Inner_le P a (u x),
      neg_abs_le (periodicH2Inner P a (u x)), hxM.trans (le_max_left M 1)]
  have htail_x : |periodicH2Inner P (a - u x) (a - projN 2 K a)| ≤ δ / 8 :=
    (abs_periodicH2Inner_le P _ _).trans
      ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsub_bd) (Real.sqrt_nonneg _)).trans hsqrtK)
  have hsplit : periodicH2Inner P (a - u x) a =
      periodicH2Inner P (a - u x) (projN 2 K a) +
        periodicH2Inner P (a - u x) (a - projN 2 K a) := by
    have hadd : ∀ v w₁ w₂ : CircleSobolev 2 ℂ,
        periodicH2Inner P v (w₁ + w₂) = periodicH2Inner P v w₁ + periodicH2Inner P v w₂ :=
      fun _ _ _ ↦ by simp only [periodicH2Inner, map_add, realInner_add_right]; ring
    rw [← hadd, add_sub_cancel]
  have hlinL : periodicH2Inner P (a - u x) a =
      periodicH2EnergySq P a - periodicH2Inner P (u x) a := by
    simp only [periodicH2Inner, periodicH2EnergySq_def, map_sub, realInner_sub_left, realInner_self]
    ring
  have hEn : periodicH2EnergySq P (u x - a) ≤ δ := by
    have h2 : |periodicH2Inner P (a - u x) a| ≤ δ / 4 := by
      rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
    linarith [periodicH2EnergySq_sub P (u x) a, le_abs_self (periodicH2Inner P (a - u x) a)]
  have hnorm_le : ‖u x - a‖ ≤ ε / 2 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      (le_of_mul_le_mul_left ((hequiv (u x - a)).1.trans hEn) hc)
  rw [dist_eq_norm]; linarith

end PeriodicEnergyNorms

end Papers.arxiv_2207_09116

end
