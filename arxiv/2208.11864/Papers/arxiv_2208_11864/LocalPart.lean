/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.AdmissibleCovering
public import Papers.arxiv_2208_11864.BerezhnoiOverlap
public import Papers.arxiv_2208_11864.LocalKernelIntegration

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Part $I_{\beta, L}$ Boundedness on $L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$

Formalizes the local-part Hardy–Littlewood maximal domination, duality, exponential weight
equivalence on the admissible covering $\mathcal{F}, \hat{\mathcal{F}}$, and Berezhnoĭ
bounded-overlap estimate establishing boundedness of $I_{\beta, L}$ on
$L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$ from Section 2 (lines 477–593) of Navas, Pineda, and
Urbina (`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».local_potential_maximal_bound`: pointwise Hardy–Littlewood maximal
  domination $|I_{\beta, L} f(x)| \le C M(f \chi_{\hat{B}_k})(x)$ and local kernel
  integrability on $x \in B_k$.
- `Papers.«arxiv-2208.11864».local_potential_bounded`: a.e. well-definedness and
  $L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$-boundedness of `gaussianRieszLocal d β`.

## Source correspondence

- `main.tex`:
  - Section 2, lines 477–542: dyadic-shell Hardy–Littlewood maximal bounds for $IV$ and $V$
    (`local_potential_maximal_bound`).
  - Section 2, lines 543–593 (`\label{ineq2}`, `\label{ineq3}`, `\label{equiv}`): duality,
    weight equivalence, and Berezhnoĭ overlap (`local_potential_bounded`).
-/

public section

namespace Papers.arxiv_2208_11864

open Filter MeasureTheory MeasureTheory.VariableLebesgue Set
open scoped ENNReal

section LocalPart

private noncomputable def localBallCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hr : 0 < r) : AxisCube d :=
  ⟨x, 2 * r, by positivity⟩

private lemma norm_sub_le_mem_localBallCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hy : ‖y - x‖ ≤ r) : y ∈ (localBallCube x r hr).toSet := by
  intro i; dsimp [localBallCube]
  have hi : |(y - x) i| ≤ ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
  calc |y i - x i| = |(y - x) i| := rfl
    _ ≤ ‖y - x‖ := hi
    _ ≤ r := hy
    _ = 2 * r / 2 := by ring

private lemma localBallCube_volume {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hr : 0 < r) : (localBallCube x r hr).volume = (2 : ℝ) ^ d * r ^ d := by
  rw [AxisCube.volume_def]; simp [localBallCube, mul_pow]

private lemma cube_lintegral_le_maximal {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
    (hE : E ⊆ (localBallCube x r hr).toSet)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hpt : ∀ y ∈ E, φ y ≤ M) :
    ∫⁻ y in E, ENNReal.ofReal (φ y * g y) ≤
      ENNReal.ofReal (M * ((2 : ℝ) ^ d * r ^ d)) * hardyLittlewoodMaximal g x := by
  let Q := localBallCube x r hr
  calc ∫⁻ y in E, ENNReal.ofReal (φ y * g y)
      ≤ ∫⁻ y in E, ENNReal.ofReal (M * g y) :=
        setLIntegral_mono' hE_meas fun y hy ↦
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hpt y hy) (hg_nn y))
    _ ≤ ∫⁻ y in Q.toSet, ENNReal.ofReal (M * g y) := lintegral_mono_set hE
    _ = ∫⁻ y in Q.toSet, ENNReal.ofReal M * ENNReal.ofReal |g y| := by
        refine setLIntegral_congr_fun Q.measurableSet_toSet fun y _ ↦ ?_
        rw [abs_of_nonneg (hg_nn y), ENNReal.ofReal_mul hM]
    _ = ENNReal.ofReal M * ∫⁻ y in Q.toSet, ENNReal.ofReal |g y| :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal M * (ENNReal.ofReal Q.volume * cubeAverageENNReal Q
          (fun y ↦ ENNReal.ofReal |g y|)) := by
        rw [cubeAverageENNReal_def, ← mul_assoc (ENNReal.ofReal Q.volume),
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Q.volume_pos).ne' ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal Q.volume * hardyLittlewoodMaximal g x) := by
        rw [hardyLittlewoodMaximal_def, hardyLittlewoodMaximalENNReal_def]
        have havg_le : cubeAverageENNReal Q (fun y ↦ ENNReal.ofReal |g y|) ≤
            ⨆ (Q' : AxisCube d) (_ : x ∈ Q'.toSet),
              cubeAverageENNReal Q' (fun y ↦ ENNReal.ofReal |g y|) :=
          le_iSup₂ (f := fun (Q' : AxisCube d) (_ : x ∈ Q'.toSet) ↦
            cubeAverageENNReal Q' (fun y ↦ ENNReal.ofReal |g y|)) Q Q.center_mem_toSet
        gcongr
    _ = ENNReal.ofReal (M * ((2 : ℝ) ^ d * r ^ d)) * hardyLittlewoodMaximal g x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hM, localBallCube_volume]

private lemma localKernelK3_lintegral_le_maximal (d : ℕ) [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ y, 0 ≤ g y) :
    ∫⁻ y in hyperbolicBall d x, ENNReal.ofReal (localKernelK3 d x y * g y) ≤
      ENNReal.ofReal (4 * (d : ℝ) * (2 : ℝ) ^ (2 * d - 1)) * hardyLittlewoodMaximal g x := by
  have hd_ge1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hrad_pos : 0 < hyperbolicRadius x := hyperbolicRadius_pos x
  let r : ℝ := (d : ℝ) * hyperbolicRadius x
  have hr_pos : 0 < r := mul_pos hd_rpos hrad_pos
  have hxr_le : (‖x‖ + 1) * r ≤ 2 * (d : ℝ) := by
    dsimp only [r]
    by_cases hx1 : ‖x‖ ≤ 1
    · have hrad_le1 : hyperbolicRadius x ≤ 1 := hyperbolicRadius_le_one x
      have h1 : ‖x‖ + 1 ≤ 2 := by linarith
      calc (‖x‖ + 1) * ((d : ℝ) * hyperbolicRadius x)
          ≤ 2 * ((d : ℝ) * 1) := by gcongr
        _ = 2 * (d : ℝ) := by ring
    · push Not at hx1
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx1
      have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
      have hmin : hyperbolicRadius x ≤ 1 / ‖x‖ := by
        rw [hyperbolicRadius_of_ne_zero hx_ne]
        exact min_le_right _ _
      have h1 : (‖x‖ + 1) * (1 / ‖x‖) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ hx_pos]; linarith
      calc (‖x‖ + 1) * ((d : ℝ) * hyperbolicRadius x)
          ≤ (‖x‖ + 1) * ((d : ℝ) * (1 / ‖x‖)) := by gcongr
        _ = (d : ℝ) * ((‖x‖ + 1) * (1 / ‖x‖)) := by ring
        _ ≤ (d : ℝ) * 2 := mul_le_mul_of_nonneg_left h1 hd_rpos.le
        _ = 2 * (d : ℝ) := by ring
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    {y | ((2 : ℝ) ^ (k + 1))⁻¹ * r < ‖x - y‖ ∧ ‖x - y‖ ≤ ((2 : ℝ) ^ k)⁻¹ * r}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (isOpen_lt continuous_const (continuous_const.sub continuous_id).norm).measurableSet.inter
      (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  have hcover : hyperbolicBall d x \ {x} ⊆ ⋃ k : ℕ, S k := by
    intro y hy
    have hy_ball : ‖x - y‖ < r := by
      simpa [hyperbolicBall_def, Metric.mem_ball, dist_comm, dist_eq_norm, r] using hy.1
    have hyx_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy.2))
    have hgt1 : 1 < r / ‖x - y‖ := (one_lt_div hyx_pos).mpr hy_ball
    obtain ⟨N, hN⟩ := exists_nat_gt (r / ‖x - y‖)
    have hpow_ex : ∃ n : ℕ, r / ‖x - y‖ < (2 : ℝ) ^ (n + 1) :=
      ⟨N, hN.trans_le (by
        have : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
          have h1 : N < 2 ^ (N + 1) :=
            (Nat.lt_two_pow_self (n := N)).trans (Nat.pow_lt_pow_right one_lt_two (by omega))
          exact_mod_cast h1
        exact this.le)⟩
    classical
    let k := Nat.find hpow_ex
    have hk_hi : r / ‖x - y‖ < (2 : ℝ) ^ (k + 1) := Nat.find_spec hpow_ex
    have hk_lo : (2 : ℝ) ^ k ≤ r / ‖x - y‖ := by
      cases hk_eq : k with
      | zero => simpa using hgt1.le
      | succ k' =>
          by_contra hlt
          push Not at hlt
          have hlt_k : k' < Nat.find hpow_ex := by change k' < k; omega
          exact Nat.find_min hpow_ex hlt_k hlt
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      rw [inv_mul_eq_div, div_lt_iff₀ hpos, mul_comm, ← div_lt_iff₀ hyx_pos]
      exact hk_hi
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm, ← le_div_iff₀ hyx_pos]
      exact hk_lo
  have hsplit_eq : (∫⁻ y in hyperbolicBall d x, ENNReal.ofReal (localKernelK3 d x y * g y)) =
      ∫⁻ y in hyperbolicBall d x \ {x}, ENNReal.ofReal (localKernelK3 d x y * g y) := by
    have hae : (volume.restrict (hyperbolicBall d x)) =
        volume.restrict (hyperbolicBall d x \ {x}) := by
      refine (Measure.restrict_congr_set ?_).symm
      filter_upwards [ae_ne_of_neZero x] with y hy
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
    rw [hae]
  have hshell : ∀ k : ℕ,
      (∫⁻ y in S k, ENNReal.ofReal (localKernelK3 d x y * g y)) ≤
        ENNReal.ofReal (2 * (d : ℝ) * (2 : ℝ) ^ (2 * d - 1) * (1 / 2 : ℝ) ^ k) *
          hardyLittlewoodMaximal g x := by
    intro k
    let rk : ℝ := ((2 : ℝ) ^ k)⁻¹ * r
    have hrk_pos : 0 < rk := by positivity
    let Mk : ℝ := (‖x‖ + 1) * ((2 : ℝ) ^ (k + 1) / r) ^ (d - 1)
    have hMk_nn : 0 ≤ Mk := by positivity
    have hboundk : (∫⁻ y in S k, ENNReal.ofReal (localKernelK3 d x y * g y)) ≤
        ENNReal.ofReal (Mk * ((2 : ℝ) ^ d * rk ^ d)) * hardyLittlewoodMaximal g x := by
      refine cube_lintegral_le_maximal hrk_pos hMk_nn hg_nn (hS_meas k) (fun y hy ↦ ?_)
        (fun y hy ↦ ?_)
      · refine norm_sub_le_mem_localBallCube hrk_pos ?_
        rw [norm_sub_rev]; exact hy.2
      · rw [localKernelK3_def]
        have hlo : ((2 : ℝ) ^ (k + 1))⁻¹ * r < ‖x - y‖ := hy.1
        have hlo_pos : 0 < ((2 : ℝ) ^ (k + 1))⁻¹ * r := by positivity
        have hinv_le : ‖x - y‖⁻¹ ≤ (2 : ℝ) ^ (k + 1) / r := by
          rw [inv_le_iff_one_le_mul₀ (hlo_pos.trans hlo)]
          calc 1 = (((2 : ℝ) ^ (k + 1))⁻¹ * r) * ((2 : ℝ) ^ (k + 1) / r) := by
                field_simp [hr_pos.ne']
            _ ≤ ‖x - y‖ * ((2 : ℝ) ^ (k + 1) / r) :=
                mul_le_mul_of_nonneg_right hlo.le (by positivity)
            _ = ((2 : ℝ) ^ (k + 1) / r) * ‖x - y‖ := mul_comm _ _
        have hcast_exp : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hd_ge1, Nat.cast_one]
        rw [div_eq_mul_inv, hcast_exp, Real.rpow_natCast, ← inv_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_le _)
          (by positivity)
    have hMk_prod : Mk * ((2 : ℝ) ^ d * rk ^ d) ≤
        2 * (d : ℝ) * (2 : ℝ) ^ (2 * d - 1) * (1 / 2 : ℝ) ^ k := by
      have hid_pow :
          ((2 : ℝ) ^ (k + 1) / r) ^ (d - 1) * ((2 : ℝ) ^ d * (((2 : ℝ) ^ k)⁻¹ * r) ^ d) =
            r * (2 : ℝ) ^ (2 * d - 1) * (1 / 2 : ℝ) ^ k := by
        have hd_split : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_ge1).symm
        have hr_pow : r ^ d = r * r ^ (d - 1) := by
          conv_lhs => rw [hd_split, pow_succ']
        have h2_d : (2 : ℝ) ^ (2 * d - 1) = (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ d := by
          rw [← pow_add]; congr 1; omega
        have h2pow_eq : (2 : ℝ) ^ ((k + 1) * (d - 1)) =
            (2 : ℝ) ^ (k * (d - 1)) * (2 : ℝ) ^ (d - 1) := by
          rw [← pow_add]; congr 1; ring
        have h2kd_eq : (2 : ℝ) ^ (k * d) = (2 : ℝ) ^ (k * (d - 1)) * (2 : ℝ) ^ k := by
          rw [← pow_add]; congr 1
          conv_lhs => rw [hd_split, mul_add, mul_one]
        calc ((2 : ℝ) ^ (k + 1) / r) ^ (d - 1) * ((2 : ℝ) ^ d * (((2 : ℝ) ^ k)⁻¹ * r) ^ d)
            = ((2 : ℝ) ^ (k + 1)) ^ (d - 1) / r ^ (d - 1) *
                ((2 : ℝ) ^ d * (((2 : ℝ) ^ k)⁻¹ ^ d * r ^ d)) := by
              rw [div_pow]; congr 2; exact mul_pow _ _ _
          _ = (2 : ℝ) ^ ((k + 1) * (d - 1)) / r ^ (d - 1) *
                ((2 : ℝ) ^ d * (((2 : ℝ) ^ (k * d))⁻¹ * (r * r ^ (d - 1)))) := by
              rw [← pow_mul, inv_pow, ← pow_mul, hr_pow]
          _ = ((2 : ℝ) ^ (k * (d - 1)) * (2 : ℝ) ^ (d - 1)) / r ^ (d - 1) *
                ((2 : ℝ) ^ d * (((2 : ℝ) ^ (k * (d - 1)) * (2 : ℝ) ^ k)⁻¹ *
                  (r * r ^ (d - 1)))) := by
              rw [h2pow_eq, h2kd_eq]
          _ = r * ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ k := by
              rw [one_div, inv_pow]; field_simp [hr_pos.ne']
          _ = r * (2 : ℝ) ^ (2 * d - 1) * (1 / 2 : ℝ) ^ k := by rw [← h2_d]
      calc Mk * ((2 : ℝ) ^ d * rk ^ d)
          = (‖x‖ + 1) * (((2 : ℝ) ^ (k + 1) / r) ^ (d - 1) *
              ((2 : ℝ) ^ d * (((2 : ℝ) ^ k)⁻¹ * r) ^ d)) := by dsimp [Mk, rk]; ring
        _ = ((‖x‖ + 1) * r) * (2 : ℝ) ^ (2 * d - 1) * (1 / 2 : ℝ) ^ k := by
              rw [hid_pow]; ring
        _ ≤ (2 * (d : ℝ)) * (2 : ℝ) ^ (2 * d - 1) * (1 / 2 : ℝ) ^ k := by gcongr
    exact hboundk.trans (by gcongr)
  let w : ℕ → ℝ := fun k ↦ 2 * (d : ℝ) * (2 : ℝ) ^ (2 * d - 1) * (1 / 2 : ℝ) ^ k
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by dsimp [w]; positivity
  have hw_sum : Summable w := summable_geometric_two.mul_left _
  have hw_tsum : ∑' k : ℕ, w k = 4 * (d : ℝ) * (2 : ℝ) ^ (2 * d - 1) := by
    dsimp [w]; rw [tsum_mul_left, tsum_geometric_two]; ring
  calc ∫⁻ y in hyperbolicBall d x, ENNReal.ofReal (localKernelK3 d x y * g y)
      = ∫⁻ y in hyperbolicBall d x \ {x}, ENNReal.ofReal (localKernelK3 d x y * g y) :=
        hsplit_eq
    _ ≤ ∫⁻ y in ⋃ k : ℕ, S k, ENNReal.ofReal (localKernelK3 d x y * g y) :=
        lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ y in S k, ENNReal.ofReal (localKernelK3 d x y * g y) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (w k) * hardyLittlewoodMaximal g x := tsum_le_tsum hshell
    _ = (∑' k : ℕ, ENNReal.ofReal (w k)) * hardyLittlewoodMaximal g x := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (∑' k : ℕ, w k) * hardyLittlewoodMaximal g x := by
        rw [ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]
    _ = ENNReal.ofReal (4 * (d : ℝ) * (2 : ℝ) ^ (2 * d - 1)) * hardyLittlewoodMaximal g x := by
        rw [hw_tsum]

private lemma gaussian_heat_lintegral_le_maximal (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ), 0 < u →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ), (∀ y, 0 ≤ g y) →
        ∫⁻ y : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2) * g y) ≤
          ENNReal.ofReal C * hardyLittlewoodMaximal g x := by
  obtain ⟨C₁, hC₁, hdec1⟩ := exp_rpow_mul_exp_neg_sq_le (α := 2 * (d : ℝ) + 1) (c := 1 / 2)
    (by positivity) (by norm_num)
  let C : ℝ := (2 : ℝ) ^ d + 2 * ((4 : ℝ) ^ d * C₁)
  refine ⟨C, by positivity, fun u hu x g hg_nn ↦ ?_⟩
  let s : ℝ := Real.sqrt u
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu
  have hsd_eq : s ^ d = u ^ ((d : ℝ) / 2) := by
    dsimp [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1; ring
  let D : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    match n with
    | 0 => {y | ‖x - y‖ ≤ s}
    | k + 1 => {y | (2 : ℝ) ^ k * s < ‖x - y‖ ∧ ‖x - y‖ ≤ (2 : ℝ) ^ (k + 1) * s}
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n ↦ by
    cases n with
    | zero =>
        exact (isClosed_le (continuous_const.sub continuous_id).norm
          continuous_const).measurableSet
    | succ k =>
        exact (isOpen_lt continuous_const
          (continuous_const.sub continuous_id).norm).measurableSet.inter
          (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  have hcover : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ n : ℕ, D n := by
    intro y _
    by_cases h0 : ‖x - y‖ ≤ s
    · exact Set.mem_iUnion.mpr ⟨0, h0⟩
    · push Not at h0
      have hgt1 : 1 < ‖x - y‖ / s := (one_lt_div hs_pos).mpr h0
      obtain ⟨N, hN⟩ := exists_nat_gt (‖x - y‖ / s)
      have hpow_ex : ∃ n : ℕ, ‖x - y‖ / s ≤ (2 : ℝ) ^ n :=
        ⟨N, hN.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)⟩
      classical
      let m := Nat.find hpow_ex
      have hm_spec : ‖x - y‖ / s ≤ (2 : ℝ) ^ m := Nat.find_spec hpow_ex
      have hm_ne0 : m ≠ 0 := fun hm0 ↦ by rw [hm0, pow_zero] at hm_spec; linarith
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
      rw [hk_eq] at hm_spec
      have hk_lt : (2 : ℝ) ^ k < ‖x - y‖ / s := by
        by_contra hle; push Not at hle
        exact Nat.find_min hpow_ex (show k < m by omega) hle
      refine Set.mem_iUnion.mpr ⟨k + 1, ?_, ?_⟩
      · rw [lt_div_iff₀ hs_pos] at hk_lt; exact hk_lt
      · rw [div_le_iff₀ hs_pos] at hm_spec; exact hm_spec
  let w : ℕ → ℝ := fun n ↦ match n with
    | 0 => (2 : ℝ) ^ d
    | k + 1 => (4 : ℝ) ^ d * C₁ * (1 / 2 : ℝ) ^ k
  have hw_nn : ∀ n, 0 ≤ w n := fun n ↦ by cases n <;> dsimp [w] <;> positivity
  have hshell : ∀ n,
      (∫⁻ y in D n, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2) * g y)) ≤
        ENNReal.ofReal (w n) * hardyLittlewoodMaximal g x := by
    intro n; cases n with
    | zero =>
        have hM0 : 0 ≤ (u ^ ((d : ℝ) / 2))⁻¹ := by positivity
        have hbound0 := cube_lintegral_le_maximal
          (φ := fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2))
          hs_pos hM0 hg_nn (hD_meas 0)
          (fun y hy ↦ norm_sub_le_mem_localBallCube hs_pos (by rwa [norm_sub_rev]))
          (fun y _ ↦ by
            calc Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)
                ≤ 1 / u ^ ((d : ℝ) / 2) :=
                  div_le_div_of_nonneg_right
                    (Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity))
                    (by positivity)
              _ = (u ^ ((d : ℝ) / 2))⁻¹ := one_div _)
        have heq0 : (u ^ ((d : ℝ) / 2))⁻¹ * ((2 : ℝ) ^ d * s ^ d) = w 0 := by
          rw [hsd_eq]
          have hupos : 0 < u ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hu _
          dsimp [w]; field_simp [hupos.ne']
        rwa [heq0] at hbound0
    | succ k =>
        let rk : ℝ := (2 : ℝ) ^ (k + 1) * s
        have hrk_pos : 0 < rk := by positivity
        let M : ℝ := Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ 2) / u ^ ((d : ℝ) / 2)
        have hM_nn : 0 ≤ M := by positivity
        have hboundk := cube_lintegral_le_maximal
          (φ := fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2))
          hrk_pos hM_nn hg_nn (hD_meas (k + 1))
          (fun y hy ↦ norm_sub_le_mem_localBallCube hrk_pos (by rw [norm_sub_rev]; exact hy.2))
          (fun y hy ↦ by
            refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hu.le _)
            have hnorm_sq : ((2 : ℝ) ^ k) ^ 2 * u ≤ ‖x - y‖ ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hy.1.le 2
              rw [mul_pow, Real.sq_sqrt hu.le] at h1
              exact h1
            rw [neg_div, neg_mul, neg_le_neg_iff, show (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ 2 =
              ((2 : ℝ) ^ k) ^ 2 * u / (2 * u) by field_simp [hu.ne']]
            exact div_le_div_of_nonneg_right hnorm_sq (by positivity))
        have hdec := hdec1 ((2 : ℝ) ^ k) (by positivity)
        have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
        have hpow_le : ((2 : ℝ) ^ k) ^ d ≤ ((2 : ℝ) ^ k) ^ (2 * d) :=
          pow_le_pow_right₀ h2k_ge1 (by omega)
        have hrpow_id : ((2 : ℝ) ^ k) ^ (2 * (d : ℝ) + 1) =
            ((2 : ℝ) ^ k) ^ (2 * d) * (2 : ℝ) ^ k := by
          have hexp : 2 * (d : ℝ) + 1 = (2 * d : ℕ) + (1 : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_add_one (by positivity), Real.rpow_natCast]
        rw [hrpow_id] at hdec
        have hvol_le : M * ((2 : ℝ) ^ d * rk ^ d) ≤ w (k + 1) := by
          have hupos : 0 < u ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hu _
          have hrk_pow : rk ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d * u ^ ((d : ℝ) / 2) := by
            dsimp [rk]
            rw [mul_pow, pow_succ', mul_pow, hsd_eq]
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have h4eq : (4 : ℝ) ^ d = (2 : ℝ) ^ (2 * d) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          calc M * ((2 : ℝ) ^ d * rk ^ d)
              = (2 : ℝ) ^ (2 * d) * (((2 : ℝ) ^ k) ^ d *
                  Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ 2)) := by
                dsimp [M]; rw [hrk_pow, show (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d by
                  rw [← pow_add]; congr 1; omega]
                field_simp [hupos.ne']
            _ ≤ (4 : ℝ) ^ d * (((2 : ℝ) ^ k) ^ (2 * d) *
                  Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ 2)) := by
                rw [h4eq]
                gcongr
            _ = (4 : ℝ) ^ d * ((((2 : ℝ) ^ k) ^ (2 * d) * (2 : ℝ) ^ k *
                  Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ 2)) * (1 / 2 : ℝ) ^ k) := by
                rw [one_div, inv_pow]; field_simp [h2k_pos.ne']
            _ ≤ (4 : ℝ) ^ d * (C₁ * (1 / 2 : ℝ) ^ k) := by
                gcongr
            _ = w (k + 1) := by dsimp [w]; ring
        exact hboundk.trans (by gcongr)
  have hw_sum : Summable w := by
    rw [← summable_nat_add_iff 1]
    exact summable_geometric_two.mul_left ((4 : ℝ) ^ d * C₁)
  have hw_tsum : ∑' n : ℕ, w n = C := by
    rw [Summable.tsum_eq_zero_add hw_sum]
    have htail : ∑' k : ℕ, w (k + 1) = 2 * ((4 : ℝ) ^ d * C₁) := by
      dsimp [w]; rw [tsum_mul_left, tsum_geometric_two]; ring
    rw [htail]
  calc ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2) * g y)
      = ∫⁻ y in (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2) * g y) :=
        Measure.restrict_univ.symm ▸ rfl
    _ ≤ ∫⁻ y in ⋃ n : ℕ, D n,
          ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2) * g y) :=
        lintegral_mono_set hcover
    _ ≤ ∑' n : ℕ, ∫⁻ y in D n,
          ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2) * g y) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (w n) * hardyLittlewoodMaximal g x := tsum_le_tsum hshell
    _ = (∑' n : ℕ, ENNReal.ofReal (w n)) * hardyLittlewoodMaximal g x := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (∑' n : ℕ, w n) * hardyLittlewoodMaximal g x := by
        rw [ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]
    _ = ENNReal.ofReal C * hardyLittlewoodMaximal g x := by rw [hw_tsum]

private lemma localKernelK2_lintegral_le_maximal (d : ℕ) [NeZero d] {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ y, 0 ≤ g y) → AEStronglyMeasurable g volume →
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (localKernelK2 d β (x - y) * g y) ≤
        ENNReal.ofReal C * hardyLittlewoodMaximal g x := by
  obtain ⟨C_G, hC_G, hheat⟩ := gaussian_heat_lintegral_le_maximal d
  have hint_gamma := lemma_gamma_log_sqrt_integrable (α := β / 2) (half_pos hβ)
  let I_β : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1)
  have hI_nn : 0 ≤ I_β := setIntegral_nonneg measurableSet_Ioo fun u hu ↦
    Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _
  let C : ℝ := C_G * max 1 I_β
  refine ⟨C, by positivity, fun x g hg_nn hg_meas ↦ ?_⟩
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal ((-Real.log (Real.sqrt (1 - q.1))) ^ (β / 2 - 1)) *
      ENNReal.ofReal (Real.exp (-‖x - q.2‖ ^ 2 / (2 * q.1)) / q.1 ^ ((d : ℝ) / 2) * g q.2)
  have hF_meas : AEMeasurable F ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
    have hm1 : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((-Real.log (Real.sqrt (1 - q.1))) ^ (β / 2 - 1))) :=
      (ENNReal.measurable_ofReal.comp
        ((((measurable_const.sub measurable_id).sqrt.log.neg).pow_const
          (β / 2 - 1)))).comp measurable_fst
    have hm2 : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-‖x - q.2‖ ^ 2 / (2 * q.1)) / q.1 ^ ((d : ℝ) / 2)) :=
      (Real.measurable_exp.comp
        (((continuous_const.sub continuous_snd).norm.measurable.pow_const 2).neg.div
          (measurable_const.mul measurable_fst))).div (measurable_fst.pow_const _)
    have hm3 : AEMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ g q.2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) :=
      hg_meas.comp_snd.aemeasurable
    exact hm1.aemeasurable.mul
      (ENNReal.measurable_ofReal.comp_aemeasurable (hm2.aemeasurable.mul hm3))
  have hae_repr : (fun y ↦ ENNReal.ofReal (localKernelK2 d β (x - y) * g y)) =ᵐ[volume]
      fun y ↦ ∫⁻ u in Set.Ioo (0 : ℝ) 1, F (u, y) := by
    filter_upwards [ae_ne_of_neZero x] with y hyx
    have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
    have hc_xy : 0 < ‖x - y‖ ^ 2 / 2 := by positivity
    have hK2_int : Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
        (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      simpa [show ∀ u, (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
          (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)) =
          ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) / u ^ ((d : ℝ) / 2)) *
            Real.exp (-(‖x - y‖ ^ 2 / 2) / u) from fun u ↦ by ring_nf] using
        integrable_neg_log_sqrt_mul_exp_div (γ := β / 2 - 1) (k := (d : ℝ) / 2) (by linarith)
          (by positivity) hc_xy
    have hK2_of : ENNReal.ofReal (localKernelK2 d β (x - y)) =
        ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
            (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2))) := by
      rw [localKernelK2_def]
      exact ofReal_integral_eq_lintegral_ofReal hK2_int
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
          mul_nonneg (Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _)
            (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _)))
    rw [ENNReal.ofReal_mul (localKernelK2_nonneg d β (x - y)), hK2_of,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1_nn : 0 ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) :=
      Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _
    have h2_nn : 0 ≤ Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2) :=
      div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _)
    dsimp only [F]
    rw [ENNReal.ofReal_mul h1_nn, ENNReal.ofReal_mul h2_nn, mul_assoc]
  calc ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (localKernelK2 d β (x - y) * g y)
      = ∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ u in Set.Ioo (0 : ℝ) 1, F (u, y) :=
        lintegral_congr_ae hae_repr
    _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ y : EuclideanSpace ℝ (Fin d), F (u, y) :=
        (lintegral_lintegral_swap hF_meas).symm
    _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1)) *
            ∫⁻ y : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2) * g y) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        dsimp only [F]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1)) *
            (ENNReal.ofReal C_G * hardyLittlewoodMaximal g x) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
        gcongr
        exact hheat u hu.1 x g hg_nn
    _ = (∫⁻ u in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1))) *
          (ENNReal.ofReal C_G * hardyLittlewoodMaximal g x) := by
        have hm1_u : Measurable (fun u : ℝ ↦
            ENNReal.ofReal ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1))) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_const.sub measurable_id).sqrt.log.neg).pow_const (β / 2 - 1))
        exact lintegral_mul_const (ENNReal.ofReal C_G * hardyLittlewoodMaximal g x) hm1_u
    _ = ENNReal.ofReal I_β * (ENNReal.ofReal C_G * hardyLittlewoodMaximal g x) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_gamma
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
            Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _)]
    _ ≤ ENNReal.ofReal C * hardyLittlewoodMaximal g x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hI_nn]
        gcongr
        calc I_β * C_G = C_G * I_β := mul_comm _ _
          _ ≤ C_G * max 1 I_β := mul_le_mul_of_nonneg_left (le_max_right _ _) hC_G.le
          _ = C := rfl

private lemma aestronglyMeasurable_gaussianRieszKernel_snd (d : ℕ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun y ↦ gaussianRieszKernel d β x y) volume := by
  let P := EuclideanSpace ℝ (Fin d)
  let F : P × ℝ → ℝ := fun q ↦ q.2 ^ (β / 2 - 1) *
    (Real.exp (-‖q.1 - Real.exp (-q.2) • x‖ ^ 2 / (1 - Real.exp (-2 * q.2))) /
      (1 - Real.exp (-2 * q.2)) ^ ((d : ℝ) / 2) - Real.exp (-‖q.1‖ ^ 2))
  have hF_meas : Measurable F := by
    have h2 : Measurable (fun q : P × ℝ ↦ q.1 - Real.exp (-q.2) • x) :=
      measurable_fst.sub
        (((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_snd).smul
          measurable_const)
    have h3 : Measurable (fun q : P × ℝ ↦ 1 - Real.exp (-2 * q.2)) :=
      (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).measurable.comp measurable_snd
    exact (measurable_snd.pow_const _).mul
      ((Real.measurable_exp.comp ((h2.norm.pow_const 2).neg.div h3)).div (h3.pow_const _) |>.sub
        (Real.measurable_exp.comp (measurable_fst.norm.pow_const 2).neg))
  have hm_prod : StronglyMeasurable
      (fun q : P × ℝ ↦ {r : P × ℝ | r.2 ∈ Set.Ioi (0 : ℝ)}.indicator F q) :=
    (hF_meas.indicator (measurableSet_Ioi.preimage measurable_snd)).stronglyMeasurable
  have hint_all := (hm_prod.aestronglyMeasurable
    (μ := volume.prod (volume.restrict (Set.Ioi 0)))).integral_prod_right'
  let c₀ : ℝ := (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2))⁻¹
  refine ((aestronglyMeasurable_const (b := c₀)).mul hint_all).congr
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.mul_apply]; rw [gaussianRieszKernel_def]; congr 1
  have hrew : (fun t : ℝ ↦ {r : P × ℝ | r.2 ∈ Set.Ioi (0 : ℝ)}.indicator F (y, t)) =
      (Set.Ioi (0 : ℝ)).indicator (fun t ↦ F (y, t)) := by
    ext t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht,
        Set.indicator_of_mem (show (y, t) ∈ {r : P × ℝ | r.2 ∈ Set.Ioi (0 : ℝ)} from ht)]
    · rw [Set.indicator_of_notMem ht,
        Set.indicator_of_notMem (show (y, t) ∉ {r : P × ℝ | r.2 ∈ Set.Ioi (0 : ℝ)} from ht)]
  rw [hrew, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_self]

private lemma gaussianRieszLocal_aestronglyMeasurable {d : ℕ} (β : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (gaussianRieszLocal d β f) volume := by
  have hball : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      q.2 ∈ hyperbolicBall d q.1} := by
    simp_rw [hyperbolicBall_def, Metric.mem_ball, dist_eq_norm]
    exact measurableSet_lt (continuous_snd.sub continuous_fst).norm.measurable
      (measurable_const.mul ((measurable_hyperbolicRadius d).comp measurable_fst))
  have h_ind : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r.2 ∈ hyperbolicBall d r.1}.indicator
          (fun r ↦ gaussianRieszKernel d β r.1 r.2 * f r.2) q) (volume.prod volume) :=
    (aemeasurable_gaussianRieszKernel_fn.mul hf_meas.comp_snd).indicator hball
  refine h_ind.integral_prod_right'.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
      {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        r.2 ∈ hyperbolicBall d r.1}.indicator
        (fun r ↦ gaussianRieszKernel d β r.1 r.2 * f r.2) (x, y)) =
      (hyperbolicBall d x).indicator (fun y ↦ gaussianRieszKernel d β x y * f y) := by
    ext y
    by_cases hy : y ∈ hyperbolicBall d x
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
        (show (x, y) ∈ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r.2 ∈ hyperbolicBall d r.1} from hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
        (show (x, y) ∉ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r.2 ∈ hyperbolicBall d r.1} from hy)]
  have hB_meas : MeasurableSet (hyperbolicBall d x) := Metric.isOpen_ball.measurableSet
  rw [hrew, integral_indicator hB_meas, gaussianRieszLocal_def,
    gaussianRieszPotential_def]
  have hmul_ind : (fun y ↦ gaussianRieszKernel d β x y * (hyperbolicBall d x).indicator f y) =
      (hyperbolicBall d x).indicator (fun y ↦ gaussianRieszKernel d β x y * f y) := by
    ext y
    by_cases hy : y ∈ hyperbolicBall d x <;> simp [hy]
  rw [hmul_ind, integral_indicator hB_meas]

/-- **Local Hardy–Littlewood maximal domination** (Section 2, lines 477–542):
for every $d \ge 1$, $\beta > 0$, covering index $k \in \mathbb{N}$, and $x \in B_k \in
\mathcal{F}$, the local part is controlled pointwise by the Hardy–Littlewood maximal function of
$f \chi_{\hat{B}_k}$, and wherever the maximal function is finite the local kernel integral
converges absolutely. -/
theorem local_potential_maximal_bound (d : ℕ) [NeZero d] {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Metric.ball (admissibleBallFamily d k).1 (admissibleBallFamily d k).2 →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, AEStronglyMeasurable f volume →
        (∫⁻ y in hyperbolicBall d x,
            ENNReal.ofReal (|gaussianRieszKernel d β x y| * |f y|) ≤
          ENNReal.ofReal C *
            hardyLittlewoodMaximal
              ((Metric.ball (admissibleDilatedFamily d k).1
                (admissibleDilatedFamily d k).2).indicator f) x) ∧
        (ENNReal.ofReal |gaussianRieszLocal d β f x| ≤
          ENNReal.ofReal C *
            hardyLittlewoodMaximal
              ((Metric.ball (admissibleDilatedFamily d k).1
                (admissibleDilatedFamily d k).2).indicator f) x) ∧
        (hardyLittlewoodMaximal
            ((Metric.ball (admissibleDilatedFamily d k).1
              (admissibleDilatedFamily d k).2).indicator f) x < ⊤ →
          Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
            (volume.restrict (hyperbolicBall d x)) ∧
          |gaussianRieszLocal d β f x| ≤
            C * (hardyLittlewoodMaximal
              ((Metric.ball (admissibleDilatedFamily d k).1
                (admissibleDilatedFamily d k).2).indicator f) x).toReal) := by
  obtain ⟨C_K, hC_K, hker⟩ := local_gaussianRieszKernel_bound d hβ
  obtain ⟨C₂, hC₂, hK2⟩ := localKernelK2_lintegral_le_maximal d hβ
  let C₃ : ℝ := 4 * (d : ℝ) * (2 : ℝ) ^ (2 * d - 1)
  have hC₃ : 0 < C₃ := by
    have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    dsimp [C₃]; positivity
  let C : ℝ := C_K * (C₃ + C₂)
  refine ⟨C, by positivity, fun k x hx f hf_meas ↦ ?_⟩
  let B_dil := Metric.ball (admissibleDilatedFamily d k).1 (admissibleDilatedFamily d k).2
  let g : EuclideanSpace ℝ (Fin d) → ℝ := B_dil.indicator (fun y ↦ |f y|)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp only [g]; by_cases hy : y ∈ B_dil <;> simp [hy]
  have hg_meas : AEStronglyMeasurable g volume :=
    hf_meas.norm.indicator Metric.isOpen_ball.measurableSet
  have hmax_eq : hardyLittlewoodMaximal g x = hardyLittlewoodMaximal (B_dil.indicator f) x := by
    rw [hardyLittlewoodMaximal_def, hardyLittlewoodMaximal_def]
    congr 1; ext y; dsimp only [g]
    by_cases hy : y ∈ B_dil <;> simp [hy]
  have hsub : hyperbolicBall d x ⊆ B_dil :=
    admissibleBallFamily_hyperbolicBall_subset d k hx
  have hK3_meas : Measurable (fun y ↦ localKernelK3 d x y) := by
    simp_rw [localKernelK3_def]
    exact measurable_const.div ((continuous_const.sub continuous_id).norm.measurable.pow_const _)
  have hae_pt : ∀ᵐ y ∂volume.restrict (hyperbolicBall d x),
      ENNReal.ofReal (|gaussianRieszKernel d β x y| * |f y|) ≤
        ENNReal.ofReal C_K *
          (ENNReal.ofReal (localKernelK3 d x y * g y) +
            ENNReal.ofReal (localKernelK2 d β (x - y) * g y)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (ae_ne_of_neZero x)] with y hy hyx
    have hxy : x ≠ y := Ne.symm hyx
    have hpt := hker x y hy hxy
    have hgy : g y = |f y| := Set.indicator_of_mem (hsub hy) _
    rw [← hgy, ← ENNReal.ofReal_add (mul_nonneg (localKernelK3_nonneg d x y) (hg_nn y))
      (mul_nonneg (localKernelK2_nonneg d β (x - y)) (hg_nn y)),
      ← ENNReal.ofReal_mul hC_K.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |gaussianRieszKernel d β x y| * g y
        ≤ (C_K * (localKernelK3 d x y + localKernelK2 d β (x - y))) * g y :=
          mul_le_mul_of_nonneg_right hpt (hg_nn y)
      _ = C_K * (localKernelK3 d x y * g y + localKernelK2 d β (x - y) * g y) := by ring
  have hlint : ∫⁻ y in hyperbolicBall d x,
        ENNReal.ofReal (|gaussianRieszKernel d β x y| * |f y|) ≤
      ENNReal.ofReal C * hardyLittlewoodMaximal (B_dil.indicator f) x := by
    have hm_K3 : AEMeasurable (fun y ↦ ENNReal.ofReal (localKernelK3 d x y * g y))
        (volume.restrict (hyperbolicBall d x)) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hK3_meas.aemeasurable.mul hg_meas.aemeasurable)).mono_measure Measure.restrict_le_self
    have hK3_le := localKernelK3_lintegral_le_maximal d x hg_nn
    have hK2_le : ∫⁻ y in hyperbolicBall d x, ENNReal.ofReal (localKernelK2 d β (x - y) * g y) ≤
        ENNReal.ofReal C₂ * hardyLittlewoodMaximal g x :=
      (setLIntegral_le_lintegral _ _).trans (hK2 x g hg_nn hg_meas)
    rw [← hmax_eq]
    calc ∫⁻ y in hyperbolicBall d x,
          ENNReal.ofReal (|gaussianRieszKernel d β x y| * |f y|)
        ≤ ∫⁻ y in hyperbolicBall d x,
            ENNReal.ofReal C_K * (ENNReal.ofReal (localKernelK3 d x y * g y) +
              ENNReal.ofReal (localKernelK2 d β (x - y) * g y)) := lintegral_mono_ae hae_pt
      _ = ENNReal.ofReal C_K *
            ((∫⁻ y in hyperbolicBall d x, ENNReal.ofReal (localKernelK3 d x y * g y)) +
              ∫⁻ y in hyperbolicBall d x, ENNReal.ofReal (localKernelK2 d β (x - y) * g y)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm_K3]
      _ ≤ ENNReal.ofReal C_K *
            (ENNReal.ofReal C₃ * hardyLittlewoodMaximal g x +
              ENNReal.ofReal C₂ * hardyLittlewoodMaximal g x) := by
          gcongr
      _ = ENNReal.ofReal C * hardyLittlewoodMaximal g x := by
          rw [← add_mul, ← ENNReal.ofReal_add hC₃.le hC₂.le, ← mul_assoc,
            ← ENNReal.ofReal_mul hC_K.le]
  have hfin_part : hardyLittlewoodMaximal (B_dil.indicator f) x < ⊤ →
      Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict (hyperbolicBall d x)) ∧
      |gaussianRieszLocal d β f x| ≤
        C * (hardyLittlewoodMaximal (B_dil.indicator f) x).toReal := by
    intro hm_lt
    have hint : Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict (hyperbolicBall d x)) := by
      refine ⟨((aestronglyMeasurable_gaussianRieszKernel_snd d β x).mul hf_meas).restrict, ?_⟩
      rw [HasFiniteIntegral]
      have hrew : (fun y ↦ ‖gaussianRieszKernel d β x y * f y‖ₑ) =
          fun y ↦ ENNReal.ofReal (|gaussianRieszKernel d β x y| * |f y|) := by
        ext y; rw [Real.eNorm_eq_ofReal_abs, abs_mul]
      rw [hrew]
      exact hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm_lt)
    refine ⟨hint, ?_⟩
    have hloc_eq : gaussianRieszLocal d β f x =
        ∫ y in hyperbolicBall d x, gaussianRieszKernel d β x y * f y := by
      rw [gaussianRieszLocal_def, gaussianRieszPotential_def]
      have hmul_ind : (fun y ↦ gaussianRieszKernel d β x y * (hyperbolicBall d x).indicator f y) =
          (hyperbolicBall d x).indicator (fun y ↦ gaussianRieszKernel d β x y * f y) := by
        ext y; by_cases hy : y ∈ hyperbolicBall d x <;> simp [hy]
      have hB_meas : MeasurableSet (hyperbolicBall d x) := Metric.isOpen_ball.measurableSet
      rw [hmul_ind, integral_indicator hB_meas]
    have habs_int : Integrable (fun y ↦ |gaussianRieszKernel d β x y| * |f y|)
        (volume.restrict (hyperbolicBall d x)) := by
      simpa [Real.norm_eq_abs, abs_mul] using hint.norm
    have hof_norm : ENNReal.ofReal |gaussianRieszLocal d β f x| ≤
        ∫⁻ y in hyperbolicBall d x, ENNReal.ofReal (|gaussianRieszKernel d β x y| * |f y|) := by
      rw [← ofReal_integral_eq_lintegral_ofReal habs_int
        (Eventually.of_forall fun _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hloc_eq, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
      exact Eventually.of_forall fun y ↦ by dsimp only; rw [Real.norm_eq_abs, abs_mul]
    have hof_le : ENNReal.ofReal |gaussianRieszLocal d β f x| ≤
        ENNReal.ofReal (C * (hardyLittlewoodMaximal (B_dil.indicator f) x).toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hm_lt.ne]
      exact hof_norm.trans hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof_le
  refine ⟨hlint, ?_, hfin_part⟩
  by_cases htop : hardyLittlewoodMaximal (B_dil.indicator f) x = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < C)).ne']
    exact le_top
  · have hm_lt : hardyLittlewoodMaximal (B_dil.indicator f) x < ⊤ := lt_top_iff_ne_top.mpr htop
    have hbd := (hfin_part hm_lt).2
    calc ENNReal.ofReal |gaussianRieszLocal d β f x|
        ≤ ENNReal.ofReal (C * (hardyLittlewoodMaximal (B_dil.indicator f) x).toReal) :=
          ENNReal.ofReal_le_ofReal hbd
      _ = ENNReal.ofReal C * hardyLittlewoodMaximal (B_dil.indicator f) x := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop]

private lemma continuous_of_isLocalLogHolder {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hloc : IsLocalLogHolder Set.univ p) : Continuous p := by
  obtain ⟨C₁, hC₁, hbd⟩ := isLocalLogHolder_iff.mp hloc
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨1 / Real.exp (C₁ / ε), by positivity, fun y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simpa [Real.dist_eq] using hε
  · have hdist_pos : 0 < ‖x - y‖ := by
      rw [← dist_eq_norm, dist_comm]; exact dist_pos.mpr (Ne.symm hxy)
    have hexp_lt : Real.exp (C₁ / ε) < 1 / ‖x - y‖ := by
      rw [lt_div_iff₀ hdist_pos, mul_comm]
      exact (lt_div_iff₀ (Real.exp_pos _)).mp
        (by simpa [dist_eq_norm, norm_sub_rev] using hy)
    have hlog_gt : C₁ / ε < Real.log (Real.exp 1 + 1 / ‖x - y‖) := by
      rw [← Real.log_exp (C₁ / ε)]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_pos 1])
    have hlog_pos : 0 < Real.log (Real.exp 1 + 1 / ‖x - y‖) :=
      Real.log_pos (by linarith [Real.one_le_exp zero_le_one, one_div_pos.mpr hdist_pos])
    have hdiv_lt : C₁ / Real.log (Real.exp 1 + 1 / ‖x - y‖) < ε := by
      rw [div_lt_iff₀ hlog_pos]
      have h1 : C₁ = ε * (C₁ / ε) := by field_simp [hε.ne']
      nlinarith
    have hpy := hbd y (Set.mem_univ y) x (Set.mem_univ x)
    rw [norm_sub_rev] at hpy
    simpa [Real.dist_eq] using hpy.trans_lt hdiv_lt

private lemma memP_of_isLocalLogHolder_Icc {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {pMin pMax : ℝ} (hpMin : 1 < pMin) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax)
    (hloc : IsLocalLogHolder Set.univ p) : VariableLebesgue.MemP p := by
  rw [memP_iff]
  refine ⟨(continuous_of_isLocalLogHolder hloc).measurable, ?_, ?_⟩
  · rw [expInfUniv_eq_sInf_range]
    exact hpMin.trans_le (le_csInf (Set.range_nonempty p) fun _ ⟨x, hx⟩ ↦ hx ▸ (hbd x).1)
  · exact ⟨pMax, fun _ ⟨x, hx⟩ ↦ hx ▸ (hbd x).2⟩

private lemma pMin_le_pInf_of_memPGammaInf {d : ℕ} [NeZero d]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {pMin pMax pInf Cγ : ℝ}
    (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) (hCγ : 0 < Cγ)
    (hγ_bd : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → |p x - pInf| ≤ Cγ / ‖x‖ ^ 2) :
    pMin ≤ pInf := by
  by_contra hlt
  push Not at hlt
  have hδ : 0 < pMin - pInf := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (Cγ / (pMin - pInf)))
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let xN : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (N : ℝ) + 1)
  have hxN_norm_ge : (N : ℝ) + 1 ≤ ‖xN‖ := by
    simpa [xN, Real.norm_eq_abs, abs_of_pos hN_pos] using PiLp.norm_apply_le xN i₀
  have hxN_ne : xN ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hbd_xN := hγ_bd xN hxN_ne
  have h1 : pMin - pInf ≤ |p xN - pInf| := by
    linarith [(hbd xN).1, le_abs_self (p xN - pInf)]
  have h2 : Cγ / ‖xN‖ ^ 2 ≤ Cγ / ((N : ℝ) + 1) ^ 2 :=
    div_le_div_of_nonneg_left hCγ.le (sq_pos_of_pos hN_pos)
      (pow_le_pow_left₀ hN_pos.le hxN_norm_ge 2)
  have h3 : Cγ / ((N : ℝ) + 1) ^ 2 < pMin - pInf := by
    rw [div_lt_iff₀ (sq_pos_of_pos hN_pos), mul_comm, ← div_lt_iff₀ hδ]
    have hsq : Real.sqrt (Cγ / (pMin - pInf)) ^ 2 < ((N : ℝ) + 1) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg hCγ.le hδ.le)] at hsq
  linarith

private lemma exp_weight_oscillation_on_dilated {d : ℕ} [NeZero d]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {pMin pMax pInf Cγ A : ℝ}
    (hpMin : 1 < pMin) (hpInf : pMin ≤ pInf) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax)
    (hγ_bd : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → |p x - pInf| ≤ Cγ / ‖x‖ ^ 2)
    {c : EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hosc : |‖x‖ ^ 2 - ‖c‖ ^ 2| ≤ A) :
    |‖x‖ ^ 2 / p x - ‖c‖ ^ 2 / pInf| ≤ A / pInf + Cγ / pMin ^ 2 := by
  have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin
  have hpInf_pos : 0 < pInf := hpMin_pos.trans_le hpInf
  have hpx_pos : 0 < p x := hpMin_pos.trans_le (hbd x).1
  have hid : ‖x‖ ^ 2 / p x - ‖c‖ ^ 2 / pInf =
      (‖x‖ ^ 2 - ‖c‖ ^ 2) / pInf + ‖x‖ ^ 2 * (1 / p x - 1 / pInf) := by ring
  have h1 : |(‖x‖ ^ 2 - ‖c‖ ^ 2) / pInf| ≤ A / pInf := by
    rw [abs_div, abs_of_pos hpInf_pos]
    exact div_le_div_of_nonneg_right hosc hpInf_pos.le
  have h2 : |‖x‖ ^ 2 * (1 / p x - 1 / pInf)| ≤ Cγ / pMin ^ 2 := by
    by_cases hx0 : x = 0
    · subst hx0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, abs_zero]
      have hCγ_nn : 0 ≤ Cγ := by
        let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
        let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
        have he_norm : 1 ≤ ‖e‖ := by simpa [e] using PiLp.norm_apply_le e i₀
        have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hpos : 0 ≤ Cγ / ‖e‖ ^ 2 := (abs_nonneg _).trans (hγ_bd e he0)
        by_contra hneg
        push Not at hneg
        have : Cγ / ‖e‖ ^ 2 < 0 := div_neg_of_neg_of_pos hneg (sq_pos_of_pos (by linarith))
        linarith
      positivity
    · have hinv : 1 / p x - 1 / pInf = (pInf - p x) / (p x * pInf) := by
        field_simp [hpx_pos.ne', hpInf_pos.ne']
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), hinv, abs_div,
        abs_of_pos (mul_pos hpx_pos hpInf_pos), abs_sub_comm]
      have hnum : ‖x‖ ^ 2 * |p x - pInf| ≤ Cγ := by
        have hle := mul_le_mul_of_nonneg_left (hγ_bd x hx0) (sq_nonneg ‖x‖)
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        rwa [mul_div_cancel₀ _ (sq_pos_of_pos hx_pos).ne'] at hle
      have hden : pMin ^ 2 ≤ p x * pInf := by
        rw [sq]; exact mul_le_mul (hbd x).1 hpInf hpMin_pos.le hpx_pos.le
      calc ‖x‖ ^ 2 * (|p x - pInf| / (p x * pInf))
          = (‖x‖ ^ 2 * |p x - pInf|) / (p x * pInf) := by ring
        _ ≤ Cγ / (p x * pInf) := div_le_div_of_nonneg_right hnum (mul_pos hpx_pos hpInf_pos).le
        _ ≤ Cγ / pMin ^ 2 := by
            have hCγ_nn : 0 ≤ Cγ := (by positivity : 0 ≤ ‖x‖ ^ 2 * |p x - pInf|).trans hnum
            exact div_le_div_of_nonneg_left hCγ_nn (sq_pos_of_pos hpMin_pos) hden
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Local part $I_{\beta, L}$ boundedness on $L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$**
(Section 2, lines 477–593): for $d \ge 1$, $\beta > 0$, and
$p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \cap LH_0(\mathbb{R}^d)$ with
$1 < p_{\min} \le p(x) \le p_{\max} < \infty$, the local operator `gaussianRieszLocal d β` is
a.e. well-defined and bounded on `MeasureTheory.MemVarLp p · (gaussianMeasure d)`. -/
theorem local_potential_bounded (d : ℕ) [NeZero d] {β pMin pMax : ℝ}
    (hβ : 0 < β) (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hpγ : MemPGammaInf p)
    (hloc : IsLocalLogHolder Set.univ p) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MeasureTheory.MemVarLp p f (gaussianMeasure d) →
      (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
          (volume.restrict (hyperbolicBall d x))) ∧
      MeasureTheory.MemVarLp p (gaussianRieszLocal d β f) (gaussianMeasure d) ∧
      MeasureTheory.varLpNorm p (gaussianRieszLocal d β f) (gaussianMeasure d) ≤
        C * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
  have hp_memP : VariableLebesgue.MemP p := memP_of_isLocalLogHolder_Icc hpMin hbd hloc
  have hp_meas : Measurable p := hp_memP.1
  have hp_pos : ∀ x, 0 < p x := fun x ↦ (zero_lt_one.trans hpMin).trans_le (hbd x).1
  have hp_gm : MeasureTheory.IsBoundedExponent p (gaussianMeasure d) pMin pMax :=
    isBoundedExponent_gaussianMeasure hpMin.le hpMax hp_meas.aemeasurable hbd
  obtain ⟨pInf, _, Cγ, hCγ_pos, hγ_bd⟩ := memPGammaInf_iff.mp hpγ
  have hpInf_ge_pMin : pMin ≤ pInf := pMin_le_pInf_of_memPGammaInf hbd hCγ_pos hγ_bd
  obtain ⟨A, hA_pos, hosc⟩ := admissibleDilatedFamily_norm_sq_oscillation d
  obtain ⟨N, hN_fin⟩ := admissibleDilatedFamily_isNFinite d
  have hp_classB : MemClassB p := (hpγ.isLogHolder hp_memP hloc).memClassB hp_memP
  obtain ⟨C_HL, hC_HL, hmax_bd⟩ := hp_classB.varLpNormENNReal_hardyLittlewoodMaximal_le
  have hp_classG : MemBerezhnoiG p :=
    corollary_pgammaInf_logHolder_memBerezhnoiG hp_memP hpγ hloc
  obtain ⟨C_G, hC_G, hberez⟩ := hp_classG N
  obtain ⟨C_M, hC_M, hloc_max⟩ := local_potential_maximal_bound d hβ
  let K_wt : ℝ := Real.exp (A / pInf + Cγ / pMin ^ 2)
  have hK_wt_pos : 0 < K_wt := Real.exp_pos _
  have hwt_lo : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Metric.ball (admissibleDilatedFamily d k).1 (admissibleDilatedFamily d k).2 →
      Real.exp (-‖x‖ ^ 2 / p x) ≤
        K_wt * Real.exp (-‖(admissibleDilatedFamily d k).1‖ ^ 2 / pInf) := by
    intro k x hx
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hosc_bd := exp_weight_oscillation_on_dilated hpMin hpInf_ge_pMin hbd hγ_bd (hosc k x hx)
    have hneg := (abs_le.mp hosc_bd).1
    rw [neg_div, neg_div]
    linarith
  have hwt_hi : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ Metric.ball (admissibleDilatedFamily d k).1 (admissibleDilatedFamily d k).2 →
      Real.exp (‖y‖ ^ 2 / p y) ≤
        K_wt * Real.exp (‖(admissibleDilatedFamily d k).1‖ ^ 2 / pInf) := by
    intro k y hy
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hosc_bd := exp_weight_oscillation_on_dilated hpMin hpInf_ge_pMin hbd hγ_bd (hosc k y hy)
    have hpos := (abs_le.mp hosc_bd).2
    linarith
  let C_op : ℝ := 2 * (C_M * K_wt ^ 2 * 2 * C_HL * C_G)
  have hC_op_pos : 0 < C_op := by positivity
  let C_tot : ℝ := max 1 (C_op * Real.pi ^ ((d : ℝ) / (2 * pMin)))
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_tot, hC_tot_pos, fun f hf ↦ ?_⟩
  have hf_vol : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_gaussianMeasure_iff.mp hf.1
  let f_w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y * Real.exp (-‖y‖ ^ 2 / p y)
  have hfw_meas : AEStronglyMeasurable f_w volume :=
    hf_vol.mul (Real.measurable_exp.comp
      ((continuous_norm.pow 2).neg.measurable.div hp_meas)).aestronglyMeasurable
  have hfw_mem : VariableLebesgue.MemVarLp p Set.univ f_w :=
    (memVarLp_gaussianMeasure_iff_variableLebesgue hp_memP.memP1.memP0 hpMin.le hbd hf_vol).mp hf
  let B := admissibleBallFamily d
  let B_dil := admissibleDilatedFamily d
  have hfw_ind_mem : ∀ k : ℕ,
      VariableLebesgue.MemVarLp p Set.univ
        ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) := by
    intro k
    have hmeas_k : AEStronglyMeasurable
        ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) (volume.restrict Set.univ) := by
      rw [Measure.restrict_univ]
      exact hfw_meas.indicator Metric.isOpen_ball.measurableSet
    rw [VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp_memP.memP1.memP0 hmeas_k]
    have hlt_fw : VariableLebesgue.varLpNorm p Set.univ f_w < ⊤ :=
      (VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp_memP.memP1.memP0
        (by simpa [Measure.restrict_univ] using hfw_meas)).mp hfw_mem
    have hmono : VariableLebesgue.varLpNorm p Set.univ
        ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) ≤
        VariableLebesgue.varLpNorm p Set.univ f_w :=
      varLpNorm_mono (fun x ↦ (hp_pos x).le) fun x ↦ by
        by_cases hx : x ∈ Metric.ball (B_dil k).1 (B_dil k).2
        · simp [hx]
        · simp [hx, abs_nonneg]
    exact hmono.trans_lt hlt_fw
  have hmax_ae_fin : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
      hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) x < ⊤ := by
    rw [ae_all_iff]
    intro k
    have hlt_k : varLpNormENNReal p Set.univ
        (hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w)) < ⊤ := by
      have h1 := hmax_bd _ (hfw_ind_mem k)
      have h2 : VariableLebesgue.varLpNorm p Set.univ
          ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) < ⊤ :=
        (VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp_memP.memP1.memP0
          (by rw [Measure.restrict_univ]
              exact hfw_meas.indicator Metric.isOpen_ball.measurableSet)).mp (hfw_ind_mem k)
      exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2)
    have hae_ne : ∀ᵐ x ∂volume.restrict Set.univ,
        hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) x ≠ ⊤ :=
      ae_ne_top_of_varLpNormENNReal_lt_top hp_memP.memP1.memP0
        (measurable_hardyLittlewoodMaximal _).aemeasurable hlt_k
    rw [Measure.restrict_univ] at hae_ne
    exact hae_ne.mono fun _ hx ↦ lt_top_iff_ne_top.mpr hx
  have hmax_transfer : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f) x ≤
        ENNReal.ofReal (K_wt * Real.exp (‖(B_dil k).1‖ ^ 2 / pInf)) *
          hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) x := by
    intro k x
    let c_k := K_wt * Real.exp (‖(B_dil k).1‖ ^ 2 / pInf)
    have hc_k_nn : 0 ≤ c_k := by positivity
    rw [hardyLittlewoodMaximal_def, hardyLittlewoodMaximal_def,
      ← hardyLittlewoodMaximalENNReal_const_mul ENNReal.ofReal_ne_top]
    refine hardyLittlewoodMaximalENNReal_mono (fun y ↦ ?_) x
    by_cases hy : y ∈ Metric.ball (B_dil k).1 (B_dil k).2
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← ENNReal.ofReal_mul hc_k_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfy_eq : |f y| = Real.exp (‖y‖ ^ 2 / p y) * |f_w y| := by
        dsimp only [f_w]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm |f y|, ← mul_assoc,
          ← Real.exp_add, show ‖y‖ ^ 2 / p y + -‖y‖ ^ 2 / p y = 0 by ring, Real.exp_zero,
          one_mul]
      rw [hfy_eq]
      exact mul_le_mul_of_nonneg_right (hwt_hi k y hy) (abs_nonneg _)
    · simp [hy]
  have hint_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict (hyperbolicBall d x)) := by
    refine hmax_ae_fin.mono fun x hx_fin ↦ ?_
    obtain ⟨k, hk⟩ := admissibleBallFamily_covers d x
    have hlt_k : hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f) x < ⊤ :=
      (hmax_transfer k x).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hx_fin k))
    exact (hloc_max k x hk f hf_vol).2.2 hlt_k |>.1
  let u := gaussianRieszLocal d β f
  have hu_meas : AEStronglyMeasurable u volume := gaussianRieszLocal_aestronglyMeasurable β hf_vol
  let u_w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x * Real.exp (-‖x‖ ^ 2 / p x)
  have huw_meas : AEStronglyMeasurable u_w volume :=
    hu_meas.mul (Real.measurable_exp.comp
      ((continuous_norm.pow 2).neg.measurable.div hp_meas)).aestronglyMeasurable
  have huw_le_ball : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Metric.ball (B k).1 (B k).2 →
      ENNReal.ofReal |u_w x| ≤
        ENNReal.ofReal (C_M * K_wt ^ 2) *
          hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) x := by
    intro k x hx
    have hx_dil : x ∈ Metric.ball (B_dil k).1 (B_dil k).2 :=
      admissibleBallFamily_subset_dilated d k hx
    have hloc_x := (hloc_max k x hx f hf_vol).2.1
    have htr_x := hmax_transfer k x
    have hexp_x := hwt_lo k x hx_dil
    have heq_cancel :
        (C_M * (K_wt * Real.exp (-‖(B_dil k).1‖ ^ 2 / pInf)) *
          (K_wt * Real.exp (‖(B_dil k).1‖ ^ 2 / pInf))) = C_M * K_wt ^ 2 := by
      have hid : Real.exp (-‖(B_dil k).1‖ ^ 2 / pInf) * Real.exp (‖(B_dil k).1‖ ^ 2 / pInf) =
        1 := by
        rw [← Real.exp_add, show -‖(B_dil k).1‖ ^ 2 / pInf + ‖(B_dil k).1‖ ^ 2 / pInf = 0 by ring,
          Real.exp_zero]
      calc C_M * (K_wt * Real.exp (-‖(B_dil k).1‖ ^ 2 / pInf)) *
            (K_wt * Real.exp (‖(B_dil k).1‖ ^ 2 / pInf))
          = C_M * K_wt ^ 2 *
              (Real.exp (-‖(B_dil k).1‖ ^ 2 / pInf) *
                Real.exp (‖(B_dil k).1‖ ^ 2 / pInf)) := by ring
        _ = C_M * K_wt ^ 2 := by rw [hid, mul_one]
    calc ENNReal.ofReal |u_w x|
        = ENNReal.ofReal |u x| * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / p x)) := by
          dsimp only [u_w]
          rw [abs_mul, abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (abs_nonneg _)]
      _ ≤ (ENNReal.ofReal C_M *
            hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f) x) *
            ENNReal.ofReal (K_wt * Real.exp (-‖(B_dil k).1‖ ^ 2 / pInf)) :=
          mul_le_mul' hloc_x (ENNReal.ofReal_le_ofReal hexp_x)
      _ ≤ (ENNReal.ofReal C_M *
            (ENNReal.ofReal (K_wt * Real.exp (‖(B_dil k).1‖ ^ 2 / pInf)) *
              hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) x)) *
            ENNReal.ofReal (K_wt * Real.exp (-‖(B_dil k).1‖ ^ 2 / pInf)) := by
          gcongr
      _ = ENNReal.ofReal (C_M * K_wt ^ 2) *
            hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) x := by
          rw [← heq_cancel,
            ENNReal.ofReal_mul (mul_nonneg hC_M.le (by positivity)),
            ENNReal.ofReal_mul hC_M.le]
          ring
  have hball_meas : ∀ k : ℕ, MeasurableSet (Metric.ball (B k).1 (B k).2) := fun _ ↦
    Metric.isOpen_ball.measurableSet
  have hdil_meas : ∀ k : ℕ, MeasurableSet (Metric.ball (B_dil k).1 (B_dil k).2) := fun _ ↦
    Metric.isOpen_ball.measurableSet
  have huw_norm_le : VariableLebesgue.varLpNorm p Set.univ u_w ≤
      ENNReal.ofReal C_op * VariableLebesgue.varLpNorm p Set.univ f_w := by
    suffices hsup_le :
        (⨆ (g : EuclideanSpace ℝ (Fin d) → ℝ)
          (_ : VariableLebesgue.MemVarLp (VariableLebesgue.conjExponent p) Set.univ g)
          (_ : VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ g ≤ 1),
          ∫⁻ x, ENNReal.ofReal |u_w x| * ENNReal.ofReal |g x|) ≤
          ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL * C_G) *
            VariableLebesgue.varLpNorm p Set.univ f_w by
      calc VariableLebesgue.varLpNorm p Set.univ u_w
          ≤ 2 * ⨆ (g : EuclideanSpace ℝ (Fin d) → ℝ)
              (_ : VariableLebesgue.MemVarLp (VariableLebesgue.conjExponent p) Set.univ g)
              (_ : VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ g ≤ 1),
              ∫⁻ x, ENNReal.ofReal |u_w x| * ENNReal.ofReal |g x| :=
            varLpNorm_le_two_mul_iSup_lintegral hp_memP huw_meas
        _ ≤ 2 * (ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL * C_G) *
              VariableLebesgue.varLpNorm p Set.univ f_w) := by gcongr
        _ = ENNReal.ofReal C_op * VariableLebesgue.varLpNorm p Set.univ f_w := by
            dsimp only [C_op]
            rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two]
    refine iSup_le fun g ↦ iSup_le fun hg_mem ↦ iSup_le fun hg_le1 ↦ ?_
    have hg_vol : AEStronglyMeasurable g volume := by simpa [Measure.restrict_univ] using hg_mem.1
    have hpt_sum : ∀ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal |u_w x| * ENNReal.ofReal |g x| ≤
          ∑' k : ℕ, (Metric.ball (B k).1 (B k).2).indicator
            (fun z ↦ ENNReal.ofReal (C_M * K_wt ^ 2) *
              hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) z *
              ENNReal.ofReal |g z|) x := by
      intro x
      obtain ⟨k, hk⟩ := admissibleBallFamily_covers d x
      have hterm : ENNReal.ofReal |u_w x| * ENNReal.ofReal |g x| ≤
          (Metric.ball (B k).1 (B k).2).indicator
            (fun z ↦ ENNReal.ofReal (C_M * K_wt ^ 2) *
              hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) z *
              ENNReal.ofReal |g z|) x := by
        rw [Set.indicator_of_mem hk]
        exact mul_le_mul_left (huw_le_ball k x hk) _
      exact hterm.trans (le_tsum (f := fun j : ℕ ↦
        (Metric.ball (B j).1 (B j).2).indicator
          (fun z ↦ ENNReal.ofReal (C_M * K_wt ^ 2) *
            hardyLittlewoodMaximal ((Metric.ball (B_dil j).1 (B_dil j).2).indicator f_w) z *
            ENNReal.ofReal |g z|) x) k)
    have hm_term : ∀ k : ℕ, AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Metric.ball (B k).1 (B k).2).indicator
          (fun z ↦ ENNReal.ofReal (C_M * K_wt ^ 2) *
            hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) z *
            ENNReal.ofReal |g z|) x) volume := fun k ↦
      ((aemeasurable_const.mul
        (measurable_hardyLittlewoodMaximal _).aemeasurable).mul
        (ENNReal.measurable_ofReal.comp_aemeasurable hg_vol.norm.aemeasurable)).indicator
        (hball_meas k)
    have hterm_lint : ∀ k : ℕ,
        ∫⁻ x, (Metric.ball (B k).1 (B k).2).indicator
            (fun z ↦ ENNReal.ofReal (C_M * K_wt ^ 2) *
              hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) z *
              ENNReal.ofReal |g z|) x ≤
          ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL) *
            (VariableLebesgue.varLpNorm p Set.univ
                ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) *
              VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
                ((Metric.ball (B_dil k).1 (B_dil k).2).indicator g)) := by
      intro k
      let M_k : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w)
      let m_k : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (M_k z).toReal
      have hm_k_meas : Measurable m_k :=
        (measurable_hardyLittlewoodMaximal _).ennreal_toReal
      have hM_k_lt : varLpNormENNReal p Set.univ M_k < ⊤ := by
        have h1 := hmax_bd _ (hfw_ind_mem k)
        have h2 : VariableLebesgue.varLpNorm p Set.univ
            ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) < ⊤ :=
          (VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp_memP.memP1.memP0
            (by rw [Measure.restrict_univ]
                exact hfw_meas.indicator (hdil_meas k))).mp (hfw_ind_mem k)
        exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2)
      have hm_k_mem : VariableLebesgue.MemVarLp p Set.univ m_k := by
        rw [VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp_memP.memP1.memP0
          (by rw [Measure.restrict_univ]; exact hm_k_meas.aestronglyMeasurable)]
        rwa [← varLpNormENNReal_eq_varLpNorm_toReal hp_memP.memP1.memP0
          (measurable_hardyLittlewoodMaximal _).aemeasurable hM_k_lt]
      have hm_k_norm : VariableLebesgue.varLpNorm p Set.univ m_k ≤
          ENNReal.ofReal C_HL * VariableLebesgue.varLpNorm p Set.univ
            ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) := by
        rw [← varLpNormENNReal_eq_varLpNorm_toReal hp_memP.memP1.memP0
          (measurable_hardyLittlewoodMaximal _).aemeasurable hM_k_lt]
        exact hmax_bd _ (hfw_ind_mem k)
      have hM_k_ae_eq : M_k =ᵐ[volume] fun z ↦ ENNReal.ofReal |m_k z| := by
        refine (hmax_ae_fin.mono fun z hz ↦ ?_)
        have hlt := hz k
        dsimp only [m_k]
        rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
      have hg_dil_mem : VariableLebesgue.MemVarLp (VariableLebesgue.conjExponent p) Set.univ
          ((Metric.ball (B_dil k).1 (B_dil k).2).indicator g) := by
        have hp' := hp_memP.conjExponent
        have hmeas_g : AEStronglyMeasurable
            ((Metric.ball (B_dil k).1 (B_dil k).2).indicator g) (volume.restrict Set.univ) := by
          rw [Measure.restrict_univ]; exact hg_vol.indicator (hdil_meas k)
        rw [VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp'.memP1.memP0 hmeas_g]
        have hmono : VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
            ((Metric.ball (B_dil k).1 (B_dil k).2).indicator g) ≤
            VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ g :=
          varLpNorm_mono (fun x ↦ (hp'.memP1.memP0.pos x).le) fun x ↦ by
            by_cases hx : x ∈ Metric.ball (B_dil k).1 (B_dil k).2 <;> simp [hx, abs_nonneg]
        exact hmono.trans_lt (hg_le1.trans_lt ENNReal.one_lt_top)
      have hm_k_ind_mem : VariableLebesgue.MemVarLp p Set.univ
          ((Metric.ball (B k).1 (B k).2).indicator m_k) := by
        have hmeas_mk : AEStronglyMeasurable
            ((Metric.ball (B k).1 (B k).2).indicator m_k) (volume.restrict Set.univ) := by
          rw [Measure.restrict_univ]
          exact (hm_k_meas.indicator (hball_meas k)).aestronglyMeasurable
        rw [VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp_memP.memP1.memP0 hmeas_mk]
        have hmono : VariableLebesgue.varLpNorm p Set.univ
            ((Metric.ball (B k).1 (B k).2).indicator m_k) ≤
            VariableLebesgue.varLpNorm p Set.univ m_k :=
          varLpNorm_mono (fun x ↦ (hp_pos x).le) fun x ↦ by
            by_cases hx : x ∈ Metric.ball (B k).1 (B k).2 <;> simp [hx, abs_nonneg]
        have hlt_mk := (VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp_memP.memP1.memP0
          (by rw [Measure.restrict_univ]; exact hm_k_meas.aestronglyMeasurable)).mp hm_k_mem
        exact hmono.trans_lt hlt_mk
      have hg_ball_mem : VariableLebesgue.MemVarLp (VariableLebesgue.conjExponent p) Set.univ
          ((Metric.ball (B k).1 (B k).2).indicator g) := by
        have hp' := hp_memP.conjExponent
        have hmeas_g : AEStronglyMeasurable
            ((Metric.ball (B k).1 (B k).2).indicator g) (volume.restrict Set.univ) := by
          rw [Measure.restrict_univ]; exact hg_vol.indicator (hball_meas k)
        rw [VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp'.memP1.memP0 hmeas_g]
        have hmono : VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
            ((Metric.ball (B k).1 (B k).2).indicator g) ≤
            VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ g :=
          varLpNorm_mono (fun x ↦ (hp'.memP1.memP0.pos x).le) fun x ↦ by
            by_cases hx : x ∈ Metric.ball (B k).1 (B k).2 <;> simp [hx, abs_nonneg]
        exact hmono.trans_lt (hg_le1.trans_lt ENNReal.one_lt_top)
      have hae_congr : (fun z ↦ (Metric.ball (B k).1 (B k).2).indicator
            (fun w ↦ ENNReal.ofReal (C_M * K_wt ^ 2) * M_k w * ENNReal.ofReal |g w|) z) =ᵐ[volume]
          fun z ↦ ENNReal.ofReal (C_M * K_wt ^ 2) *
            (ENNReal.ofReal |((Metric.ball (B k).1 (B k).2).indicator m_k) z| *
              ENNReal.ofReal |((Metric.ball (B k).1 (B k).2).indicator g) z|) := by
        refine hM_k_ae_eq.mono fun z hz ↦ ?_
        by_cases hzk : z ∈ Metric.ball (B k).1 (B k).2
        · simp [hzk, hz, mul_assoc]
        · simp [hzk]
      have hhold := varLpNorm_holder_lintegral_le hp_memP hm_k_ind_mem hg_ball_mem
      have hm_mono : VariableLebesgue.varLpNorm p Set.univ
          ((Metric.ball (B k).1 (B k).2).indicator m_k) ≤
          VariableLebesgue.varLpNorm p Set.univ m_k :=
        varLpNorm_mono (fun x ↦ (hp_pos x).le) fun x ↦ by
          by_cases hx : x ∈ Metric.ball (B k).1 (B k).2 <;> simp [hx, abs_nonneg]
      have hg_mono : VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
          ((Metric.ball (B k).1 (B k).2).indicator g) ≤
          VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
            ((Metric.ball (B_dil k).1 (B_dil k).2).indicator g) :=
        varLpNorm_mono (fun x ↦ (hp_memP.conjExponent.memP1.memP0.pos x).le) fun x ↦ by
          by_cases hxk : x ∈ Metric.ball (B k).1 (B k).2
          · have hxd : x ∈ Metric.ball (B_dil k).1 (B_dil k).2 :=
              admissibleBallFamily_subset_dilated d k hxk
            simp [hxk, hxd]
          · simp [hxk, abs_nonneg]
      calc ∫⁻ x, (Metric.ball (B k).1 (B k).2).indicator
              (fun z ↦ ENNReal.ofReal (C_M * K_wt ^ 2) * M_k z * ENNReal.ofReal |g z|) x
          = ∫⁻ x, ENNReal.ofReal (C_M * K_wt ^ 2) *
              (ENNReal.ofReal |((Metric.ball (B k).1 (B k).2).indicator m_k) x| *
                ENNReal.ofReal |((Metric.ball (B k).1 (B k).2).indicator g) x|) :=
            lintegral_congr_ae hae_congr
        _ = ENNReal.ofReal (C_M * K_wt ^ 2) *
              ∫⁻ x, ENNReal.ofReal |((Metric.ball (B k).1 (B k).2).indicator m_k) x| *
                ENNReal.ofReal |((Metric.ball (B k).1 (B k).2).indicator g) x| :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (C_M * K_wt ^ 2) *
              (2 * VariableLebesgue.varLpNorm p Set.univ
                  ((Metric.ball (B k).1 (B k).2).indicator m_k) *
                VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
                  ((Metric.ball (B k).1 (B k).2).indicator g)) := by gcongr
        _ ≤ ENNReal.ofReal (C_M * K_wt ^ 2) *
              (2 * (ENNReal.ofReal C_HL * VariableLebesgue.varLpNorm p Set.univ
                  ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w)) *
                VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
                  ((Metric.ball (B_dil k).1 (B_dil k).2).indicator g)) := by
            gcongr; exact hm_mono.trans hm_k_norm
        _ = ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL) *
              (VariableLebesgue.varLpNorm p Set.univ
                  ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) *
                VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
                  ((Metric.ball (B_dil k).1 (B_dil k).2).indicator g)) := by
            have hconst : ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL) =
                ENNReal.ofReal (C_M * K_wt ^ 2) * (2 * ENNReal.ofReal C_HL) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
              simpa [ENNReal.ofReal_ofNat] using by ac_rfl
            rw [hconst]
            ac_rfl
    calc ∫⁻ x, ENNReal.ofReal |u_w x| * ENNReal.ofReal |g x|
        ≤ ∫⁻ x, ∑' k : ℕ, (Metric.ball (B k).1 (B k).2).indicator
            (fun z ↦ ENNReal.ofReal (C_M * K_wt ^ 2) *
              hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) z *
              ENNReal.ofReal |g z|) x := lintegral_mono hpt_sum
      _ = ∑' k : ℕ, ∫⁻ x, (Metric.ball (B k).1 (B k).2).indicator
            (fun z ↦ ENNReal.ofReal (C_M * K_wt ^ 2) *
              hardyLittlewoodMaximal ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) z *
              ENNReal.ofReal |g z|) x := lintegral_tsum hm_term
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL) *
            (VariableLebesgue.varLpNorm p Set.univ
                ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) *
              VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
                ((Metric.ball (B_dil k).1 (B_dil k).2).indicator g)) :=
          tsum_le_tsum hterm_lint
      _ = ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL) *
            ∑' k : ℕ, VariableLebesgue.varLpNorm p Set.univ
                ((Metric.ball (B_dil k).1 (B_dil k).2).indicator f_w) *
              VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ
                ((Metric.ball (B_dil k).1 (B_dil k).2).indicator g) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL) *
            (ENNReal.ofReal C_G * VariableLebesgue.varLpNorm p Set.univ f_w *
              VariableLebesgue.varLpNorm (VariableLebesgue.conjExponent p) Set.univ g) := by
          gcongr
          exact hberez B_dil hN_fin f_w g hfw_mem hg_mem
      _ ≤ ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL) *
            (ENNReal.ofReal C_G * VariableLebesgue.varLpNorm p Set.univ f_w * 1) := by
          gcongr
      _ = ENNReal.ofReal (C_M * K_wt ^ 2 * 2 * C_HL * C_G) *
            VariableLebesgue.varLpNorm p Set.univ f_w := by
          rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have he_le : MeasureTheory.eVarLpNorm p u (gaussianMeasure d) ≤
      ENNReal.ofReal C_tot * MeasureTheory.eVarLpNorm p f (gaussianMeasure d) := by
    have h1 := eVarLpNorm_gaussianMeasure_le_varLpNorm hp_pos hp_meas.aemeasurable hu_meas
    have h2 := varLpNorm_le_const_mul_eVarLpNorm_gaussianMeasure hpMin.le hp_meas.aemeasurable
      hbd hf_vol
    calc MeasureTheory.eVarLpNorm p u (gaussianMeasure d)
        ≤ VariableLebesgue.varLpNorm p Set.univ u_w := h1
      _ ≤ ENNReal.ofReal C_op * VariableLebesgue.varLpNorm p Set.univ f_w := huw_norm_le
      _ ≤ ENNReal.ofReal C_op *
            (ENNReal.ofReal (Real.pi ^ ((d : ℝ) / (2 * pMin))) *
              MeasureTheory.eVarLpNorm p f (gaussianMeasure d)) := by gcongr
      _ = ENNReal.ofReal (C_op * Real.pi ^ ((d : ℝ) / (2 * pMin))) *
            MeasureTheory.eVarLpNorm p f (gaussianMeasure d) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_op_pos.le]
      _ ≤ ENNReal.ofReal C_tot * MeasureTheory.eVarLpNorm p f (gaussianMeasure d) := by
          gcongr
          exact le_max_right _ _
  have hu_gm_mem : MeasureTheory.MemVarLp p u (gaussianMeasure d) :=
    ⟨aestronglyMeasurable_gaussianMeasure_iff.mpr hu_meas,
      he_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩
  have hnorm_le : MeasureTheory.varLpNorm p u (gaussianMeasure d) ≤
      C_tot * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
    calc MeasureTheory.varLpNorm p u (gaussianMeasure d)
        = (MeasureTheory.eVarLpNorm p u (gaussianMeasure d)).toReal := rfl
      _ ≤ (ENNReal.ofReal C_tot * MeasureTheory.eVarLpNorm p f (gaussianMeasure d)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne) he_le
      _ = C_tot * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_tot_pos.le, MeasureTheory.varLpNorm_def]
  exact ⟨hint_ae, hu_gm_mem, hnorm_le⟩

end LocalPart

end Papers.arxiv_2208_11864
