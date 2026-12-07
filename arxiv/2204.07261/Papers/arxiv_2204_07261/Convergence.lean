module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Cont, Alain Rossier, RenYuan Xu,
   "Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual
   Networks", arXiv:2204.07261 (v4), https://arxiv.org/abs/2204.07261. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07261.GradientBounds
public import Papers.arxiv_2204_07261.NormDynamics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Convergence of Gradient Descent (`thm:global-convergence`)

Trajectory-level inductive bounds on the MSE loss, layerwise Frobenius norms, and
neighbouring-layer differences along gradient descent (`trajectory_bounds`), yielding Theorem
`thm:global-convergence` (`global_convergence`).

## Main declarations

- `Papers.arxiv_2204_07261.trajectory_bounds`: joint trajectory estimates along gradient descent
  for `t ≤ T`: MSE loss bound, `mseLoss ≤ 2 * J₀`, `weightMaxFrobNorm ≤ c₀ * deltaScale L`, and
  uniform neighbouring-layer Lipschitz bound `L * ‖A_{k+1}(t) - A_k(t)‖_F ≤ 8 * √2`.
- `Papers.arxiv_2204_07261.global_convergence`: Theorem `thm:global-convergence`.

## Source correspondence

Corresponds to `arXiv:2204.07261v4`:
- `sec/3_results.tex`: Theorem `\ref{thm:global-convergence}` (`\eqref{eq:lr_bounds}`).

## Formalization Notes

- In `sec/3_results.tex`, the proof of Theorem `\ref{thm:global-convergence}` invokes the bound
  `η_L(t) < (1/2) c₀ exp(-3.2 c₀)`, which fails for small `c₀ > 0`; we instead verify the
  segment bound directly via `mseLoss_gdTrajectory_le_of_segment_bound`. It also writes
  `L⁻¹ < c₀ L⁻¹/²`, which requires `L > c₀⁻²`, and `g_{k,m}(0)^{1/2} ≤ 2^{-9/2}...`, missing a
  factor `√2` from `A_{k+1} - A_k`; our proof bounds `layerDiffGNorm` directly via
  `sqrt_layerDiffGNorm_gradStep_le` and `gronwall_linear`.
-/

public section

noncomputable section

open Matrix
open scoped Gradient Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_07261

/-! ### 1. Elementary Exponential and Logarithmic Helpers -/

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_pow_two, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma sub_exp_neg_ge_half {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y / 2 ≤ 1 - Real.exp (-y) := by
  have hc : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
      Nat.cast_one, div_one, pow_one] at h
    norm_num at h
    linarith
  have hexp : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    have hnn : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    have hle : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
      rw [show (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) =
        1 + y ^ 3 / 6 + y ^ 4 / 12 + y ^ 5 / 12 by ring]
      linarith [pow_nonneg hy0 3, sq_nonneg (y ^ 2), pow_nonneg hy0 5]
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
      (by simpa [mul_comm] using hle.trans (mul_le_mul_of_nonneg_left hc hnn))
  nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy1)]

private lemma rpow_neg_nine_halves_eq :
    (2 : ℝ) ^ (-(9 / 2 : ℝ)) = (16 * Real.sqrt 2)⁻¹ := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, inv_pow, mul_pow,
    Real.sq_sqrt zero_le_two]
  norm_num [Real.rpow_neg]

private lemma rpow_neg_half_eq {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow]

private lemma log_le_six_rpow_sixth {L : ℕ} (hL1 : 1 ≤ L) :
    Real.log L ≤ 6 * (L : ℝ) ^ (1 / 6 : ℝ) := by
  have hLpos : (0 : ℝ) < L := by positivity
  let u : ℝ := (L : ℝ) ^ (1 / 6 : ℝ)
  have hu_pos : 0 < u := by positivity
  have hlog_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog_eq : Real.log u = (1 / 6 : ℝ) * Real.log L := by
    dsimp [u]
    rw [Real.log_rpow hLpos]
  linarith

private lemma log_cubed_mul_le_self {C : ℝ} (hC : 0 ≤ C) {L : ℕ} (hL1 : 1 ≤ L)
    (hLbd : (216 * C) ^ 2 ≤ (L : ℝ)) :
    C * (Real.log L) ^ 3 ≤ (L : ℝ) := by
  have hLr : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL1
  have hLpos : (0 : ℝ) < L := by positivity
  have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg hLr
  have hcube : (Real.log L) ^ 3 ≤ 216 * Real.sqrt L := by
    have hpow := pow_le_pow_left₀ hlog_nn (log_le_six_rpow_sixth hL1) 3
    have hu3 : ((L : ℝ) ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, Real.sqrt_eq_rpow]
      norm_num
    rw [mul_pow, hu3] at hpow
    linarith
  have hsqrt_bd : 216 * C ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hLbd
  calc
    C * (Real.log L) ^ 3 ≤ C * (216 * Real.sqrt L) := mul_le_mul_of_nonneg_left hcube hC
    _ = (216 * C) * Real.sqrt L := by ring
    _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_right hsqrt_bd (Real.sqrt_nonneg _)
    _ = (L : ℝ) := Real.mul_self_sqrt hLpos.le

private lemma one_le_log_of_three_le {L : ℕ} (hL : 3 ≤ L) : 1 ≤ Real.log L := by
  have h3 : Real.exp 1 ≤ (L : ℝ) := by
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  exact (Real.le_log_iff_exp_le (by positivity)).mpr h3

/-! ### 2. Trajectory Inductive Bounds (`thm:global-convergence` Core) -/

private lemma sqrt_initial_loss_le {N L d : ℕ} {σ : ℝ → ℝ} {c₀ : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : ParamSpace L d}
    (hloss : HasSmallInitialLoss σ c₀ x y α₀) :
    Real.sqrt (mseLoss σ (deltaScale L) x y α₀) ≤
      (384 * Real.sqrt 2)⁻¹ * (N : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * c₀ * Real.exp (-4.1 * c₀) := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hrhs_sq :
      ((384 * Real.sqrt 2)⁻¹ * (N : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * c₀ * Real.exp (-4.1 * c₀)) ^ 2 =
        (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * (N : ℝ) ^ (-(2 : ℤ)) *
          (d : ℝ) ^ (-(1 : ℤ)) * c₀ ^ 2 * Real.exp (-8.2 * c₀) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, mul_pow,
      Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg d), ← Real.exp_nat_mul]
    have hexp : (2 : ℕ) * (-4.1 * c₀) = -8.2 * c₀ := by ring
    rw [hexp, _root_.zpow_neg, _root_.zpow_neg, _root_.zpow_neg, _root_.zpow_neg]
    norm_num [hN0, hd0]
  exact (hasSmallInitialLoss_def _ _ _ _ _).mp hloss |>.trans_eq hrhs_sq.symm

private lemma grad_layer_norm_le_of_twice_init {N L d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) (hN : 0 < N) (hd : 0 < d) {c₀ : ℝ} (hc₀ : 0 < c₀) (hL : 0 < L)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {α α₀ : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c₀ * deltaScale L)
    (hloss : HasSmallInitialLoss σ c₀ x y α₀)
    (hJ2 : mseLoss σ (deltaScale L) x y α ≤ 2 * mseLoss σ (deltaScale L) x y α₀)
    (k : Fin L) :
    ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ≤
      (1 / 20 : ℝ) * c₀ * deltaScale L := by
  have h1 : ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ^ 2 ≤
      4 * Real.exp (2 * c₀) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀ := by
    have hg := norm_grad_layer_mseLoss_sq_le_two_exp (y := y) hσ hc₀.le hα hx k
    calc
      ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ^ 2
          ≤ 2 * Real.exp (2 * c₀) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α := hg
      _ ≤ 2 * Real.exp (2 * c₀) * (L : ℝ)⁻¹ * (2 * mseLoss σ (deltaScale L) x y α₀) := by gcongr
      _ = 4 * Real.exp (2 * c₀) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀ := by ring
  have hJ0_sq := sqrt_initial_loss_le hN hd hc₀ hloss
  have hJ0_bd : mseLoss σ (deltaScale L) x y α₀ ≤
      ((384 * Real.sqrt 2)⁻¹ * (N : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * c₀ * Real.exp (-4.1 * c₀)) ^ 2 := by
    simpa [Real.sq_sqrt (mseLoss_nonneg _ _ _ _ _)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hJ0_sq 2
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hexp_le : Real.exp (-6.2 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 4 * Real.exp (2 * c₀) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀ ≤
      ((1 / 20 : ℝ) * c₀ * deltaScale L) ^ 2 := by
    have h3 : 4 * Real.exp (2 * c₀) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀ ≤
        4 * Real.exp (2 * c₀) * (L : ℝ)⁻¹ *
          ((384 * Real.sqrt 2)⁻¹ * (N : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * c₀ *
            Real.exp (-4.1 * c₀)) ^ 2 := by gcongr
    refine h3.trans ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, deltaScale_sq hL, inv_pow, inv_pow,
      inv_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg d),
      ← Real.exp_nat_mul]
    have hNinv : (N : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hN1)
    have hdinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
    have he62 : Real.exp (2 * c₀) * Real.exp ((2 : ℕ) * (-4.1 * c₀)) = Real.exp (-6.2 * c₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnum : (4 : ℝ) * (384 ^ 2 * 2)⁻¹ ≤ (1 / 20 : ℝ) ^ 2 := by norm_num
    calc
      4 * Real.exp (2 * c₀) * (L : ℝ)⁻¹ *
          ((384 ^ 2 * 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ * (d : ℝ)⁻¹ * c₀ ^ 2 *
            Real.exp ((2 : ℕ) * (-4.1 * c₀)))
          = (4 * (384 ^ 2 * 2)⁻¹) * ((N : ℝ)⁻¹ ^ 2) * (d : ℝ)⁻¹ *
              Real.exp (-6.2 * c₀) * (c₀ ^ 2 * (L : ℝ)⁻¹) := by
            rw [← he62, inv_pow]; ring
      _ ≤ (1 / 20 : ℝ) ^ 2 * 1 * 1 * 1 * (c₀ ^ 2 * (L : ℝ)⁻¹) := by gcongr
      _ = (1 / 20 : ℝ) ^ 2 * c₀ ^ 2 * (L : ℝ)⁻¹ := by ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) hc₀.le) (deltaScale_nonneg L))).mp (h1.trans h2)

private lemma R_sum_bound {N L d : ℕ} {σ : ℝ → ℝ} (hN : 0 < N) (hd : 0 < d) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hL3 : 3 ≤ L)
    (hL_log : 34 * c₀ ^ 4 * Real.exp (6.4 * c₀) * (Real.log L) ^ 3 ≤ (L : ℝ))
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} {η : ℕ → ℝ} {α₀ : ParamSpace L d}
    (hloss : HasSmallInitialLoss σ c₀ x y α₀)
    {T t : ℕ} (ht : t < T)
    (hη_nn : ∀ s < T, 0 ≤ η s)
    (hη_ub : ∀ s < T, η s ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀))
    (hη_sum : ∑ s ∈ Finset.range T, η s ≤ (d : ℝ)⁻¹ * Real.log L)
    (hJ_bd : ∀ s ≤ t, mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ s) ≤
      Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ r ∈ Finset.range s, η r) *
        mseLoss σ (deltaScale L) x y α₀ +
      34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (∑ r ∈ Finset.range s, η r) *
        (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀) :
    ∑ s ∈ Finset.range (t + 1),
        η s * Real.sqrt (mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ s)) ≤
      ((1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) *
        Real.exp (-2.1 * c₀) := by
  let J₀ := mseLoss σ (deltaScale L) x y α₀
  let S : ℕ → ℝ := fun s ↦ ∑ r ∈ Finset.range s, η r
  let a : ℝ := (64 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀)
  let cbar : ℝ := 34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * J₀
  have hJ₀_nn : 0 ≤ J₀ := mseLoss_nonneg _ _ _ _ _
  have ha_pos : 0 < a := by positivity
  have hcbar_nn : 0 ≤ cbar := by positivity
  have hLpos : (0 : ℝ) < L := by positivity
  have hlog1 : 1 ≤ Real.log L := one_le_log_of_three_le hL3
  have hS_bd : ∀ s ≤ T, S s ≤ (d : ℝ)⁻¹ * Real.log L := fun s hs ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
      fun r hr _ ↦ hη_nn r (Finset.mem_range.mp hr)).trans hη_sum
  have hsplit : ∀ s ∈ Finset.range (t + 1),
      η s * Real.sqrt (mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ s)) ≤
        (η s * Real.exp (-a * S s)) * Real.sqrt J₀ +
        η s * Real.sqrt (cbar * (L : ℝ)⁻¹ * S s) := fun s hs ↦ by
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hJs := hJ_bd s hst
    have heq1 : -(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * S s = -2 * (a * S s) := by
      dsimp [a]; ring
    have heq2 : Real.exp (-2 * (a * S s)) * J₀ = (Real.exp (-a * S s) * Real.sqrt J₀) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt hJ₀_nn]
      congr 2; ring
    have hs_nn : 0 ≤ S s := Finset.sum_nonneg fun r hr ↦
      hη_nn r ((Finset.mem_range.mp hr).trans_le (hst.trans ht.le))
    have hJs' : mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ s) ≤
        Real.exp (-2 * (a * S s)) * J₀ + cbar * (L : ℝ)⁻¹ * S s := by
      refine hJs.trans_eq ?_
      dsimp [J₀, S, cbar]; rw [← heq1]; ring
    have hsqrt_le := Real.sqrt_le_sqrt hJs'
    rw [heq2] at hsqrt_le
    have hadd := sqrt_add_le_add_sqrt (sq_nonneg (Real.exp (-a * S s) * Real.sqrt J₀))
      (mul_nonneg (mul_nonneg hcbar_nn (inv_nonneg.mpr hLpos.le)) hs_nn)
    rw [Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))] at hadd
    have hηs := hη_nn s (hst.trans_lt ht)
    exact (mul_le_mul_of_nonneg_left (hsqrt_le.trans hadd) hηs).trans_eq (by ring)
  have htele_sum : ∑ s ∈ Finset.range (t + 1), η s * Real.exp (-a * S s) ≤
      128 * (N : ℝ) * Real.exp (2 * c₀) := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hstep : ∀ s ∈ Finset.range (t + 1),
        a * (η s * Real.exp (-a * S s)) ≤
          2 * (Real.exp (-a * S s) - Real.exp (-a * S (s + 1))) := fun s hs ↦ by
      have hsT : s < T := (Finset.mem_range.mp hs).trans_le ht
      have hηs := hη_nn s hsT
      have hay1 : a * η s ≤ 1 := by
        have ha_le : a ≤ (64 : ℝ)⁻¹ := by
          have hNi : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
          have he2 : Real.exp (-2 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          calc
            a = (64 : ℝ)⁻¹ * (N : ℝ)⁻¹ * Real.exp (-2 * c₀) := by
                dsimp [a]; rw [_root_.mul_inv_rev]; ring
            _ ≤ (64 : ℝ)⁻¹ * 1 * 1 := by gcongr
            _ = (64 : ℝ)⁻¹ := by ring
        have hη_le : η s ≤ 1 := by
          have hNdi : (160 * (N : ℝ) * (d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
          have he10 : Real.exp (-10.5 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact (hη_ub s hsT).trans
            ((mul_le_mul hNdi he10 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _))
        nlinarith
      have hsub := sub_exp_neg_ge_half (mul_nonneg ha_pos.le hηs) hay1
      have hSsucc : S (s + 1) = S s + η s := Finset.sum_range_succ η s
      have hexp_mul : Real.exp (-a * S (s + 1)) = Real.exp (-(a * η s)) * Real.exp (-a * S s) := by
        rw [hSsucc, ← Real.exp_add]; congr 1; ring
      have h2 := mul_le_mul_of_nonneg_right hsub (Real.exp_pos (-a * S s)).le
      nlinarith
    have hsum_le : a * ∑ s ∈ Finset.range (t + 1), η s * Real.exp (-a * S s) ≤
        2 * (Real.exp (-a * S 0) - Real.exp (-a * S (t + 1))) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hstep).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun s ↦ Real.exp (-a * S s)) (t + 1)]
    have hS0 : S 0 = 0 := Finset.sum_range_zero η
    have hrhs : 2 * (Real.exp (-a * S 0) - Real.exp (-a * S (t + 1))) ≤ 2 := by
      rw [hS0, mul_zero, Real.exp_zero]; linarith [Real.exp_pos (-a * S (t + 1))]
    have hdiv := (le_div_iff₀' ha_pos).mpr (hsum_le.trans hrhs)
    refine hdiv.trans_eq ?_
    dsimp [a]
    rw [show -2 * c₀ = -(2 * c₀) by ring, Real.exp_neg]
    field_simp [(Nat.cast_pos.mpr hN).ne', (Real.exp_pos _).ne']
    ring
  have hterm1 : (∑ s ∈ Finset.range (t + 1), η s * Real.exp (-a * S s)) * Real.sqrt J₀ ≤
      ((1 / (3 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) * Real.exp (-2.1 * c₀) := by
    have hJ0_sq := sqrt_initial_loss_le hN hd hc₀ hloss
    have hmul := mul_le_mul htele_sum hJ0_sq (Real.sqrt_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    have hexp : Real.exp (2 * c₀) * Real.exp (-4.1 * c₀) = Real.exp (-2.1 * c₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    calc
      128 * (N : ℝ) * Real.exp (2 * c₀) *
          ((384 * Real.sqrt 2)⁻¹ * (N : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * c₀ * Real.exp (-4.1 * c₀))
          = (128 * (384 * Real.sqrt 2)⁻¹) * ((N : ℝ) * (N : ℝ)⁻¹) * (Real.sqrt d)⁻¹ * c₀ *
              (Real.exp (2 * c₀) * Real.exp (-4.1 * c₀)) := by ring
      _ = ((1 / (3 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) * Real.exp (-2.1 * c₀) := by
          rw [mul_inv_cancel₀ hNne, hexp]; ring
  have hterm2 : ∑ s ∈ Finset.range (t + 1), η s * Real.sqrt (cbar * (L : ℝ)⁻¹ * S s) ≤
      ((1 / (64 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) * Real.exp (-2.1 * c₀) := by
    have hitem : ∀ s ∈ Finset.range (t + 1),
        η s * Real.sqrt (cbar * (L : ℝ)⁻¹ * S s) ≤
          η s * Real.sqrt (cbar * (L : ℝ)⁻¹ * ((d : ℝ)⁻¹ * Real.log L)) := fun s hs ↦ by
      have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hS_bd s (hst.trans ht.le)) (by positivity)))
        (hη_nn s (hst.trans_lt ht))
    have hsum_le : ∑ s ∈ Finset.range (t + 1), η s * Real.sqrt (cbar * (L : ℝ)⁻¹ * S s) ≤
        ((d : ℝ)⁻¹ * Real.log L) *
          Real.sqrt (cbar * (L : ℝ)⁻¹ * ((d : ℝ)⁻¹ * Real.log L)) := by
      refine (Finset.sum_le_sum hitem).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hS_bd (t + 1) ht) (Real.sqrt_nonneg _)
    have hsqrt_eq : cbar * (L : ℝ)⁻¹ * ((d : ℝ)⁻¹ * Real.log L) =
        34 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Real.log L * (L : ℝ)⁻¹ * J₀ := by
      dsimp [cbar]
      have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
      calc
        34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * J₀ * (L : ℝ)⁻¹ * ((d : ℝ)⁻¹ * Real.log L)
            = 34 * ((d : ℝ) * (d : ℝ)⁻¹) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
                Real.log L * (L : ℝ)⁻¹ * J₀ := by ring
        _ = _ := by rw [mul_inv_cancel₀ hdne, mul_one]
    have hsqrt_bd : Real.sqrt (cbar * (L : ℝ)⁻¹ * ((d : ℝ)⁻¹ * Real.log L)) ≤
        Real.sqrt 34 * c₀ ^ 2 * Real.exp (3.2 * c₀) * Real.sqrt (Real.log L) * (Real.sqrt L)⁻¹ *
          ((384 * Real.sqrt 2)⁻¹ * (N : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * c₀ * Real.exp (-4.1 * c₀)) := by
      rw [hsqrt_eq]
      have hsq_first : Real.sqrt (34 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Real.log L * (L : ℝ)⁻¹) =
          Real.sqrt 34 * c₀ ^ 2 * Real.exp (3.2 * c₀) *
            Real.sqrt (Real.log L) * (Real.sqrt L)⁻¹ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_inv, show c₀ ^ 4 = (c₀ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg c₀),
          show Real.exp (6.4 * c₀) = (Real.exp (3.2 * c₀)) ^ 2 by
            rw [← Real.exp_nat_mul]; congr 1; ring,
          Real.sqrt_sq (Real.exp_pos _).le]
      rw [Real.sqrt_mul (by positivity), hsq_first]
      exact mul_le_mul_of_nonneg_left (sqrt_initial_loss_le hN hd hc₀ hloss) (by positivity)
    have hlog3_eq : Real.log L * Real.sqrt (Real.log L) = Real.sqrt ((Real.log L) ^ 3) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hL_ratio : c₀ ^ 2 * Real.exp (1.2 * c₀) * (Real.log L * Real.sqrt (Real.log L)) *
        (Real.sqrt L)⁻¹ ≤ 1 := by
      rw [hlog3_eq, mul_inv_le_iff₀ (Real.sqrt_pos.mpr hLpos), one_mul]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have he24 : Real.exp ((2 : ℕ) * (1.2 * c₀)) = Real.exp (2.4 * c₀) := by congr 1; ring
      have he_le : Real.exp (2.4 * c₀) ≤ Real.exp (6.4 * c₀) := Real.exp_le_exp.mpr (by linarith)
      rw [he24, show (c₀ ^ 2) ^ 2 = c₀ ^ 4 by ring]
      calc
        c₀ ^ 4 * Real.exp (2.4 * c₀) * (Real.log L) ^ 3
            = 1 * c₀ ^ 4 * Real.exp (2.4 * c₀) * (Real.log L) ^ 3 := by ring
        _ ≤ 34 * c₀ ^ 4 * Real.exp (6.4 * c₀) * (Real.log L) ^ 3 := by gcongr; norm_num
        _ ≤ (L : ℝ) := hL_log
    have h34_64 : Real.sqrt 34 * (384 * Real.sqrt 2)⁻¹ ≤ (64 * Real.sqrt 2)⁻¹ := by
      have hs34 : Real.sqrt 34 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h1 : Real.sqrt 34 * (384 * Real.sqrt 2)⁻¹ ≤ 6 * (384 * Real.sqrt 2)⁻¹ := by gcongr
      refine h1.trans_eq ?_
      have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hs2ne]; norm_num
    have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hd)
    have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN)
    have he_eq : Real.exp (3.2 * c₀) * Real.exp (-4.1 * c₀) =
        Real.exp (1.2 * c₀) * Real.exp (-2.1 * c₀) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine hsum_le.trans ?_
    refine (mul_le_mul_of_nonneg_left hsqrt_bd (by positivity)).trans ?_
    calc
      (d : ℝ)⁻¹ * Real.log L *
          (Real.sqrt 34 * c₀ ^ 2 * Real.exp (3.2 * c₀) * Real.sqrt (Real.log L) *
            (Real.sqrt L)⁻¹ *
            ((384 * Real.sqrt 2)⁻¹ * (N : ℝ)⁻¹ * (Real.sqrt d)⁻¹ * c₀ * Real.exp (-4.1 * c₀)))
          = (Real.sqrt 34 * (384 * Real.sqrt 2)⁻¹) * (d : ℝ)⁻¹ * (N : ℝ)⁻¹ *
              (Real.sqrt d)⁻¹ * c₀ * (Real.exp (3.2 * c₀) * Real.exp (-4.1 * c₀)) *
              (c₀ ^ 2 * (Real.log L * Real.sqrt (Real.log L)) * (Real.sqrt L)⁻¹) := by ring
      _ = (Real.sqrt 34 * (384 * Real.sqrt 2)⁻¹) * (d : ℝ)⁻¹ * (N : ℝ)⁻¹ *
            (Real.sqrt d)⁻¹ * c₀ * Real.exp (-2.1 * c₀) *
            (c₀ ^ 2 * Real.exp (1.2 * c₀) * (Real.log L * Real.sqrt (Real.log L)) *
              (Real.sqrt L)⁻¹) := by rw [he_eq]; ring
      _ ≤ ((64 * Real.sqrt 2)⁻¹ * 1 * 1 * (Real.sqrt d)⁻¹ * c₀ * Real.exp (-2.1 * c₀)) * 1 := by
            gcongr
      _ = ((1 / (64 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) * Real.exp (-2.1 * c₀) := by ring
  calc
    ∑ s ∈ Finset.range (t + 1),
        η s * Real.sqrt (mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ s))
        ≤ ∑ s ∈ Finset.range (t + 1),
            ((η s * Real.exp (-a * S s)) * Real.sqrt J₀ +
              η s * Real.sqrt (cbar * (L : ℝ)⁻¹ * S s)) := Finset.sum_le_sum hsplit
    _ = (∑ s ∈ Finset.range (t + 1), η s * Real.exp (-a * S s)) * Real.sqrt J₀ +
          ∑ s ∈ Finset.range (t + 1), η s * Real.sqrt (cbar * (L : ℝ)⁻¹ * S s) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ ((1 / (3 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) * Real.exp (-2.1 * c₀) +
          ((1 / (64 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) * Real.exp (-2.1 * c₀) :=
        add_le_add hterm1 hterm2
    _ = ((1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) *
          Real.exp (-2.1 * c₀) := by ring

private lemma layer_diff_norm_le_of_R {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    (hN : 0 < N) {c₀ : ℝ} (hc₀ : 0 < c₀) (hL4 : 4 * c₀ ^ 2 ≤ (L : ℝ)) (hLc4 : c₀ ^ 4 ≤ (L : ℝ))
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {η : ℕ → ℝ} {α₀ : ParamSpace L d} (hinit : HasSmallInitWeights N c₀ α₀)
    {T t : ℕ} (ht : t ≤ T) (hη_nn : ∀ s < T, 0 ≤ η s)
    (hα_bd : ∀ s < t, weightMaxFrobNorm (gdTrajectory σ (deltaScale L) x y η α₀ s) ≤
      c₀ * deltaScale L)
    (hR : ∑ s ∈ Finset.range t,
        η s * Real.sqrt (mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ s)) ≤
      c₀ * Real.exp (-2 * c₀))
    {k : ℕ} (hk : k + 1 < L) :
    Real.sqrt (layerDiffGNorm (gdTrajectory σ (deltaScale L) x y η α₀ t) k hk) ≤ 8 ∧
      (L : ℝ) * ‖weightLayer (gdTrajectory σ (deltaScale L) x y η α₀ t) ⟨k + 1, hk⟩ -
        weightLayer (gdTrajectory σ (deltaScale L) x y η α₀ t)
          ⟨k, Nat.lt_of_succ_lt hk⟩‖ ≤ 8 * Real.sqrt 2 := by
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  let A := gdTrajectory σ (deltaScale L) x y η α₀
  let e : ℕ → ℝ := fun s ↦ if s ≤ t then Real.sqrt (layerDiffGNorm (A s) k hk) else 0
  let u : ℕ → ℝ := fun s ↦ if s < t then 1 + Real.sqrt 2 * Real.exp (2 * c₀) *
    (Real.sqrt L)⁻¹ * η s * Real.sqrt (mseLoss σ (deltaScale L) x y (A s)) else 1
  let v : ℕ → ℝ := fun s ↦ if s < t then c₀ * Real.exp (2 * c₀) *
    (c₀ * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) * η s *
    Real.sqrt (mseLoss σ (deltaScale L) x y (A s)) else 0
  have hu_pos : ∀ s, 0 < u s := fun s ↦ by
    dsimp [u]; split_ifs with hs
    · have := hη_nn s (hs.trans_le ht); positivity
    · exact zero_lt_one
  have he_step : ∀ s, e (s + 1) ≤ u s * e s + v s := fun s ↦ by
    by_cases hs : s < t
    · have hs1 : s + 1 ≤ t := hs
      simp only [e, hs1, hs.le, ↓reduceIte, u, v, hs]
      have hstep_s := sqrt_layerDiffGNorm_gradStep_le (y := y) hσ hc₀.le
        (hη_nn s (hs.trans_le ht)) (hα_bd s hs) hx hk
      dsimp [A]; rw [gdTrajectory_succ]
      exact hstep_s.trans_eq (by ring)
    · have hs1 : ¬ s + 1 ≤ t := by omega
      simp only [e, hs1, ↓reduceIte, u, v, hs]
      split_ifs <;> positivity
  have hgron := gronwall_linear hu_pos he_step t
  have hprod_le : ∀ s ∈ Finset.range t, ∏ j ∈ Finset.Ico (s + 1) t, u j ≤
      ∏ j ∈ Finset.range t, u j := fun s _ ↦ by
    have hsub : Finset.Ico (s + 1) t ⊆ Finset.range t := fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hge1 : ∀ j ∈ Finset.range t, 1 ≤ u j := fun j hj ↦ by
      have hjT : j < t := Finset.mem_range.mp hj
      dsimp [u]; simp only [hjT, ↓reduceIte]
      have := hη_nn j (hjT.trans_le ht)
      linarith [show 0 ≤ Real.sqrt 2 * Real.exp (2 * c₀) * (Real.sqrt L)⁻¹ * η j *
        Real.sqrt (mseLoss σ (deltaScale L) x y (A j)) by positivity]
    have hcomp : 1 ≤ ∏ j ∈ Finset.range t \ Finset.Ico (s + 1) t, u j :=
      Finset.prod_induction u (fun x ↦ 1 ≤ x) (fun _ _ ha hb ↦ by nlinarith) le_rfl
        fun j hj ↦ hge1 j (Finset.sdiff_subset hj)
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico (s + 1) t, u j :=
      Finset.prod_nonneg fun j _ ↦ (hu_pos j).le
    calc
      ∏ j ∈ Finset.Ico (s + 1) t, u j
          = 1 * ∏ j ∈ Finset.Ico (s + 1) t, u j := (one_mul _).symm
      _ ≤ (∏ j ∈ Finset.range t \ Finset.Ico (s + 1) t, u j) *
            ∏ j ∈ Finset.Ico (s + 1) t, u j := mul_le_mul_of_nonneg_right hcomp hprod_nn
      _ = ∏ j ∈ Finset.range t, u j := Finset.prod_sdiff hsub
  have hprod_exp : ∏ j ∈ Finset.range t, u j ≤ Real.exp 1 := by
    have hle1 : ∀ j < t, u j ≤
        Real.exp (Real.sqrt 2 * Real.exp (2 * c₀) * (Real.sqrt L)⁻¹ *
          (η j * Real.sqrt (mseLoss σ (deltaScale L) x y (A j)))) := fun j hj ↦ by
      dsimp [u]; simp only [hj, ↓reduceIte]
      simpa [add_comm, mul_assoc] using Real.add_one_le_exp (Real.sqrt 2 * Real.exp (2 * c₀) *
        (Real.sqrt L)⁻¹ * (η j * Real.sqrt (mseLoss σ (deltaScale L) x y (A j))))
    have hprod_ind : ∀ m ≤ t, ∏ j ∈ Finset.range m, u j ≤
        Real.exp (∑ j ∈ Finset.range m, Real.sqrt 2 * Real.exp (2 * c₀) * (Real.sqrt L)⁻¹ *
          (η j * Real.sqrt (mseLoss σ (deltaScale L) x y (A j)))) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
        exact mul_le_mul (ih (Nat.le_of_succ_le hm)) (hle1 m hm) (hu_pos m).le
          (Real.exp_pos _).le
    have h1 := hprod_ind t le_rfl
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [← Finset.mul_sum]
    have hR1 : Real.sqrt 2 * Real.exp (2 * c₀) * (Real.sqrt L)⁻¹ * ∑ j ∈ Finset.range t,
        η j * Real.sqrt (mseLoss σ (deltaScale L) x y (A j)) ≤
        Real.sqrt 2 * c₀ * (Real.sqrt L)⁻¹ := by
      have he1 : Real.exp (2 * c₀) * Real.exp (-2 * c₀) = 1 := by rw [← Real.exp_add]; simp
      calc
        Real.sqrt 2 * Real.exp (2 * c₀) * (Real.sqrt L)⁻¹ * ∑ j ∈ Finset.range t,
            η j * Real.sqrt (mseLoss σ (deltaScale L) x y (A j))
            ≤ Real.sqrt 2 * Real.exp (2 * c₀) * (Real.sqrt L)⁻¹ * (c₀ * Real.exp (-2 * c₀)) := by
              gcongr
        _ = Real.sqrt 2 * c₀ * (Real.sqrt L)⁻¹ := by
              rw [show Real.sqrt 2 * Real.exp (2 * c₀) * (Real.sqrt L)⁻¹ * (c₀ * Real.exp (-2 * c₀))
                = Real.sqrt 2 * c₀ * (Real.sqrt L)⁻¹ * (Real.exp (2 * c₀) * Real.exp (-2 * c₀))
                by ring, he1, mul_one]
    have h2c : 2 * c₀ ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
    have hc_le : c₀ * (Real.sqrt L)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (Real.sqrt_pos.mpr hLr)]; linarith
    have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc
      Real.sqrt 2 * Real.exp (2 * c₀) * (Real.sqrt L)⁻¹ * ∑ j ∈ Finset.range t,
          η j * Real.sqrt (mseLoss σ (deltaScale L) x y (A j))
          ≤ Real.sqrt 2 * c₀ * (Real.sqrt L)⁻¹ := hR1
      _ ≤ 2 * (1 / 2 : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul hs2 hc_le (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have he0 : e 0 ≤ 1 / 16 := by
    simp only [e, Nat.zero_le, ↓reduceIte, A, gdTrajectory_zero]
    rw [sqrt_layerDiffGNorm_eq]
    have h0 := norm_weightLayer_le_of_hasSmallInitWeights hinit ⟨k, Nat.lt_of_succ_lt hk⟩
    have h1 := norm_weightLayer_le_of_hasSmallInitWeights hinit ⟨k + 1, hk⟩
    have hdiff : ‖weightLayer α₀ ⟨k + 1, hk⟩ - weightLayer α₀ ⟨k, Nat.lt_of_succ_lt hk⟩‖ ≤
        (8 * Real.sqrt 2)⁻¹ * (L : ℝ)⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      have hN1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [rpow_neg_half_eq hN]
        exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN))
      have hexp : Real.exp (-4.2 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc
        ‖weightLayer α₀ ⟨k + 1, hk⟩‖ + ‖weightLayer α₀ ⟨k, Nat.lt_of_succ_lt hk⟩‖
            ≤ 2 * ((2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹) := by linarith
        _ ≤ 2 * ((16 * Real.sqrt 2)⁻¹ * 1 * 1 * (L : ℝ)⁻¹) := by
              rw [rpow_neg_nine_halves_eq]; gcongr
        _ = (8 * Real.sqrt 2)⁻¹ * (L : ℝ)⁻¹ := by field_simp [hs2ne]; ring
    have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc
      (L : ℝ) / Real.sqrt 2 *
          ‖weightLayer α₀ ⟨k + 1, hk⟩ - weightLayer α₀ ⟨k, Nat.lt_of_succ_lt hk⟩‖
          ≤ (L : ℝ) / Real.sqrt 2 * ((8 * Real.sqrt 2)⁻¹ * (L : ℝ)⁻¹) := by gcongr
      _ = 1 / 16 := by
          field_simp [hLr.ne', hs2ne]
          ring_nf; rw [Real.sq_sqrt zero_le_two]; norm_num
  have hv_sum : ∑ i ∈ Finset.range t, v i ≤ 5 / 2 := by
    have heq : ∑ i ∈ Finset.range t, v i =
        c₀ * Real.exp (2 * c₀) * (c₀ * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) *
          ∑ i ∈ Finset.range t, η i * Real.sqrt (mseLoss σ (deltaScale L) x y (A i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp [v]; simp only [Finset.mem_range.mp hi, ↓reduceIte]; ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hR (by positivity :
      0 ≤ c₀ * Real.exp (2 * c₀) * (c₀ * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹))
    have he1 : Real.exp (2 * c₀) * Real.exp (-2 * c₀) = 1 := by rw [← Real.exp_add]; simp
    have h2c : 2 * c₀ ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
    have hc_le : c₀ * (Real.sqrt L)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (Real.sqrt_pos.mpr hLr)]; linarith
    have hcL : c₀ * (L : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (Real.sqrt L)⁻¹ := by
      rw [show (L : ℝ)⁻¹ = (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹ by
        rw [← mul_inv, Real.mul_self_sqrt hLr.le], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hc2L : c₀ ^ 2 * (Real.sqrt L)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (Real.sqrt_pos.mpr hLr), one_mul]
      exact Real.le_sqrt_of_sq_le (by linarith [show c₀ ^ 4 = (c₀ ^ 2) ^ 2 by ring])
    calc
      c₀ * Real.exp (2 * c₀) * (c₀ * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) *
          ∑ i ∈ Finset.range t, η i * Real.sqrt (mseLoss σ (deltaScale L) x y (A i))
          ≤ c₀ * Real.exp (2 * c₀) * (c₀ * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) *
              (c₀ * Real.exp (-2 * c₀)) := hmul
      _ = (c₀ * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) * c₀ ^ 2 := by
            rw [show c₀ * Real.exp (2 * c₀) * (c₀ * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) *
              (c₀ * Real.exp (-2 * c₀)) =
              (c₀ * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) * c₀ ^ 2 *
                (Real.exp (2 * c₀) * Real.exp (-2 * c₀)) by ring, he1, mul_one]
      _ ≤ ((5 / 2 : ℝ) * (Real.sqrt L)⁻¹) * c₀ ^ 2 := by gcongr; linarith
      _ = (5 / 2 : ℝ) * (c₀ ^ 2 * (Real.sqrt L)⁻¹) := by ring
      _ ≤ 5 / 2 := by linarith
  have he_t : e t ≤ 8 := by
    have hsum_v_prod : ∑ i ∈ Finset.range t, (∏ j ∈ Finset.Ico (i + 1) t, u j) * v i ≤
        (∏ j ∈ Finset.range t, u j) * ∑ i ∈ Finset.range t, v i := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hvi : 0 ≤ v i := by
        dsimp [v]; simp only [Finset.mem_range.mp hi, ↓reduceIte]
        have := hη_nn i ((Finset.mem_range.mp hi).trans_le ht); positivity
      exact mul_le_mul_of_nonneg_right (hprod_le i hi) hvi
    have hcomb := hgron.trans (add_le_add (mul_le_mul_of_nonneg_right hprod_exp (by
      dsimp [e]; simp [Real.sqrt_nonneg]))
      (hsum_v_prod.trans (mul_le_mul hprod_exp hv_sum
        (Finset.sum_nonneg fun i hi ↦ by
          dsimp [v]; simp only [Finset.mem_range.mp hi, ↓reduceIte]
          have := hη_nn i ((Finset.mem_range.mp hi).trans_le ht); positivity)
        (Real.exp_pos 1).le)))
    have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hlin : Real.exp 1 * e 0 + Real.exp 1 * (5 / 2 : ℝ) ≤
        3 * (1 / 16 : ℝ) + 3 * (5 / 2 : ℝ) := by
      nlinarith [he0, Real.exp_pos 1]
    linarith
  have he_sq : Real.sqrt (layerDiffGNorm (A t) k hk) ≤ 8 := by simpa [e] using he_t
  refine ⟨he_sq, ?_⟩
  rw [sqrt_layerDiffGNorm_eq] at he_sq
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  calc
    (L : ℝ) * ‖weightLayer (A t) ⟨k + 1, hk⟩ - weightLayer (A t) ⟨k, Nat.lt_of_succ_lt hk⟩‖
        = ((L : ℝ) / Real.sqrt 2 * ‖weightLayer (A t) ⟨k + 1, hk⟩ -
            weightLayer (A t) ⟨k, Nat.lt_of_succ_lt hk⟩‖) * Real.sqrt 2 := by
          field_simp [hs2pos.ne']
    _ ≤ 8 * Real.sqrt 2 := mul_le_mul_of_nonneg_right he_sq hs2pos.le

/-- Joint trajectory estimates along gradient descent (`thm:global-convergence` together with the
uniform `weightMaxFrobNorm`, `2 * J₀`, and neighbouring-layer `layerDiffGNorm` bounds used in the
scaling limit). -/
theorem trajectory_bounds {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ {L : ℕ}, L₀ ≤ L →
      ∀ {α₀ : ParamSpace L d} {η : ℕ → ℝ} {T : ℕ},
        HasSmallInitWeights N c₀ α₀ →
        HasSmallInitialLoss σ c₀ x y α₀ →
        (∀ t < T, 0 ≤ η t) →
        (∀ t < T, η t ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀)) →
        ∑ t ∈ Finset.range T, η t ≤ (d : ℝ)⁻¹ * Real.log L →
        ∀ t ≤ T,
          mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤
            Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t' ∈ Finset.range t, η t') *
              mseLoss σ (deltaScale L) x y α₀ +
            34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
              (∑ t' ∈ Finset.range t, η t') * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀ ∧
          mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤
            2 * mseLoss σ (deltaScale L) x y α₀ ∧
          weightMaxFrobNorm (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤ c₀ * deltaScale L ∧
          (∀ (k : ℕ) (hk : k + 1 < L),
            Real.sqrt (layerDiffGNorm (gdTrajectory σ (deltaScale L) x y η α₀ t) k hk) ≤ 8 ∧
            (L : ℝ) * ‖weightLayer (gdTrajectory σ (deltaScale L) x y η α₀ t) ⟨k + 1, hk⟩ -
              weightLayer (gdTrajectory σ (deltaScale L) x y η α₀ t)
                ⟨k, Nat.lt_of_succ_lt hk⟩‖ ≤ 8 * Real.sqrt 2) := by
  let Clog : ℝ := 34 * c₀ ^ 4 * Real.exp (6.4 * c₀)
  let L₀ : ℕ := max 3 (max (Nat.ceil (5 * c₀)) (max (Nat.ceil (4 * c₀ ^ 2))
    (max (Nat.ceil (c₀ ^ 2)⁻¹) (Nat.ceil ((216 * Clog) ^ 2)))))
  refine ⟨L₀, by positivity, fun {L} hL {α₀ η T} hinit hloss hη_nn hη_ub hη_sum ↦ ?_⟩
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  have hL_c5 : Nat.ceil (5 * c₀) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL5 : 5 * c₀ ≤ (L : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hL_c5)
  have hL_c4 : Nat.ceil (4 * c₀ ^ 2) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL4 : 4 * c₀ ^ 2 ≤ (L : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hL_c4)
  have hLc2 : 1 ≤ c₀ ^ 2 * (L : ℝ) := by
    have hL_inv : Nat.ceil (c₀ ^ 2)⁻¹ ≤ L := le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
    exact (inv_le_iff_one_le_mul₀' (by positivity)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hL_inv))
  have hL_log3 : Clog * (Real.log L) ^ 3 ≤ (L : ℝ) := by
    have hL_bd : Nat.ceil ((216 * Clog) ^ 2) ≤ L := le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
    exact log_cubed_mul_le_self (by positivity) (by omega)
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hL_bd))
  have hL_log1 : Clog * Real.log L ≤ (L : ℝ) := by
    have hlog1 : 1 ≤ Real.log L := one_le_log_of_three_le hL3
    have hcube : Real.log L ≤ (Real.log L) ^ 3 := by
      calc Real.log L = Real.log L * 1 ^ 2 := by ring
        _ ≤ Real.log L * (Real.log L) ^ 2 := by gcongr
        _ = (Real.log L) ^ 3 := by ring
    exact (mul_le_mul_of_nonneg_left hcube (by positivity)).trans hL_log3
  have hLc4 : c₀ ^ 4 ≤ (L : ℝ) := by
    have hlog1 : 1 ≤ Real.log L := one_le_log_of_three_le hL3
    have hexp1 : 1 ≤ Real.exp (6.4 * c₀) := Real.one_le_exp (by positivity)
    calc c₀ ^ 4 ≤ 34 * c₀ ^ 4 * 1 * 1 ^ 3 := by nlinarith [pow_nonneg hc₀.le 4]
      _ ≤ Clog * (Real.log L) ^ 3 := by dsimp [Clog]; gcongr
      _ ≤ (L : ℝ) := hL_log3
  have hx : ∀ i, ‖x i‖ ≤ 1 := fun i ↦ (hdata.norm_x i).le
  have hy : ∀ i, ‖y i‖ ≤ 1 := fun i ↦ (hdata.norm_y i).le
  let A := gdTrajectory σ (deltaScale L) x y η α₀
  let J₀ := mseLoss σ (deltaScale L) x y α₀
  have hJ₀_nn : 0 ≤ J₀ := mseLoss_nonneg _ _ _ _ _
  have hbase_w : weightMaxFrobNorm α₀ ≤ c₀ * deltaScale L := by
    refine weightMaxFrobNorm_le_of_forall (mul_nonneg hc₀.le (deltaScale_nonneg L)) fun k ↦ ?_
    have hwk := norm_weightLayer_le_of_hasSmallInitWeights hinit k
    have hN1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [rpow_neg_half_eq hN]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN))
    have hexp : Real.exp (-4.2 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hinv : (L : ℝ)⁻¹ ≤ c₀ * deltaScale L := by
      rw [deltaScale_of_pos hLpos]
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [inv_pow, mul_pow, inv_pow, Real.sq_sqrt hLr.le]
      calc
        ((L : ℝ) ^ 2)⁻¹ = 1 * ((L : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ (c₀ ^ 2 * (L : ℝ)) * ((L : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hLc2 (by positivity)
        _ = c₀ ^ 2 * (L : ℝ)⁻¹ := by field_simp [hLr.ne']
    have h29 : (2 : ℝ) ^ (-(9 / 2 : ℝ)) ≤ 1 := by
      rw [rpow_neg_nine_halves_eq]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)])
    calc
      ‖weightLayer α₀ k‖
          ≤ (2 : ℝ) ^ (-(9 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-4.2 * c₀) *
              (L : ℝ)⁻¹ := hwk
      _ ≤ 1 * 1 * 1 * (c₀ * deltaScale L) := by gcongr
      _ = c₀ * deltaScale L := by ring
  have hind : ∀ t ≤ T, ∀ s ≤ t,
      mseLoss σ (deltaScale L) x y (A s) ≤
        Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ r ∈ Finset.range s, η r) * J₀ +
        34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
          (∑ r ∈ Finset.range s, η r) * (L : ℝ)⁻¹ * J₀ ∧
      mseLoss σ (deltaScale L) x y (A s) ≤ 2 * J₀ ∧
      weightMaxFrobNorm (A s) ≤ c₀ * deltaScale L := by
    intro t
    induction t with
    | zero =>
      intro _ s hs
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      have hA0 : mseLoss σ (deltaScale L) x y (A 0) = J₀ := by simp [A, J₀]
      refine ⟨by simp [A, J₀], by rw [hA0]; linarith, by simpa [A] using hbase_w⟩
    | succ t ih =>
      intro ht1
      have ht : t < T := ht1
      have ih_t := ih ht.le
      have hloss_seg : ∀ s ≤ t + 1,
          mseLoss σ (deltaScale L) x y (A s) ≤
            Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ r ∈ Finset.range s, η r) * J₀ +
            34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
              (∑ r ∈ Finset.range s, η r) * (L : ℝ)⁻¹ * J₀ := by
        let c_under : ℝ := (16 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀)
        let c_bar : ℝ := 34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * J₀
        have htraj := mseLoss_gdTrajectory_le_of_segment_bound hσ hLpos hx hy α₀
          (c_α := fun _ ↦ c₀) (c_under := fun _ ↦ c_under) (c_bar := fun _ ↦ c_bar)
          (T := t + 1) (fun _ _ ↦ hc₀) (fun _ _ ↦ by dsimp [c_under]; positivity)
          (fun _ _ ↦ by dsimp [c_bar]; positivity)
          (fun s hs ↦ (ih_t s (Nat.lt_succ_iff.mp hs)).2.2)
          (fun s hs ↦ by
            have hs_le : s ≤ t := Nat.lt_succ_iff.mp hs
            have hgrad := norm_grad_mseLoss_sq_ge hσ hc₀ hL5 hL4 hdata (ih_t s hs_le).2.2
            have hJ2 := (ih_t s hs_le).2.1
            have hnonneg : 0 ≤ 17 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹ := by
              positivity
            have hsub : 17 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) * (L : ℝ)⁻¹ *
                mseLoss σ (deltaScale L) x y (A s) ≤ c_bar * (L : ℝ)⁻¹ :=
              (mul_le_mul_of_nonneg_left hJ2 hnonneg).trans_eq (by dsimp [c_bar]; ring)
            dsimp [c_under]; linarith)
          (fun s hs ↦ hη_nn s (hs.trans_le ht1))
          (fun s hs k ↦ by
            have hs_le : s ≤ t := Nat.lt_succ_iff.mp hs
            have hsT : s < T := hs.trans_le ht1
            have hη_le1 : η s ≤ 1 := by
              have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
              have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
              have hNdi : (160 * (N : ℝ) * (d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
              have he10 : Real.exp (-10.5 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              exact (hη_ub s hsT).trans
                ((mul_le_mul hNdi he10 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _))
            have hgrad := grad_layer_norm_le_of_twice_init hσ hN hd hc₀ hLpos hx
              (ih_t s hs_le).2.2 hloss (ih_t s hs_le).2.1 k
            calc η s * ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) (A s)) k‖
                ≤ 1 * ((1 / 20 : ℝ) * c₀ * deltaScale L) :=
                  mul_le_mul hη_le1 hgrad (norm_nonneg _) zero_le_one
              _ = (1 / 20 : ℝ) * c₀ * deltaScale L := one_mul _)
          (fun s hs ↦ by
            have hreq : (1 / 10 : ℝ) * c_under * (d : ℝ)⁻¹ * Real.exp (-8.5 * c₀) =
                (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀) := by
              have hexp : Real.exp (-2 * c₀) * Real.exp (-8.5 * c₀) = Real.exp (-10.5 * c₀) := by
                rw [← Real.exp_add]; congr 1; ring
              dsimp [c_under]
              calc
                (1 / 10 : ℝ) * ((16 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀)) * (d : ℝ)⁻¹ *
                    Real.exp (-8.5 * c₀)
                    = ((1 / 10 : ℝ) * (16 * (N : ℝ))⁻¹ * (d : ℝ)⁻¹) *
                        (Real.exp (-2 * c₀) * Real.exp (-8.5 * c₀)) := by ring
                _ = (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀) := by
                    rw [hexp]; ring
            exact hreq ▸ hη_ub s (hs.trans_le ht1))
        intro s hs
        refine (htraj s hs).trans_eq ?_
        have hsum1 : -(1 / 2 : ℝ) * ∑ r ∈ Finset.range s, c_under * η r =
            -(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ r ∈ Finset.range s, η r := by
          rw [← Finset.mul_sum]; dsimp [c_under]; ring
        have hsum2 : (L : ℝ)⁻¹ * ∑ r ∈ Finset.range s, c_bar * η r =
            34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
              (∑ r ∈ Finset.range s, η r) * (L : ℝ)⁻¹ * J₀ := by
          rw [← Finset.mul_sum]; dsimp [c_bar]; ring
        rw [hsum1, hsum2]
      have hJ_succ : mseLoss σ (deltaScale L) x y (A (t + 1)) ≤ 2 * J₀ := by
        have hb := hloss_seg (t + 1) le_rfl
        have hS_nn : 0 ≤ ∑ r ∈ Finset.range (t + 1), η r :=
          Finset.sum_nonneg fun r hr ↦ hη_nn r ((Finset.mem_range.mp hr).trans_le ht1)
        have hneg_c : -(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
        have hexp_le1 : Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) *
            ∑ r ∈ Finset.range (t + 1), η r) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg_c hS_nn)
        have hS_le : ∑ r ∈ Finset.range (t + 1), η r ≤ (d : ℝ)⁻¹ * Real.log L :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht1)
            fun r hr _ ↦ hη_nn r (Finset.mem_range.mp hr)).trans hη_sum
        have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
        have hC_inv : Clog * Real.log L * (L : ℝ)⁻¹ ≤ 1 :=
          mul_inv_le_one_of_le₀ hL_log1 hLr.le
        have hterm2 : 34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
            (∑ r ∈ Finset.range (t + 1), η r) * (L : ℝ)⁻¹ * J₀ ≤ J₀ := by
          calc
            34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
                (∑ r ∈ Finset.range (t + 1), η r) * (L : ℝ)⁻¹ * J₀
                ≤ 34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
                    ((d : ℝ)⁻¹ * Real.log L) * (L : ℝ)⁻¹ * J₀ := by gcongr
            _ = (Clog * Real.log L * (L : ℝ)⁻¹) * J₀ := by
                  dsimp [Clog]
                  calc 34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
                      ((d : ℝ)⁻¹ * Real.log L) * (L : ℝ)⁻¹ * J₀
                      = (34 * c₀ ^ 4 * Real.exp (6.4 * c₀) * Real.log L * (L : ℝ)⁻¹) *
                          ((d : ℝ) * (d : ℝ)⁻¹) * J₀ := by ring
                    _ = _ := by rw [mul_inv_cancel₀ hdne, mul_one]
            _ ≤ 1 * J₀ := mul_le_mul_of_nonneg_right hC_inv hJ₀_nn
            _ = J₀ := one_mul _
        linarith [mul_le_mul_of_nonneg_right hexp_le1 hJ₀_nn]
      have hw_succ : weightMaxFrobNorm (A (t + 1)) ≤ c₀ * deltaScale L := by
        have hR := R_sum_bound hN hd hc₀ hL3 hL_log3 hloss ht hη_nn hη_ub hη_sum
          fun s hs ↦ (ih_t s hs).1
        have hrow_sqrt : ∀ (k : Fin L) (m : Fin d),
            Real.sqrt (rowWeightFNorm (A (t + 1)) k m) ≤
              (Real.sqrt 2)⁻¹ * (Real.sqrt d)⁻¹ * c₀ := fun k m ↦ by
          have hstep : ∀ s ∈ Finset.range (t + 1),
              Real.sqrt (rowWeightFNorm (A (s + 1)) k m) -
                Real.sqrt (rowWeightFNorm (A s) k m) ≤
                Real.exp (2.1 * c₀) * (η s * Real.sqrt (mseLoss σ (deltaScale L) x y (A s))) :=
            fun s hs ↦ by
              have hs_le : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
              have hsT : s < T := hs_le.trans_lt ht
              have h1 := sqrt_rowWeightFNorm_gradStep_le_of_bounded (y := y) hσ hc₀.le
                (hη_nn s hsT) (ih_t s hs_le).2.2 hx k m
              dsimp [A]; rw [gdTrajectory_succ]; linarith
          have htele : Real.sqrt (rowWeightFNorm (A (t + 1)) k m) -
              Real.sqrt (rowWeightFNorm α₀ k m) ≤
              Real.exp (2.1 * c₀) * ∑ s ∈ Finset.range (t + 1),
                η s * Real.sqrt (mseLoss σ (deltaScale L) x y (A s)) := by
            have hsum := Finset.sum_le_sum hstep
            have hdiff : ∑ s ∈ Finset.range (t + 1),
                (Real.sqrt (rowWeightFNorm (A (s + 1)) k m) -
                  Real.sqrt (rowWeightFNorm (A s) k m)) =
                Real.sqrt (rowWeightFNorm (A (t + 1)) k m) -
                  Real.sqrt (rowWeightFNorm α₀ k m) := by
              have hneg := Finset.sum_range_sub'
                (fun s ↦ Real.sqrt (rowWeightFNorm (A s) k m)) (t + 1)
              have hflip : ∑ s ∈ Finset.range (t + 1),
                  (Real.sqrt (rowWeightFNorm (A (s + 1)) k m) -
                    Real.sqrt (rowWeightFNorm (A s) k m)) =
                  -∑ s ∈ Finset.range (t + 1),
                    (Real.sqrt (rowWeightFNorm (A s) k m) -
                      Real.sqrt (rowWeightFNorm (A (s + 1)) k m)) := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hflip, hneg]; simp [A]
            rw [hdiff, ← Finset.mul_sum] at hsum; exact hsum
          have h0_le : Real.sqrt (rowWeightFNorm α₀ k m) ≤
              (1 / 32 : ℝ) * (Real.sqrt d)⁻¹ * c₀ := by
            rw [sqrt_rowWeightFNorm_eq]
            have hN1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
              rw [rpow_neg_half_eq hN]
              exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN))
            have hexp : Real.exp (-4.2 * c₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hcL : 1 ≤ c₀ * Real.sqrt L := by
              have : 1 ≤ (c₀ * Real.sqrt L) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hLr.le]; exact hLc2
              exact (sq_le_sq₀ zero_le_one (by positivity)).mp (by simpa using this)
            have hLinv : (L : ℝ)⁻¹ ≤ c₀ * (Real.sqrt L)⁻¹ := by
              rw [show (L : ℝ)⁻¹ = (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹ by
                rw [← mul_inv, Real.mul_self_sqrt hLr.le]]
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcL
                (inv_nonneg.mpr (Real.sqrt_nonneg L))) (inv_nonneg.mpr (Real.sqrt_nonneg L))
              have hLne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hLr).ne'
              calc
                (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹
                    = 1 * (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹ := by ring
                _ ≤ (c₀ * Real.sqrt L) * (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹ := this
                _ = c₀ * (Real.sqrt L)⁻¹ := by field_simp [hLne]
            have hsqrt_L2 : Real.sqrt ((L : ℝ) / 2) = Real.sqrt L / Real.sqrt 2 :=
              Real.sqrt_div hLr.le 2
            have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
            calc
              Real.sqrt ((L : ℝ) / 2) * ‖WithLp.toLp 2 ((weightLayer α₀ k) m)‖
                  ≤ (Real.sqrt L / Real.sqrt 2) * ((2 : ℝ) ^ (-(9 / 2 : ℝ)) *
                      (N : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
                      Real.exp (-4.2 * c₀) * (L : ℝ)⁻¹) :=
                    mul_le_mul (le_of_eq hsqrt_L2) ((hasSmallInitWeights_def _ _ _).mp hinit k m)
                      (norm_nonneg _) (by positivity)
              _ ≤ (Real.sqrt L / Real.sqrt 2) * ((16 * Real.sqrt 2)⁻¹ * 1 * (Real.sqrt d)⁻¹ *
                    1 * (c₀ * (Real.sqrt L)⁻¹)) := by
                  rw [rpow_neg_nine_halves_eq, rpow_neg_half_eq hd]; gcongr
              _ = (1 / 32 : ℝ) * (Real.sqrt d)⁻¹ * c₀ := by
                  have hLne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hLr).ne'
                  field_simp [hLne, hs2ne]
                  ring_nf; rw [Real.sq_sqrt zero_le_two]; norm_num
          have hR_exp : Real.exp (2.1 * c₀) * ∑ s ∈ Finset.range (t + 1),
              η s * Real.sqrt (mseLoss σ (deltaScale L) x y (A s)) ≤
              (1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀ := by
            have he1 : Real.exp (2.1 * c₀) * Real.exp (-2.1 * c₀) = 1 := by
              rw [← Real.exp_add]; simp
            exact (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le).trans_eq (by
              rw [show Real.exp (2.1 * c₀) * (((1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2)) *
                (Real.sqrt d)⁻¹ * c₀) * Real.exp (-2.1 * c₀)) =
                ((1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) *
                  (Real.exp (2.1 * c₀) * Real.exp (-2.1 * c₀)) by ring, he1, mul_one])
          have hconst : (1 / 32 : ℝ) + (1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2)) ≤
              (Real.sqrt 2)⁻¹ := by
            have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
            have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            have h192 : (125 / 192 : ℝ) * (Real.sqrt 2)⁻¹ =
                (Real.sqrt 2)⁻¹ - (1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2)) := by
              field_simp [hs2pos.ne']; ring
            have hcmp : (1 / 32 : ℝ) ≤ (125 / 192 : ℝ) * (Real.sqrt 2)⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀ hs2pos]
              nlinarith
            linarith
          have hcomb : Real.sqrt (rowWeightFNorm (A (t + 1)) k m) ≤
              ((1 / 32 : ℝ) + (1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2))) *
                (Real.sqrt d)⁻¹ * c₀ := by linarith
          exact hcomb.trans (by gcongr)
        refine weightMaxFrobNorm_le_of_forall (mul_nonneg hc₀.le (deltaScale_nonneg L)) fun k ↦ ?_
        have hrow_sq : ∀ m : Fin d,
            ‖WithLp.toLp 2 ((weightLayer (A (t + 1)) k) m)‖ ^ 2 ≤
              (d : ℝ)⁻¹ * c₀ ^ 2 * (L : ℝ)⁻¹ := fun m ↦ by
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrow_sqrt k m) 2
          rw [Real.sq_sqrt (rowWeightFNorm_nonneg _ k m), rowWeightFNorm_def, mul_pow, mul_pow,
            inv_pow, inv_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
          have hLne : (L : ℝ) ≠ 0 := hLr.ne'
          calc
            ‖WithLp.toLp 2 ((weightLayer (A (t + 1)) k) m)‖ ^ 2
                = (2 * (L : ℝ)⁻¹) * ((1 / 2 : ℝ) * (L : ℝ) *
                    ‖WithLp.toLp 2 ((weightLayer (A (t + 1)) k) m)‖ ^ 2) := by
                  field_simp [hLne]
            _ ≤ (2 * (L : ℝ)⁻¹) * ((2 : ℝ)⁻¹ * (d : ℝ)⁻¹ * c₀ ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (d : ℝ)⁻¹ * c₀ ^ 2 * (L : ℝ)⁻¹ := by ring
        have hlayer_sq : ‖weightLayer (A (t + 1)) k‖ ^ 2 ≤ (c₀ * deltaScale L) ^ 2 := by
          rw [frobenius_norm_weightLayer_sq]
          have hsum_rows : ∑ m : Fin d, ∑ n : Fin d, (A (t + 1) (k, m, n)) ^ 2 =
              ∑ m : Fin d, ‖WithLp.toLp 2 ((weightLayer (A (t + 1)) k) m)‖ ^ 2 :=
            Finset.sum_congr rfl fun m _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; simp
          rw [hsum_rows]
          have hle := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hrow_sq m
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
          have hdne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
          refine hle.trans_eq ?_
          rw [mul_pow, deltaScale_sq hLpos]
          field_simp [hdne]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc₀.le (deltaScale_nonneg L))).mp hlayer_sq
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hs) with hlt | rfl
      · exact ih_t s (Nat.lt_succ_iff.mp hlt)
      · exact ⟨hloss_seg (t + 1) le_rfl, hJ_succ, hw_succ⟩
  intro t ht
  refine ⟨(hind t ht t le_rfl).1, (hind t ht t le_rfl).2.1, (hind t ht t le_rfl).2.2,
    fun k hk ↦ ?_⟩
  have hR_t : ∑ s ∈ Finset.range t, η s * Real.sqrt (mseLoss σ (deltaScale L) x y (A s)) ≤
      c₀ * Real.exp (-2 * c₀) := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' htpos
      have ht' : t' < T := ht
      have hRb := R_sum_bound hN hd hc₀ hL3 hL_log3 hloss ht' hη_nn hη_ub hη_sum
        fun s hs ↦ (hind t' ht'.le s hs).1
      have hd1 : (Real.sqrt d)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd))
      have hexp : Real.exp (-2.1 * c₀) ≤ Real.exp (-2 * c₀) := Real.exp_le_exp.mpr (by linarith)
      have hcoef : 1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2) ≤ 1 := by
        have hs2ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs2ge1
        calc
          1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2)
              = (1 / 3 + 1 / 64) * (Real.sqrt 2)⁻¹ := by ring
          _ ≤ (1 / 3 + 1 / 64) * 1 := by gcongr
          _ ≤ 1 := by norm_num
      calc
        ∑ s ∈ Finset.range (t' + 1), η s * Real.sqrt (mseLoss σ (deltaScale L) x y (A s))
            ≤ ((1 / (3 * Real.sqrt 2) + 1 / (64 * Real.sqrt 2)) * (Real.sqrt d)⁻¹ * c₀) *
                Real.exp (-2.1 * c₀) := hRb
        _ ≤ (1 * 1 * c₀) * Real.exp (-2 * c₀) := by gcongr
        _ = c₀ * Real.exp (-2 * c₀) := by ring
  exact layer_diff_norm_le_of_R hσ hN hc₀ hL4 hLc4 hx hinit ht hη_nn
    (fun s hs ↦ (hind t ht s hs.le).2.2) hR_t hk

/-! ### 3. Theorem `thm:global-convergence` -/

/-- Theorem `thm:global-convergence`: for sufficiently large depth `L` depending only on `c₀`
(under Assumption 1 `(i)`--`(v)` and learning rates `η` satisfying `\eqref{eq:lr_bounds}`), the
MSE loss satisfies the exponential-plus-`O(L⁻¹ log L)` bound along gradient descent up to `T`. -/
theorem global_convergence {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hdata : IsSeparatedUnitData c₀ x y) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ {L : ℕ}, L₀ ≤ L →
      ∀ {α₀ : ParamSpace L d} {η : ℕ → ℝ} {T : ℕ},
        HasSmallInitWeights N c₀ α₀ →
        HasSmallInitialLoss σ c₀ x y α₀ →
        (∀ t < T, 0 ≤ η t) →
        (∀ t < T, η t ≤ (160 * (N : ℝ) * (d : ℝ))⁻¹ * Real.exp (-10.5 * c₀)) →
        ∑ t ∈ Finset.range T, η t ≤ (d : ℝ)⁻¹ * Real.log L →
        ∀ t ≤ T,
          mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤
            Real.exp (-(32 * (N : ℝ))⁻¹ * Real.exp (-2 * c₀) * ∑ t' ∈ Finset.range t, η t') *
              mseLoss σ (deltaScale L) x y α₀ +
            34 * (d : ℝ) * c₀ ^ 4 * Real.exp (6.4 * c₀) *
              (∑ t' ∈ Finset.range t, η t') * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α₀ := by
  obtain ⟨L₀, hL₀, htraj⟩ := trajectory_bounds hN hd hσ hc₀ hdata
  exact ⟨L₀, hL₀, fun {L} hL {α₀ η T} hinit hloss hη_nn hη_ub hη_sum t ht ↦
    (htraj hL hinit hloss hη_nn hη_ub hη_sum t ht).1⟩

end Papers.arxiv_2204_07261
