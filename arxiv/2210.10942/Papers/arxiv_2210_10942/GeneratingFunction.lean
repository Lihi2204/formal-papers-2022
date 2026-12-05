module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. M. S. Lima, "Lecture notes on Legendre
   polynomials: their origin and main properties", arXiv:2210.10942 (v2),
   https://arxiv.org/abs/2210.10942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10942.LegendreOrthogonality
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Generating Function for Legendre Polynomials and Multipole Expansion

This module formalizes the classical generating function for Legendre polynomials,
`∑_{n=0}^∞ P_n(x) t^n = 1 / √(1 - 2 x t + t^2)` for `|x| ≤ 1` and `|t| < 1`, together with the
multipole expansion of the Newtonian potential in both scalar polar-angle coordinates and
three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`.

The generating function is proved by factoring `1 - 2 x w + w^2 = (1 - u w)(1 - v w)` on the
unit disc `|w| < 1`, proving analyticity and the first-order ODE
`(1 - 2 x w + w^2) g'(w) = (x - w) g(w)` for `g(w) = (1 - u w)^(-1/2) (1 - v w)^(-1/2)`,
identifying the Taylor coefficients with `P_n(x)` via Bonnet's three-term recurrence, and
evaluating at real `t` with `|t| < 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_10942

open Complex
open scoped BigOperators ENNReal Nat NNReal Real Topology

private noncomputable def genRoot (x : ℝ) : ℂ :=
  (x : ℂ) + I * (Real.sqrt (1 - x ^ 2) : ℂ)

private lemma genRoot_conj {x : ℝ} :
    starRingEnd ℂ (genRoot x) = (x : ℂ) - I * (Real.sqrt (1 - x ^ 2) : ℂ) := by
  simp [genRoot, conj_ofReal, conj_I]; ring

private lemma genRoot_add_conj (x : ℝ) :
    genRoot x + starRingEnd ℂ (genRoot x) = 2 * (x : ℂ) := by
  rw [genRoot_conj]; simp only [genRoot]; ring

private lemma genRoot_mul_conj {x : ℝ} (hx : |x| ≤ 1) :
    genRoot x * starRingEnd ℂ (genRoot x) = 1 := by
  have hxsq : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  rw [genRoot_conj]; simp only [genRoot]
  have hid : ((x : ℂ) + I * (Real.sqrt (1 - x ^ 2) : ℂ)) *
      ((x : ℂ) - I * (Real.sqrt (1 - x ^ 2) : ℂ)) =
      ((x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -I_sq * (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2
  rw [hid, hsq, show x ^ 2 + (1 - x ^ 2) = 1 by ring, ofReal_one]

private lemma norm_genRoot {x : ℝ} (hx : |x| ≤ 1) : ‖genRoot x‖ = 1 := by
  have hmul : ((‖genRoot x‖ : ℂ) ^ 2) = 1 := by
    rw [← Complex.mul_conj', genRoot_mul_conj hx]
  have hre : ‖genRoot x‖ ^ 2 = 1 := by exact_mod_cast hmul
  exact (sq_eq_one_iff.mp hre).resolve_right (by linarith [norm_nonneg (genRoot x)])

private lemma norm_conj_genRoot {x : ℝ} (hx : |x| ≤ 1) :
    ‖starRingEnd ℂ (genRoot x)‖ = 1 := by
  simpa using norm_genRoot hx

private lemma one_sub_genRoot_mul_mem_slitPlane {x : ℝ} (hx : |x| ≤ 1) {w : ℂ}
    (hw : ‖w‖ < 1) : 1 - genRoot x * w ∈ slitPlane := by
  rw [sub_eq_add_neg]
  refine mem_slitPlane_of_norm_lt_one ?_
  rw [norm_neg, norm_mul, norm_genRoot hx, one_mul]
  exact hw

private lemma one_sub_conj_genRoot_mul_mem_slitPlane {x : ℝ} (hx : |x| ≤ 1) {w : ℂ}
    (hw : ‖w‖ < 1) : 1 - starRingEnd ℂ (genRoot x) * w ∈ slitPlane := by
  rw [sub_eq_add_neg]
  refine mem_slitPlane_of_norm_lt_one ?_
  rw [norm_neg, norm_mul, norm_conj_genRoot hx, one_mul]
  exact hw

private lemma quad_factor (x : ℝ) (hx : |x| ≤ 1) (w : ℂ) :
    (1 - genRoot x * w) * (1 - starRingEnd ℂ (genRoot x) * w) =
      1 - 2 * (x : ℂ) * w + w ^ 2 := by
  have hadd := genRoot_add_conj x
  have hmul := genRoot_mul_conj hx
  linear_combination -w * hadd + w ^ 2 * hmul

private noncomputable def genFun (x : ℝ) (w : ℂ) : ℂ :=
  (1 - genRoot x * w) ^ (-1 / 2 : ℂ) * (1 - starRingEnd ℂ (genRoot x) * w) ^ (-1 / 2 : ℂ)

private lemma hasDerivAt_inv_sqrt_linear {a w : ℂ} (h : 1 - a * w ∈ slitPlane) :
    HasDerivAt (fun z : ℂ ↦ (1 - a * z) ^ (-1 / 2 : ℂ))
      ((a / 2) * (1 - a * w)⁻¹ * (1 - a * w) ^ (-1 / 2 : ℂ)) w := by
  have hne : 1 - a * w ≠ 0 := slitPlane_ne_zero h
  have hlin : HasDerivAt (fun z : ℂ ↦ 1 - a * z) (-a) w := by
    simpa using ((hasDerivAt_id w).const_mul a).const_sub (1 : ℂ)
  refine (hlin.cpow_const h).congr_deriv ?_
  have hpow : (1 - a * w) ^ ((-1 / 2 : ℂ) - 1) =
      (1 - a * w) ^ (-1 / 2 : ℂ) * (1 - a * w)⁻¹ := by
    rw [show (-1 / 2 : ℂ) - 1 = (-1 / 2 : ℂ) + (-1) from sub_eq_add_neg _ _,
      cpow_add _ _ hne, cpow_neg_one]
  rw [hpow]; ring

private lemma hasDerivAt_genFun {x : ℝ} (hx : |x| ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (genFun x)
      (((genRoot x / 2) * (1 - genRoot x * w)⁻¹ +
          (starRingEnd ℂ (genRoot x) / 2) * (1 - starRingEnd ℂ (genRoot x) * w)⁻¹) *
        genFun x w) w := by
  have h1 := hasDerivAt_inv_sqrt_linear (one_sub_genRoot_mul_mem_slitPlane hx hw)
  have h2 := hasDerivAt_inv_sqrt_linear (one_sub_conj_genRoot_mul_mem_slitPlane hx hw)
  refine (h1.mul h2).congr_deriv ?_
  simp only [genFun]; ring

private lemma genFun_differentiableOn {x : ℝ} (hx : |x| ≤ 1) :
    DifferentiableOn ℂ (genFun x) (Metric.ball 0 1) := fun w hw ↦ by
  have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  exact (hasDerivAt_genFun hx hw').differentiableAt.differentiableWithinAt

private lemma genFun_ode {x : ℝ} (hx : |x| ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - 2 * (x : ℂ) * w + w ^ 2) * deriv (genFun x) w = ((x : ℂ) - w) * genFun x w := by
  have h1_ne : 1 - genRoot x * w ≠ 0 :=
    slitPlane_ne_zero (one_sub_genRoot_mul_mem_slitPlane hx hw)
  have h2_ne : 1 - starRingEnd ℂ (genRoot x) * w ≠ 0 :=
    slitPlane_ne_zero (one_sub_conj_genRoot_mul_mem_slitPlane hx hw)
  rw [(hasDerivAt_genFun hx hw).deriv, ← quad_factor x hx w]
  have hadd := genRoot_add_conj x
  have hmul := genRoot_mul_conj hx
  have ht1 : (1 - genRoot x * w) * (1 - starRingEnd ℂ (genRoot x) * w) *
      ((genRoot x / 2) * (1 - genRoot x * w)⁻¹) =
      (genRoot x / 2) * (1 - starRingEnd ℂ (genRoot x) * w) := by
    calc
      (1 - genRoot x * w) * (1 - starRingEnd ℂ (genRoot x) * w) *
          ((genRoot x / 2) * (1 - genRoot x * w)⁻¹)
        = ((1 - genRoot x * w) * (1 - genRoot x * w)⁻¹) *
            ((genRoot x / 2) * (1 - starRingEnd ℂ (genRoot x) * w)) := by ring
      _ = (genRoot x / 2) * (1 - starRingEnd ℂ (genRoot x) * w) := by
          rw [mul_inv_cancel₀ h1_ne, one_mul]
  have ht2 : (1 - genRoot x * w) * (1 - starRingEnd ℂ (genRoot x) * w) *
      ((starRingEnd ℂ (genRoot x) / 2) * (1 - starRingEnd ℂ (genRoot x) * w)⁻¹) =
      (starRingEnd ℂ (genRoot x) / 2) * (1 - genRoot x * w) := by
    calc
      (1 - genRoot x * w) * (1 - starRingEnd ℂ (genRoot x) * w) *
          ((starRingEnd ℂ (genRoot x) / 2) * (1 - starRingEnd ℂ (genRoot x) * w)⁻¹)
        = ((1 - starRingEnd ℂ (genRoot x) * w) * (1 - starRingEnd ℂ (genRoot x) * w)⁻¹) *
            ((starRingEnd ℂ (genRoot x) / 2) * (1 - genRoot x * w)) := by ring
      _ = (starRingEnd ℂ (genRoot x) / 2) * (1 - genRoot x * w) := by
          rw [mul_inv_cancel₀ h2_ne, one_mul]
  have hid : (1 - genRoot x * w) * (1 - starRingEnd ℂ (genRoot x) * w) *
      ((genRoot x / 2) * (1 - genRoot x * w)⁻¹ +
        (starRingEnd ℂ (genRoot x) / 2) * (1 - starRingEnd ℂ (genRoot x) * w)⁻¹) =
      (x : ℂ) - w := by
    rw [mul_add, ht1, ht2]
    linear_combination (1 / 2 : ℂ) * hadd - w * hmul
  calc
    (1 - genRoot x * w) * (1 - starRingEnd ℂ (genRoot x) * w) *
        (((genRoot x / 2) * (1 - genRoot x * w)⁻¹ +
            (starRingEnd ℂ (genRoot x) / 2) * (1 - starRingEnd ℂ (genRoot x) * w)⁻¹) *
          genFun x w)
      = ((1 - genRoot x * w) * (1 - starRingEnd ℂ (genRoot x) * w) *
          ((genRoot x / 2) * (1 - genRoot x * w)⁻¹ +
            (starRingEnd ℂ (genRoot x) / 2) * (1 - starRingEnd ℂ (genRoot x) * w)⁻¹)) *
          genFun x w := by ring
    _ = ((x : ℂ) - w) * genFun x w := by rw [hid]

private lemma genFun_hasSum {x : ℝ} (hx : |x| ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (genFun x) 0 / (n ! : ℂ)) * w ^ n) (genFun x w) := by
  let R : ℝ≥0 := ⟨(‖w‖ + 1) / 2, by positivity⟩
  have hR_pos : 0 < R := by
    change (0 : ℝ) < (‖w‖ + 1) / 2; linarith [norm_nonneg w]
  have hR_lt_one : (R : ℝ) < 1 := by
    change (‖w‖ + 1) / 2 < 1; linarith
  have hw_lt_R : ‖w‖ < (R : ℝ) := by
    change ‖w‖ < (‖w‖ + 1) / 2; linarith
  have hdiff : DifferentiableOn ℂ (genFun x) (Metric.closedBall 0 (R : ℝ)) :=
    (genFun_differentiableOn hx).mono fun z hz ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right] at hz
      simp only [Metric.mem_ball, dist_zero_right]
      exact hz.trans_lt hR_lt_one
  have hfps : HasFPowerSeriesOnBall (genFun x) (cauchyPowerSeries (genFun x) 0 R) 0 R :=
    hdiff.hasFPowerSeriesOnBall hR_pos
  have hw_eball : w ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
    exact_mod_cast hw_lt_R
  have hsum := hfps.hasSum hw_eball
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hcoeff : (n ! : ℂ) * (cauchyPowerSeries (genFun x) 0 R).coeff n =
      iteratedDeriv n (genFun x) 0 := by
    have hsmul := hfps.factorial_smul (1 : ℂ) n
    rw [nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hsmul
    exact hsmul
  have hterm : cauchyPowerSeries (genFun x) 0 R n (fun _ ↦ w) =
      w ^ n * (cauchyPowerSeries (genFun x) 0 R).coeff n := by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  rw [hterm, ← hcoeff]
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

private lemma iteratedDeriv_quad_zero (x : ℝ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ 1 - 2 * (x : ℂ) * w + w ^ 2) 0 =
      if k = 0 then 1 else if k = 1 then -2 * (x : ℂ) else if k = 2 then 2 else 0 := by
  let f1 : ℂ → ℂ := fun _ ↦ 1
  let f2 : ℂ → ℂ := fun w ↦ 2 * (x : ℂ) * w
  let f3 : ℂ → ℂ := fun w ↦ w ^ 2
  have h1 : ContDiffAt ℂ k f1 0 := contDiffAt_const
  have h2 : ContDiffAt ℂ k f2 0 := contDiffAt_const.mul contDiffAt_id
  have h3 : ContDiffAt ℂ k f3 0 := (contDiff_id.pow 2).contDiffAt
  have h12 : ContDiffAt ℂ k (f1 - f2) 0 := h1.sub h2
  change iteratedDeriv k ((f1 - f2) + f3) 0 = _
  rw [iteratedDeriv_add h12 h3, iteratedDeriv_sub h1 h2]
  simp only [f1, f2, f3, iteratedDeriv_const,
    iteratedDeriv_const_mul_field (2 * (x : ℂ)) (fun w : ℂ ↦ w), iteratedDeriv_fun_id_zero,
    iteratedDeriv_fun_pow_zero]
  rcases k with _ | _ | _ | k <;> simp

private lemma iteratedDeriv_linear_zero (x : ℝ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ (x : ℂ) - w) 0 =
      if k = 0 then (x : ℂ) else if k = 1 then -1 else 0 := by
  have h1 : ContDiffAt ℂ k (fun _ : ℂ ↦ (x : ℂ)) 0 := contDiffAt_const
  have h2 : ContDiffAt ℂ k (fun w : ℂ ↦ w) 0 := contDiffAt_id
  change iteratedDeriv k ((fun _ : ℂ ↦ (x : ℂ)) - fun w : ℂ ↦ w) 0 = _
  rw [iteratedDeriv_sub h1 h2, iteratedDeriv_const, iteratedDeriv_fun_id_zero]
  rcases k with _ | _ | k <;> simp

private lemma genFun_coeff_zero (x : ℝ) :
    iteratedDeriv 0 (genFun x) 0 / ((Nat.factorial 0 : ℕ) : ℂ) = 1 := by
  simp [genFun]

private lemma genFun_coeff_one {x : ℝ} (hx : |x| ≤ 1) :
    iteratedDeriv 1 (genFun x) 0 / ((Nat.factorial 1 : ℕ) : ℂ) = (x : ℂ) := by
  have h0 := genFun_ode hx (w := 0) (by simp)
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, one_mul, genFun, one_cpow, mul_one] at h0
  rw [iteratedDeriv_one, h0]
  simp

private lemma genFun_coeff_recurrence {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℂ) + 1) * (iteratedDeriv (n + 1) (genFun x) 0 / ((n + 1)! : ℂ)) =
      (2 * (n : ℂ) + 1) * (x : ℂ) * (iteratedDeriv n (genFun x) 0 / (n ! : ℂ)) -
        (n : ℂ) * (iteratedDeriv (n - 1) (genFun x) 0 / ((n - 1)! : ℂ)) := by
  let c : ℕ → ℂ := fun k ↦ iteratedDeriv k (genFun x) 0 / (k ! : ℂ)
  have hderiv_val : ∀ k : ℕ, iteratedDeriv k (genFun x) 0 = (k ! : ℂ) * c k := fun k ↦ by
    simp only [c]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hg_an : AnalyticAt ℂ (genFun x) 0 :=
    ((genFun_differentiableOn hx).analyticOnNhd Metric.isOpen_ball) 0 (by simp)
  have hg_cd : ContDiffAt ℂ n (genFun x) 0 := hg_an.contDiffAt
  have hdg_cd : ContDiffAt ℂ n (deriv (genFun x)) 0 := hg_an.deriv.contDiffAt
  have hq_cd : ContDiffAt ℂ n (fun w : ℂ ↦ 1 - 2 * (x : ℂ) * w + w ^ 2) 0 :=
    ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).add
      (contDiff_id.pow 2).contDiffAt)
  have hr_cd : ContDiffAt ℂ n (fun w : ℂ ↦ (x : ℂ) - w) 0 :=
    contDiffAt_const.sub contDiffAt_id
  have heq : (fun w : ℂ ↦ (1 - 2 * (x : ℂ) * w + w ^ 2) * deriv (genFun x) w) =ᶠ[𝓝 0]
      (fun w : ℂ ↦ ((x : ℂ) - w) * genFun x w) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    exact genFun_ode hx (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hid_eq :
      iteratedDeriv n (fun w : ℂ ↦ (1 - 2 * (x : ℂ) * w + w ^ 2) * deriv (genFun x) w) 0 =
        iteratedDeriv n (fun w : ℂ ↦ ((x : ℂ) - w) * genFun x w) 0 :=
    heq.iteratedDeriv_eq n
  change iteratedDeriv n ((fun w : ℂ ↦ 1 - 2 * (x : ℂ) * w + w ^ 2) * deriv (genFun x)) 0 =
      iteratedDeriv n ((fun w : ℂ ↦ (x : ℂ) - w) * genFun x) 0 at hid_eq
  rw [iteratedDeriv_mul hq_cd hdg_cd, iteratedDeriv_mul hr_cd hg_cd] at hid_eq
  have hr_sum :
      ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ (x : ℂ) - w) 0 *
            iteratedDeriv (n - i) (genFun x) 0 =
        (n ! : ℂ) * ((x : ℂ) * c n - c (n - 1)) := by
    have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ (Finset.range (n + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hrest :
        ∑ i ∈ ((Finset.range (n + 1)).erase 0).erase 1,
          (n.choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ (x : ℂ) - w) 0 *
            iteratedDeriv (n - i) (genFun x) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [iteratedDeriv_linear_zero, hi0, hi1]
    rw [hrest, add_zero, Nat.sub_zero, iteratedDeriv_linear_zero x 0,
      iteratedDeriv_linear_zero x 1, Nat.choose_zero_right, Nat.choose_one_right,
      hderiv_val n, hderiv_val (n - 1)]
    have hnfac : (n ! : ℂ) = (n : ℂ) * ((n - 1)! : ℂ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
    simp only [↓reduceIte, one_ne_zero, Nat.cast_one, one_mul]
    rw [hnfac]; ring
  have hl_sum :
      ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) *
            iteratedDeriv i (fun w : ℂ ↦ 1 - 2 * (x : ℂ) * w + w ^ 2) 0 *
            iteratedDeriv (n - i) (deriv (genFun x)) 0 =
        (n ! : ℂ) * (((n : ℂ) + 1) * c (n + 1) - 2 * (n : ℂ) * (x : ℂ) * c n +
          ((n : ℂ) - 1) * c (n - 1)) := by
    have hd : ∀ m : ℕ, iteratedDeriv m (deriv (genFun x)) 0 = ((m + 1)! : ℂ) * c (m + 1) :=
      fun m ↦ by rw [← iteratedDeriv_succ', hderiv_val (m + 1)]
    have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ (Finset.range (n + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hrest :
          ∑ i ∈ ((Finset.range 2).erase 0).erase 1,
            ((1 : ℕ).choose i : ℂ) *
              iteratedDeriv i (fun w : ℂ ↦ 1 - 2 * (x : ℂ) * w + w ^ 2) 0 *
              iteratedDeriv (1 - i) (deriv (genFun x)) 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        exfalso; have := Finset.mem_erase.mp hi; have := Finset.mem_erase.mp this.2
        have := Finset.mem_range.mp this.2; omega
      rw [hrest, add_zero, Nat.sub_zero, Nat.sub_self, hd 1, hd 0,
        iteratedDeriv_quad_zero x 0, iteratedDeriv_quad_zero x 1]
      simp [Nat.factorial_succ]; ring
    · have h2mem : 2 ∈ ((Finset.range (n + 1)).erase 0).erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
      rw [← Finset.add_sum_erase _ _ h2mem]
      have hrest :
          ∑ i ∈ (((Finset.range (n + 1)).erase 0).erase 1).erase 2,
            (n.choose i : ℂ) *
              iteratedDeriv i (fun w : ℂ ↦ 1 - 2 * (x : ℂ) * w + w ^ 2) 0 *
              iteratedDeriv (n - i) (deriv (genFun x)) 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi2 : i ≠ 2 := (Finset.mem_erase.mp hi).1
        have hi1 : i ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hi0 : i ≠ 0 :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
        simp [iteratedDeriv_quad_zero, hi0, hi1, hi2]
      rw [hrest, add_zero, Nat.sub_zero, hd n, hd (n - 1), hd (n - 2),
        iteratedDeriv_quad_zero x 0, iteratedDeriv_quad_zero x 1, iteratedDeriv_quad_zero x 2,
        Nat.choose_zero_right, Nat.choose_one_right,
        show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega]
      have hn1fac : ((n + 1)! : ℂ) = ((n : ℂ) + 1) * (n ! : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hch2 : (n.choose 2 : ℂ) * 2 = (n : ℂ) * ((n : ℂ) - 1) := by
        have hnat : n.choose 2 * 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.div_mul_cancel (by simpa [Nat.add_sub_cancel] using
            (Nat.even_mul_pred_self n).two_dvd)
        have hcast := congr_arg (Nat.cast : ℕ → ℂ) hnat
        push_cast [show 1 ≤ n by omega] at hcast
        exact hcast
      have hnfac : (n ! : ℂ) = (n : ℂ) * ((n - 1)! : ℂ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
      simp only [↓reduceIte, one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, Nat.cast_one, one_mul]
      calc
        ((n + 1)! : ℂ) * c (n + 1) +
            ((n : ℂ) * (-2 * (x : ℂ)) * ((n ! : ℂ) * c n) +
              (n.choose 2 : ℂ) * 2 * (((n - 1)! : ℂ) * c (n - 1)))
          = ((n + 1)! : ℂ) * c (n + 1) - 2 * (n : ℂ) * (x : ℂ) * ((n ! : ℂ) * c n) +
              ((n.choose 2 : ℂ) * 2) * (((n - 1)! : ℂ) * c (n - 1)) := by ring
        _ = ((n : ℂ) + 1) * (n ! : ℂ) * c (n + 1) -
              2 * (n : ℂ) * (x : ℂ) * ((n ! : ℂ) * c n) +
              ((n : ℂ) - 1) * ((n : ℂ) * ((n - 1)! : ℂ)) * c (n - 1) := by
            rw [hn1fac, hch2]; ring
        _ = (n ! : ℂ) * (((n : ℂ) + 1) * c (n + 1) - 2 * (n : ℂ) * (x : ℂ) * c n +
              ((n : ℂ) - 1) * c (n - 1)) := by rw [← hnfac]; ring
  rw [hl_sum, hr_sum] at hid_eq
  have hdiff_eq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hid_eq
  change ((n : ℂ) + 1) * c (n + 1) = _
  linear_combination hdiff_eq

private lemma genFun_coeff_eq_legendre {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    iteratedDeriv n (genFun x) 0 / (n ! : ℂ) = (((Polynomial.legendre n).eval x : ℝ) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [genFun_coeff_zero]
    simp
  | one =>
    rw [genFun_coeff_one hx]
    simp
  | more k ih0 ih1 =>
    have hrec := genFun_coeff_recurrence hx (n := k + 1) (by omega)
    have hbonC : (((Polynomial.legendre (k + 2)).eval x : ℝ) : ℂ) =
        (2 * ((k + 1 : ℕ) : ℂ) + 1) / (((k + 1 : ℕ) : ℂ) + 1) * (x : ℂ) *
          (((Polynomial.legendre (k + 1)).eval x : ℝ) : ℂ) -
        ((k + 1 : ℕ) : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) *
          (((Polynomial.legendre k).eval x : ℝ) : ℂ) := by
      simpa using congr_arg ((↑) : ℝ → ℂ) (bonnet_recurrence_eval (by omega : 1 ≤ k + 1) x)
    have hk_ne : ((k + 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by omega : k + 1 + 1 ≠ 0)
    rw [show k + 1 - 1 = k by omega] at hrec
    rw [ih1, ih0] at hrec
    refine mul_left_cancel₀ hk_ne ?_
    calc
      (((k + 1 : ℕ) : ℂ) + 1) * (iteratedDeriv (k + 2) (genFun x) 0 / ((k + 2)! : ℂ))
        = (2 * ((k + 1 : ℕ) : ℂ) + 1) * (x : ℂ) *
              (((Polynomial.legendre (k + 1)).eval x : ℝ) : ℂ) -
            ((k + 1 : ℕ) : ℂ) * (((Polynomial.legendre k).eval x : ℝ) : ℂ) := hrec
      _ = (((k + 1 : ℕ) : ℂ) + 1) * (((Polynomial.legendre (k + 2)).eval x : ℝ) : ℂ) := by
            rw [hbonC]; field_simp [hk_ne]

private lemma quad_pos {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 1) :
    0 < 1 - 2 * x * t + t ^ 2 := by
  have hxt : x * t ≤ |t| := by
    calc
      x * t ≤ |x * t| := le_abs_self _
      _ = |x| * |t| := abs_mul x t
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hx (abs_nonneg t)
      _ = |t| := one_mul _
  have hpos : 0 < (1 - |t|) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht)
  rw [show (1 - |t|) ^ 2 = 1 - 2 * |t| + |t| ^ 2 by ring, sq_abs] at hpos
  linarith

private lemma genFun_ofReal_eq {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 1) :
    genFun x (t : ℂ) = ((1 / Real.sqrt (1 - 2 * x * t + t ^ 2) : ℝ) : ℂ) := by
  have hwt : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
  let z : ℂ := 1 - genRoot x * (t : ℂ)
  have hz_slit : z ∈ slitPlane := one_sub_genRoot_mul_mem_slitPlane hx hwt
  have hz_ne : z ≠ 0 := slitPlane_ne_zero hz_slit
  have hz_arg : z.arg ≠ π := slitPlane_arg_ne_pi hz_slit
  have hconj_z : starRingEnd ℂ z = 1 - starRingEnd ℂ (genRoot x) * (t : ℂ) := by
    simp [z, conj_ofReal]
  have hconj_pow : (starRingEnd ℂ z) ^ (-1 / 2 : ℂ) = starRingEnd ℂ (z ^ (-1 / 2 : ℂ)) := by
    have hpow := conj_cpow z (-1 / 2 : ℂ) hz_arg
    have hhalf : starRingEnd ℂ (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by
      rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num, conj_ofReal]
    simpa [hhalf] using hpow
  let y : ℝ := ‖z ^ (-1 / 2 : ℂ)‖ ^ 2
  have hg_y : genFun x (t : ℂ) = (y : ℂ) := by
    change z ^ (-1 / 2 : ℂ) * (1 - starRingEnd ℂ (genRoot x) * (t : ℂ)) ^ (-1 / 2 : ℂ) = _
    rw [← hconj_z, hconj_pow, Complex.mul_conj']
    push_cast [y]; rfl
  have hsq_z : (z ^ (-1 / 2 : ℂ)) ^ 2 = z⁻¹ := by
    rw [sq, ← cpow_add _ _ hz_ne, show (-1 / 2 : ℂ) + (-1 / 2 : ℂ) = -1 by ring, cpow_neg_one]
  have hsq_cz : ((starRingEnd ℂ z) ^ (-1 / 2 : ℂ)) ^ 2 = (starRingEnd ℂ z)⁻¹ := by
    have hne : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz_ne
    rw [sq, ← cpow_add _ _ hne, show (-1 / 2 : ℂ) + (-1 / 2 : ℂ) = -1 by ring, cpow_neg_one]
  have hysqC : ((y ^ 2 : ℝ) : ℂ) = ((1 - 2 * x * t + t ^ 2 : ℝ) : ℂ)⁻¹ := by
    calc
      ((y ^ 2 : ℝ) : ℂ) = (genFun x (t : ℂ)) ^ 2 := by rw [hg_y]; push_cast; rfl
      _ = (z ^ (-1 / 2 : ℂ)) ^ 2 * ((starRingEnd ℂ z) ^ (-1 / 2 : ℂ)) ^ 2 := by
          simp only [genFun, z, hconj_z]; ring
      _ = z⁻¹ * (starRingEnd ℂ z)⁻¹ := by rw [hsq_z, hsq_cz]
      _ = (z * starRingEnd ℂ z)⁻¹ := by rw [mul_inv]
      _ = (1 - 2 * (x : ℂ) * (t : ℂ) + (t : ℂ) ^ 2)⁻¹ := by
          rw [hconj_z]; dsimp only [z]; rw [quad_factor x hx (t : ℂ)]
      _ = ((1 - 2 * x * t + t ^ 2 : ℝ) : ℂ)⁻¹ := by push_cast; rfl
  have hysq : y ^ 2 = (1 - 2 * x * t + t ^ 2)⁻¹ := by
    have hre := congr_arg Complex.re hysqC
    rw [← ofReal_inv, ofReal_re, ofReal_re] at hre
    exact hre
  have hquad := quad_pos hx ht
  have hy_eq : y = 1 / Real.sqrt (1 - 2 * x * t + t ^ 2) := by
    refine (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp ?_
    rw [hysq, div_pow, one_pow, Real.sq_sqrt hquad.le, one_div]
  rw [hg_y, hy_eq]

/-- Generating function for classical Legendre polynomials: for `|x| ≤ 1` and `|t| < 1`,
`∑_{n=0}^∞ P_n(x) t^n = 1 / √(1 - 2 x t + t^2)`. -/
theorem hasSum_legendre_generating {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.legendre n).eval x * t ^ n)
      (1 / Real.sqrt (1 - 2 * x * t + t ^ 2)) := by
  have hwt : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
  have hC := genFun_hasSum hx hwt
  have hC' : HasSum (fun n : ℕ ↦ (((Polynomial.legendre n).eval x * t ^ n : ℝ) : ℂ))
      ((1 / Real.sqrt (1 - 2 * x * t + t ^ 2) : ℝ) : ℂ) := by
    rw [← genFun_ofReal_eq hx ht]
    refine hC.congr_fun fun n ↦ ?_
    rw [genFun_coeff_eq_legendre hx n]
    push_cast; rfl
  simpa only [ofReal_re] using Complex.hasSum_re hC'

/-- Summability of the Legendre generating series for `|x| ≤ 1` and `|t| < 1`. -/
theorem summable_legendre_generating {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 1) :
    Summable (fun n : ℕ ↦ (Polynomial.legendre n).eval x * t ^ n) :=
  (hasSum_legendre_generating hx ht).summable

/-- `tsum` form of the generating function for classical Legendre polynomials. -/
theorem tsum_legendre_generating {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 1) :
    (∑' n : ℕ, (Polynomial.legendre n).eval x * t ^ n) =
      1 / Real.sqrt (1 - 2 * x * t + t ^ 2) :=
  (hasSum_legendre_generating hx ht).tsum_eq

private lemma mul_sqrt_generating {r r' x : ℝ} (hr : 0 < r) :
    r * Real.sqrt (1 - 2 * x * (r' / r) + (r' / r) ^ 2) =
      Real.sqrt (r ^ 2 + r' ^ 2 - 2 * r * r' * x) := by
  calc
    r * Real.sqrt (1 - 2 * x * (r' / r) + (r' / r) ^ 2)
      = Real.sqrt (r ^ 2) * Real.sqrt (1 - 2 * x * (r' / r) + (r' / r) ^ 2) := by
          rw [Real.sqrt_sq hr.le]
    _ = Real.sqrt (r ^ 2 * (1 - 2 * x * (r' / r) + (r' / r) ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg r)]
    _ = Real.sqrt (r ^ 2 + r' ^ 2 - 2 * r * r' * x) := by
          congr 1; field_simp [hr.ne']; ring

/-- Scalar polar-angle multipole expansion of the Newtonian potential for `0 < r` and
`|r'| < r`. -/
theorem hasSum_multipole_polar {r r' θ : ℝ} (hr : 0 < r) (hr' : |r'| < r) :
    HasSum (fun n : ℕ ↦ (1 / r) * (r' / r) ^ n * (Polynomial.legendre n).eval (Real.cos θ))
      (1 / Real.sqrt (r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos θ)) := by
  have ht : |r' / r| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    exact hr'
  have hgen := (hasSum_legendre_generating (Real.abs_cos_le_one θ) ht).mul_left (1 / r)
  have hsum_val : (1 / r) * (1 / Real.sqrt (1 - 2 * Real.cos θ * (r' / r) + (r' / r) ^ 2)) =
      1 / Real.sqrt (r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos θ) := by
    rw [one_div_mul_one_div, mul_sqrt_generating hr]
  rw [hsum_val] at hgen
  refine hgen.congr_fun fun n ↦ ?_
  ring

/-- Scalar polar-angle multipole expansion for `0 ≤ r' < r`. -/
theorem hasSum_multipole_polar_nonneg {r r' θ : ℝ} (hr'0 : 0 ≤ r') (hr' : r' < r) :
    HasSum (fun n : ℕ ↦ (1 / r) * (r' / r) ^ n * (Polynomial.legendre n).eval (Real.cos θ))
      (1 / Real.sqrt (r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos θ)) :=
  hasSum_multipole_polar (lt_of_le_of_lt hr'0 hr') (by rwa [abs_of_nonneg hr'0])

/-- `tsum` form of the scalar polar-angle multipole expansion. -/
theorem tsum_multipole_polar {r r' θ : ℝ} (hr : 0 < r) (hr' : |r'| < r) :
    (∑' n : ℕ, (1 / r) * (r' / r) ^ n * (Polynomial.legendre n).eval (Real.cos θ)) =
      1 / Real.sqrt (r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos θ) :=
  (hasSum_multipole_polar hr hr').tsum_eq

/-- Euclidean norm of the difference `u - v` in terms of norms and cosine of the angle. -/
theorem norm_sub_eq_sqrt_inner_cos {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖u - v‖ = Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2 -
      2 * ‖u‖ * ‖v‖ * (inner ℝ u v / (‖u‖ * ‖v‖))) := by
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [← Real.sqrt_sq (norm_nonneg (u - v)), norm_sub_sq_real]
  congr 1
  field_simp [hu_ne, hv_ne]
  ring

/-- Three-dimensional Euclidean multipole expansion of the Newtonian potential `1 / ‖u - v‖` for
nonzero vectors `u, v : EuclideanSpace ℝ (Fin 3)` with `‖v‖ < ‖u‖`. -/
theorem hasSum_multipole_euclidean {u v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (hvu : ‖v‖ < ‖u‖) :
    HasSum
      (fun n : ℕ ↦ (1 / ‖u‖) * (‖v‖ / ‖u‖) ^ n *
        (Polynomial.legendre n).eval (inner ℝ u v / (‖u‖ * ‖v‖)))
      (1 / ‖u - v‖) := by
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (norm_nonneg v) hvu
  have hu : u ≠ 0 := norm_pos_iff.mp hu_pos
  let x : ℝ := inner ℝ u v / (‖u‖ * ‖v‖)
  have hx : |x| ≤ 1 := abs_real_inner_div_norm_mul_norm_le_one u v
  have ht : |‖v‖ / ‖u‖| < 1 := by
    rw [abs_div, abs_of_nonneg (norm_nonneg v), abs_of_pos hu_pos, div_lt_one hu_pos]
    exact hvu
  have hgen := (hasSum_legendre_generating hx ht).mul_left (1 / ‖u‖)
  have hsum_val :
      (1 / ‖u‖) * (1 / Real.sqrt (1 - 2 * x * (‖v‖ / ‖u‖) + (‖v‖ / ‖u‖) ^ 2)) =
        1 / ‖u - v‖ := by
    rw [one_div_mul_one_div, mul_sqrt_generating hu_pos, ← norm_sub_eq_sqrt_inner_cos hu hv]
  rw [hsum_val] at hgen
  refine hgen.congr_fun fun n ↦ ?_
  dsimp only [x]; ring

/-- `tsum` form of the three-dimensional Euclidean multipole expansion for `v ≠ 0` and
`‖v‖ < ‖u‖`. -/
theorem tsum_multipole_euclidean {u v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (hvu : ‖v‖ < ‖u‖) :
    (∑' n : ℕ, (1 / ‖u‖) * (‖v‖ / ‖u‖) ^ n *
        (Polynomial.legendre n).eval (inner ℝ u v / (‖u‖ * ‖v‖))) =
      1 / ‖u - v‖ :=
  (hasSum_multipole_euclidean hv hvu).tsum_eq

private lemma hasSum_multipole_euclidean_zero (u : EuclideanSpace ℝ (Fin 3)) :
    HasSum (fun n : ℕ ↦ (1 / ‖u‖) * (‖(0 : EuclideanSpace ℝ (Fin 3))‖ / ‖u‖) ^ n *
        (Polynomial.legendre n).eval 0)
      (1 / ‖u - 0‖) := by
  have hsingle := hasSum_ite_eq (0 : ℕ) (1 / ‖u‖)
  rw [sub_zero]
  refine hsingle.congr_fun fun n ↦ ?_
  rcases n with _ | n <;> simp

/-- Unified three-dimensional Euclidean multipole expansion for `‖v‖ < ‖u‖`, handling `v = 0`
explicitly without division by zero. -/
theorem hasSum_multipole_euclidean_of_norm_lt {u v : EuclideanSpace ℝ (Fin 3)}
    (hvu : ‖v‖ < ‖u‖) :
    HasSum
      (fun n : ℕ ↦ (1 / ‖u‖) * (‖v‖ / ‖u‖) ^ n *
        (Polynomial.legendre n).eval (if v = 0 then 0 else inner ℝ u v / (‖u‖ * ‖v‖)))
      (1 / ‖u - v‖) := by
  by_cases hv : v = 0
  · subst hv
    simpa only [↓reduceIte] using hasSum_multipole_euclidean_zero u
  · simpa only [hv, ↓reduceIte] using hasSum_multipole_euclidean hv hvu

end Papers.arxiv_2210_10942
