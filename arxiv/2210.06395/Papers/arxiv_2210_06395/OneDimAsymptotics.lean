/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2210_06395.FiniteVolumeMassless

import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.BernoulliPolynomials
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# One-Dimensional Asymptotics and Euler–Maclaurin Expansions for `arXiv:2210.06395`

Section 6 (`asyquJTPArev.tex`, L800–881) of Fabio Ciolli and Francesco Fidaleo,
*"Spectral actions for $q$-particles and their asymptotics"* (`arXiv:2210.06395`):

* Repaired $d = 1, q = 0$ massive Jacobi theta identity and $o(\beta^\infty)$ asymptotic
  (`L802–808`, restoring the missing activity factor `z`).
* Massless $d = 1, q = 0$ exact closed form and convergent Bernoulli series `\eqref{anzze}`
  (`L812–820`).
* General all-orders Poincaré Euler–Maclaurin expansion `sum_pnat_genPlanckKernel_eulerMaclaurin`
  for $x^k (z^{-1} e^{ax} - q)^{-1}$ (`q ≤ 0`), together with Proposition `\ref{mls}`
  (`\eqref{berrie}`, `L822–840`) and the `n = 0` cancellation identity.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2210_06395

/-! ### 1. Massive One-Dimensional Case ($q = 0$) via Jacobi Theta Identity -/

/-- Repaired $d = 1, q = 0$ massive Jacobi theta identity (`Section 6`, `L802–808`, restoring the
activity prefactor `z`). -/
theorem torusMassiveNumber_one_zero_eq_theta {h m L β z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) (hβ : 0 < β) (_hz : 0 < z) :
    torusMassiveNumber 1 h m L 0 β z =
      z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β +
        2 * z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β *
          ∑' n : ℕ, Real.exp (-2 * m * L ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (h ^ 2 * β)) := by
  let s : ℝ := Real.sqrt m * L / (h * Real.sqrt β)
  have hs_pos : 0 < s := by positivity
  let e1 : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have hnorm_1 : ∀ k : ℤ,
      ‖WithLp.toLp 2 (fun i : Fin 1 ↦ (e1 k i : ℝ))‖ ^ 2 = (k : ℝ) ^ 2 := fun k ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hk0 : (e1 k 0 : ℝ) = (k : ℝ) := rfl
    change (e1 k 0 : ℝ) ^ 2 = (k : ℝ) ^ 2
    rw [hk0]
  have hsum_lat :
      (∑' k : Fin 1 → ℤ, planckDist 0 β z (torusMassiveEigenvalue h m L k)) =
        z * Real.gaussianLatticeSum 0 s := by
    rw [← e1.tsum_eq, Real.gaussianLatticeSum_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [torusMassiveEigenvalue_def, hnorm_1 k, planckDist_zero_left]
    congr 1
    rw [sub_zero, show s ^ 2 = m * L ^ 2 / (h ^ 2 * β) by
      dsimp only [s]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hβ.le]]
    field_simp [hh.ne', hm.ne', hL.ne', hβ.ne']
  rw [torusMassiveNumber_def, hsum_lat, Real.gaussianLatticeSum_eq_cosineSeries 0 s,
    abs_of_pos hs_pos]
  have hpref : h * (z * (Real.sqrt (2 * Real.pi) * s)) =
      z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β := by
    dsimp only [s]
    have hsqrt : Real.sqrt (2 * Real.pi) * Real.sqrt m = Real.sqrt (2 * m * Real.pi) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    calc
      h * (z * (Real.sqrt (2 * Real.pi) * (Real.sqrt m * L / (h * Real.sqrt β))))
          = z * (Real.sqrt (2 * Real.pi) * Real.sqrt m) * L / Real.sqrt β * (h / h) := by ring
      _ = z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β := by
          rw [hsqrt, div_self hh.ne', mul_one]
  have hcos : ∀ n : ℕ,
      Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * (n + 1 : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (n + 1 : ℝ) * 0) =
        Real.exp (-2 * m * L ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (h ^ 2 * β)) := fun n ↦ by
    rw [mul_zero, Real.cos_zero, mul_one]
    congr 1
    rw [show s ^ 2 = m * L ^ 2 / (h ^ 2 * β) by
      dsimp only [s]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hβ.le]]
    ring
  simp_rw [hcos]
  calc
    h * (z * (Real.sqrt (2 * Real.pi) * s *
          (1 + 2 * ∑' n : ℕ,
            Real.exp (-2 * m * L ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (h ^ 2 * β)))))
        = h * (z * (Real.sqrt (2 * Real.pi) * s)) *
            (1 + 2 * ∑' n : ℕ,
              Real.exp (-2 * m * L ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (h ^ 2 * β))) := by ring
    _ = z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β *
          (1 + 2 * ∑' n : ℕ,
            Real.exp (-2 * m * L ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (h ^ 2 * β))) := by
          rw [hpref]
    _ = z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β +
          2 * z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β *
            ∑' n : ℕ, Real.exp
              (-2 * m * L ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (h ^ 2 * β)) := by
          ring

/-- Operator spectral-action form of `torusMassiveNumber_one_zero_eq_theta`. -/
theorem spectralAction_torusMassiveHamiltonian_one_zero {h m L β z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) (hβ : 0 < β) (hz : 0 < z) :
    ∃ (hf_meas : Measurable (fNumber h 0 β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h 0 β z t| ≤ M),
      IsTraceClass (spectralActionOp (torusMassiveHamiltonian 1 h m L)
        (isSelfAdjoint_torusMassiveHamiltonian 1 h m L) (fNumber h 0 β z) hf_meas 0 hf_bdd) ∧
      spectralAction (torusMassiveHamiltonian 1 h m L)
        (isSelfAdjoint_torusMassiveHamiltonian 1 h m L) (fNumber h 0 β z) hf_meas 0 hf_bdd =
        z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β +
          2 * z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β *
            ∑' n : ℕ,
              Real.exp (-2 * m * L ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (h ^ 2 * β)) := by
  have hadm : IsAdmissibleActivity 0 β 0 z :=
    (isAdmissibleActivity_def 0 β 0 z).mpr ⟨hz, fun hq ↦ absurd hq (lt_irrefl 0)⟩
  obtain ⟨hf_meas, hf_bdd, htc, hact⟩ :=
    spectralAction_torusMassiveHamiltonian 1 hh hm hL hβ hadm
  exact ⟨hf_meas, hf_bdd, htc, hact.trans (torusMassiveNumber_one_zero_eq_theta hh hm hL hβ hz)⟩

private lemma exp_neg_div_isLittleORapidDecay {C : ℝ} (hC : 0 < C) :
    IsLittleORapidDecay fun β : ℝ ↦ Real.exp (-C / β) := by
  rw [isLittleORapidDecay_def]
  intro N
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) hp
    exact False.elim ((pow_pos hβ N).ne' hp)
  · have hbound : ∀ β ∈ Ioi (0 : ℝ),
        |Real.exp (-C / β) / β ^ N| ≤ ((N + 1).factorial : ℝ) / C ^ (N + 1) * β := fun β hβ ↦ by
      have hpos : 0 < C / β := div_pos hC hβ
      have hpow : (C / β) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ Real.exp (C / β) :=
        Real.pow_div_factorial_le_exp (C / β) hpos.le (N + 1)
      have hinv : Real.exp (-C / β) ≤ ((N + 1).factorial : ℝ) / (C / β) ^ (N + 1) := by
        rw [neg_div, Real.exp_neg, le_div_iff₀ (pow_pos hpos (N + 1)),
          inv_mul_le_iff₀ (Real.exp_pos _)]
        have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (N + 1)))).mp hpow
        linarith
      rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le (pow_nonneg hβ.le N))]
      calc
        Real.exp (-C / β) / β ^ N
            ≤ (((N + 1).factorial : ℝ) / (C / β) ^ (N + 1)) / β ^ N :=
              div_le_div_of_nonneg_right hinv (pow_nonneg hβ.le N)
        _ = ((N + 1).factorial : ℝ) / C ^ (N + 1) * β := by
              rw [div_pow, pow_succ β N]
              field_simp [hC.ne', hβ.ne']
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun β : ℝ ↦ ((N + 1).factorial : ℝ) / C ^ (N + 1) * β)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
      simpa only [Real.norm_eq_abs] using hbound β hβ
    · have h0 : Tendsto (fun β : ℝ ↦ ((N + 1).factorial : ℝ) / C ^ (N + 1) * β)
          (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun β : ℝ ↦ ((N + 1).factorial : ℝ) / C ^ (N + 1) * β :=
          continuous_const.mul continuous_id
        simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact h0

/-- Repaired $d = 1, q = 0$ massive `o(β^∞)` asymptotic (`Section 6`, `L807`). -/
theorem torusMassiveNumber_one_zero_asymptotic {h m L z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) (hz : 0 < z) :
    IsLittleORapidDecay fun β : ℝ ↦
      torusMassiveNumber 1 h m L 0 β z - z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β := by
  let C : ℝ := 2 * m * L ^ 2 * Real.pi ^ 2 / h ^ 2
  have hC : 0 < C := by positivity
  let A : ℝ := 2 * z * Real.sqrt (2 * m * Real.pi) * L
  have hA : 0 ≤ A := by positivity
  have hO_half : (fun β : ℝ ↦ Real.exp (-C / β) / Real.sqrt β) =O[𝓝[>] 0]
      fun β : ℝ ↦ Real.exp (-(C / 2) / β) := by
    refine IsBigO.of_bound (Real.sqrt (2 / C)) ?_
    filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
    have hpow : (C / (2 * β)) ^ 1 / ((1 : ℕ).factorial : ℝ) ≤ Real.exp (C / (2 * β)) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hpow
    have hsqrt_le : (β : ℝ)⁻¹ ≤ 2 / C * Real.exp (C / (2 * β)) := by
      have : (2 / C) * (C / (2 * β)) = β⁻¹ := by field_simp [hC.ne', hβ.ne']
      calc
        β⁻¹ = 2 / C * (C / (2 * β)) := this.symm
        _ ≤ 2 / C * Real.exp (C / (2 * β)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    have h1 : (Real.sqrt β)⁻¹ ≤ Real.sqrt (2 / C) * Real.exp (C / (4 * β)) := by
      have hsq : ((Real.sqrt β)⁻¹) ^ 2 ≤ (Real.sqrt (2 / C) * Real.exp (C / (4 * β))) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hβ.le, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.exp_nat_mul]
        simpa [show (2 : ℝ) * (C / (4 * β)) = C / (2 * β) by ring] using hsqrt_le
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (-C / β) / Real.sqrt β = Real.exp (-C / β) * (Real.sqrt β)⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp (-C / β) * (Real.sqrt (2 / C) * Real.exp (C / (4 * β))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.sqrt (2 / C) * Real.exp (-C * 3 / (4 * β)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
      _ ≤ Real.sqrt (2 / C) * Real.exp (-(C / 2) / β) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
          have hposβ : 0 ≤ C / β := (div_pos hC hβ).le
          have hrew1 : -C * 3 / (4 * β) = -(3 / 4 : ℝ) * (C / β) := by ring
          have hrew2 : -(C / 2) / β = -(1 / 2 : ℝ) * (C / β) := by ring
          rw [hrew1, hrew2]
          nlinarith
  have hO_diff : (fun β : ℝ ↦
      torusMassiveNumber 1 h m L 0 β z - z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β)
      =O[𝓝[>] 0] fun β : ℝ ↦ Real.exp (-C / β) / Real.sqrt β := by
    obtain ⟨β₀, hβ₀, hsmall⟩ : ∃ β₀ > (0 : ℝ), ∀ β ∈ Ioo 0 β₀, Real.exp (-C / β) ≤ 1 / 2 := by
      refine ⟨C / Real.log 2, div_pos hC (Real.log_pos one_lt_two), fun β hβ ↦ ?_⟩
      have hlog : Real.log 2 ≤ C / β := by
        rw [le_div_iff₀ hβ.1]
        have := (lt_div_iff₀ (Real.log_pos one_lt_two)).mp hβ.2
        linarith
      calc
        Real.exp (-C / β) = (Real.exp (C / β))⁻¹ := by rw [neg_div, Real.exp_neg]
        _ ≤ (Real.exp (Real.log 2))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hlog)
        _ = 1 / 2 := by rw [Real.exp_log zero_lt_two, one_div]
    refine IsBigO.of_bound (2 * A) ?_
    filter_upwards [Ioo_mem_nhdsGT hβ₀] with β hβ
    have hθ := torusMassiveNumber_one_zero_eq_theta hh hm hL hβ.1 hz
    have hdiff_eq :
        torusMassiveNumber 1 h m L 0 β z - z * Real.sqrt (2 * m * Real.pi) * L / Real.sqrt β =
          A / Real.sqrt β *
            ∑' n : ℕ, Real.exp (-C * ((n : ℝ) + 1) ^ 2 / β) := by
      rw [hθ, add_sub_cancel_left]
      have hexp : ∀ n : ℕ,
          -2 * m * L ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (h ^ 2 * β) =
            -C * ((n : ℝ) + 1) ^ 2 / β := fun n ↦ by
        dsimp only [C]; ring
      simp_rw [hexp]
      dsimp only [A]
    let r : ℝ := Real.exp (-C / β)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr_half : r ≤ 1 / 2 := hsmall β hβ
    have hr1 : r < 1 := hr_half.trans_lt (by norm_num)
    have hterm_le : ∀ n : ℕ,
        Real.exp (-C * ((n : ℝ) + 1) ^ 2 / β) ≤ r * r ^ n := fun n ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 + (n : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (0 : ℝ) ≤ C / β := (div_pos hC hβ.1).le
      have h1 : -C / β + (n : ℝ) * (-C / β) = -(C / β) * (1 + (n : ℝ)) := by ring
      have h2 : -C * ((n : ℝ) + 1) ^ 2 / β = -(C / β) * ((n : ℝ) + 1) ^ 2 := by ring
      rw [h1, h2]
      nlinarith
    have hsum_le : (∑' n : ℕ, Real.exp (-C * ((n : ℝ) + 1) ^ 2 / β)) ≤ 2 * r := by
      have hs_geo : Summable fun n : ℕ ↦ r * r ^ n :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left r
      have hts := (Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm_le
        hs_geo).tsum_le_tsum hterm_le hs_geo
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at hts
      have h1r : (1 / 2 : ℝ) ≤ 1 - r := by linarith
      calc
        ∑' n : ℕ, Real.exp (-C * ((n : ℝ) + 1) ^ 2 / β) ≤ r * (1 - r)⁻¹ := hts
        _ ≤ r * (1 / 2 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h1r) hr0
        _ = 2 * r := by norm_num; ring
    have hnn_sum : 0 ≤ ∑' n : ℕ, Real.exp (-C * ((n : ℝ) + 1) ^ 2 / β) :=
      tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    rw [hdiff_eq, Real.norm_of_nonneg (mul_nonneg (div_nonneg hA (Real.sqrt_nonneg β)) hnn_sum),
      Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg β))]
    calc
      A / Real.sqrt β * ∑' n : ℕ, Real.exp (-C * ((n : ℝ) + 1) ^ 2 / β)
          ≤ A / Real.sqrt β * (2 * r) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hA (Real.sqrt_nonneg β))
      _ = 2 * A * (r / Real.sqrt β) := by ring
  rw [isLittleORapidDecay_def]
  intro N
  have hrapid := (isLittleORapidDecay_def _).mp (exp_neg_div_isLittleORapidDecay (half_pos hC)) N
  exact (hO_diff.trans hO_half).trans_isLittleO hrapid

/-! ### 2. Massless One-Dimensional Case ($q = 0$) and Convergent Bernoulli Series -/

/-- Exact closed form `\eqref{anzze}` (first equality, `L816`) for massless $d = 1, q = 0$. -/
theorem torusMasslessNumber_one_zero_eq {h c L β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) (hβ : 0 < β) (hz : 0 < z) :
    torusMasslessNumber 1 h c L 0 β z =
      z * h * (Real.exp (c * h * β / L) + 1) / (Real.exp (c * h * β / L) - 1) := by
  have hadm : IsAdmissibleActivity 0 β 0 z :=
    (isAdmissibleActivity_def 0 β 0 z).mpr ⟨hz, fun hq ↦ absurd hq (lt_irrefl 0)⟩
  rw [torusMasslessNumber_one_eq hh hc hL hβ hadm]
  let t : ℝ := c * h * β / L
  have ht : 0 < t := by positivity
  let r : ℝ := Real.exp (-t)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  let e_pnat : ℕ ≃ ℕ+ :=
    { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun k ↦ (k : ℕ) - 1
      left_inv := fun n ↦ by simp
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.pos) }
  have hterm : ∀ k : ℕ+, planckDist 0 β z (c * h / L * (k : ℝ)) = z * r ^ (k : ℕ) := fun k ↦ by
    rw [planckDist_zero_left]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [t]
    ring
  have hpnat_sum : (∑' k : ℕ+, planckDist 0 β z (c * h / L * (k : ℝ))) = z * (r / (1 - r)) := by
    simp_rw [hterm]
    rw [← e_pnat.tsum_eq, tsum_mul_left]
    have hpow : (∑' n : ℕ, r ^ (e_pnat n : ℕ)) = r / (1 - r) := by
      have hcongr : (fun n : ℕ ↦ r ^ (e_pnat n : ℕ)) = fun n : ℕ ↦ r * r ^ n := funext fun n ↦ by
        change r ^ (n + 1) = r * r ^ n
        rw [pow_succ']
      rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
    rw [hpow]
  rw [hpnat_sum, mul_zero, sub_zero, div_one]
  have hne_exp : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht).ne'
  have hr_eq : r = (Real.exp t)⁻¹ := Real.exp_neg t
  have harg : c * h * β / L = t := rfl
  rw [hr_eq, harg]
  field_simp [hne_exp, (Real.exp_pos t).ne']
  ring

/-- Convergent Bernoulli power series `\eqref{anzze}` (`L817–820`) for massless $d = 1, q = 0$
when `0 < β < 2 * π * L / (c * h)`. -/
theorem torusMasslessNumber_one_zero_hasSum_bernoulli {h c L β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) (hz : 0 < z)
    (hβ0 : 0 < β) (hβ_lt : β < 2 * Real.pi * L / (c * h)) :
    HasSum
      (fun n : ℕ ↦
        2 * z * h * (c * h / L) ^ (2 * (n + 1) - 1) *
            (_root_.bernoulli (2 * (n + 1)) : ℝ) / (((2 * (n + 1)).factorial : ℝ)) *
          β ^ (2 * (n + 1) - 1))
      (torusMasslessNumber 1 h c L 0 β z - 2 * z * L / (c * β)) := by
  let t : ℝ := c * h * β / L
  have ht0 : 0 < t := by positivity
  have ht_lt : t < 2 * Real.pi := by
    dsimp only [t]
    rw [div_lt_iff₀ hL]
    have h1 := (lt_div_iff₀ (mul_pos hc hh)).mp hβ_lt
    linarith
  have hnorm_t : ‖(t : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, abs_of_pos ht0] using ht_lt
  have hC := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (0 : ℂ) hnorm_t
  let g : ℕ → ℝ := fun k ↦ (_root_.bernoulli k : ℝ) * t ^ k / (k.factorial : ℝ)
  have hker_re : (Bernoulli.bernoulliGenKernel (0 : ℂ) (t : ℂ)).re = t / (Real.exp t - 1) := by
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero (0 : ℂ) ht_ne, zero_mul, Complex.exp_zero, mul_one]
    have hcast : ((t / (Real.exp t - 1) : ℝ) : ℂ) = (t : ℂ) / (Complex.exp (t : ℂ) - 1) := by
      push_cast; rfl
    rw [← hcast, Complex.ofReal_re]
  have haeval_zero : ∀ k : ℕ,
      Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) =
        ((_root_.bernoulli k : ℚ) : ℂ) := fun k ↦ by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero]
    rfl
  have hR : HasSum g (t / (Real.exp t - 1)) := by
    have hre := Complex.reCLM.hasSum hC
    simp only [Complex.reCLM_apply] at hre
    rw [hker_re] at hre
    refine hre.congr_fun fun k ↦ ?_
    dsimp only [g]
    rw [haeval_zero k]
    have hcast : (((_root_.bernoulli k : ℝ) * t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) =
        ((_root_.bernoulli k : ℚ) : ℂ) * (t : ℂ) ^ k / (k.factorial : ℂ) := by
      push_cast; rfl
    rw [← hcast, Complex.ofReal_re]
  have hS_norm : Summable fun k : ℕ ↦ ‖g k‖ := by
    have hnormC := (Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial
      (0 : ℂ) hnorm_t)
    refine hnormC.congr fun k ↦ ?_
    rw [haeval_zero k]
    have hcast : (((_root_.bernoulli k : ℝ) * t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) =
        ((_root_.bernoulli k : ℚ) : ℂ) * (t : ℂ) ^ k / (k.factorial : ℂ) := by
      push_cast; rfl
    rw [← hcast, Complex.norm_real]
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = -t / 2 := by simp [g]; ring
  have hshift_norm2 : Summable fun n : ℕ ↦ ‖g (n + 2)‖ :=
    (summable_nat_add_iff 2).mpr hS_norm
  have hR_shift : HasSum (fun n : ℕ ↦ g (n + 2)) (t / (Real.exp t - 1) - (1 - t / 2)) := by
    have hlim := (hasSum_iff_tendsto_nat_of_summable_norm hS_norm).mp hR
    rw [hasSum_iff_tendsto_nat_of_summable_norm hshift_norm2]
    have hshift_eq : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, g (k + 2)) = (∑ k ∈ Finset.range (N + 2), g k) - (1 - t / 2) :=
      fun N ↦ by
        rw [show N + 2 = 2 + N by omega, Finset.sum_range_add]
        have h01 : ∑ k ∈ Finset.range 2, g k = g 0 + g 1 := by
          simp [Finset.sum_range_succ]
        rw [h01, hg0, hg1]
        have hcomm : (∑ x ∈ Finset.range N, g (2 + x)) = ∑ k ∈ Finset.range N, g (k + 2) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 2 k]
        rw [hcomm]
        ring
    simp_rw [hshift_eq]
    exact (hlim.comp (tendsto_add_atTop_nat 2)).sub_const _
  have h_odd_zero : ∀ m : ℕ, g (2 * m + 3) = 0 := fun m ↦ by
    dsimp only [g]
    rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega,
      bernoulli_eq_zero_of_odd (odd_two_mul_add_one (m + 1)) (by omega)]
    simp
  have hR_even : HasSum (fun n : ℕ ↦ g (2 * (n + 1))) (t / (Real.exp t - 1) - (1 - t / 2)) := by
    have hshift_norm : Summable fun n : ℕ ↦ ‖g (2 * (n + 1))‖ := by
      have h : Summable ((fun n : ℕ ↦ ‖g (n + 2)‖) ∘ fun n : ℕ ↦ 2 * n) :=
        hshift_norm2.comp_injective (fun a b (hab : 2 * a = 2 * b) ↦ by omega)
      refine h.congr fun n ↦ ?_
      rw [Function.comp_apply, show 2 * n + 2 = 2 * (n + 1) by omega]
    rw [hasSum_iff_tendsto_nat_of_summable_norm hshift_norm]
    have hsum_even : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, g (2 * (n + 1))) = ∑ k ∈ Finset.range (2 * N), g (k + 2) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ,
            show 2 * N + 2 = 2 * (N + 1) by omega, show 2 * N + 1 + 2 = 2 * N + 3 by omega,
            h_odd_zero N, add_zero]
    simp_rw [hsum_even]
    have hshift_lim := (hasSum_iff_tendsto_nat_of_summable_norm hshift_norm2).mp hR_shift
    have h2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    exact hshift_lim.comp h2
  have hscaled := hR_even.mul_left (2 * z * h / t)
  have hsum_eq :
      2 * z * h / t * (t / (Real.exp t - 1) - (1 - t / 2)) =
        torusMasslessNumber 1 h c L 0 β z - 2 * z * L / (c * β) := by
    rw [torusMasslessNumber_one_zero_eq hh hc hL hβ0 hz]
    have hne : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht0).ne'
    have harg : c * h * β / L = t := rfl
    have h2 : 2 * z * L / (c * β) = 2 * z * h / t := by
      dsimp only [t]
      field_simp [hh.ne', hc.ne', hL.ne', hβ0.ne']
    rw [harg, h2]
    field_simp [ht0.ne', hne]
    ring
  rw [hsum_eq] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  have hexp_n : t ^ (2 * (n + 1)) = t * t ^ (2 * (n + 1) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  dsimp only [g]
  rw [hexp_n]
  have ht_pow :
      t ^ (2 * (n + 1) - 1) = (c * h / L) ^ (2 * (n + 1) - 1) * β ^ (2 * (n + 1) - 1) := by
    dsimp only [t]
    rw [← mul_pow]
    congr 1; ring
  rw [ht_pow]
  field_simp [ht0.ne']

/-! ### 3. Reusable Euler–Maclaurin Asymptotics and Proposition `\ref{mls}` -/

/-- General Planck/Fermi-Dirac-type moment kernel `x ^ k * (z⁻¹ * exp (a * x) - q)⁻¹`. -/
def genPlanckKernel (a q z : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x ^ k * (z⁻¹ * Real.exp (a * x) - q)⁻¹

theorem genPlanckKernel_def (a q z : ℝ) (k : ℕ) (x : ℝ) :
    genPlanckKernel a q z k x = x ^ k * (z⁻¹ * Real.exp (a * x) - q)⁻¹ := (rfl)

theorem genPlanckKernel_zero (a q z : ℝ) :
    genPlanckKernel a q z 0 = fun x : ℝ ↦ (z⁻¹ * Real.exp (a * x) - q)⁻¹ := by
  ext x
  simp [genPlanckKernel]

private lemma psi_denom_pos {a q z : ℝ} (hq : q ≤ 0) (hz : 0 < z) (x : ℝ) :
    0 < z⁻¹ * Real.exp (a * x) - q := by
  have h1 : 0 < z⁻¹ * Real.exp (a * x) := mul_pos (inv_pos.mpr hz) (Real.exp_pos _)
  linarith

private lemma contDiff_psi {a q z : ℝ} (hq : q ≤ 0) (hz : 0 < z) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (z⁻¹ * Real.exp (a * x) - q)⁻¹) := by
  have hnum : ContDiff ℝ ∞ (fun x : ℝ ↦ z⁻¹ * Real.exp (a * x) - q) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).sub
      contDiff_const
  exact hnum.inv fun x ↦ (psi_denom_pos hq hz x).ne'

theorem contDiff_genPlanckKernel {a q z : ℝ} (hq : q ≤ 0) (hz : 0 < z) (k : ℕ) :
    ContDiff ℝ ∞ (genPlanckKernel a q z k) := by
  change ContDiff ℝ ∞ ((fun x : ℝ ↦ x ^ k) * fun x : ℝ ↦ (z⁻¹ * Real.exp (a * x) - q)⁻¹)
  exact (contDiff_id.pow k).mul (contDiff_psi hq hz)

private lemma hasDerivAt_psi {a q z : ℝ} (hq : q ≤ 0) (hz : 0 < z) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (z⁻¹ * Real.exp (a * t) - q)⁻¹)
      ((z⁻¹ * Real.exp (a * x) - q)⁻¹ * (-a - a * q * (z⁻¹ * Real.exp (a * x) - q)⁻¹)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hg : HasDerivAt (fun t : ℝ ↦ z⁻¹ * Real.exp (a * t) - q)
      (z⁻¹ * (Real.exp (a * x) * a)) x :=
    (((Real.hasDerivAt_exp (a * x)).comp x hlin).const_mul z⁻¹).sub_const q
  have hne : z⁻¹ * Real.exp (a * x) - q ≠ 0 := (psi_denom_pos hq hz x).ne'
  refine (hg.inv hne).congr_deriv ?_
  let d : ℝ := z⁻¹ * Real.exp (a * x) - q
  have hd : d ≠ 0 := hne
  have hu : z⁻¹ * Real.exp (a * x) = d + q := by dsimp only [d]; ring
  change -(z⁻¹ * (Real.exp (a * x) * a)) / d ^ 2 = d⁻¹ * (-a - a * q * d⁻¹)
  rw [show -(z⁻¹ * (Real.exp (a * x) * a)) = -((z⁻¹ * Real.exp (a * x)) * a) by ring, hu]
  field_simp [hd]
  ring

private lemma exists_poly_iteratedDeriv_psi {a q z : ℝ} (hq : q ≤ 0) (hz : 0 < z) (n : ℕ) :
    ∃ Q : Polynomial ℝ, ∀ x : ℝ,
      iteratedDeriv n (fun t : ℝ ↦ (z⁻¹ * Real.exp (a * t) - q)⁻¹) x =
        (z⁻¹ * Real.exp (a * x) - q)⁻¹ * Q.eval ((z⁻¹ * Real.exp (a * x) - q)⁻¹) := by
  let ψ : ℝ → ℝ := fun t ↦ (z⁻¹ * Real.exp (a * t) - q)⁻¹
  induction n with
  | zero => exact ⟨Polynomial.C 1, fun x ↦ by simp⟩
  | succ n ih =>
      obtain ⟨Q, hQ⟩ := ih
      let R : Polynomial ℝ :=
        (Polynomial.C (-a) - Polynomial.C (a * q) * Polynomial.X) *
          (Q + Polynomial.X * Q.derivative)
      refine ⟨R, fun x ↦ ?_⟩
      rw [iteratedDeriv_succ]
      have hfun_eq : iteratedDeriv n ψ = fun t ↦ ψ t * Q.eval (ψ t) := funext hQ
      rw [hfun_eq]
      have hdψ := hasDerivAt_psi (a := a) hq hz x
      have hdQ : HasDerivAt (fun t ↦ Q.eval (ψ t))
          (Q.derivative.eval (ψ x) * (ψ x * (-a - a * q * ψ x))) x :=
        (Q.hasDerivAt (ψ x)).comp x hdψ
      have hprod := hdψ.mul hdQ
      change deriv ((fun t ↦ ψ t) * fun t ↦ Q.eval (ψ t)) x = _
      rw [hprod.deriv]
      dsimp only [R, ψ]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
      ring

private lemma exists_exp_bound_iteratedDeriv_psi {a q z : ℝ} (ha : 0 < a) (hq : q ≤ 0)
    (hz : 0 < z) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ),
      |iteratedDeriv n (fun t : ℝ ↦ (z⁻¹ * Real.exp (a * t) - q)⁻¹) x| ≤ C * Real.exp (-a * x) := by
  obtain ⟨Q, hQ⟩ := exists_poly_iteratedDeriv_psi (a := a) hq hz n
  let C_Q : ℝ := ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * z ^ i
  have hC_Q : 0 ≤ C_Q := Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hz.le i)
  refine ⟨z * C_Q, mul_nonneg hz.le hC_Q, fun x hx ↦ ?_⟩
  rw [hQ x, abs_mul]
  let ψx : ℝ := (z⁻¹ * Real.exp (a * x) - q)⁻¹
  have hden : z⁻¹ * Real.exp (a * x) ≤ z⁻¹ * Real.exp (a * x) - q := by linarith
  have hψ_pos : 0 < ψx := inv_pos.mpr (psi_denom_pos hq hz x)
  have hψ_exp : ψx ≤ z * Real.exp (-a * x) := by
    have h1 := inv_anti₀ (mul_pos (inv_pos.mpr hz) (Real.exp_pos _)) hden
    refine h1.trans_eq ?_
    rw [mul_inv, inv_inv, neg_mul, Real.exp_neg]
  have hψ_z : ψx ≤ z := hψ_exp.trans (mul_le_of_le_one_right hz.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx)))
  have hQ_bd : |Q.eval ψx| ≤ C_Q := by
    rw [Q.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_pow, abs_of_pos hψ_pos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hψ_pos.le hψ_z i) (abs_nonneg _)
  rw [abs_of_pos hψ_pos]
  calc
    ψx * |Q.eval ψx| ≤ (z * Real.exp (-a * x)) * C_Q :=
        mul_le_mul hψ_exp hQ_bd (abs_nonneg _) (by positivity)
    _ = (z * C_Q) * Real.exp (-a * x) := by ring

private lemma exists_poly_bound_iteratedDeriv_pow (j m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ), |iteratedDeriv j (fun t : ℝ ↦ t ^ m) x| ≤ C * (1 + x) ^ m := by
  induction j generalizing m with
  | zero =>
      refine ⟨1, zero_le_one, fun x hx ↦ ?_⟩
      simp only [iteratedDeriv_zero, one_mul, abs_pow, abs_of_nonneg hx]
      exact pow_le_pow_left₀ hx (by linarith) m
  | succ j ih =>
      rcases m with _ | m
      · refine ⟨0, le_rfl, fun x _ ↦ ?_⟩
        have hc : (fun t : ℝ ↦ t ^ 0) = fun _ ↦ (1 : ℝ) := by ext; simp
        have h0 : ∀ n (y : ℝ), iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) y = 0 := by
          intro n
          induction n with
          | zero => intro y; simp
          | succ k ihk => intro y; rw [iteratedDeriv_succ', deriv_const']; exact ihk y
        rw [hc, iteratedDeriv_succ', deriv_const', h0 j x]
        simp
      · obtain ⟨C, hC0, hC⟩ := ih m
        refine ⟨((m + 1 : ℕ) : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC0, fun x hx ↦ ?_⟩
        have hd_eq : deriv (fun t : ℝ ↦ t ^ (m + 1)) = fun t ↦ ((m + 1 : ℕ) : ℝ) * t ^ m := by
          ext t
          simp [Nat.cast_add, Nat.cast_one]
        rw [iteratedDeriv_succ', hd_eq, iteratedDeriv_const_mul_field, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (m + 1))]
        have h1x : 1 ≤ 1 + x := by linarith
        have hpow : (1 + x) ^ m ≤ (1 + x) ^ (m + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (pow_nonneg (by linarith) m) h1x
        calc
          ((m + 1 : ℕ) : ℝ) * |iteratedDeriv j (fun t : ℝ ↦ t ^ m) x|
              ≤ ((m + 1 : ℕ) : ℝ) * (C * (1 + x) ^ m) :=
                mul_le_mul_of_nonneg_left (hC x hx) (Nat.cast_nonneg _)
          _ = (((m + 1 : ℕ) : ℝ) * C) * (1 + x) ^ m := by rw [← mul_assoc]
          _ ≤ ((m + 1 : ℕ) : ℝ) * C * (1 + x) ^ (m + 1) :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) hC0)

private lemma exists_bound_iteratedDeriv_genPlanckKernel {a q z : ℝ} (ha : 0 < a) (hq : q ≤ 0)
    (hz : 0 < z) (k m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ),
      |iteratedDeriv m (genPlanckKernel a q z k) x| ≤ C * (1 + x) ^ k * Real.exp (-a * x) := by
  have hpow_bd : ∀ j : ℕ, ∃ C₁ ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ),
      |iteratedDeriv j (fun t : ℝ ↦ t ^ k) x| ≤ C₁ * (1 + x) ^ k :=
    fun j ↦ exists_poly_bound_iteratedDeriv_pow j k
  have hpsi_bd : ∀ j : ℕ, ∃ C₂ ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ),
      |iteratedDeriv j (fun t : ℝ ↦ (z⁻¹ * Real.exp (a * t) - q)⁻¹) x| ≤ C₂ * Real.exp (-a * x) :=
    fun j ↦ exists_exp_bound_iteratedDeriv_psi ha hq hz j
  choose C₁ hC₁_nn hC₁ using hpow_bd
  choose C₂ hC₂_nn hC₂ using hpsi_bd
  let C_tot : ℝ := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * C₁ j * C₂ (m - j)
  have hC_tot : 0 ≤ C_tot := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC₁_nn j)) (hC₂_nn (m - j))
  refine ⟨C_tot, hC_tot, fun x hx ↦ ?_⟩
  have hmul := iteratedDeriv_mul
    (f := fun t : ℝ ↦ t ^ k)
    (g := fun t : ℝ ↦ (z⁻¹ * Real.exp (a * t) - q)⁻¹)
    ((contDiff_id.pow k).contDiffAt.of_le (mod_cast le_top))
    ((contDiff_psi (a := a) hq hz).contDiffAt.of_le (mod_cast le_top)) (n := m) (x := x)
  have hfn_eq : (fun t : ℝ ↦ t ^ k) * (fun t : ℝ ↦ (z⁻¹ * Real.exp (a * t) - q)⁻¹) =
      genPlanckKernel a q z k := rfl
  rw [hfn_eq] at hmul
  rw [hmul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ j ∈ Finset.range (m + 1),
        |(m.choose j : ℝ) * iteratedDeriv j (fun t : ℝ ↦ t ^ k) x *
          iteratedDeriv (m - j) (fun t : ℝ ↦ (z⁻¹ * Real.exp (a * t) - q)⁻¹) x|
        ≤ ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (C₁ j * (1 + x) ^ k) * (C₂ (m - j) * Real.exp (-a * x)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hC₁ j x hx) (Nat.cast_nonneg _))
            (hC₂ (m - j) x hx) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (hC₁_nn j) (pow_nonneg (by linarith) k)))
    _ = C_tot * (1 + x) ^ k * Real.exp (-a * x) := by
          dsimp only [C_tot]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrableOn_one_add_pow_mul_exp_Ioi {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ k * Real.exp (-a * x)) (Set.Ioi 0) := by
  have hsum_nat : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦
      ∑ j ∈ Finset.range n, (k.choose j : ℝ) * (x ^ j * Real.exp (-a * x))) (Set.Ioi 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      have h1 : IntegrableOn
          (fun x : ℝ ↦ (k.choose n : ℝ) * (x ^ n * Real.exp (-(a * x)))) (Set.Ioi 0) :=
        Integrable.const_mul (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n ha) (k.choose n : ℝ)
      have hterm : IntegrableOn
          (fun x : ℝ ↦ (k.choose n : ℝ) * (x ^ n * Real.exp (-a * x))) (Set.Ioi 0) :=
        h1.congr_fun (fun x _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi
      exact ih.add hterm
  refine (hsum_nat (k + 1)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  rw [add_comm 1 x, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one]
  ring

theorem genPlanckKernel_integrableOn_Ioi {a q z : ℝ} (ha : 0 < a) (hq : q ≤ 0)
    (hz : 0 < z) (k : ℕ) :
    IntegrableOn (genPlanckKernel a q z k) (Set.Ioi 0) := by
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedDeriv_genPlanckKernel ha hq hz k 0
  have hcont := (contDiff_genPlanckKernel (a := a) hq hz k).continuous
  refine ((integrableOn_one_add_pow_mul_exp_Ioi ha k).const_mul C).mono'
    (hcont.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  simpa only [iteratedDeriv_zero, Real.norm_eq_abs, ← mul_assoc] using hC x hx.le

private lemma abs_iteratedDeriv_genPlanckKernel_integrableOn_Ioi {a q z : ℝ} (ha : 0 < a)
    (hq : q ≤ 0) (hz : 0 < z) (k m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ |iteratedDeriv m (genPlanckKernel a q z k) x|) (Set.Ioi 0) := by
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedDeriv_genPlanckKernel ha hq hz k m
  have hcont : Continuous fun x : ℝ ↦ |iteratedDeriv m (genPlanckKernel a q z k) x| :=
    ((contDiff_genPlanckKernel (a := a) hq hz k).continuous_iteratedDeriv m (mod_cast le_top)).abs
  refine ((integrableOn_one_add_pow_mul_exp_Ioi ha k).const_mul C).mono'
    (hcont.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  simpa only [Real.norm_eq_abs, abs_abs] using (hC x hx.le).trans_eq (by ring)

private lemma tendsto_iteratedDeriv_genPlanckKernel_atTop {a q z : ℝ} (ha : 0 < a) (hq : q ≤ 0)
    (hz : 0 < z) (k r : ℕ) :
    Tendsto (fun x : ℝ ↦ iteratedDeriv r (genPlanckKernel a q z k) x) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedDeriv_genPlanckKernel ha hq hz k r
  have ha2 : 0 < a / 2 := half_pos ha
  have hpoly_exp : ∃ D ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ),
      (1 + x) ^ k * Real.exp (-(a / 2) * x) ≤ D := by
    let M : ℝ := (k.factorial : ℝ) / (a / 2) ^ k
    refine ⟨Real.exp (a / 2) * M, mul_nonneg (Real.exp_pos _).le (by positivity), fun x hx ↦ ?_⟩
    have hpow : (a / 2 * (1 + x)) ^ k / (k.factorial : ℝ) ≤ Real.exp (a / 2 * (1 + x)) :=
      Real.pow_div_factorial_le_exp _ (by positivity) k
    have h1 : (1 + x) ^ k * Real.exp (-(a / 2) * (1 + x)) ≤ M := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h2 := (div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp hpow
      rw [mul_pow] at h2
      calc
        (1 + x) ^ k = (a / 2) ^ k * (1 + x) ^ k / (a / 2) ^ k := by
            field_simp [ha2.ne']
        _ ≤ (Real.exp (a / 2 * (1 + x)) * (k.factorial : ℝ)) / (a / 2) ^ k :=
            div_le_div_of_nonneg_right h2 (pow_pos ha2 k).le
        _ = M * Real.exp (a / 2 * (1 + x)) := by dsimp only [M]; ring
    calc
      (1 + x) ^ k * Real.exp (-(a / 2) * x)
          = Real.exp (a / 2) * ((1 + x) ^ k * Real.exp (-(a / 2) * (1 + x))) := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2; ring
      _ ≤ Real.exp (a / 2) * M := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  obtain ⟨D, hD0, hD⟩ := hpoly_exp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun x : ℝ ↦ (C * D) * Real.exp (-(a / 2) * x))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs]
    calc
      |iteratedDeriv r (genPlanckKernel a q z k) x|
          ≤ C * (1 + x) ^ k * Real.exp (-a * x) := hC x hx
      _ = C * ((1 + x) ^ k * Real.exp (-(a / 2) * x)) * Real.exp (-(a / 2) * x) := by
          rw [show -a * x = -(a / 2) * x + -(a / 2) * x by ring, Real.exp_add]
          ring
      _ ≤ (C * D) * Real.exp (-(a / 2) * x) := by
          have hCD : C * ((1 + x) ^ k * Real.exp (-(a / 2) * x)) ≤ C * D :=
            mul_le_mul_of_nonneg_left (hD x hx) (by
              have := (abs_nonneg (iteratedDeriv r (genPlanckKernel a q z k) 0)).trans (hC 0 le_rfl)
              simpa using this)
          exact mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le
  · have hlim_exp : Tendsto (fun x : ℝ ↦ Real.exp (-(a / 2) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos ha2) tendsto_id)
    simpa only [mul_zero] using hlim_exp.const_mul (C * D)

private lemma summable_genPlanckKernel_pnat {a q z : ℝ} (ha : 0 < a) (hq : q ≤ 0)
    (hz : 0 < z) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    Summable fun n : ℕ+ ↦ genPlanckKernel a q z k (β * (n : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedDeriv_genPlanckKernel ha hq hz k 0
  have ha2 : 0 < a / 2 := half_pos ha
  have hpoly_exp : ∃ D ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ),
      (1 + x) ^ k * Real.exp (-(a / 2) * x) ≤ D := by
    let M : ℝ := (k.factorial : ℝ) / (a / 2) ^ k
    refine ⟨Real.exp (a / 2) * M, mul_nonneg (Real.exp_pos _).le (by positivity), fun x _ ↦ ?_⟩
    have hpow : (a / 2 * (1 + x)) ^ k / (k.factorial : ℝ) ≤ Real.exp (a / 2 * (1 + x)) :=
      Real.pow_div_factorial_le_exp _ (by positivity) k
    have h1 : (1 + x) ^ k * Real.exp (-(a / 2) * (1 + x)) ≤ M := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h2 := (div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp hpow
      rw [mul_pow] at h2
      calc
        (1 + x) ^ k = (a / 2) ^ k * (1 + x) ^ k / (a / 2) ^ k := by
            field_simp [ha2.ne']
        _ ≤ (Real.exp (a / 2 * (1 + x)) * (k.factorial : ℝ)) / (a / 2) ^ k :=
            div_le_div_of_nonneg_right h2 (pow_pos ha2 k).le
        _ = M * Real.exp (a / 2 * (1 + x)) := by dsimp only [M]; ring
    calc
      (1 + x) ^ k * Real.exp (-(a / 2) * x)
          = Real.exp (a / 2) * ((1 + x) ^ k * Real.exp (-(a / 2) * (1 + x))) := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2; ring
      _ ≤ Real.exp (a / 2) * M := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  obtain ⟨D, _, hD⟩ := hpoly_exp
  have hr1 : Real.exp (-(a / 2) * β) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha2) hβ)
  have hgeo_nat : Summable fun n : ℕ ↦ (Real.exp (-(a / 2) * β)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hr1
  have hgeo_pnat : Summable fun n : ℕ+ ↦ (C * D) * Real.exp (-(a / 2) * (β * (n : ℝ))) := by
    refine ((hgeo_nat.comp_injective PNat.coe_injective).congr fun n ↦ ?_).mul_left (C * D)
    rw [Function.comp_apply, ← Real.exp_nat_mul]
    congr 1; ring
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeo_pnat
  · dsimp only [genPlanckKernel]
    exact mul_nonneg (pow_nonneg (mul_nonneg hβ.le (Nat.cast_nonneg _)) k)
      (inv_pos.mpr (psi_denom_pos hq hz _)).le
  · have hnn := hC (β * (n : ℝ)) (mul_nonneg hβ.le (Nat.cast_nonneg _))
    rw [iteratedDeriv_zero] at hnn
    refine (le_abs_self _).trans (hnn.trans ?_)
    have hD_n := hD (β * (n : ℝ)) (mul_nonneg hβ.le (Nat.cast_nonneg _))
    have hC0 : 0 ≤ C := by
      have := (abs_nonneg (genPlanckKernel a q z k 0)).trans (by simpa using hC 0 le_rfl)
      exact this
    have hexp_split :
        Real.exp (-a * (β * (n : ℝ))) =
          Real.exp (-(a / 2) * (β * (n : ℝ))) * Real.exp (-(a / 2) * (β * (n : ℝ))) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc
      C * (1 + β * (n : ℝ)) ^ k * Real.exp (-a * (β * (n : ℝ)))
          = C * ((1 + β * (n : ℝ)) ^ k * Real.exp (-(a / 2) * (β * (n : ℝ)))) *
              Real.exp (-(a / 2) * (β * (n : ℝ))) := by
              rw [hexp_split]; ring
      _ ≤ (C * D) * Real.exp (-(a / 2) * (β * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_n hC0) (Real.exp_pos _).le

private lemma genPlanckKernel_eulerMaclaurin_finite_bound {a q z : ℝ} (ha : 0 < a) (hq : q ≤ 0)
    (hz : 0 < z) (k N : ℕ) {β : ℝ} (hβ : 0 < β) :
    |(∑' n : ℕ+, genPlanckKernel a q z k (β * (n : ℝ))) -
        ((∫ y in Set.Ioi (0 : ℝ), genPlanckKernel a q z k y) / β +
          ∑ n ∈ Finset.range (N + 2),
            (riemannZeta (-(n : ℂ))).re * iteratedDeriv n (genPlanckKernel a q z k) 0 /
              (n.factorial : ℝ) * β ^ n)| ≤
      (Asymptotics.bernoulliPolyBound (N + 2) / ((N + 2).factorial : ℝ) *
        ∫ y in Set.Ioi (0 : ℝ), |iteratedDeriv (N + 2) (genPlanckKernel a q z k) y|) *
        β ^ (N + 1) := by
  let f : ℝ → ℝ := genPlanckKernel a q z k
  let m : ℕ := N + 2
  let M_int : ℝ := ∫ y in Set.Ioi (0 : ℝ), |iteratedDeriv m f y|
  let C_tot : ℝ := Asymptotics.bernoulliPolyBound m / (m.factorial : ℝ) * M_int
  have hf_cd : ContDiff ℝ ∞ f := contDiff_genPlanckKernel hq hz k
  have hf_m : ContDiff ℝ m f := hf_cd.of_le (mod_cast le_top)
  let g : ℝ → ℝ := fun x ↦ f (β * x)
  have hg_m : ContDiff ℝ m g := hf_m.comp (contDiff_const.mul contDiff_id)
  have hderiv_g : ∀ r ≤ m, ∀ x : ℝ,
      iteratedDeriv r g x = β ^ r * iteratedDeriv r f (β * x) := fun r _ x ↦ by
    have h := iteratedDeriv_comp_const_mul (n := r) (hf_cd.of_le (mod_cast le_top)) β
    exact congrFun h x
  have hzeta_coeff : ∀ r ∈ Finset.Icc 2 m,
      -((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) =
        (riemannZeta (-((r - 1 : ℕ) : ℂ))).re / (((r - 1).factorial : ℝ)) := fun r hr ↦ by
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel, riemannZeta_neg_nat_re n, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    push_cast
    ring
  have hzeta_zero : -(1 / 2 : ℝ) = (riemannZeta (-(0 : ℂ))).re / ((0).factorial : ℝ) := by
    rw [show -(0 : ℂ) = -((0 : ℕ) : ℂ) by simp, riemannZeta_neg_nat_re 0]
    simp [_root_.bernoulli_one]
    norm_num
  have hK_bd : ∀ K : ℕ,
      |(∑ n ∈ Finset.Icc 1 K, g n) -
        ((∫ x in (0 : ℝ)..(K : ℝ), g x) + (g K - f 0) / 2 +
          ∑ r ∈ Finset.Icc 2 m,
            ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
              (β ^ (r - 1) * iteratedDeriv (r - 1) f (β * K) -
                β ^ (r - 1) * iteratedDeriv (r - 1) f 0))| ≤
        C_tot * β ^ (N + 1) := fun K ↦ by
    have hEM := Asymptotics.sum_Ioc_euler_maclaurin_iteratedDeriv (f := g) (m := m)
      (a := 0) (b := (K : ℤ)) (by omega) (by exact_mod_cast Nat.zero_le K) hg_m
    have hsum_Icc : ∑ n ∈ Finset.Ioc (0 : ℤ) (K : ℤ), g (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 K, g (n : ℝ) := by
      refine Finset.sum_nbij' Int.toNat (fun n : ℕ ↦ (n : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Ioc] at hn
        rw [Finset.mem_Icc]
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ioc]
        omega
      · intro n hn
        rw [Finset.mem_Ioc] at hn
        exact Int.toNat_of_nonneg (by omega)
      · intro k _; simp
      · intro n hn
        rw [Finset.mem_Ioc] at hn
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hsum_Icc] at hEM
    simp only [Int.cast_zero, Int.cast_natCast] at hEM
    have hder_eq : ∀ r ∈ Finset.Icc 2 m,
        iteratedDeriv (r - 1) g K - iteratedDeriv (r - 1) g 0 =
          β ^ (r - 1) * iteratedDeriv (r - 1) f (β * K) -
            β ^ (r - 1) * iteratedDeriv (r - 1) f 0 := fun r hr ↦ by
      have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
      rw [hderiv_g (r - 1) (by omega) K, hderiv_g (r - 1) (by omega) 0, mul_zero]
    have hsum_der :
        (∑ r ∈ Finset.Icc 2 m,
            ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
              (iteratedDeriv (r - 1) g K - iteratedDeriv (r - 1) g 0)) =
          ∑ r ∈ Finset.Icc 2 m,
            ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
              (β ^ (r - 1) * iteratedDeriv (r - 1) f (β * K) -
                β ^ (r - 1) * iteratedDeriv (r - 1) f 0) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [hder_eq r hr]
    rw [hsum_der] at hEM
    have hg0_eq : g 0 = f 0 := by simp [g]
    rw [hg0_eq] at hEM
    have hdiff_rem :
        (∑ n ∈ Finset.Icc 1 K, g n) -
          ((∫ x in (0 : ℝ)..(K : ℝ), g x) + (g K - f 0) / 2 +
            ∑ r ∈ Finset.Icc 2 m,
              ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
                (β ^ (r - 1) * iteratedDeriv (r - 1) f (β * K) -
                  β ^ (r - 1) * iteratedDeriv (r - 1) f 0)) =
          ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            ∫ x in (0 : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m g x := by
      linarith
    rw [hdiff_rem, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.mpr m.factorial_pos)]
    have hint_abs : IntervalIntegrable (fun x ↦ |iteratedDeriv m g x|) volume 0 (K : ℝ) :=
      (hg_m.continuous_iteratedDeriv m le_rfl).abs.intervalIntegrable 0 (K : ℝ)
    have hint_g : IntervalIntegrable
        (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m g x) volume 0 (K : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg K)]
      have hint_abs_on : IntegrableOn
          (fun x ↦ Asymptotics.bernoulliPolyBound m * |iteratedDeriv m g x|) (Set.Ioc 0 K) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg K)).mp hint_abs).const_mul
          (Asymptotics.bernoulliPolyBound m)
      have haesm : AEStronglyMeasurable
          (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m g x)
          (volume.restrict (Set.Ioc 0 K)) :=
        ((Asymptotics.measurable_periodicBernoulli m).aestronglyMeasurable.mul
          (hg_m.continuous_iteratedDeriv m le_rfl).aestronglyMeasurable).restrict
      refine hint_abs_on.mono' haesm ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound m x) (abs_nonneg _)
    have h_abs_int :
        |∫ x in (0 : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m g x| ≤
          Asymptotics.bernoulliPolyBound m * ∫ x in (0 : ℝ)..(K : ℝ), |iteratedDeriv m g x| := by
      refine (intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg K)).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (Nat.cast_nonneg K) hint_g.abs
        (hint_abs.const_mul _) fun x _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound m x) (abs_nonneg _)
    have h_scale_int :
        (∫ x in (0 : ℝ)..(K : ℝ), |iteratedDeriv m g x|) ≤ β ^ (m - 1) * M_int := by
      have hcongr_g :
          (∫ x in (0 : ℝ)..(K : ℝ), |iteratedDeriv m g x|) =
            β ^ m * ∫ x in (0 : ℝ)..(K : ℝ), |iteratedDeriv m f (β * x)| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [hderiv_g m le_rfl x, abs_mul, abs_of_nonneg (pow_nonneg hβ.le m)]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun y : ℝ ↦ |iteratedDeriv m f y|) (a := 0) (b := (K : ℝ)) hβ.ne'
      simp only [mul_zero, smul_eq_mul] at hcomp
      have hsub_le : (∫ y in (0 : ℝ)..(β * K), |iteratedDeriv m f y|) ≤ M_int := by
        have hint_Ioi := abs_iteratedDeriv_genPlanckKernel_integrableOn_Ioi ha hq hz k m
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set hint_Ioi
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Ioc_subset_Ioi_self.eventuallySubset)
      have heq_sub :
          β * ∫ x in (0 : ℝ)..(K : ℝ), |iteratedDeriv m f (β * x)| =
            ∫ y in (0 : ℝ)..(β * K), |iteratedDeriv m f y| := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
      have hrew_m : β ^ m * β⁻¹ = β ^ (N + 1) := by
        rw [show m = (N + 1) + 1 from rfl, pow_succ]
        field_simp [hβ.ne']
      calc
        (∫ x in (0 : ℝ)..(K : ℝ), |iteratedDeriv m g x|)
            = β ^ m * ∫ x in (0 : ℝ)..(K : ℝ), |iteratedDeriv m f (β * x)| := hcongr_g
        _ = (β ^ m * β⁻¹) * (β * ∫ x in (0 : ℝ)..(K : ℝ), |iteratedDeriv m f (β * x)|) := by
              field_simp [hβ.ne']
        _ = β ^ (N + 1) * ∫ y in (0 : ℝ)..(β * K), |iteratedDeriv m f y| := by
              rw [hrew_m, heq_sub]
        _ ≤ β ^ (N + 1) * M_int := mul_le_mul_of_nonneg_left hsub_le (pow_nonneg hβ.le _)
        _ = β ^ (m - 1) * M_int := by rw [show m - 1 = N + 1 by dsimp only [m]; omega]
    calc
      1 / (m.factorial : ℝ) *
          |∫ x in (0 : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m g x|
          ≤ 1 / (m.factorial : ℝ) *
              (Asymptotics.bernoulliPolyBound m * (β ^ (N + 1) * M_int)) := by
            refine mul_le_mul_of_nonneg_left (h_abs_int.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (h_scale_int.trans_eq (by rw [show m - 1 = N + 1 by dsimp only [m]; omega]))
              (Asymptotics.bernoulliPolyBound_nonneg m)
      _ = C_tot * β ^ (N + 1) := by dsimp only [C_tot]; ring
  have hsum_tendsto :
      Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc 1 K, g n)
        atTop (𝓝 (∑' n : ℕ+, g n)) := by
    have hs := summable_genPlanckKernel_pnat ha hq hz k hβ
    have hnn : ∀ n : ℕ, 0 ≤ g (n + 1 : ℕ) := fun n ↦ by
      dsimp only [g, f, genPlanckKernel]
      exact mul_nonneg (pow_nonneg (by positivity) k) (inv_pos.mpr (psi_denom_pos hq hz _)).le
    have hs_nat : HasSum (fun n : ℕ ↦ g (n + 1 : ℕ)) (∑' n : ℕ+, g n) := by
      let e_pnat : ℕ ≃ ℕ+ :=
        { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
          invFun := fun j ↦ (j : ℕ) - 1
          left_inv := fun n ↦ by simp
          right_inv := fun j ↦ Subtype.ext (Nat.sub_add_cancel j.pos) }
      rw [← e_pnat.tsum_eq]
      exact (e_pnat.summable_iff.mpr hs).hasSum
    have hlim := (hasSum_iff_tendsto_nat_of_nonneg hnn _).mp hs_nat
    refine hlim.congr fun K ↦ ?_
    refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro n _; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro n _; simp
  have hint_tendsto :
      Tendsto (fun K : ℕ ↦ ∫ x in (0 : ℝ)..(K : ℝ), g x)
        atTop (𝓝 ((∫ y in Set.Ioi (0 : ℝ), f y) / β)) := by
    have hcomp_lim :
        Tendsto (fun K : ℕ ↦ β⁻¹ * ∫ y in (0 : ℝ)..(β * K), f y)
          atTop (𝓝 (β⁻¹ * ∫ y in Set.Ioi (0 : ℝ), f y)) := by
      refine (intervalIntegral_tendsto_integral_Ioi 0
        (genPlanckKernel_integrableOn_Ioi ha hq hz k) ?_).const_mul β⁻¹
      exact tendsto_const_nhds.pos_mul_atTop hβ tendsto_natCast_atTop_atTop
    have hcongr_K : ∀ K : ℕ,
        (∫ x in (0 : ℝ)..(K : ℝ), g x) = β⁻¹ * ∫ y in (0 : ℝ)..(β * K), f y := fun K ↦ by
      have h := intervalIntegral.integral_comp_mul_left (f := f) (a := 0) (b := (K : ℝ)) hβ.ne'
      simpa only [mul_zero, smul_eq_mul] using h
    simp_rw [hcongr_K, ← div_eq_inv_mul]
    simpa only [div_eq_inv_mul] using hcomp_lim
  have hder_lim : ∀ r ∈ Finset.Icc 2 m,
      Tendsto (fun K : ℕ ↦
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (β ^ (r - 1) * iteratedDeriv (r - 1) f (β * K) -
            β ^ (r - 1) * iteratedDeriv (r - 1) f 0))
        atTop (𝓝 (((riemannZeta (-((r - 1 : ℕ) : ℂ))).re *
          iteratedDeriv (r - 1) f 0 / ((r - 1).factorial : ℝ) * β ^ (r - 1)))) := fun r hr ↦ by
    have h0_lim : Tendsto (fun K : ℕ ↦ iteratedDeriv (r - 1) f (β * K)) atTop (𝓝 0) :=
      (tendsto_iteratedDeriv_genPlanckKernel_atTop ha hq hz k (r - 1)).comp
        (tendsto_const_nhds.pos_mul_atTop hβ tendsto_natCast_atTop_atTop)
    have h_all := ((h0_lim.const_mul (β ^ (r - 1))).sub_const
      (β ^ (r - 1) * iteratedDeriv (r - 1) f 0)).const_mul
      ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ))
    have hlim_eq :
        (-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ) *
            (β ^ (r - 1) * 0 - β ^ (r - 1) * iteratedDeriv (r - 1) f 0) =
          (riemannZeta (-((r - 1 : ℕ) : ℂ))).re * iteratedDeriv (r - 1) f 0 /
            ((r - 1).factorial : ℝ) * β ^ (r - 1) := by
      rw [mul_zero, zero_sub, mul_neg, ← neg_mul, hzeta_coeff r hr]
      ring
    rwa [hlim_eq] at h_all
  have hgK_lim : Tendsto (fun K : ℕ ↦ (g K - f 0) / 2) atTop
      (𝓝 ((riemannZeta (-(0 : ℂ))).re * iteratedDeriv 0 f 0 / ((0).factorial : ℝ) * β ^ 0)) := by
    have h0_lim : Tendsto (fun K : ℕ ↦ g K) atTop (𝓝 0) := by
      refine ((tendsto_iteratedDeriv_genPlanckKernel_atTop ha hq hz k 0).comp
        (tendsto_const_nhds.pos_mul_atTop hβ tendsto_natCast_atTop_atTop)).congr fun K ↦ ?_
      dsimp only [g, f, Function.comp_apply]
      rw [iteratedDeriv_zero]
    have h_all := ((h0_lim.sub_const (f 0)).div_const 2)
    have hlim_eq : (0 - f 0) / 2 =
        (riemannZeta (-(0 : ℂ))).re * iteratedDeriv 0 f 0 / ((0).factorial : ℝ) * β ^ 0 := by
      rw [zero_sub, neg_div, show -(f 0 / 2) = -(1 / 2 : ℝ) * f 0 by ring, hzeta_zero,
        iteratedDeriv_zero, pow_zero]
      ring
    rwa [hlim_eq] at h_all
  have hsum_fin_lim :
      Tendsto (fun K : ℕ ↦ ∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (β ^ (r - 1) * iteratedDeriv (r - 1) f (β * K) -
            β ^ (r - 1) * iteratedDeriv (r - 1) f 0))
        atTop (𝓝 (∑ r ∈ Finset.Icc 2 m,
          (riemannZeta (-((r - 1 : ℕ) : ℂ))).re * iteratedDeriv (r - 1) f 0 /
            ((r - 1).factorial : ℝ) * β ^ (r - 1))) := by
    have hgen : ∀ s : Finset ℕ, (∀ r ∈ s, Tendsto (fun K : ℕ ↦
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (β ^ (r - 1) * iteratedDeriv (r - 1) f (β * K) -
            β ^ (r - 1) * iteratedDeriv (r - 1) f 0))
        atTop (𝓝 ((riemannZeta (-((r - 1 : ℕ) : ℂ))).re * iteratedDeriv (r - 1) f 0 /
          ((r - 1).factorial : ℝ) * β ^ (r - 1)))) →
        Tendsto (fun K : ℕ ↦ ∑ r ∈ s,
          ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
            (β ^ (r - 1) * iteratedDeriv (r - 1) f (β * K) -
              β ^ (r - 1) * iteratedDeriv (r - 1) f 0))
          atTop (𝓝 (∑ r ∈ s,
            (riemannZeta (-((r - 1 : ℕ) : ℂ))).re * iteratedDeriv (r - 1) f 0 /
              ((r - 1).factorial : ℝ) * β ^ (r - 1))) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        simpa [Finset.sum_insert has] using
          (hs a (Finset.mem_insert_self a s)).add
            (ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
    exact hgen (Finset.Icc 2 m) hder_lim
  have h_all_lim := (hsum_tendsto.sub ((hint_tendsto.add hgK_lim).add hsum_fin_lim)).abs
  have h_rhs_eq :
      ((∫ y in Set.Ioi (0 : ℝ), f y) / β +
        (riemannZeta (-(0 : ℂ))).re * iteratedDeriv 0 f 0 / ((0).factorial : ℝ) * β ^ 0 +
        ∑ r ∈ Finset.Icc 2 m,
          (riemannZeta (-((r - 1 : ℕ) : ℂ))).re * iteratedDeriv (r - 1) f 0 /
            ((r - 1).factorial : ℝ) * β ^ (r - 1)) =
      (∫ y in Set.Ioi (0 : ℝ), f y) / β +
        ∑ n ∈ Finset.range (N + 2),
          (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 / (n.factorial : ℝ) * β ^ n := by
    have hbij :
        (∑ r ∈ Finset.Icc 2 m,
            (riemannZeta (-((r - 1 : ℕ) : ℂ))).re * iteratedDeriv (r - 1) f 0 /
              ((r - 1).factorial : ℝ) * β ^ (r - 1)) =
          ∑ n ∈ Finset.Icc 1 (N + 1),
            (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 / (n.factorial : ℝ) * β ^ n := by
      refine Finset.sum_nbij' (fun r ↦ r - 1) (fun n ↦ n + 1) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; dsimp only [m] at hr; omega
      · intro n hn; rw [Finset.mem_Icc] at hn ⊢; dsimp only [m]; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro n _; omega
      · intro _ _; rfl
    have hrange :
        (∑ n ∈ Finset.range (N + 2),
            (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 / (n.factorial : ℝ) * β ^ n) =
          (riemannZeta (-(0 : ℂ))).re * iteratedDeriv 0 f 0 / ((0).factorial : ℝ) * β ^ 0 +
            ∑ n ∈ Finset.Icc 1 (N + 1),
              (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 / (n.factorial : ℝ) * β ^ n := by
      have hrange0 : Finset.range (N + 2) = insert 0 (Finset.Icc 1 (N + 1)) := by
        ext n; simp [Finset.mem_range, Finset.mem_Icc]; omega
      rw [hrange0, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero]
    rw [hbij, hrange]
    ring
  rw [h_rhs_eq] at h_all_lim
  exact le_of_tendsto h_all_lim (Eventually.of_forall hK_bd)

/-- Reusable all-orders Poincaré Euler–Maclaurin expansion (`Section 6`) for
`genPlanckKernel a q z k x = x ^ k * (z⁻¹ * Real.exp (a * x) - q)⁻¹` (`0 < a`, `q ≤ 0`, `0 < z`). -/
theorem sum_pnat_genPlanckKernel_eulerMaclaurin {a q z : ℝ} (ha : 0 < a) (hq : q ≤ 0)
    (hz : 0 < z) (k N : ℕ) :
    (fun β : ℝ ↦
      (∑' n : ℕ+, genPlanckKernel a q z k (β * (n : ℝ))) -
        ((∫ y in Set.Ioi (0 : ℝ), genPlanckKernel a q z k y) / β +
          ∑ n ∈ Finset.range (N + 1),
            (riemannZeta (-(n : ℂ))).re * iteratedDeriv n (genPlanckKernel a q z k) 0 /
              (n.factorial : ℝ) * β ^ n)) =O[𝓝[>] 0]
      fun β : ℝ ↦ β ^ (N + 1) := by
  let f : ℝ → ℝ := genPlanckKernel a q z k
  let C_rem : ℝ := Asymptotics.bernoulliPolyBound (N + 2) / ((N + 2).factorial : ℝ) *
    ∫ y in Set.Ioi (0 : ℝ), |iteratedDeriv (N + 2) f y|
  let c_last : ℝ :=
    |(riemannZeta (-((N + 1 : ℕ) : ℂ))).re * iteratedDeriv (N + 1) f 0 /
      ((N + 1).factorial : ℝ)|
  refine IsBigO.of_bound (C_rem + c_last) ?_
  filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
  have hbd := genPlanckKernel_eulerMaclaurin_finite_bound ha hq hz k N hβ
  have hsplit :
      (∑ n ∈ Finset.range (N + 2),
          (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 / (n.factorial : ℝ) * β ^ n) =
        (∑ n ∈ Finset.range (N + 1),
          (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 / (n.factorial : ℝ) * β ^ n) +
          (riemannZeta (-((N + 1 : ℕ) : ℂ))).re * iteratedDeriv (N + 1) f 0 /
            ((N + 1).factorial : ℝ) * β ^ (N + 1) :=
    Finset.sum_range_succ _ (N + 1)
  rw [hsplit] at hbd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hβ.le (N + 1))]
  calc
    |(∑' n : ℕ+, f (β * (n : ℝ))) -
        ((∫ y in Set.Ioi (0 : ℝ), f y) / β +
          ∑ n ∈ Finset.range (N + 1),
            (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 / (n.factorial : ℝ) * β ^ n)|
        ≤ |(∑' n : ℕ+, f (β * (n : ℝ))) -
            ((∫ y in Set.Ioi (0 : ℝ), f y) / β +
              ((∑ n ∈ Finset.range (N + 1),
                (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 / (n.factorial : ℝ) * β ^ n) +
                (riemannZeta (-((N + 1 : ℕ) : ℂ))).re * iteratedDeriv (N + 1) f 0 /
                  ((N + 1).factorial : ℝ) * β ^ (N + 1)))| +
          |(riemannZeta (-((N + 1 : ℕ) : ℂ))).re * iteratedDeriv (N + 1) f 0 /
            ((N + 1).factorial : ℝ) * β ^ (N + 1)| := by
          have hid :
              (∑' n : ℕ+, f (β * (n : ℝ))) -
                ((∫ y in Set.Ioi (0 : ℝ), f y) / β +
                  ∑ n ∈ Finset.range (N + 1),
                    (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 /
                      (n.factorial : ℝ) * β ^ n) =
              ((∑' n : ℕ+, f (β * (n : ℝ))) -
                ((∫ y in Set.Ioi (0 : ℝ), f y) / β +
                  ((∑ n ∈ Finset.range (N + 1),
                    (riemannZeta (-(n : ℂ))).re * iteratedDeriv n f 0 /
                      (n.factorial : ℝ) * β ^ n) +
                    (riemannZeta (-((N + 1 : ℕ) : ℂ))).re * iteratedDeriv (N + 1) f 0 /
                      ((N + 1).factorial : ℝ) * β ^ (N + 1)))) +
              (riemannZeta (-((N + 1 : ℕ) : ℂ))).re * iteratedDeriv (N + 1) f 0 /
                ((N + 1).factorial : ℝ) * β ^ (N + 1) := by ring
          rw [hid]
          exact abs_add_le _ _
    _ ≤ C_rem * β ^ (N + 1) + c_last * β ^ (N + 1) := by
          refine add_le_add hbd ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hβ.le (N + 1))]
    _ = (C_rem + c_last) * β ^ (N + 1) := by ring

/-- `n = 0` constant-term cancellation identity in `\eqref{berrie}` (`Section 6`, `L828–829`). -/
theorem torusMasslessNumber_one_const_cancel {c h L q z : ℝ} (hq : q ≤ 0) (hz : 0 < z) :
    h * z / (1 - z * q) +
      2 * h * ((riemannZeta (-(0 : ℂ))).re *
        iteratedDeriv 0 (fun x : ℝ ↦ (z⁻¹ * Real.exp (c * h / L * x) - q)⁻¹) 0 /
          ((0).factorial : ℝ)) = 0 := by
  have hden : 1 - z * q ≠ 0 := by nlinarith
  have hden2 : z⁻¹ - q ≠ 0 := by simpa using (psi_denom_pos (a := c * h / L) hq hz 0).ne'
  rw [iteratedDeriv_zero, mul_zero, Real.exp_zero, mul_one,
    show -(0 : ℂ) = -((0 : ℕ) : ℂ) by simp, riemannZeta_neg_nat_re 0,
    Nat.factorial_zero, Nat.cast_one, div_one]
  simp only [_root_.bernoulli_one, pow_zero, zero_add, one_mul]
  field_simp [hz.ne', hden, hden2]
  ring

/-- Proposition `\ref{mls}` (`\eqref{berrie}`, `L822–840`) — quantitative `O(β^{N+1})` remainder
bound for massless $d = 1, q \in [-1, 0]$ spectral action. -/
theorem torusMasslessNumber_one_eulerMaclaurin_isBigO {h c L q z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) (_hq0 : -1 ≤ q) (hq1 : q ≤ 0) (hz : 0 < z)
    (N : ℕ) :
    (fun β : ℝ ↦
      torusMasslessNumber 1 h c L q β z -
        ((2 * L / c * ∫ y in Set.Ioi (0 : ℝ), (z⁻¹ * Real.exp y - q)⁻¹) / β +
          h * z / (1 - z * q) +
          2 * h * ∑ n ∈ Finset.range (N + 1),
            (riemannZeta (-(n : ℂ))).re *
              iteratedDeriv n (fun x : ℝ ↦ (z⁻¹ * Real.exp (c * h / L * x) - q)⁻¹) 0 /
                (n.factorial : ℝ) * β ^ n)) =O[𝓝[>] 0]
      fun β : ℝ ↦ β ^ (N + 1) := by
  let a : ℝ := c * h / L
  have ha : 0 < a := by positivity
  have hEM := (sum_pnat_genPlanckKernel_eulerMaclaurin ha hq1 hz 0 N).const_mul_left (2 * h)
  have hint_scale :
      2 * h * ∫ x in Set.Ioi (0 : ℝ), genPlanckKernel a q z 0 x =
        2 * L / c * ∫ y in Set.Ioi (0 : ℝ), (z⁻¹ * Real.exp y - q)⁻¹ := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ (z⁻¹ * Real.exp y - q)⁻¹) 0 ha
    simp only [mul_zero, smul_eq_mul, genPlanckKernel_zero] at hcomp ⊢
    rw [hcomp]
    dsimp only [a]
    field_simp [hh.ne', hc.ne', hL.ne']
  refine hEM.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
  have hadm : IsAdmissibleActivity q β 0 z :=
    (isAdmissibleActivity_def q β 0 z).mpr
      ⟨hz, fun hq_pos ↦ absurd (hq_pos.trans_le hq1) (lt_irrefl 0)⟩
  rw [torusMasslessNumber_one_eq hh hc hL hβ hadm]
  have hsum_eq :
      (∑' k : ℕ+, planckDist q β z (c * h / L * (k : ℝ))) =
        ∑' k : ℕ+, genPlanckKernel a q z 0 (β * (k : ℝ)) :=
    tsum_congr fun k ↦ by
      have harg : β * (c * h / L * (k : ℝ)) = a * (β * (k : ℝ)) := by
        dsimp only [a]; ring
      rw [planckDist_def, genPlanckKernel_zero]
      dsimp only
      rw [harg]
  have hker_fn : genPlanckKernel a q z 0 = fun x : ℝ ↦ (z⁻¹ * Real.exp (c * h / L * x) - q)⁻¹ :=
    genPlanckKernel_zero a q z
  have hcongr_sum :
      (∑ n ∈ Finset.range (N + 1),
          (riemannZeta (-(n : ℂ))).re * iteratedDeriv n (genPlanckKernel a q z 0) 0 /
            (n.factorial : ℝ) * β ^ n) =
        ∑ n ∈ Finset.range (N + 1),
          (riemannZeta (-(n : ℂ))).re *
            iteratedDeriv n (fun x : ℝ ↦ (z⁻¹ * Real.exp (c * h / L * x) - q)⁻¹) 0 /
              (n.factorial : ℝ) * β ^ n := by
    rw [hker_fn]
  rw [hsum_eq, mul_sub, mul_add, ← mul_div_assoc, hint_scale, hcongr_sum]
  ring

/-- Section 6, Proposition `\ref{mls}` (`\eqref{berrie}`, `L822–840`): all-orders Poincaré
asymptotic expansion `o(β^N)` for every `N : ℕ` when `d = 1` and `q ∈ [-1, 0]`. -/
theorem torusMasslessNumber_one_asymptotic {h c L q z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) (hq0 : -1 ≤ q) (hq1 : q ≤ 0) (hz : 0 < z)
    (N : ℕ) :
    (fun β : ℝ ↦
      torusMasslessNumber 1 h c L q β z -
        ((2 * L / c * ∫ y in Set.Ioi (0 : ℝ), (z⁻¹ * Real.exp y - q)⁻¹) / β +
          h * z / (1 - z * q) +
          2 * h * ∑ n ∈ Finset.range (N + 1),
            (riemannZeta (-(n : ℂ))).re *
              iteratedDeriv n (fun x : ℝ ↦ (z⁻¹ * Real.exp (c * h / L * x) - q)⁻¹) 0 /
                (n.factorial : ℝ) * β ^ n)) =o[𝓝[>] 0]
      fun β : ℝ ↦ β ^ N := by
  have hO := torusMasslessNumber_one_eulerMaclaurin_isBigO hh hc hL hq0 hq1 hz N
  have ho : (fun β : ℝ ↦ β ^ (N + 1)) =o[𝓝[>] 0] fun β : ℝ ↦ β ^ N := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) h0
      exact False.elim ((pow_pos hβ N).ne' h0)
    · have hlim : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
      refine hlim.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
      rw [pow_succ]
      field_simp [(pow_pos hβ N).ne']
  exact hO.trans_isLittleO ho

end Papers.arxiv_2210_06395
