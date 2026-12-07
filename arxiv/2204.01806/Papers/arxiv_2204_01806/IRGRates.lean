/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "Inexact reduced gradient methods in nonconvex optimization", arXiv:2204.01806,
   https://arxiv.org/abs/2204.01806. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import Papers.arxiv_2204_01806.AbstractLinesearch
public import Papers.arxiv_2204_01806.Defs
public import Papers.arxiv_2204_01806.IRGConvergence
public import Papers.arxiv_2204_01806.IRGFramework
public import Papers.arxiv_2204_01806.Preliminaries
import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import TauCeti.Analysis.Calculus.Gradient

/-!
# Convergence Rates for Inexact Reduced Gradient Methods (`arXiv:2204.01806v2`, Section 5 Part 2)

This module formalizes the stepsize lower-bound proposition and the linear/sublinear convergence
rate theorems for Algorithm 1 (`IRGTrace`) under power-type Kurdyka–Łojasiewicz inequalities from
Section 5 (`main.tex:1130–1245`) of:

- Pham Duy Khanh, Boris S. Mordukhovich, Dat Ba Tran,
  *Inexact reduced gradient methods in nonconvex optimization*, `arXiv:2204.01806v2` (2022).

## Main declarations

- `irgBacktracking_stepsize_bddBelow` — Proposition 5.7: backtracking
  stepsizes along a convergent subsequence are bounded away from `0` when `∇ f` is locally
  Lipschitz around the limit.
- `irgBacktracking_convergence_rate` — Theorem 5.8: R-linear (`q ≤ 1 / 2`) and
  sublinear `O(k^(-(1 - q) / (2q - 1)))` (`q > 1 / 2`) convergence rates for the active sequence
  `z^k = x^{j_k}` under backtracking stepsizes.
- `irgConstant_convergence_rate` — Theorem 5.9: R-linear and sublinear
  convergence rates for the active sequence `z^k = x^{j_k}` under constant stepsizes.
- `exists_irgConstant_rate_nonvacuity`, `exists_irgBacktracking_rate_nonvacuity` — end-to-end
  joint non-vacuity instantiations of `irgConstant_convergence_rate` and
  `irgBacktracking_convergence_rate` (including `IRGBacktracking`) in any nontrivial Hilbert
  space `E`.

## Source correspondence

Compiled `main.tex` (`arXiv:2204.01806v2`), Section 5,
lines 1130–1245: Proposition `\ref{bounded away}`, Theorem `\ref{rate}`, and
Theorem `\ref{rate constant}`.

## Formalization Notes

None for Section 5 Part 2.
-/

public section

namespace Papers.arxiv_2204_01806

open Filter Topology
open scoped RealInnerProductSpace NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Proposition 5.7: stepsizes bounded away from zero -/

section BacktrackingStepsizeLowerBound

private lemma exists_pos_le_on_lt {t : ℕ → ℝ} (ht_pos : ∀ k : ℕ, 0 < t k) :
    ∀ N : ℕ, ∃ c > 0, ∀ k < N, c ≤ t k
  | 0 => ⟨1, zero_lt_one, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨c, hc, hle⟩ := exists_pos_le_on_lt ht_pos N
    refine ⟨min c (t N), lt_min hc (ht_pos N), fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · exact (min_le_left _ _).trans (hle k hlt)
    · exact min_le_right _ _

private lemma exists_mem_ge_and_lt_of_not_bddBelow {t : ℕ → ℝ} {J : Set ℕ}
    (ht_pos : ∀ k : ℕ, 0 < t k) (hnot : ¬ ∃ tMin > 0, ∀ k ∈ J, tMin ≤ t k)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ J, N ≤ k ∧ t k < ε := by
  by_contra hnone
  push Not at hnone
  obtain ⟨c, hc, hle⟩ := exists_pos_le_on_lt ht_pos N
  refine hnot ⟨min ε c, lt_min hε hc, fun k hkJ ↦ ?_⟩
  by_cases hNk : N ≤ k
  · exact (min_le_left _ _).trans (hnone k hkJ hNk)
  · exact (min_le_right _ _).trans (hle k (Nat.lt_of_not_ge hNk))

/-- Proposition `\ref{bounded away}` (`main.tex:1132–1175`): for Algorithm 1 with backtracking
stepsizes and `ρ_k → 0`, if `x^k → xBar` along `J` and `∇ f` is locally Lipschitz around `xBar`,
then the stepsizes `{t_k}_{k ∈ J}` are bounded away from `0`.

Note: the paper states `J` is infinite so that `x^k → xBar` along `J` is a genuine subsequence
limit; because `t_k > 0` for all `k`, the positive lower bound also holds trivially for finite
`J`, so `J.Infinite` is omitted as a strictly stronger statement. -/
theorem irgBacktracking_stepsize_bddBelow {f : E → ℝ} {J : Set ℕ} {xBar : E}
    (hf_diff : Differentiable ℝ f) (hgrad_cont : Continuous (∇ f))
    (tr : IRGTrace f) (bt : IRGBacktracking tr)
    (hxJ : Tendsto tr.x (atTop ⊓ 𝓟 J) (𝓝 xBar))
    (hlip : HasLocallyLipschitzGradAt f xBar)
    (hrho : Tendsto tr.rho atTop (𝓝 0)) :
    ∃ tMin > 0, ∀ k ∈ J, tMin ≤ tr.t k := by
  by_contra hnot
  have hpick : ∀ (N : ℕ) {ε : ℝ}, 0 < ε → ∃ k ∈ J, N ≤ k ∧ tr.t k < ε :=
    fun N _ hε ↦ exists_mem_ge_and_lt_of_not_bddBelow tr.t_pos hnot N hε
  let step : ℕ → ℕ := fun n ↦
    Nat.rec (hpick 0 zero_lt_one).choose
      (fun m prev ↦ (hpick (prev + 1) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))).choose) n
  have hstep_spec : ∀ n : ℕ, step n ∈ J ∧ tr.t (step n) < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      have h0 := (hpick 0 zero_lt_one).choose_spec
      dsimp only [step]
      exact ⟨h0.1, by simpa using h0.2.2⟩
    | succ m =>
      have hm := (hpick (step m + 1) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))).choose_spec
      refine ⟨hm.1, ?_⟩
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      exact hm.2.2
  have hstep_strict : StrictMono step := strictMono_nat_of_lt_succ fun m ↦ by
    have hm := (hpick (step m + 1) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))).choose_spec
    exact Nat.lt_of_succ_le hm.2.1
  have hstep_inf : Tendsto step atTop (atTop ⊓ 𝓟 J) :=
    tendsto_inf.2 ⟨hstep_strict.tendsto_atTop,
      tendsto_principal.2 (Eventually.of_forall fun n ↦ (hstep_spec n).1)⟩
  have ht_zero : Tendsto (fun n ↦ tr.t (step n)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n ↦ (tr.t_pos (step n)).le)
      (fun n ↦ (hstep_spec n).2.le) hinv
  have hx_lim : Tendsto (fun n ↦ tr.x (step n)) atTop (𝓝 xBar) := hxJ.comp hstep_inf
  have hgrad_lim : Tendsto (fun n ↦ ∇ f (tr.x (step n))) atTop (𝓝 (∇ f xBar)) :=
    (hgrad_cont.tendsto xBar).comp hx_lim
  have hrho_lim : Tendsto (fun n ↦ tr.rho (step n)) atTop (𝓝 0) :=
    hrho.comp hstep_strict.tendsto_atTop
  have hdiff_zero : Tendsto (fun n ↦ tr.g (step n) - ∇ f (tr.x (step n))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ tr.approx_grad_le_rho (step n)) hrho_lim)
  have hg_lim : Tendsto (fun n ↦ tr.g (step n)) atTop (𝓝 (∇ f xBar)) := by
    simpa [sub_add_cancel] using hdiff_zero.add hgrad_lim
  have hstep_vec_zero :
      Tendsto (fun n ↦ (bt.gamma⁻¹ * tr.t (step n)) • tr.d (step n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hprod_zero :
        Tendsto (fun n ↦ bt.gamma⁻¹ * tr.t (step n) * ‖tr.g (step n)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ bt.gamma⁻¹ * tr.t (step n)) atTop (𝓝 0) := by
        simpa using ht_zero.const_mul bt.gamma⁻¹
      simpa using h1.mul hg_lim.norm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod_zero
    have hcoef_nn : 0 ≤ bt.gamma⁻¹ * tr.t (step n) :=
      mul_nonneg (inv_pos.2 bt.gamma_mem.1).le (tr.t_pos (step n)).le
    rw [norm_smul, Real.norm_of_nonneg hcoef_nn]
    exact mul_le_mul_of_nonneg_left (tr.norm_d_le_norm_g (step n)) hcoef_nn
  have hy_lim :
      Tendsto (fun n ↦ tr.x (step n) + (bt.gamma⁻¹ * tr.t (step n)) • tr.d (step n))
        atTop (𝓝 xBar) := by
    simpa [add_zero] using hx_lim.add hstep_vec_zero
  obtain ⟨L, U, hU, hLipU⟩ := hasLocallyLipschitzGradAt_iff.1 hlip
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hLipBall : LipschitzOnWith L (∇ f) (Metric.ball xBar δ) := hLipU.mono hball
  have hev_tau : ∀ᶠ n in atTop, tr.t (step n) < bt.tau :=
    ht_zero.eventually (Iio_mem_nhds bt.tau_mem.1)
  have hev_one : ∀ᶠ n in atTop, tr.t (step n) < 1 :=
    ht_zero.eventually (Iio_mem_nhds zero_lt_one)
  have hev_x : ∀ᶠ n in atTop, tr.x (step n) ∈ Metric.ball xBar δ :=
    hx_lim.eventually (Metric.ball_mem_nhds xBar hδ)
  have hev_y :
      ∀ᶠ n in atTop,
        tr.x (step n) + (bt.gamma⁻¹ * tr.t (step n)) • tr.d (step n) ∈ Metric.ball xBar δ :=
    hy_lim.eventually (Metric.ball_mem_nhds xBar hδ)
  have hev_small :
      ∀ᶠ n in atTop, ((L : ℝ) / 2) * (bt.gamma⁻¹ * tr.t (step n)) < 1 - bt.beta := by
    have hlim :
        Tendsto (fun n ↦ ((L : ℝ) / 2) * (bt.gamma⁻¹ * tr.t (step n))) atTop (𝓝 0) := by
      simpa using (ht_zero.const_mul bt.gamma⁻¹).const_mul ((L : ℝ) / 2)
    exact hlim.eventually (Iio_mem_nhds (sub_pos.2 bt.beta_mem.2))
  have hall :
      ∀ᶠ n in atTop,
        tr.t (step n) < bt.tau ∧ tr.t (step n) < 1 ∧
          tr.x (step n) ∈ Metric.ball xBar δ ∧
          tr.x (step n) + (bt.gamma⁻¹ * tr.t (step n)) • tr.d (step n) ∈ Metric.ball xBar δ ∧
          ((L : ℝ) / 2) * (bt.gamma⁻¹ * tr.t (step n)) < 1 - bt.beta := by
    filter_upwards [hev_tau, hev_one, hev_x, hev_y, hev_small] with n h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨n, ht_tau, ht_one, hx_ball, hy_ball, hsmall⟩ := hall.exists
  set k : ℕ := step n
  set α : ℝ := bt.gamma⁻¹ * tr.t k
  have hα_pos : 0 < α := mul_pos (inv_pos.2 bt.gamma_mem.1) (tr.t_pos k)
  have hdk : tr.d k ≠ 0 := fun hd0 ↦ by
    have hEq := bt.t_null k hd0
    linarith
  obtain ⟨m, htm, _, hexit_all⟩ := bt.t_backtrack k hdk
  have hm_ne : m ≠ 0 := by
    rintro rfl
    simp at htm
    linarith
  have hm_pred : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) zero_lt_one
  have hpow_pred : bt.gamma ^ (m - 1) = α := by
    have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)
    have hmul : bt.gamma * bt.gamma ^ (m - 1) = tr.t k := by
      rw [← pow_succ', hsucc, ← htm]
    dsimp [α]
    rw [← hmul, inv_mul_cancel_left₀ bt.gamma_mem.1.ne']
  have hexit : f (tr.x k) - bt.beta * α * ‖tr.d k‖ ^ 2 < f (tr.x k + α • tr.d k) := by
    have h := hexit_all (m - 1) hm_pred
    rwa [hpow_pred] at h
  have hdesc_k :
      f (tr.x k + α • tr.d k) ≤
        f (tr.x k) + α * ⟪∇ f (tr.x k), tr.d k⟫ + ((L : ℝ) / 2) * α ^ 2 * ‖tr.d k‖ ^ 2 :=
    Optimization.descent_lemma_of_lipschitzOnWith_gradient (convex_ball xBar δ) hα_pos.le
      hx_ball hy_ball (fun z _ ↦ hf_diff z) hLipBall
  have hinner : α * ⟪∇ f (tr.x k), tr.d k⟫ ≤ -(α * ‖tr.d k‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (tr.inner_grad_d_le_neg_norm_sq k) hα_pos.le
    linarith
  have hd_norm_pos : 0 < ‖tr.d k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hdk)
  have hpos_factor : 0 < α * ‖tr.d k‖ ^ 2 := mul_pos hα_pos hd_norm_pos
  have hneg_factor : bt.beta - 1 + ((L : ℝ) / 2) * α < 0 := by linarith
  have hprod_neg : (bt.beta - 1 + ((L : ℝ) / 2) * α) * (α * ‖tr.d k‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos hneg_factor hpos_factor
  have hprod_pos : 0 < (bt.beta - 1 + ((L : ℝ) / 2) * α) * (α * ‖tr.d k‖ ^ 2) := by
    nlinarith
  linarith

end BacktrackingStepsizeLowerBound

/-! ### Theorems 5.8 and 5.9: KL convergence rates -/

section IRGConvergenceRates

private lemma bddBelow_range_of_tendsto {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    BddBelow (Set.range u) :=
  (Metric.isBounded_range_of_tendsto u hu).bddBelow

private lemma irg_active_rate_of_tail_descent {f : E → ℝ} {xBar : E} {c M q : ℝ} {N₀ : ℕ}
    (hf_cont : Continuous f) (tr : IRGTrace f) (hc : 0 < c)
    (hdesc_tail : ∀ k ≥ N₀, c * tr.t k * ‖tr.d k‖ ^ 2 ≤ f (tr.x k) - f (tr.x (k + 1)))
    (htau_bdd : ∃ tMin > 0, ∀ k : ℕ, tMin ≤ activeStep tr k)
    (htheta : tr.theta < tr.mu) (heps : Tendsto tr.eps atTop (𝓝 0))
    (hinf_act : (nullIter tr)ᶜ.Infinite)
    (hcluster : MapClusterPt xBar atTop tr.x) (hkl : AbsilPowerKLAt f xBar M q) :
    (q ≤ 1 / 2 → Optimization.ConvergesRLinearlyTo (activeSeq tr) xBar) ∧
      (1 / 2 < q → ∃ ϱ > 0, ∀ᶠ k : ℕ in atTop,
        ‖activeSeq tr k - xBar‖ ≤ ϱ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  have hstep_norm : ∀ k : ℕ,
      ‖activeSeq tr (k + 1) - activeSeq tr k‖ = activeStep tr k * ‖tr.d (activeIdx tr k)‖ := by
    intro k
    rw [tr.activeSeq_succ_eq hinf_act k, activeSeq_def, activeStep_def, tr.x_succ (activeIdx tr k),
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (tr.t_pos (activeIdx tr k)).le]
  have h1 : ∃ N₁ : ℕ, ∀ k ≥ N₁,
      (c / activeStep tr k) * ‖activeSeq tr (k + 1) - activeSeq tr k‖ ^ 2 ≤
        f (activeSeq tr k) - f (activeSeq tr (k + 1)) := by
    refine ⟨N₀, fun k hk ↦ ?_⟩
    have hj_ge : N₀ ≤ activeIdx tr k := hk.trans (tr.le_activeIdx hinf_act k)
    rw [hstep_norm k, tr.activeSeq_succ_eq hinf_act k, activeSeq_def, activeStep_def]
    have hsimp :
        (c / tr.t (activeIdx tr k)) * (tr.t (activeIdx tr k) * ‖tr.d (activeIdx tr k)‖) ^ 2 =
          c * tr.t (activeIdx tr k) * ‖tr.d (activeIdx tr k)‖ ^ 2 := by
      have ht_ne : tr.t (activeIdx tr k) ≠ 0 := (tr.t_pos (activeIdx tr k)).ne'
      field_simp [ht_ne]
    rw [hsimp]
    exact hdesc_tail (activeIdx tr k) hj_ge
  obtain ⟨N₂, hN₂⟩ := tr.eventually_norm_grad_le_three_norm_d htheta heps
  have h2 : ∃ N₂' : ℕ, ∀ k ≥ N₂',
      ‖∇ f (activeSeq tr k)‖ ≤
        ((3 : ℝ) / activeStep tr k) * ‖activeSeq tr (k + 1) - activeSeq tr k‖ := by
    refine ⟨N₂, fun k hk ↦ ?_⟩
    have hj_ge : N₂ ≤ activeIdx tr k := hk.trans (tr.le_activeIdx hinf_act k)
    have hj_act : activeIdx tr k ∉ nullIter tr := tr.activeIdx_not_mem_nullIter hinf_act k
    have hgrad_le : ‖∇ f (tr.x (activeIdx tr k))‖ ≤ 3 * ‖tr.d (activeIdx tr k)‖ :=
      hN₂ (activeIdx tr k) hj_ge hj_act
    rw [hstep_norm k, activeSeq_def, activeStep_def]
    have ht_ne : tr.t (activeIdx tr k) ≠ 0 := (tr.t_pos (activeIdx tr k)).ne'
    have hsimp :
        ((3 : ℝ) / tr.t (activeIdx tr k)) * (tr.t (activeIdx tr k) * ‖tr.d (activeIdx tr k)‖) =
          3 * ‖tr.d (activeIdx tr k)‖ := by
      field_simp [ht_ne]
    rw [hsimp]
    exact hgrad_le
  exact general_rate_of_powerKL hf_cont hc (by norm_num : (0 : ℝ) < 3) htau_bdd
    (tr.activeSeq_succ_ne hinf_act) h1 h2
    ((tr.mapClusterPt_activeSeq_iff hinf_act xBar).2 hcluster) hkl

/-- Theorem `\ref{rate}` (`main.tex:1193–1216`): convergence rates for Algorithm 1 with
backtracking stepsizes under `θ < μ`, `ρ_k → 0`, local Lipschitz continuity of `∇ f` around an
accumulation point `xBar`, and the power-type KL property with exponent `q ∈ (0, 1)`. Assuming
infinitely many active iterations (`(nullIter tr)ᶜ.Infinite`), the active sequence `z^k = x^{j_k}`
converges to the stationary point `xBar`:
- R-linearly if `q ≤ 1 / 2`;
- at rate `O(k ^ (-((1 - q) / (2 * q - 1))))` if `1 / 2 < q`. -/
theorem irgBacktracking_convergence_rate {f : E → ℝ} {xBar : E} {M q : ℝ}
    (hf_diff : Differentiable ℝ f) (hgrad_cont : Continuous (∇ f))
    (tr : IRGTrace f) (bt : IRGBacktracking tr)
    (htheta : tr.theta < tr.mu) (hrho : Tendsto tr.rho atTop (𝓝 0))
    (hinf_act : (nullIter tr)ᶜ.Infinite)
    (hcluster : MapClusterPt xBar atTop tr.x)
    (hkl : AbsilPowerKLAt f xBar M q)
    (hlip : HasLocallyLipschitzGradAt f xBar) :
    (IsStationaryPoint f xBar ∧ Tendsto (activeSeq tr) atTop (𝓝 xBar)) ∧
      (q ≤ 1 / 2 → Optimization.ConvergesRLinearlyTo (activeSeq tr) xBar) ∧
      (1 / 2 < q → ∃ ϱ > 0, ∀ᶠ k : ℕ in atTop,
        ‖activeSeq tr k - xBar‖ ≤ ϱ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  have hf_cont : Continuous f := hf_diff.continuous
  obtain ⟨hstat, hx_lim⟩ :=
    irgBacktracking_tendsto_of_absilKLAt hf_diff hgrad_cont tr bt htheta hrho hcluster
      hkl.absilKLAt
  have hz_lim : Tendsto (activeSeq tr) atTop (𝓝 xBar) :=
    (tr.tendsto_activeSeq_iff hinf_act xBar).2 hx_lim
  obtain ⟨tMin, htMin, ht_ge⟩ :=
    irgBacktracking_stepsize_bddBelow (J := Set.univ) hf_diff hgrad_cont tr bt
      (by simpa [Filter.principal_univ] using hx_lim) hlip hrho
  have htau_bdd : ∃ tMin > 0, ∀ k : ℕ, tMin ≤ activeStep tr k :=
    ⟨tMin, htMin, fun k ↦ by rw [activeStep_def]; exact ht_ge (activeIdx tr k) trivial⟩
  have hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k))) :=
    bddBelow_range_of_tendsto ((hf_cont.tendsto xBar).comp hx_lim)
  obtain ⟨heps, _, _⟩ :=
    irgBacktracking_tendsto_eps_r_and_stationary hf_diff hgrad_cont tr bt hbdd hrho
  have hrates :=
    irg_active_rate_of_tail_descent (N₀ := 0) hf_cont tr bt.beta_mem.1
      (fun k _ ↦ bt.descent_le k) htau_bdd htheta heps hinf_act hcluster hkl
  exact ⟨⟨hstat, hz_lim⟩, hrates⟩

/-- Theorem `\ref{rate constant}` (`main.tex:1220–1244`): convergence rates for Algorithm 1 under
the `L`-descent condition with constant stepsizes `t_k ∈ [δ', (2 - δ) / L]`, `θ < μ`, and the
power-type KL property with exponent `q ∈ (0, 1)` at an accumulation point `xBar`. Assuming
infinitely many active iterations (`(nullIter tr)ᶜ.Infinite`), the active sequence `z^k = x^{j_k}`
converges to the stationary point `xBar`:
- R-linearly if `q ≤ 1 / 2`;
- at rate `O(k ^ (-((1 - q) / (2 * q - 1))))` if `1 / 2 < q`.

Note: `IRGTrace` already enforces `‖g^k - ∇ f(x^k)‖ ≤ min (ε_k) (ρ_k) ≤ ε_k`, so this statement
strictly generalizes the paper's explicit assumption `ρ_k = ε_k` without restricting `ρ_k`. -/
theorem irgConstant_convergence_rate {L δ δ' : ℝ} {f : E → ℝ} {xBar : E} {M q : ℝ}
    (hgrad_cont : Continuous (∇ f)) (tr : IRGTrace f)
    (hdesc : DescentCondition L f) (hconst : IsConstantStepsizeRange L δ δ' tr.t)
    (htheta : tr.theta < tr.mu) (hinf_act : (nullIter tr)ᶜ.Infinite)
    (hcluster : MapClusterPt xBar atTop tr.x) (hkl : AbsilPowerKLAt f xBar M q) :
    (IsStationaryPoint f xBar ∧ Tendsto (activeSeq tr) atTop (𝓝 xBar)) ∧
      (q ≤ 1 / 2 → Optimization.ConvergesRLinearlyTo (activeSeq tr) xBar) ∧
      (1 / 2 < q → ∃ ϱ > 0, ∀ᶠ k : ℕ in atTop,
        ‖activeSeq tr k - xBar‖ ≤ ϱ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  have hf_cont : Continuous f := (descentCondition_iff.1 hdesc).2.1.continuous
  obtain ⟨hstat, hx_lim⟩ :=
    irg_diminishing_or_constant_tendsto_of_absilKLAt hgrad_cont tr hdesc htheta
      (Or.inr ⟨δ, δ', hconst⟩) hcluster hkl.absilKLAt
  have hz_lim : Tendsto (activeSeq tr) atTop (𝓝 xBar) :=
    (tr.tendsto_activeSeq_iff hinf_act xBar).2 hx_lim
  rcases isConstantStepsizeRange_iff.1 hconst with ⟨_, hδ, hδ', _, hIcc⟩
  have htau_bdd : ∃ tMin > 0, ∀ k : ℕ, tMin ≤ activeStep tr k :=
    ⟨δ', hδ', fun k ↦ by rw [activeStep_def]; exact (hIcc (activeIdx tr k)).1⟩
  have hdesc_all : ∀ k : ℕ, (δ / 2) * tr.t k * ‖tr.d k‖ ^ 2 ≤ f (tr.x k) - f (tr.x (k + 1)) := by
    intro k
    have hstep := f_sub_succ_ge_of_descentCondition (κ := 1) (δ := δ) hdesc
      (by simpa using tr.inner_grad_d_le_neg_norm_sq k) (tr.t_pos k).le
      (by simpa using (hIcc k).2)
    rw [← tr.x_succ k] at hstep
    exact hstep
  have hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k))) :=
    bddBelow_range_of_tendsto ((hf_cont.tendsto xBar).comp hx_lim)
  obtain ⟨⟨heps, _⟩, _, _⟩ :=
    irg_diminishing_or_constant_tendsto_eps_r_and_stationary hgrad_cont tr hdesc
      (Or.inr ⟨δ, δ', hconst⟩) hbdd
  have hrates :=
    irg_active_rate_of_tail_descent (N₀ := 0) hf_cont tr (half_pos hδ)
      (fun k _ ↦ hdesc_all k) htau_bdd htheta heps hinf_act hcluster hkl
  exact ⟨⟨hstat, hz_lim⟩, hrates⟩

end IRGConvergenceRates

/-! ### End-to-end intended-domain non-vacuity check -/

section NonVacuity

private noncomputable def irgNormSqState (x₀ : E) : ℕ → E × ℝ × ℝ
  | 0 => (x₀, 1 / 4, 1 / 2)
  | k + 1 =>
    let st := irgNormSqState x₀ k
    let x := st.1
    let eps := st.2.1
    let r := st.2.2
    let g := (2 : ℝ) • x
    let d := if ‖g‖ ≤ r + eps then (0 : E) else -(((‖g‖ - eps) / ‖g‖) • g)
    let rNext := if ‖g‖ ≤ r + eps then (1 / 2 : ℝ) * r else r
    let epsNext := if ‖g‖ ≤ r + eps then (1 / 4 : ℝ) * eps else eps
    (x + (1 / 4 : ℝ) • d, epsNext, rNext)

private lemma hasGradientAt_norm_sq (x : E) :
    HasGradientAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
  simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : E) x

private lemma gradient_norm_sq (x : E) :
    ∇ (fun z : E ↦ ‖z‖ ^ 2) x = (2 : ℝ) • x :=
  (hasGradientAt_norm_sq x).gradient

/-- End-to-end joint non-vacuity check of Theorem 5.9 (`irgConstant_convergence_rate`) in any
Hilbert space `E` with a nonzero starting point `x₀`: the quadratic objective `f x = ‖x‖ ^ 2`
admits a concrete constant-stepsize `IRGTrace` satisfying all hypotheses jointly, with infinitely
many active steps and R-linear convergence of `activeSeq tr` to `0`. -/
theorem exists_irgConstant_rate_nonvacuity {x₀ : E} (hx₀ : x₀ ≠ 0) :
    ∃ tr : IRGTrace (fun x : E ↦ ‖x‖ ^ 2),
      tr.x 0 = x₀ ∧ (nullIter tr)ᶜ.Infinite ∧
        IsStationaryPoint (fun x : E ↦ ‖x‖ ^ 2) 0 ∧
        Tendsto (activeSeq tr) atTop (𝓝 0) ∧
        Optimization.ConvergesRLinearlyTo (activeSeq tr) 0 := by
  have hpos_state : ∀ n : ℕ,
      (irgNormSqState x₀ n).1 ≠ 0 ∧ 0 < (irgNormSqState x₀ n).2.1 ∧
        0 < (irgNormSqState x₀ n).2.2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx₀, by norm_num [irgNormSqState], by norm_num [irgNormSqState]⟩
    | succ n ih =>
      rcases ih with ⟨hx_ne, heps_pos, hr_pos⟩
      dsimp [irgNormSqState]
      split_ifs with hle
      · exact ⟨by simpa using hx_ne, by positivity, by positivity⟩
      · refine ⟨?_, heps_pos, hr_pos⟩
        set x := (irgNormSqState x₀ n).1
        set eps := (irgNormSqState x₀ n).2.1
        have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx_ne
        have hg_norm : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hscale :
            x + (1 / 4 : ℝ) • -(((‖(2 : ℝ) • x‖ - eps) / ‖(2 : ℝ) • x‖) • ((2 : ℝ) • x)) =
              ((1 / 2 : ℝ) + eps / (4 * ‖x‖)) • x := by
          calc x + (1 / 4 : ℝ) • -(((‖(2 : ℝ) • x‖ - eps) / ‖(2 : ℝ) • x‖) • ((2 : ℝ) • x))
              = (1 : ℝ) • x + (-((1 / 4 : ℝ) * (((2 * ‖x‖ - eps) / (2 * ‖x‖)) * 2))) • x := by
                rw [hg_norm, one_smul, smul_neg, smul_smul, smul_smul, ← neg_smul, mul_assoc]
            _ = ((1 : ℝ) + -((1 / 4 : ℝ) * (((2 * ‖x‖ - eps) / (2 * ‖x‖)) * 2))) • x := by
                rw [← add_smul]
            _ = ((1 / 2 : ℝ) + eps / (4 * ‖x‖)) • x := by
                congr 1
                field_simp [hx_norm_pos.ne']
                ring
        rw [hscale]
        have hc_pos : 0 < (1 / 2 : ℝ) + eps / (4 * ‖x‖) := by positivity
        exact smul_ne_zero hc_pos.ne' hx_ne
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2
  let tr : IRGTrace f :=
    { mu := 1 / 2
      theta := 1 / 4
      rho := fun _ ↦ 1 / 4
      x := fun k ↦ (irgNormSqState x₀ k).1
      g := fun k ↦ (2 : ℝ) • (irgNormSqState x₀ k).1
      d := fun k ↦
        let st := irgNormSqState x₀ k
        let g := (2 : ℝ) • st.1
        if ‖g‖ ≤ st.2.2 + st.2.1 then (0 : E) else -(((‖g‖ - st.2.1) / ‖g‖) • g)
      t := fun _ ↦ 1 / 4
      eps := fun k ↦ (irgNormSqState x₀ k).2.1
      r := fun k ↦ (irgNormSqState x₀ k).2.2
      eps_zero_pos := by norm_num [irgNormSqState]
      r_zero_pos := by norm_num [irgNormSqState]
      mu_mem := by norm_num
      theta_mem := by norm_num
      rho_pos := fun _ ↦ by norm_num
      approx_grad := fun k ↦ by
        change ‖(2 : ℝ) • (irgNormSqState x₀ k).1 - ∇ (fun z : E ↦ ‖z‖ ^ 2) _‖ ≤ _
        rw [gradient_norm_sq, sub_self, norm_zero]
        exact le_min (hpos_state k).2.1.le (by norm_num)
      r_succ := fun _ ↦ rfl
      eps_succ := fun _ ↦ rfl
      d_eq := fun _ ↦ rfl
      t_pos := fun _ ↦ by norm_num
      x_succ := fun _ ↦ rfl }
  have hgrad_cont : Continuous (∇ f) := by
    have hfun : ∇ f = fun x : E ↦ (2 : ℝ) • x := funext gradient_norm_sq
    rw [hfun]
    exact continuous_const.smul continuous_id
  have hdesc : DescentCondition 2 f := by
    rw [descentCondition_iff]
    refine ⟨by norm_num, fun x ↦ (hasGradientAt_norm_sq x).differentiableAt, fun x y ↦ ?_⟩
    change ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + ⟪∇ (fun z : E ↦ ‖z‖ ^ 2) x, y - x⟫ + (2 / 2) * ‖y - x‖ ^ 2
    rw [gradient_norm_sq, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have hexp : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫ + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real y x, real_inner_comm y x]
    linarith
  have hconst : IsConstantStepsizeRange 2 1 (1 / 4) tr.t := by
    rw [isConstantStepsizeRange_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ ?_⟩
    change (1 / 4 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) ((2 - 1) / 2)
    constructor <;> norm_num
  have hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨_, _, hgrad_lim_imp⟩ :=
    irg_diminishing_or_constant_tendsto_eps_r_and_stationary hgrad_cont tr hdesc
      (Or.inr ⟨1, 1 / 4, hconst⟩) hbdd
  have hgrad_lim : Tendsto (fun k ↦ ∇ f (tr.x k)) atTop (𝓝 0) :=
    hgrad_lim_imp ⟨1, 1 / 4, hconst⟩
  have hx_lim : Tendsto tr.x atTop (𝓝 0) := by
    have hscaled : Tendsto (fun k ↦ (1 / 2 : ℝ) • ∇ f (tr.x k)) atTop (𝓝 0) := by
      simpa using hgrad_lim.const_smul (1 / 2 : ℝ)
    refine hscaled.congr fun k ↦ ?_
    change (1 / 2 : ℝ) • ∇ (fun z : E ↦ ‖z‖ ^ 2) (tr.x k) = tr.x k
    rw [gradient_norm_sq, smul_smul]
    norm_num
  have hinf_act : (nullIter tr)ᶜ.Infinite := by
    by_contra hnot
    obtain ⟨k₀, _, hstat_k₀, _⟩ :=
      tr.stationary_and_eventually_const_of_finite_active (Set.not_infinite.1 hnot)
    rw [isStationaryPoint_iff] at hstat_k₀
    change ∇ (fun z : E ↦ ‖z‖ ^ 2) (tr.x k₀) = 0 at hstat_k₀
    rw [gradient_norm_sq] at hstat_k₀
    have hx_zero : tr.x k₀ = 0 := (smul_eq_zero.1 hstat_k₀).resolve_left (by norm_num)
    exact (hpos_state k₀).1 hx_zero
  have hkl : AbsilPowerKLAt f 0 2 (1 / 2) := by
    rw [absilPowerKLAt_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, 1, Set.univ, zero_lt_one, Filter.univ_mem,
      fun x _ _ _ ↦ ?_⟩
    change 2 * (‖x‖ ^ 2 - ‖(0 : E)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ ‖∇ (fun z : E ↦ ‖z‖ ^ 2) x‖
    rw [gradient_norm_sq, norm_zero, zero_pow two_ne_zero, sub_zero, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg x), norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨⟨hstat0, hz_lim⟩, hlin, _⟩ :=
    irgConstant_convergence_rate hgrad_cont tr hdesc hconst (by norm_num) hinf_act
      hx_lim.mapClusterPt hkl
  exact ⟨tr, rfl, hinf_act, hstat0, hz_lim, hlin (le_refl _)⟩

private noncomputable def irgBacktrackState (x₀ : E) : ℕ → E × ℝ × ℝ
  | 0 => (x₀, 1 / 4, 1 / 2)
  | k + 1 =>
    let st := irgBacktrackState x₀ k
    let x := st.1
    let eps := st.2.1
    let r := st.2.2
    let g := (1 / 2 : ℝ) • x
    let d := if ‖g‖ ≤ r + eps then (0 : E) else -(((‖g‖ - eps) / ‖g‖) • g)
    let t := if ‖g‖ ≤ r + eps then (1 / 2 : ℝ) else (1 : ℝ)
    let rNext := if ‖g‖ ≤ r + eps then (1 / 2 : ℝ) * r else r
    let epsNext := if ‖g‖ ≤ r + eps then (1 / 4 : ℝ) * eps else eps
    (x + t • d, epsNext, rNext)

private lemma hasGradientAt_quarter_norm_sq (x : E) :
    HasGradientAt (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) ((1 / 2 : ℝ) • x) x := by
  have h : HasFDerivAt (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2)
      ((1 / 4 : ℝ) • InnerProductSpace.toDual ℝ E ((2 : ℝ) • x)) x :=
    HasFDerivAt.const_mul (hasGradientAt_norm_sq x) (1 / 4 : ℝ)
  have hmap :
      (1 / 4 : ℝ) • InnerProductSpace.toDual ℝ E ((2 : ℝ) • x) =
        InnerProductSpace.toDual ℝ E ((1 / 2 : ℝ) • x) := by
    rw [← map_smul, smul_smul]
    norm_num
  rw [hmap] at h
  exact h

private lemma gradient_quarter_norm_sq (x : E) :
    ∇ (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) x = (1 / 2 : ℝ) • x :=
  (hasGradientAt_quarter_norm_sq x).gradient

/-- End-to-end joint non-vacuity check of Theorem 5.8 (`irgBacktracking_convergence_rate`) and
`IRGBacktracking` in any Hilbert space `E` with a nonzero starting point `x₀`: the quadratic
objective `f x = (1 / 4) * ‖x‖ ^ 2` admits concrete `tr : IRGTrace f` and
`bt : IRGBacktracking tr` satisfying all hypotheses jointly, with infinitely many active steps
and R-linear convergence of `activeSeq tr` to `0`. -/
theorem exists_irgBacktracking_rate_nonvacuity {x₀ : E} (hx₀ : x₀ ≠ 0) :
    ∃ (tr : IRGTrace (fun x : E ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2)) (_ : IRGBacktracking tr),
      tr.x 0 = x₀ ∧ (nullIter tr)ᶜ.Infinite ∧
        IsStationaryPoint (fun x : E ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2) 0 ∧
        Tendsto (activeSeq tr) atTop (𝓝 0) ∧
        Optimization.ConvergesRLinearlyTo (activeSeq tr) 0 := by
  have hpos_state : ∀ n : ℕ,
      (irgBacktrackState x₀ n).1 ≠ 0 ∧ 0 < (irgBacktrackState x₀ n).2.1 ∧
        0 < (irgBacktrackState x₀ n).2.2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx₀, by norm_num [irgBacktrackState], by norm_num [irgBacktrackState]⟩
    | succ n ih =>
      rcases ih with ⟨hx_ne, heps_pos, hr_pos⟩
      dsimp [irgBacktrackState]
      split_ifs with hle
      · exact ⟨by simpa using hx_ne, by positivity, by positivity⟩
      · refine ⟨?_, heps_pos, hr_pos⟩
        set x := (irgBacktrackState x₀ n).1
        set eps := (irgBacktrackState x₀ n).2.1
        have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx_ne
        have hg_norm : ‖(1 / 2 : ℝ) • x‖ = (1 / 2 : ℝ) * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hscale :
            x + (1 : ℝ) • -(((‖(1 / 2 : ℝ) • x‖ - eps) / ‖(1 / 2 : ℝ) • x‖) •
                ((1 / 2 : ℝ) • x)) =
              ((1 / 2 : ℝ) + eps / ‖x‖) • x := by
          calc x + (1 : ℝ) • -(((‖(1 / 2 : ℝ) • x‖ - eps) / ‖(1 / 2 : ℝ) • x‖) •
                  ((1 / 2 : ℝ) • x))
              = (1 : ℝ) • x +
                  (-(((1 / 2 : ℝ) * ‖x‖ - eps) / ((1 / 2 : ℝ) * ‖x‖) * (1 / 2 : ℝ))) • x := by
                rw [hg_norm, one_smul, one_smul, smul_smul, ← neg_smul]
            _ = ((1 : ℝ) +
                  -(((1 / 2 : ℝ) * ‖x‖ - eps) / ((1 / 2 : ℝ) * ‖x‖) * (1 / 2 : ℝ))) • x := by
                rw [← add_smul]
            _ = ((1 / 2 : ℝ) + eps / ‖x‖) • x := by
                congr 1
                field_simp [hx_norm_pos.ne']
                ring
        rw [hscale]
        have hc_pos : 0 < (1 / 2 : ℝ) + eps / ‖x‖ := by positivity
        exact smul_ne_zero hc_pos.ne' hx_ne
  let f : E → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2
  let tr : IRGTrace f :=
    { mu := 1 / 2
      theta := 1 / 4
      rho := fun k ↦ 1 / ((k : ℝ) + 1)
      x := fun k ↦ (irgBacktrackState x₀ k).1
      g := fun k ↦ (1 / 2 : ℝ) • (irgBacktrackState x₀ k).1
      d := fun k ↦
        let st := irgBacktrackState x₀ k
        let g := (1 / 2 : ℝ) • st.1
        if ‖g‖ ≤ st.2.2 + st.2.1 then (0 : E) else -(((‖g‖ - st.2.1) / ‖g‖) • g)
      t := fun k ↦
        let st := irgBacktrackState x₀ k
        let g := (1 / 2 : ℝ) • st.1
        if ‖g‖ ≤ st.2.2 + st.2.1 then (1 / 2 : ℝ) else (1 : ℝ)
      eps := fun k ↦ (irgBacktrackState x₀ k).2.1
      r := fun k ↦ (irgBacktrackState x₀ k).2.2
      eps_zero_pos := by norm_num [irgBacktrackState]
      r_zero_pos := by norm_num [irgBacktrackState]
      mu_mem := by norm_num
      theta_mem := by norm_num
      rho_pos := fun k ↦ by positivity
      approx_grad := fun k ↦ by
        change ‖(1 / 2 : ℝ) • (irgBacktrackState x₀ k).1 -
          ∇ (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) _‖ ≤ _
        rw [gradient_quarter_norm_sq, sub_self, norm_zero]
        exact le_min (hpos_state k).2.1.le (by positivity)
      r_succ := fun _ ↦ rfl
      eps_succ := fun _ ↦ rfl
      d_eq := fun _ ↦ rfl
      t_pos := fun k ↦ by dsimp; split_ifs <;> norm_num
      x_succ := fun _ ↦ rfl }
  have hdesc_quad : ∀ x d : E,
      f (x + d) = f x + ⟪∇ f x, d⟫ + (1 / 4 : ℝ) * ‖d‖ ^ 2 := by
    intro x d
    change (1 / 4 : ℝ) * ‖x + d‖ ^ 2 =
      (1 / 4 : ℝ) * ‖x‖ ^ 2 + ⟪∇ (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) x, d⟫ +
        (1 / 4 : ℝ) * ‖d‖ ^ 2
    rw [gradient_quarter_norm_sq, real_inner_smul_left, norm_add_sq_real]
    ring
  let bt : IRGBacktracking tr :=
    { beta := 1 / 2
      gamma := 1 / 2
      tau := 1 / 2
      beta_mem := by norm_num
      gamma_mem := by norm_num
      tau_mem := by norm_num
      t_null := fun k hdk ↦ by
        have hle : ‖tr.g k‖ ≤ tr.r k + tr.eps k :=
          tr.mem_nullIter_iff_norm_g_le.1 (tr.mem_nullIter_iff_d_eq_zero.2 hdk)
        change (if ‖tr.g k‖ ≤ tr.r k + tr.eps k then (1 / 2 : ℝ) else (1 : ℝ)) = 1 / 2
        simp [hle]
      t_backtrack := fun k hdk ↦ by
        have hnot_le : ¬ ‖tr.g k‖ ≤ tr.r k + tr.eps k := fun hle ↦
          hdk (tr.mem_nullIter_iff_d_eq_zero.1 (tr.mem_nullIter_iff_norm_g_le.2 hle))
        have htk : tr.t k = 1 := by
          change (if ‖tr.g k‖ ≤ tr.r k + tr.eps k then (1 / 2 : ℝ) else (1 : ℝ)) = 1
          simp [hnot_le]
        refine ⟨0, by rw [htk, pow_zero], ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
        rw [htk, one_smul, mul_one, hdesc_quad (tr.x k) (tr.d k)]
        linarith [tr.inner_grad_d_le_neg_norm_sq k, sq_nonneg ‖tr.d k‖] }
  have hf_diff : Differentiable ℝ f := fun x ↦ (hasGradientAt_quarter_norm_sq x).differentiableAt
  have hgrad_cont : Continuous (∇ f) := by
    have hfun : ∇ f = fun x : E ↦ (1 / 2 : ℝ) • x := funext gradient_quarter_norm_sq
    rw [hfun]
    exact continuous_const.smul continuous_id
  have hrho : Tendsto tr.rho atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsum_td : Summable (fun k ↦ tr.t k * ‖tr.d k‖ ^ 2) := by
    have hsum_scaled : Summable (fun k ↦ (1 / 2 : ℝ) * (tr.t k * ‖tr.d k‖ ^ 2)) := by
      refine summable_of_sum_range_le (c := f (tr.x 0)) (fun k ↦ by positivity) fun n ↦ ?_
      have hle : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) * (tr.t k * ‖tr.d k‖ ^ 2) ≤
          ∑ k ∈ Finset.range n, (f (tr.x k) - f (tr.x (k + 1))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hbt := bt.descent_le k
        dsimp [bt] at hbt
        linarith
      have htele : ∑ k ∈ Finset.range n, (f (tr.x k) - f (tr.x (k + 1))) =
          f (tr.x 0) - f (tr.x n) := Finset.sum_range_sub' (fun k ↦ f (tr.x k)) n
      have hfn_nn : 0 ≤ f (tr.x n) := mul_nonneg (by norm_num) (sq_nonneg _)
      linarith
    exact (hsum_scaled.mul_left 2).congr fun k ↦ by ring
  have hsum_d2 : Summable (fun k ↦ ‖tr.d k‖ ^ 2) := by
    have hmul : Summable (fun k ↦ (1 / 2 : ℝ) * ‖tr.d k‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        have ht_ge : (1 / 2 : ℝ) ≤ tr.t k := by
          change (1 / 2 : ℝ) ≤ if _ then (1 / 2 : ℝ) else (1 : ℝ)
          split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_right ht_ge (sq_nonneg _)) hsum_td
    exact (hmul.mul_left 2).congr fun k ↦ by ring
  have hd_lim : Tendsto tr.d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsum_d2.tendsto_atTop_zero
    rw [Real.sqrt_zero] at h
    exact h.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hgrad_lim : Tendsto (fun k ↦ ∇ f (tr.x k)) atTop (𝓝 0) := by
    have h := (isGradientAssociated_iff.1 tr.isGradientAssociated) Set.univ Set.infinite_univ
      (by simpa [Filter.principal_univ] using hd_lim)
    simpa [Filter.principal_univ] using h
  have hx_lim : Tendsto tr.x atTop (𝓝 0) := by
    have hscaled : Tendsto (fun k ↦ (2 : ℝ) • ∇ f (tr.x k)) atTop (𝓝 0) := by
      simpa using hgrad_lim.const_smul (2 : ℝ)
    refine hscaled.congr fun k ↦ ?_
    change (2 : ℝ) • ∇ (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) (tr.x k) = tr.x k
    rw [gradient_quarter_norm_sq, smul_smul]
    norm_num
  have hinf_act : (nullIter tr)ᶜ.Infinite := by
    by_contra hnot
    obtain ⟨k₀, _, hstat_k₀, _⟩ :=
      tr.stationary_and_eventually_const_of_finite_active (Set.not_infinite.1 hnot)
    rw [isStationaryPoint_iff] at hstat_k₀
    change ∇ (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) (tr.x k₀) = 0 at hstat_k₀
    rw [gradient_quarter_norm_sq] at hstat_k₀
    have hx_zero : tr.x k₀ = 0 := (smul_eq_zero.1 hstat_k₀).resolve_left (by norm_num)
    exact (hpos_state k₀).1 hx_zero
  have hkl : AbsilPowerKLAt f 0 1 (1 / 2) := by
    rw [absilPowerKLAt_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, 1, Set.univ, zero_lt_one, Filter.univ_mem,
      fun x _ _ _ ↦ ?_⟩
    change 1 * ((1 / 4 : ℝ) * ‖x‖ ^ 2 - (1 / 4 : ℝ) * ‖(0 : E)‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      ‖∇ (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) x‖
    rw [gradient_quarter_norm_sq, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, one_mul,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      Real.sqrt_sq (norm_nonneg x), norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    rw [hsqrt]
  have hlip : HasLocallyLipschitzGradAt f 0 := by
    rw [hasLocallyLipschitzGradAt_iff]
    refine ⟨(1 / 2 : ℝ≥0), Set.univ, Filter.univ_mem, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    change dist (∇ (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) x)
      (∇ (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) y) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x y
    rw [gradient_quarter_norm_sq, gradient_quarter_norm_sq, dist_eq_norm, dist_eq_norm,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  obtain ⟨⟨hstat0, hz_lim⟩, hlin, _⟩ :=
    irgBacktracking_convergence_rate hf_diff hgrad_cont tr bt (by norm_num) hrho hinf_act
      hx_lim.mapClusterPt hkl hlip
  exact ⟨tr, bt, rfl, hinf_act, hstat0, hz_lim, hlin (le_refl _)⟩

end NonVacuity

end Papers.arxiv_2204_01806
