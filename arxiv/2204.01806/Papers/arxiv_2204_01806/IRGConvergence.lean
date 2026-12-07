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

public import Papers.arxiv_2204_01806.AbstractLinesearch
public import Papers.arxiv_2204_01806.Defs
public import Papers.arxiv_2204_01806.IRGFramework

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence of Inexact Reduced Gradient Methods (`arXiv:2204.01806v2`, Section 5 Part 1)

This module formalizes the well-definedness of backtracking linesearch, subsequential and
Ostrowski convergence under backtracking, diminishing, and constant stepsizes, and global
full-sequence convergence under the Kurdyka–Łojasiewicz property from Section 5 (Part 1) of:

- Pham Duy Khanh, Boris S. Mordukhovich, Dat Ba Tran,
  *Inexact reduced gradient methods in nonconvex optimization*, `arXiv:2204.01806v2` (2022).

## Main declarations

- `irg_backtracking_interval_exist`, `exists_irgBacktracking_step` — Proposition `\ref{descent}`
  (well-definedness of the backtracking stepsize `\eqref{defi: tk}`).
- `IRGBacktracking.descent_le`, `irgBacktracking_tendsto_eps_r_and_stationary`,
  `irgBacktracking_convergence` — Theorem `\ref{convergence 1}` (convergence of Algorithm 1 with
  backtracking linesearch).
- `irg_diminishing_or_constant_step_descent`,
  `irg_diminishing_or_constant_tendsto_eps_r_and_stationary`,
  `irg_diminishing_or_constant_convergence` — Theorem `\ref{convergence constant}` (convergence
  of Algorithm 1 with diminishing or constant stepsizes under the `L`-descent condition).
- `IRGTrace.eventually_norm_grad_le_three_norm_d` — Lemma `\ref{gradien 3 dk}` (eventual bound
  `‖∇ f(x^k)‖ ≤ 3 ‖d^k‖` on non-null iterations when `θ < μ`).
- `irgBacktracking_tendsto_of_absilKLAt` — Theorem `\ref{convergence under KL}` (global
  convergence of backtracking IRG under the Absil-type KL property).
- `irg_diminishing_or_constant_tendsto_of_absilKLAt` — Theorem `\ref{convergence under KL 2}`
  (global convergence of diminishing/constant-stepsize IRG under the Absil-type KL property).

## Source correspondence

Compiled `main.tex` (`arXiv:2204.01806v2`), Section 5
(lines 959–1129): Proposition `\ref{descent}`, Theorem `\ref{convergence 1}`, Theorem
`\ref{convergence constant}`, Lemma `\ref{gradien 3 dk}`, Theorem `\ref{convergence under KL}`,
and Theorem `\ref{convergence under KL 2}`.

## Formalization Notes

None for the results formalized in this file.
-/

public section

open Filter Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2204_01806

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Private auxiliary lemmas -/

section PrivateHelpers

private lemma hasDerivAt_comp_line {f : E → ℝ} {x d : E} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f (x + t₀ • d)) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪∇ f (x + t₀ • d), d⟫ t₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d t₀ := by
    simpa only [one_smul] using ((hasDerivAt_id' t₀).smul_const d).const_add x
  have hcomp := (hf.hasGradientAt.hasFDerivAt).comp_hasDerivAt t₀ hline
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp

private lemma summable_of_nonneg_le_sub_succ_tail {a g : ℕ → ℝ} {N : ℕ}
    (ha_nn : ∀ k, 0 ≤ a k) (hbdd : BddBelow (Set.range g))
    (hstep : ∀ k ≥ N, a k ≤ g k - g (k + 1)) :
    Summable a := by
  obtain ⟨m, hm⟩ := hbdd
  have hshift : Summable (fun k : ℕ ↦ a (k + N)) := by
    refine summable_of_sum_range_le (c := g N - m) (fun k ↦ ha_nn (k + N)) fun n ↦ ?_
    have htele : ∑ k ∈ Finset.range n, a (k + N) ≤ g N - g (n + N) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hs := hstep (n + N) (Nat.le_add_left N n)
        rw [show n + 1 + N = n + N + 1 by omega]
        linarith
    have hm' : m ≤ g (n + N) := hm ⟨n + N, rfl⟩
    linarith
  exact (summable_nat_add_iff N).1 hshift

private lemma antitone_tail_le {a : ℕ → ℝ} {N : ℕ} (hanti : ∀ k ≥ N, a (k + 1) ≤ a k)
    {j k : ℕ} (hj : N ≤ j) (hjk : j ≤ k) : a k ≤ a j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (hanti (j + d) (hj.trans (Nat.le_add_right j d))).trans (ih (Nat.le_add_right j d))

private lemma bddBelow_range_of_antitone_tail_of_mapClusterPt {a : ℕ → ℝ} {L : ℝ} {N : ℕ}
    (hanti : ∀ k ≥ N, a (k + 1) ≤ a k) (hcluster : MapClusterPt L atTop a) :
    BddBelow (Set.range a) := by
  have hge : ∀ k ≥ N, L ≤ a k := by
    intro k hk
    by_contra hlt
    push Not at hlt
    have hf := (mapClusterPt_iff_frequently.1 hcluster) _ (Metric.ball_mem_nhds L (sub_pos.2 hlt))
    obtain ⟨j, hjk, hjball⟩ := Filter.frequently_atTop.1 hf k
    rw [Metric.mem_ball, Real.dist_eq] at hjball
    linarith [(abs_lt.1 hjball).1, antitone_tail_le hanti hk hjk]
  let s : Finset ℕ := Finset.range (N + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  refine ⟨min L (s.inf' hs a), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : N ≤ k
  · exact (min_le_left _ _).trans (hge k hk)
  · have hkmem : k ∈ s := Finset.mem_range.2 (by omega)
    exact (min_le_right _ _).trans (Finset.inf'_le a hkmem)

private lemma IRGBacktracking.t_le_one {f : E → ℝ} {tr : IRGTrace f}
    (bt : IRGBacktracking tr) (k : ℕ) : tr.t k ≤ 1 := by
  by_cases hd : tr.d k = 0
  · rw [bt.t_null k hd]
    exact bt.tau_mem.2.le
  · obtain ⟨m, hm_eq, _, _⟩ := bt.t_backtrack k hd
    rw [hm_eq]
    exact pow_le_one₀ bt.gamma_mem.1.le bt.gamma_mem.2.le

private lemma not_summable_of_diminishing_or_constant {L : ℝ} {t : ℕ → ℝ}
    (hsteps : IsDiminishingStepsize t ∨ ∃ δ δ', IsConstantStepsizeRange L δ δ' t) :
    ¬ Summable t := by
  rcases hsteps with hdim | ⟨δ, δ', hconst⟩
  · exact (isDiminishingStepsize_iff.1 hdim).2.2
  · rcases isConstantStepsizeRange_iff.1 hconst with ⟨_, _, hδ', _, hIcc⟩
    intro hsum
    have hzero : δ' ≤ 0 := ge_of_tendsto' hsum.tendsto_atTop_zero fun k ↦ (hIcc k).1
    linarith

end PrivateHelpers

/-! ### Proposition 5.1: well-definedness of backtracking -/

section BacktrackingExistence

/-- Proposition `\ref{descent}` (`main.tex:968–985`), first assertion: whenever `f` is
differentiable at `tr.x k`, `tr.d k ≠ 0`, and `β ∈ (0, 1)`, there exists `tBar > 0` such that the
Armijo-type backtracking decrease holds for all `t ∈ [0, tBar]`. -/
theorem irg_backtracking_interval_exist {f : E → ℝ} (tr : IRGTrace f) {k : ℕ} {β : ℝ}
    (hf : DifferentiableAt ℝ f (tr.x k)) (hdk : tr.d k ≠ 0)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ tBar > 0, ∀ t ∈ Set.Icc (0 : ℝ) tBar,
      f (tr.x k + t • tr.d k) ≤ f (tr.x k) - β * t * ‖tr.d k‖ ^ 2 := by
  have hf0 : DifferentiableAt ℝ f (tr.x k + (0 : ℝ) • tr.d k) := by simpa using hf
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (tr.x k + t • tr.d k))
      ⟪∇ f (tr.x k), tr.d k⟫ 0 := by
    simpa using hasDerivAt_comp_line hf0
  have hslope : Tendsto (fun t : ℝ ↦ (f (tr.x k + t • tr.d k) - f (tr.x k)) / t)
      (𝓝[≠] 0) (𝓝 ⟪∇ f (tr.x k), tr.d k⟫) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.1 hderiv
    refine h.congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  have hd_pos : 0 < ‖tr.d k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hdk)
  have hlt : ⟪∇ f (tr.x k), tr.d k⟫ < -β * ‖tr.d k‖ ^ 2 := by
    have hsd := tr.inner_grad_d_le_neg_norm_sq k
    have hdiff : 0 < (1 - β) * ‖tr.d k‖ ^ 2 := mul_pos (sub_pos.2 hβ.2) hd_pos
    linarith
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (f (tr.x k + t • tr.d k) - f (tr.x k)) / t < -β * ‖tr.d k‖ ^ 2 :=
    hslope.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ / 2, half_pos hδ, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have ht_ne : t ≠ 0 := ht_pos.ne'
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith [ht.2]
    have hq := hball hdist ht_ne
    have hmul : f (tr.x k + t • tr.d k) - f (tr.x k) < -β * ‖tr.d k‖ ^ 2 * t :=
      (div_lt_iff₀ ht_pos).1 hq
    linarith

/-- Proposition `\ref{descent}` (`main.tex:968–985`), second assertion: under the hypotheses of
`irg_backtracking_interval_exist` and `γ ∈ (0, 1)`, there exists a minimal `m : ℕ` (equivalently,
maximal stepsize `t = γ ^ m`) satisfying the backtracking condition `\eqref{defi: tk}`. -/
theorem exists_irgBacktracking_step {f : E → ℝ} (tr : IRGTrace f) {k : ℕ} {β γ : ℝ}
    (hf : DifferentiableAt ℝ f (tr.x k)) (hdk : tr.d k ≠ 0)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m : ℕ,
      f (tr.x k + γ ^ m • tr.d k) ≤ f (tr.x k) - β * γ ^ m * ‖tr.d k‖ ^ 2 ∧
        ∀ j < m,
          f (tr.x k) - β * γ ^ j * ‖tr.d k‖ ^ 2 < f (tr.x k + γ ^ j • tr.d k) := by
  classical
  obtain ⟨tBar, htBar, hIcc⟩ := irg_backtracking_interval_exist tr hf hdk hβ
  have hpow : Tendsto (fun n : ℕ ↦ γ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hpow.eventually (Iio_mem_nhds htBar))
  have hex : ∃ m : ℕ, f (tr.x k + γ ^ m • tr.d k) ≤ f (tr.x k) - β * γ ^ m * ‖tr.d k‖ ^ 2 :=
    ⟨n, hIcc (γ ^ n) ⟨pow_nonneg hγ.1.le n, (hn n le_rfl).le⟩⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ ?_⟩
  exact lt_of_not_ge (Nat.find_min hex hj)

end BacktrackingExistence

/-! ### Theorem 5.2: convergence with backtracking -/

section BacktrackingConvergence

/-- Single-step backtracking descent inequality (`\eqref{tk dk}`, `main.tex:1002–1004`):
`β * t_k * ‖d^k‖ ^ 2 ≤ f (x^k) - f (x^{k+1})` for every `k : ℕ`. -/
theorem IRGBacktracking.descent_le {f : E → ℝ} {tr : IRGTrace f}
    (bt : IRGBacktracking tr) (k : ℕ) :
    bt.beta * tr.t k * ‖tr.d k‖ ^ 2 ≤ f (tr.x k) - f (tr.x (k + 1)) := by
  rw [tr.x_succ k]
  by_cases hd : tr.d k = 0
  · simp [hd]
  · obtain ⟨_, _, hdec, _⟩ := bt.t_backtrack k hd
    linarith

private lemma irgBacktracking_summable_and_tendsto {f : E → ℝ}
    (hf_diff : Differentiable ℝ f) (hgrad_cont : Continuous (∇ f))
    (tr : IRGTrace f) (bt : IRGBacktracking tr)
    (hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k))))
    (hrho : Tendsto tr.rho atTop (𝓝 0)) :
    Summable (fun k ↦ tr.t k * ‖tr.d k‖ ^ 2) ∧
      Tendsto tr.eps atTop (𝓝 0) ∧ Tendsto tr.r atTop (𝓝 0) := by
  have hsum_scaled : Summable (fun k ↦ bt.beta * (tr.t k * ‖tr.d k‖ ^ 2)) :=
    summable_of_nonneg_le_sub_succ_tail (N := 0)
      (fun k ↦ mul_nonneg bt.beta_mem.1.le (mul_nonneg (tr.t_pos k).le (sq_nonneg _)))
      hbdd (fun k _ ↦ by linarith [bt.descent_le k])
  have hsum : Summable (fun k ↦ tr.t k * ‖tr.d k‖ ^ 2) :=
    (hsum_scaled.mul_left bt.beta⁻¹).congr fun k ↦ inv_mul_cancel_left₀ bt.beta_mem.1.ne' _
  have hinf : (nullIter tr).Infinite := by
    by_contra hnot
    have hfin : (nullIter tr).Finite := Set.not_infinite.1 hnot
    obtain ⟨N₁, _, htail⟩ := tr.exists_lower_bound_of_finite_nullIter hfin
    have hrN_pos : 0 < tr.r N₁ := tr.r_pos N₁
    have hepsN_pos : 0 < tr.eps N₁ := tr.eps_pos N₁
    have hsum_t : Summable tr.t := by
      have hshift : Summable (fun k ↦ tr.t (k + N₁)) := by
        have hmul : Summable (fun k ↦ tr.r N₁ ^ 2 * tr.t (k + N₁)) := by
          refine Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (sq_nonneg _) (tr.t_pos (k + N₁)).le)
            (fun k ↦ ?_) ((summable_nat_add_iff N₁).2 hsum)
          have hd_gt : tr.r N₁ < ‖tr.d (k + N₁)‖ := (htail (k + N₁) (Nat.le_add_left N₁ k)).2.2.2
          have hsq : tr.r N₁ ^ 2 ≤ ‖tr.d (k + N₁)‖ ^ 2 :=
            pow_le_pow_left₀ hrN_pos.le hd_gt.le 2
          calc tr.r N₁ ^ 2 * tr.t (k + N₁) = tr.t (k + N₁) * tr.r N₁ ^ 2 := mul_comm _ _
            _ ≤ tr.t (k + N₁) * ‖tr.d (k + N₁)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (tr.t_pos (k + N₁)).le
        exact (hmul.mul_left (tr.r N₁ ^ 2)⁻¹).congr fun k ↦
          inv_mul_cancel_left₀ (sq_pos_of_pos hrN_pos).ne' _
      exact (summable_nat_add_iff N₁).1 hshift
    have ht_zero : Tendsto tr.t atTop (𝓝 0) := hsum_t.tendsto_atTop_zero
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (ht_zero.eventually (Iio_mem_nhds zero_lt_one))
    let N : ℕ := max N₁ N₂
    have hmvt : ∀ k ≥ N, ∃ c ∈ Set.Ioo (0 : ℝ) (bt.gamma⁻¹ * tr.t k),
        ⟪-tr.d k, ∇ f (tr.x k + c • tr.d k)⟫ ≤ bt.beta * ‖tr.d k‖ ^ 2 := by
      intro k hk
      have hk1 : N₁ ≤ k := (le_max_left N₁ N₂).trans hk
      have hk2 : N₂ ≤ k := (le_max_right N₁ N₂).trans hk
      have hd_ne : tr.d k ≠ 0 := by
        intro h0
        have hgt := (htail k hk1).2.2.2
        rw [h0, norm_zero] at hgt
        linarith
      obtain ⟨m, hm_eq, _, hm_min⟩ := bt.t_backtrack k hd_ne
      have ht_lt : tr.t k < 1 := hN₂ k hk2
      have hm_ne : m ≠ 0 := by
        intro hm0
        rw [hm0, pow_zero] at hm_eq
        linarith
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hj_eq : bt.gamma ^ j = bt.gamma⁻¹ * tr.t k := by
        rw [hm_eq, pow_succ', inv_mul_cancel_left₀ bt.gamma_mem.1.ne']
      have hexit : f (tr.x k) - bt.beta * (bt.gamma⁻¹ * tr.t k) * ‖tr.d k‖ ^ 2 <
          f (tr.x k + (bt.gamma⁻¹ * tr.t k) • tr.d k) := by
        rw [← hj_eq]
        exact hm_min j (Nat.lt_succ_self j)
      have hs_pos : 0 < bt.gamma⁻¹ * tr.t k := mul_pos (inv_pos.2 bt.gamma_mem.1) (tr.t_pos k)
      have hcont_line : ContinuousOn (fun s : ℝ ↦ f (tr.x k + s • tr.d k))
          (Set.Icc 0 (bt.gamma⁻¹ * tr.t k)) :=
        (hf_diff.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      have hderiv_line : ∀ s ∈ Set.Ioo (0 : ℝ) (bt.gamma⁻¹ * tr.t k),
          HasDerivAt (fun r : ℝ ↦ f (tr.x k + r • tr.d k))
            ⟪∇ f (tr.x k + s • tr.d k), tr.d k⟫ s :=
        fun s _ ↦ hasDerivAt_comp_line (hf_diff (tr.x k + s • tr.d k))
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
        (fun s : ℝ ↦ f (tr.x k + s • tr.d k))
        (fun s : ℝ ↦ ⟪∇ f (tr.x k + s • tr.d k), tr.d k⟫) hs_pos hcont_line hderiv_line
      simp only [zero_smul, add_zero, sub_zero] at hc_eq
      have hdiff_eq : f (tr.x k + (bt.gamma⁻¹ * tr.t k) • tr.d k) - f (tr.x k) =
          (bt.gamma⁻¹ * tr.t k) * ⟪∇ f (tr.x k + c • tr.d k), tr.d k⟫ := by
        have hmul := (eq_div_iff hs_pos.ne').1 hc_eq
        linarith
      have hneg_lt : -bt.beta * ‖tr.d k‖ ^ 2 < ⟪∇ f (tr.x k + c • tr.d k), tr.d k⟫ := by
        have h1 : (bt.gamma⁻¹ * tr.t k) * (-bt.beta * ‖tr.d k‖ ^ 2) <
            (bt.gamma⁻¹ * tr.t k) * ⟪∇ f (tr.x k + c • tr.d k), tr.d k⟫ := by
          linarith
        exact lt_of_mul_lt_mul_left h1 hs_pos.le
      refine ⟨c, hc_mem, ?_⟩
      rw [inner_neg_left, real_inner_comm]
      linarith
    classical
    let c : ℕ → ℝ := fun k ↦ if h : N ≤ k then (hmvt k h).choose else 0
    have hc_spec : ∀ k ≥ N, c k ∈ Set.Ioo (0 : ℝ) (bt.gamma⁻¹ * tr.t k) ∧
        ⟪-tr.d k, ∇ f (tr.x k + c k • tr.d k)⟫ ≤ bt.beta * ‖tr.d k‖ ^ 2 := by
      intro k hk
      simp only [c, dite_eq_left hk]
      exact (hmvt k hk).choose_spec
    have hsum_prod : Summable (fun k ↦ ‖tr.x (k + 1) - tr.x k‖ * ‖tr.d k‖) := by
      refine hsum.congr fun k ↦ ?_
      rw [tr.x_succ k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (tr.t_pos k).le, sq]
      ring
    have hd_not_cl : ¬ MapClusterPt (0 : E) atTop tr.d := by
      intro hcl
      exact hnot (tr.tendsto_eps_zero_iff_infinite_nullIter.1
        (tr.tendsto_eps_zero_iff_mapClusterPt_d_zero.2 hcl))
    obtain ⟨xBar, hx_lim⟩ :=
      exists_tendsto_of_summable_step_mul_dir_of_not_cluster_zero hsum_prod hd_not_cl
    have hgrad_lim : Tendsto (fun k ↦ ∇ f (tr.x k)) atTop (𝓝 (∇ f xBar)) :=
      (hgrad_cont.continuousAt.tendsto).comp hx_lim
    have hg_diff : Tendsto (fun k ↦ tr.g k - ∇ f (tr.x k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ tr.approx_grad_le_rho k) hrho
    have hg_lim : Tendsto tr.g atTop (𝓝 (∇ f xBar)) := by
      have hadd := hg_diff.add hgrad_lim
      rw [zero_add] at hadd
      exact hadd.congr fun k ↦ sub_add_cancel (tr.g k) (∇ f (tr.x k))
    have hgnorm_lim : Tendsto (fun k ↦ ‖tr.g k‖) atTop (𝓝 ‖∇ f xBar‖) := hg_lim.norm
    have hgrad_lb : tr.r N₁ + tr.eps N₁ ≤ ‖∇ f xBar‖ := by
      refine ge_of_tendsto hgnorm_lim ?_
      filter_upwards [eventually_ge_atTop N₁] with k hk
      exact (htail k hk).2.2.1.le
    have hgrad_pos : 0 < ‖∇ f xBar‖ := by linarith
    let α : ℝ := (‖∇ f xBar‖ - tr.eps N₁) / ‖∇ f xBar‖
    let gBar : E := α • ∇ f xBar
    have hneg_d_lim : Tendsto (fun k ↦ -tr.d k) atTop (𝓝 gBar) := by
      have hcoeff : Tendsto (fun k ↦ (‖tr.g k‖ - tr.eps N₁) / ‖tr.g k‖) atTop (𝓝 α) :=
        (hgnorm_lim.sub tendsto_const_nhds).div hgnorm_lim hgrad_pos.ne'
      refine (hcoeff.smul hg_lim).congr' ?_
      filter_upwards [eventually_ge_atTop N₁] with k hk
      obtain ⟨hrk, hepsk, hgk_gt, _⟩ := htail k hk
      have hnot_le : ¬ ‖tr.g k‖ ≤ tr.r k + tr.eps k := by rw [hrk, hepsk]; linarith
      rw [tr.d_eq k, ite_eq_right hnot_le, neg_neg, hepsk]
    have hd_lim : Tendsto tr.d atTop (𝓝 (-gBar)) := by
      simpa using hneg_d_lim.neg
    have hnorm_d_lim : Tendsto (fun k ↦ ‖tr.d k‖) atTop (𝓝 ‖gBar‖) := by
      simpa using hneg_d_lim.norm
    have hgBar_lb : tr.r N₁ ≤ ‖gBar‖ := by
      refine ge_of_tendsto hnorm_d_lim ?_
      filter_upwards [eventually_ge_atTop N₁] with k hk
      exact (htail k hk).2.2.2.le
    have hc_lim : Tendsto c atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using ht_zero.const_mul bt.gamma⁻¹)
      · filter_upwards [eventually_ge_atTop N] with k hk
        exact (hc_spec k hk).1.1.le
      · filter_upwards [eventually_ge_atTop N] with k hk
        exact (hc_spec k hk).1.2.le
    have hxtilde_lim : Tendsto (fun k ↦ tr.x k + c k • tr.d k) atTop (𝓝 xBar) := by
      simpa using hx_lim.add (hc_lim.smul hd_lim)
    have hgrad_tilde_lim : Tendsto (fun k ↦ ∇ f (tr.x k + c k • tr.d k))
        atTop (𝓝 (∇ f xBar)) :=
      (hgrad_cont.continuousAt.tendsto).comp hxtilde_lim
    have hinner_lim : Tendsto (fun k ↦ ⟪-tr.d k, ∇ f (tr.x k + c k • tr.d k)⟫)
        atTop (𝓝 ⟪gBar, ∇ f xBar⟫) :=
      hneg_d_lim.inner hgrad_tilde_lim
    have hrhs_lim : Tendsto (fun k ↦ bt.beta * ‖tr.d k‖ ^ 2)
        atTop (𝓝 (bt.beta * ‖gBar‖ ^ 2)) :=
      (hnorm_d_lim.pow 2).const_mul bt.beta
    have hupper : ⟪gBar, ∇ f xBar⟫ ≤ bt.beta * ‖gBar‖ ^ 2 := by
      refine le_of_tendsto_of_tendsto hinner_lim hrhs_lim ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      exact (hc_spec k hk).2
    have hα_pos : 0 < α := div_pos (by linarith) hgrad_pos
    have hα_le : α ≤ 1 := (div_le_one hgrad_pos).2 (by linarith)
    have hgBar_sq : ‖gBar‖ ^ 2 = α ^ 2 * ‖∇ f xBar‖ ^ 2 := by
      simp only [gBar, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
    have hinner_eq : ⟪gBar, ∇ f xBar⟫ = α * ‖∇ f xBar‖ ^ 2 := by
      simp only [gBar, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hlower : ‖gBar‖ ^ 2 ≤ ⟪gBar, ∇ f xBar⟫ := by
      rw [hgBar_sq, hinner_eq]
      have hsq_le : α ^ 2 ≤ α := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    have hgBar_sq_pos : 0 < ‖gBar‖ ^ 2 := sq_pos_of_pos (by linarith)
    have hbeta_lt : bt.beta * ‖gBar‖ ^ 2 < ‖gBar‖ ^ 2 := by nlinarith [bt.beta_mem.2]
    linarith
  exact ⟨hsum, tr.tendsto_eps_zero_iff_infinite_nullIter.2 hinf,
    tr.tendsto_r_zero_iff_infinite_nullIter.2 hinf⟩

/-- Theorem `\ref{convergence 1}`(i)–(ii) (`main.tex:989–1043`), Hilbert-space form without
`[ProperSpace E]`: under backtracking linesearch, `inf f(x^k) > -∞`, and `ρ_k → 0`, we have
`ε_k → 0`, `r_k → 0`, and every accumulation point of `x^k` is stationary for `f`. -/
theorem irgBacktracking_tendsto_eps_r_and_stationary {f : E → ℝ}
    (hf_diff : Differentiable ℝ f) (hgrad_cont : Continuous (∇ f))
    (tr : IRGTrace f) (bt : IRGBacktracking tr)
    (hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k))))
    (hrho : Tendsto tr.rho atTop (𝓝 0)) :
    Tendsto tr.eps atTop (𝓝 0) ∧ Tendsto tr.r atTop (𝓝 0) ∧
      ∀ xBar : E, MapClusterPt xBar atTop tr.x → IsStationaryPoint f xBar := by
  obtain ⟨hsum, heps, hr⟩ :=
    irgBacktracking_summable_and_tendsto hf_diff hgrad_cont tr bt hbdd hrho
  have hd0 : MapClusterPt (0 : E) atTop tr.d :=
    tr.tendsto_eps_zero_iff_mapClusterPt_d_zero.1 heps
  exact ⟨heps, hr, stationary_point_of_linesearch hgrad_cont
    (fun k ↦ (tr.t_pos k).le) tr.x_succ tr.isGradientAssociated hd0 hsum⟩

/-- Theorem `\ref{convergence 1}` (`main.tex:989–1043`): full convergence theorem for Algorithm 1
with backtracking linesearch in a proper Hilbert space (`ℝ^n`), yielding (i) `ε_k → 0` and
`r_k → 0`, (ii) stationarity of all accumulation points, (iii) nonempty compact connected cluster
set when `x^k` is bounded, and (iv) full convergence to any isolated accumulation point. -/
theorem irgBacktracking_convergence [ProperSpace E] {f : E → ℝ}
    (hf_diff : Differentiable ℝ f) (hgrad_cont : Continuous (∇ f))
    (tr : IRGTrace f) (bt : IRGBacktracking tr)
    (hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k))))
    (hrho : Tendsto tr.rho atTop (𝓝 0)) :
    (Tendsto tr.eps atTop (𝓝 0) ∧ Tendsto tr.r atTop (𝓝 0)) ∧
      (∀ xBar : E, MapClusterPt xBar atTop tr.x → IsStationaryPoint f xBar) ∧
      (Bornology.IsBounded (Set.range tr.x) →
        (Optimization.clusterSet tr.x).Nonempty ∧
          IsCompact (Optimization.clusterSet tr.x) ∧
          IsConnected (Optimization.clusterSet tr.x)) ∧
      (∀ xBar : E, MapClusterPt xBar atTop tr.x →
        (∃ r > 0, ∀ y ∈ Metric.closedBall xBar r, MapClusterPt y atTop tr.x → y = xBar) →
        Tendsto tr.x atTop (𝓝 xBar)) := by
  obtain ⟨hsum, heps, hr⟩ :=
    irgBacktracking_summable_and_tendsto hf_diff hgrad_cont tr bt hbdd hrho
  have hd0 : MapClusterPt (0 : E) atTop tr.d :=
    tr.tendsto_eps_zero_iff_mapClusterPt_d_zero.1 heps
  obtain ⟨hstat, hconn, hisol⟩ := stationary_point_theorem_bounded_stepsize hgrad_cont
    (fun k ↦ (tr.t_pos k).le) tr.x_succ tr.isGradientAssociated hd0 hsum ⟨1, bt.t_le_one⟩
  exact ⟨⟨heps, hr⟩, hstat, hconn, hisol⟩

end BacktrackingConvergence

/-! ### Theorem 5.3: diminishing and constant stepsizes -/

section DiminishingAndConstantConvergence

/-- Tail descent inequality for Algorithm 1 under the `L`-descent condition with either
diminishing (`\eqref{diminishing}`) or bounded constant stepsizes (`\eqref{constant}`).
This isolates the common descent estimate used in Theorems `\ref{convergence constant}` and
`\ref{convergence under KL 2}` (`main.tex:1063–1069, 1118–1122`). -/
theorem irg_diminishing_or_constant_step_descent {L : ℝ} {f : E → ℝ}
    (tr : IRGTrace f) (hdesc : DescentCondition L f)
    (hsteps : IsDiminishingStepsize tr.t ∨ ∃ δ δ', IsConstantStepsizeRange L δ δ' tr.t) :
    ∃ δ > 0, ∃ N : ℕ,
      (∀ k ≥ N, tr.t k ≤ (2 - δ) / L) ∧
        ∀ k ≥ N, (δ / 2) * tr.t k * ‖tr.d k‖ ^ 2 ≤ f (tr.x k) - f (tr.x (k + 1)) := by
  rcases descentCondition_iff.1 hdesc with ⟨hL, _, _⟩
  rcases hsteps with hdim | ⟨δ, δ', hconst⟩
  · rcases isDiminishingStepsize_iff.1 hdim with ⟨_, ht_zero, _⟩
    have hpos : 0 < (2 - (1 : ℝ)) / L := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht_zero.eventually (Iio_mem_nhds hpos))
    refine ⟨1, zero_lt_one, N, fun k hk ↦ (hN k hk).le, fun k hk ↦ ?_⟩
    have hstep := f_sub_succ_ge_of_descentCondition (κ := 1) (δ := 1) hdesc
      (by simpa using tr.inner_grad_d_le_neg_norm_sq k) (tr.t_pos k).le
      (by simpa using (hN k hk).le)
    rw [← tr.x_succ k] at hstep
    exact hstep
  · rcases isConstantStepsizeRange_iff.1 hconst with ⟨_, hδ, _, _, hIcc⟩
    refine ⟨δ, hδ, 0, fun k _ ↦ (hIcc k).2, fun k _ ↦ ?_⟩
    have hstep := f_sub_succ_ge_of_descentCondition (κ := 1) (δ := δ) hdesc
      (by simpa using tr.inner_grad_d_le_neg_norm_sq k) (tr.t_pos k).le
      (by simpa using (hIcc k).2)
    rw [← tr.x_succ k] at hstep
    exact hstep

/-- Theorem `\ref{convergence constant}` (`main.tex:1047–1069`), Hilbert-space assertions
without `[ProperSpace E]`: under the `L`-descent condition, diminishing or constant stepsizes,
and `inf f(x^k) > -∞`, we obtain `ε_k → 0`, `r_k → 0`, stationarity of every accumulation point,
and `∇ f(x^k) → 0` under constant stepsizes.

Note: `IRGTrace` already enforces `‖g^k - ∇ f(x^k)‖ ≤ min (ε_k) (ρ_k) ≤ ε_k`, so this statement
strictly generalizes the paper's explicit assumption `ρ_k = ε_k` without restricting `ρ_k`. -/
theorem irg_diminishing_or_constant_tendsto_eps_r_and_stationary {L : ℝ} {f : E → ℝ}
    (hgrad_cont : Continuous (∇ f)) (tr : IRGTrace f) (hdesc : DescentCondition L f)
    (hsteps : IsDiminishingStepsize tr.t ∨ ∃ δ δ', IsConstantStepsizeRange L δ δ' tr.t)
    (hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k)))) :
    (Tendsto tr.eps atTop (𝓝 0) ∧ Tendsto tr.r atTop (𝓝 0)) ∧
      (∀ xBar : E, MapClusterPt xBar atTop tr.x → IsStationaryPoint f xBar) ∧
      ((∃ δ δ', IsConstantStepsizeRange L δ δ' tr.t) →
        Tendsto (fun k ↦ ∇ f (tr.x k)) atTop (𝓝 0)) := by
  obtain ⟨δ, hδ, N, _, hstep⟩ := irg_diminishing_or_constant_step_descent tr hdesc hsteps
  have hsum_scaled : Summable (fun k ↦ (δ / 2) * (tr.t k * ‖tr.d k‖ ^ 2)) :=
    summable_of_nonneg_le_sub_succ_tail (N := N)
      (fun k ↦ mul_nonneg (half_pos hδ).le (mul_nonneg (tr.t_pos k).le (sq_nonneg _)))
      hbdd (fun k hk ↦ by linarith [hstep k hk])
  have hsum : Summable (fun k ↦ tr.t k * ‖tr.d k‖ ^ 2) :=
    (hsum_scaled.mul_left (δ / 2)⁻¹).congr fun k ↦ inv_mul_cancel_left₀ (half_pos hδ).ne' _
  have hnot_sum : ¬ Summable tr.t := not_summable_of_diminishing_or_constant hsteps
  have hinf : (nullIter tr).Infinite := by
    by_contra hnot
    obtain ⟨K, _, htail⟩ := tr.exists_lower_bound_of_finite_nullIter (Set.not_infinite.1 hnot)
    have hrK_pos : 0 < tr.r K := tr.r_pos K
    have hshift : Summable (fun k ↦ tr.t (k + K)) := by
      have hmul : Summable (fun k ↦ tr.r K ^ 2 * tr.t (k + K)) := by
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (sq_nonneg _) (tr.t_pos (k + K)).le)
          (fun k ↦ ?_) ((summable_nat_add_iff K).2 hsum)
        have hsq : tr.r K ^ 2 ≤ ‖tr.d (k + K)‖ ^ 2 :=
          pow_le_pow_left₀ hrK_pos.le (htail (k + K) (Nat.le_add_left K k)).2.2.2.le 2
        calc tr.r K ^ 2 * tr.t (k + K) = tr.t (k + K) * tr.r K ^ 2 := mul_comm _ _
          _ ≤ tr.t (k + K) * ‖tr.d (k + K)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (tr.t_pos (k + K)).le
      exact (hmul.mul_left (tr.r K ^ 2)⁻¹).congr fun k ↦
        inv_mul_cancel_left₀ (sq_pos_of_pos hrK_pos).ne' _
    exact hnot_sum ((summable_nat_add_iff K).1 hshift)
  have heps : Tendsto tr.eps atTop (𝓝 0) := tr.tendsto_eps_zero_iff_infinite_nullIter.2 hinf
  have hr : Tendsto tr.r atTop (𝓝 0) := tr.tendsto_r_zero_iff_infinite_nullIter.2 hinf
  have hd0 : MapClusterPt (0 : E) atTop tr.d :=
    tr.tendsto_eps_zero_iff_mapClusterPt_d_zero.1 heps
  refine ⟨⟨heps, hr⟩,
    stationary_point_of_linesearch hgrad_cont (fun k ↦ (tr.t_pos k).le) tr.x_succ
      tr.isGradientAssociated hd0 hsum, ?_⟩
  rintro ⟨δc, δ', hconst⟩
  rcases isConstantStepsizeRange_iff.1 hconst with ⟨_, _, hδ', _, hIcc⟩
  have hsum_d2 : Summable (fun k ↦ ‖tr.d k‖ ^ 2) := by
    have hmul : Summable (fun k ↦ δ' * ‖tr.d k‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hδ'.le (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hIcc k).1 (sq_nonneg _)) hsum
    exact (hmul.mul_left δ'⁻¹).congr fun k ↦ inv_mul_cancel_left₀ hδ'.ne' _
  have hd_norm_lim : Tendsto (fun k ↦ ‖tr.d k‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsum_d2.tendsto_atTop_zero
    rw [Real.sqrt_zero] at h
    exact h.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hd_lim : Tendsto tr.d atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hd_norm_lim
  have hgrad := (isGradientAssociated_iff.1 tr.isGradientAssociated) Set.univ Set.infinite_univ
    (by simpa [Filter.principal_univ] using hd_lim)
  simpa [Filter.principal_univ] using hgrad

/-- Theorem `\ref{convergence constant}` (`main.tex:1047–1069`): full convergence theorem for
Algorithm 1 under the `L`-descent condition with diminishing or constant stepsizes in a proper
Hilbert space (`ℝ^n`), giving all four conclusions of Theorem `\ref{convergence 1}` plus
`∇ f(x^k) → 0` when constant stepsizes are used.

Note: `IRGTrace` already enforces `‖g^k - ∇ f(x^k)‖ ≤ min (ε_k) (ρ_k) ≤ ε_k`, so this statement
strictly generalizes the paper's explicit assumption `ρ_k = ε_k` without restricting `ρ_k`. -/
theorem irg_diminishing_or_constant_convergence [ProperSpace E] {L : ℝ} {f : E → ℝ}
    (hgrad_cont : Continuous (∇ f)) (tr : IRGTrace f) (hdesc : DescentCondition L f)
    (hsteps : IsDiminishingStepsize tr.t ∨ ∃ δ δ', IsConstantStepsizeRange L δ δ' tr.t)
    (hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k)))) :
    (Tendsto tr.eps atTop (𝓝 0) ∧ Tendsto tr.r atTop (𝓝 0)) ∧
      (∀ xBar : E, MapClusterPt xBar atTop tr.x → IsStationaryPoint f xBar) ∧
      (Bornology.IsBounded (Set.range tr.x) →
        (Optimization.clusterSet tr.x).Nonempty ∧
          IsCompact (Optimization.clusterSet tr.x) ∧
          IsConnected (Optimization.clusterSet tr.x)) ∧
      (∀ xBar : E, MapClusterPt xBar atTop tr.x →
        (∃ r > 0, ∀ y ∈ Metric.closedBall xBar r, MapClusterPt y atTop tr.x → y = xBar) →
        Tendsto tr.x atTop (𝓝 xBar)) ∧
      ((∃ δ δ', IsConstantStepsizeRange L δ δ' tr.t) →
        Tendsto (fun k ↦ ∇ f (tr.x k)) atTop (𝓝 0)) := by
  obtain ⟨δ, hδ, N, hupper, _⟩ := irg_diminishing_or_constant_step_descent tr hdesc hsteps
  have hnot_sum : ¬ Summable tr.t := not_summable_of_diminishing_or_constant hsteps
  obtain ⟨hd0, hstat, hconn, hisol, hgrad0⟩ :=
    convergence_of_descent_linesearch (κ := 1) hgrad_cont tr.x_succ (fun k ↦ (tr.t_pos k).le)
      hbdd hdesc tr.isGradientAssociated tr.isSufficientDescent_one hnot_sum
      ⟨δ, hδ, N, fun k hk ↦ by simpa using hupper k hk⟩
  have heps : Tendsto tr.eps atTop (𝓝 0) :=
    tr.tendsto_eps_zero_iff_mapClusterPt_d_zero.2 hd0
  have hr : Tendsto tr.r atTop (𝓝 0) :=
    tr.tendsto_eps_zero_iff_tendsto_r_zero.1 heps
  refine ⟨⟨heps, hr⟩, hstat, hconn, hisol, ?_⟩
  rintro ⟨_, δ', hconst⟩
  rcases isConstantStepsizeRange_iff.1 hconst with ⟨_, _, hδ', _, hIcc⟩
  exact hgrad0 ⟨δ', hδ', fun k ↦ (hIcc k).1⟩

end DiminishingAndConstantConvergence

/-! ### Lemma 5.4, Theorems 5.5 and 5.6 (KL convergence) -/

section KLConvergence

/-- Lemma `\ref{gradien 3 dk}` (`main.tex:1073–1089`): when `θ < μ` and `ε_k → 0` (which is
equivalent to `r_k → 0` by `IRGTrace.tendsto_eps_zero_iff_tendsto_r_zero`), there exists `N : ℕ`
such that `‖∇ f(x^k)‖ ≤ 3 * ‖d^k‖` for every non-null iteration `k ≥ N`. -/
theorem IRGTrace.eventually_norm_grad_le_three_norm_d {f : E → ℝ}
    (tr : IRGTrace f) (htheta : tr.theta < tr.mu)
    (heps : Tendsto tr.eps atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ k ≥ N, k ∉ nullIter tr → ‖∇ f (tr.x k)‖ ≤ 3 * ‖tr.d k‖ := by
  have hinf : (nullIter tr).Infinite := tr.tendsto_eps_zero_iff_infinite_nullIter.1 heps
  have hnc : Tendsto tr.nullCount atTop atTop := tr.tendsto_nullCount_atTop_iff.2 hinf
  have hratio_nn : 0 ≤ tr.theta / tr.mu := div_nonneg tr.theta_mem.1.le tr.mu_mem.1.le
  have hratio_lt : tr.theta / tr.mu < 1 := (div_lt_one tr.mu_mem.1).2 htheta
  have hpow : Tendsto (fun k ↦ (tr.theta / tr.mu) ^ tr.nullCount k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).comp hnc
  have hscaled : Tendsto (fun k ↦ (tr.eps 0 / tr.r 0) * (tr.theta / tr.mu) ^ tr.nullCount k)
      atTop (𝓝 0) := by
    simpa using hpow.const_mul (tr.eps 0 / tr.r 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hscaled.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨N, fun k hk hk_act ↦ ?_⟩
  have heps_le_r : tr.eps k ≤ tr.r k := by
    have hlt : (tr.eps 0 / tr.r 0) * (tr.theta / tr.mu) ^ tr.nullCount k < 1 := hN k hk
    rw [tr.eps_eq_pow_nullCount k, tr.r_eq_pow_nullCount k]
    have hden_pos : 0 < tr.mu ^ tr.nullCount k * tr.r 0 :=
      mul_pos (pow_pos tr.mu_mem.1 _) tr.r_zero_pos
    have hfrac : (tr.theta ^ tr.nullCount k * tr.eps 0) / (tr.mu ^ tr.nullCount k * tr.r 0) =
        (tr.eps 0 / tr.r 0) * (tr.theta / tr.mu) ^ tr.nullCount k := by
      rw [div_pow]
      ring
    exact ((div_lt_one hden_pos).1 (hfrac.symm ▸ hlt)).le
  have hnot_le : ¬ ‖tr.g k‖ ≤ tr.r k + tr.eps k := fun h ↦
    hk_act (tr.mem_nullIter_iff_norm_g_le.2 h)
  obtain ⟨hd_eq, hr_lt⟩ := tr.norm_d_of_not_null hnot_le
  have htri : ‖∇ f (tr.x k)‖ ≤ ‖tr.g k‖ + ‖tr.g k - ∇ f (tr.x k)‖ := by
    calc ‖∇ f (tr.x k)‖ = ‖tr.g k - (tr.g k - ∇ f (tr.x k))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖tr.g k‖ + ‖tr.g k - ∇ f (tr.x k)‖ := norm_sub_le _ _
  linarith [tr.approx_grad_le_eps k]

private lemma irg_tendsto_of_absilKLAt_of_tail_descent {f : E → ℝ} {xBar : E} {c : ℝ} {N₀ : ℕ}
    (hf_cont : Continuous f) (tr : IRGTrace f) (hc : 0 < c)
    (hdesc_tail : ∀ k ≥ N₀, c * tr.t k * ‖tr.d k‖ ^ 2 ≤ f (tr.x k) - f (tr.x (k + 1)))
    (htheta : tr.theta < tr.mu) (heps : Tendsto tr.eps atTop (𝓝 0))
    (hcluster : MapClusterPt xBar atTop tr.x) (hkl : AbsilKLAt f xBar) :
    Tendsto tr.x atTop (𝓝 xBar) := by
  obtain ⟨N₁, hN₁⟩ := tr.eventually_norm_grad_le_three_norm_d htheta heps
  have hH1 : ∃ N : ℕ, ∀ k ≥ N,
      (c / 3) * ‖∇ f (tr.x k)‖ * ‖tr.x (k + 1) - tr.x k‖ ≤ f (tr.x k) - f (tr.x (k + 1)) := by
    refine ⟨max N₀ N₁, fun k hk ↦ ?_⟩
    by_cases hk_null : k ∈ nullIter tr
    · have hxeq : tr.x (k + 1) = tr.x k := mem_nullIter_iff.1 hk_null
      simp [hxeq]
    · have hgrad_le : ‖∇ f (tr.x k)‖ ≤ 3 * ‖tr.d k‖ :=
        hN₁ k ((le_max_right N₀ N₁).trans hk) hk_null
      have hstep_norm : ‖tr.x (k + 1) - tr.x k‖ = tr.t k * ‖tr.d k‖ := by
        rw [tr.x_succ k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (tr.t_pos k).le]
      have hmul : (c / 3) * ‖∇ f (tr.x k)‖ * ‖tr.x (k + 1) - tr.x k‖ ≤
          c * tr.t k * ‖tr.d k‖ ^ 2 := by
        rw [hstep_norm]
        have h1 : (c / 3) * ‖∇ f (tr.x k)‖ * (tr.t k * ‖tr.d k‖) ≤
            (c / 3) * (3 * ‖tr.d k‖) * (tr.t k * ‖tr.d k‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgrad_le (by positivity))
            (mul_nonneg (tr.t_pos k).le (norm_nonneg _))
        linarith
      exact hmul.trans (hdesc_tail k ((le_max_left N₀ N₁).trans hk))
  have hH2 : ∃ N : ℕ, ∀ k ≥ N, f (tr.x (k + 1)) = f (tr.x k) → tr.x (k + 1) = tr.x k := by
    refine ⟨N₀, fun k hk hfeq ↦ ?_⟩
    have hle : c * tr.t k * ‖tr.d k‖ ^ 2 ≤ 0 := by linarith [hdesc_tail k hk]
    have hct_pos : 0 < c * tr.t k := mul_pos hc (tr.t_pos k)
    have hsq_le : ‖tr.d k‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hct_pos
    have hd_zero : tr.d k = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq_le (sq_nonneg _)))
    rw [tr.x_succ k, hd_zero, smul_zero, add_zero]
  exact tendsto_of_absilKLAt_of_descent hf_cont (by positivity) hH1 hH2 hcluster hkl

/-- Theorem `\ref{convergence under KL}` (`main.tex:1093–1111`): for Algorithm 1 with backtracking
linesearch, `θ < μ`, and `ρ_k → 0`, if `xBar` is an accumulation point of `x^k` at which `f`
satisfies the Absil-type KL property, then `xBar` is stationary and the entire sequence `x^k`
converges to `xBar`. -/
theorem irgBacktracking_tendsto_of_absilKLAt {f : E → ℝ} {xBar : E}
    (hf_diff : Differentiable ℝ f) (hgrad_cont : Continuous (∇ f))
    (tr : IRGTrace f) (bt : IRGBacktracking tr)
    (htheta : tr.theta < tr.mu) (hrho : Tendsto tr.rho atTop (𝓝 0))
    (hcluster : MapClusterPt xBar atTop tr.x) (hkl : AbsilKLAt f xBar) :
    IsStationaryPoint f xBar ∧ Tendsto tr.x atTop (𝓝 xBar) := by
  have hf_cont : Continuous f := hf_diff.continuous
  have hanti : ∀ k ≥ 0, f (tr.x (k + 1)) ≤ f (tr.x k) := fun k _ ↦ by
    have hnn : 0 ≤ bt.beta * tr.t k * ‖tr.d k‖ ^ 2 :=
      mul_nonneg (mul_nonneg bt.beta_mem.1.le (tr.t_pos k).le) (sq_nonneg _)
    linarith [bt.descent_le k]
  have hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k))) :=
    bddBelow_range_of_antitone_tail_of_mapClusterPt hanti
      (hcluster.continuousAt_comp hf_cont.continuousAt)
  obtain ⟨heps, _, hstat_all⟩ :=
    irgBacktracking_tendsto_eps_r_and_stationary hf_diff hgrad_cont tr bt hbdd hrho
  exact ⟨hstat_all xBar hcluster,
    irg_tendsto_of_absilKLAt_of_tail_descent (N₀ := 0) hf_cont tr bt.beta_mem.1
      (fun k _ ↦ bt.descent_le k) htheta heps hcluster hkl⟩

/-- Theorem `\ref{convergence under KL 2}` (`main.tex:1115–1128`): for Algorithm 1 under the
`L`-descent condition with `θ < μ` and either diminishing or constant stepsizes, if `xBar` is an
accumulation point of `x^k` at which `f` satisfies the Absil-type KL property, then `xBar` is
stationary and the entire sequence `x^k` converges to `xBar`.

Note: `IRGTrace` already enforces `‖g^k - ∇ f(x^k)‖ ≤ min (ε_k) (ρ_k) ≤ ε_k`, so this statement
strictly generalizes the paper's explicit assumption `ρ_k = ε_k` without restricting `ρ_k`. -/
theorem irg_diminishing_or_constant_tendsto_of_absilKLAt {L : ℝ} {f : E → ℝ} {xBar : E}
    (hgrad_cont : Continuous (∇ f)) (tr : IRGTrace f) (hdesc : DescentCondition L f)
    (htheta : tr.theta < tr.mu)
    (hsteps : IsDiminishingStepsize tr.t ∨ ∃ δ δ', IsConstantStepsizeRange L δ δ' tr.t)
    (hcluster : MapClusterPt xBar atTop tr.x) (hkl : AbsilKLAt f xBar) :
    IsStationaryPoint f xBar ∧ Tendsto tr.x atTop (𝓝 xBar) := by
  have hf_cont : Continuous f := (descentCondition_iff.1 hdesc).2.1.continuous
  obtain ⟨δ, hδ, N, _, hstep⟩ := irg_diminishing_or_constant_step_descent tr hdesc hsteps
  have hanti : ∀ k ≥ N, f (tr.x (k + 1)) ≤ f (tr.x k) := fun k hk ↦ by
    have hnn : 0 ≤ (δ / 2) * tr.t k * ‖tr.d k‖ ^ 2 :=
      mul_nonneg (mul_nonneg (half_pos hδ).le (tr.t_pos k).le) (sq_nonneg _)
    linarith [hstep k hk]
  have hbdd : BddBelow (Set.range (fun k ↦ f (tr.x k))) :=
    bddBelow_range_of_antitone_tail_of_mapClusterPt hanti
      (hcluster.continuousAt_comp hf_cont.continuousAt)
  obtain ⟨⟨heps, _⟩, hstat_all, _⟩ :=
    irg_diminishing_or_constant_tendsto_eps_r_and_stationary hgrad_cont tr hdesc hsteps hbdd
  exact ⟨hstat_all xBar hcluster,
    irg_tendsto_of_absilKLAt_of_tail_descent hf_cont tr (half_pos hδ) hstep htheta heps
      hcluster hkl⟩

end KLConvergence

end Papers.arxiv_2204_01806
