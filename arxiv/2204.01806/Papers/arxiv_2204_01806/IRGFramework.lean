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

public import Papers.arxiv_2204_01806.Defs

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# General Framework for Inexact Reduced Gradient Methods (`arXiv:2204.01806v1`)

This module formalizes Section 4.2 (Remarks 4.2–4.3, Propositions 4.4, 4.6, 4.7, Corollary 4.8)
and the active subsequence properties (`\eqref{z_k}`–`\eqref{differ}`) from Section 5 of:

- Pham Duy Khanh, Boris S. Mordukhovich, Dat Ba Tran,
  *Inexact reduced gradient methods in nonconvex optimization*, `arXiv:2204.01806v1` (2022).

## Main declarations

- `IRGTrace.eps_pos`, `IRGTrace.r_pos`, `IRGTrace.eps_antitone`, `IRGTrace.r_antitone`,
  `IRGTrace.approx_grad_le_eps`, `IRGTrace.approx_grad_le_rho` — basic invariants of `IRGTrace`.
- `IRGTrace.nullCount`, `IRGTrace.eps_eq_pow_nullCount`, `IRGTrace.r_eq_pow_nullCount`,
  `IRGTrace.tendsto_nullCount_atTop_iff` — null-iteration counter and geometric decay formulas.
- `IRGTrace.norm_grad_le_of_le_r_add_eps`, `IRGTrace.d_eq_reduced_gradient_of_exact` —
  Remark `\ref{remark intu}` (Remark 4.2).
- `IRGTrace.neg_d_eq_projClosedBall_zero`, `IRGTrace.norm_d_of_not_null` —
  Remark `\ref{remark 1}` (Remark 4.3).
- `IRGTrace.inner_grad_d_le_neg_norm_sq`, `IRGTrace.isSufficientDescent_one` —
  Proposition `\ref{prop sufi holds}` (Proposition 4.4).
- `IRGTrace.mem_nullIter_iff_d_eq_zero`, `IRGTrace.mem_nullIter_iff_r_succ`,
  `IRGTrace.mem_nullIter_iff_eps_succ`, `IRGTrace.mem_nullIter_iff_norm_g_le`,
  `IRGTrace.tendsto_eps_zero_iff_infinite_nullIter`,
  `IRGTrace.tendsto_r_zero_iff_infinite_nullIter`,
  `IRGTrace.tendsto_eps_zero_iff_tendsto_r_zero`,
  `IRGTrace.exists_lower_bound_of_finite_nullIter`,
  `IRGTrace.lower_bound_of_finite_nonempty_nullIter`,
  `IRGTrace.stationary_and_eventually_const_of_finite_active`,
  `IRGTrace.stationary_and_eventually_const_of_finite_nonempty_active`,
  `IRGTrace.mapClusterPt_iff_active`, `IRGTrace.tendsto_iff_active` —
  Proposition `\ref{null properties}` (Proposition 4.6).
- `IRGTrace.norm_d_le_norm_g`, `IRGTrace.norm_g_le_norm_d_add`,
  `IRGTrace.tendsto_eps_zero_iff_exists_subseq_g_zero`,
  `IRGTrace.tendsto_g_zero_iff_tendsto_d_zero`,
  `IRGTrace.tendsto_eps_zero_iff_mapClusterPt_d_zero` —
  Proposition `\ref{goes to 0}` (Proposition 4.7).
- `IRGTrace.isGradientAssociated` — Corollary `\ref{overall}` (Corollary 4.8).
- `IRGTrace.activeIdx_strictMono`, `IRGTrace.le_activeIdx`,
  `IRGTrace.activeIdx_not_mem_nullIter`, `IRGTrace.activeSeq_succ_eq`,
  `IRGTrace.activeSeq_succ_ne`, `IRGTrace.mapClusterPt_activeSeq_iff`,
  `IRGTrace.tendsto_activeSeq_iff` — active subsequence properties (`main.tex:1177–1189`).

## Source correspondence

Compiled `main.tex` (`arXiv:2204.01806v1`), Section 4.2 (lines
765–957) and Section 5 active subsequence setup (lines 1177–1189).

## Formalization Notes

None for the results in this file.
-/

public section

open Filter Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2204_01806

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ}

/-! ### Basic invariants and null-iteration count -/

/-- Positivity of the tolerance radii `ε_k > 0` for all `k`. -/
theorem IRGTrace.eps_pos (tr : IRGTrace f) (k : ℕ) : 0 < tr.eps k := by
  induction k with
  | zero => exact tr.eps_zero_pos
  | succ k ih =>
    rw [tr.eps_succ k]
    split_ifs
    · exact mul_pos tr.theta_mem.1 ih
    · exact ih

/-- Positivity of the null-test thresholds `r_k > 0` for all `k`. -/
theorem IRGTrace.r_pos (tr : IRGTrace f) (k : ℕ) : 0 < tr.r k := by
  induction k with
  | zero => exact tr.r_zero_pos
  | succ k ih =>
    rw [tr.r_succ k]
    split_ifs
    · exact mul_pos tr.mu_mem.1 ih
    · exact ih

/-- The tolerance sequence `ε_k` is nonincreasing. -/
theorem IRGTrace.eps_antitone (tr : IRGTrace f) : Antitone tr.eps := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [tr.eps_succ k]
  split_ifs
  · exact mul_le_of_le_one_left (tr.eps_pos k).le tr.theta_mem.2.le
  · exact le_rfl

/-- The threshold sequence `r_k` is nonincreasing. -/
theorem IRGTrace.r_antitone (tr : IRGTrace f) : Antitone tr.r := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [tr.r_succ k]
  split_ifs
  · exact mul_le_of_le_one_left (tr.r_pos k).le tr.mu_mem.2.le
  · exact le_rfl

/-- Inexact gradient error bound `‖g^k - ∇ f(x^k)‖ ≤ ε_k` from Step 1
(`\eqref{calculate approx grad}`). -/
theorem IRGTrace.approx_grad_le_eps (tr : IRGTrace f) (k : ℕ) :
    ‖tr.g k - ∇ f (tr.x k)‖ ≤ tr.eps k :=
  (tr.approx_grad k).trans (min_le_left _ _)

/-- Inexact gradient error bound `‖g^k - ∇ f(x^k)‖ ≤ ρ_k` from Step 1
(`\eqref{calculate approx grad}`). -/
theorem IRGTrace.approx_grad_le_rho (tr : IRGTrace f) (k : ℕ) :
    ‖tr.g k - ∇ f (tr.x k)‖ ≤ tr.rho k :=
  (tr.approx_grad k).trans (min_le_right _ _)

/-- Number of radius-reduction (null) steps strictly before iteration `k`. -/
noncomputable def IRGTrace.nullCount (tr : IRGTrace f) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i ↦ ‖tr.g i‖ ≤ tr.r i + tr.eps i)).card

/-- Definitional equality unfolding `IRGTrace.nullCount`. -/
theorem IRGTrace.nullCount_def (tr : IRGTrace f) (k : ℕ) :
    tr.nullCount k = ((Finset.range k).filter (fun i ↦ ‖tr.g i‖ ≤ tr.r i + tr.eps i)).card := by
  rfl

/-- At iteration `0`, no null steps have occurred. -/
@[simp]
theorem IRGTrace.nullCount_zero (tr : IRGTrace f) : tr.nullCount 0 = 0 := by
  simp [IRGTrace.nullCount_def]

/-- One-step recurrence for `IRGTrace.nullCount`. -/
theorem IRGTrace.nullCount_succ (tr : IRGTrace f) (k : ℕ) :
    tr.nullCount (k + 1) =
      if ‖tr.g k‖ ≤ tr.r k + tr.eps k then tr.nullCount k + 1 else tr.nullCount k := by
  simp only [IRGTrace.nullCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

private theorem IRGTrace.nullCount_mono (tr : IRGTrace f) : Monotone tr.nullCount := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [tr.nullCount_succ k]
  split_ifs
  · exact Nat.le_succ _
  · exact le_rfl

/-- Exact geometric formula `ε_k = θ^{nullCount k} * ε_0`. -/
theorem IRGTrace.eps_eq_pow_nullCount (tr : IRGTrace f) (k : ℕ) :
    tr.eps k = tr.theta ^ tr.nullCount k * tr.eps 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tr.eps_succ k, tr.nullCount_succ k, ih]
    split_ifs
    · rw [pow_succ', mul_assoc]
    · rfl

/-- Exact geometric formula `r_k = μ^{nullCount k} * r_0`. -/
theorem IRGTrace.r_eq_pow_nullCount (tr : IRGTrace f) (k : ℕ) :
    tr.r k = tr.mu ^ tr.nullCount k * tr.r 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tr.r_succ k, tr.nullCount_succ k, ih]
    split_ifs
    · rw [pow_succ', mul_assoc]
    · rfl

/-! ### Remarks 4.2 and 4.3 (`\ref{remark intu}`, `\ref{remark 1}`) -/

/-- Remark 4.2(ii) (`\ref{remark intu}`): whenever `‖g^k‖ ≤ r_k + ε_k`, the exact gradient satisfies
`‖∇ f(x^k)‖ ≤ r_k + 2 ε_k`. -/
theorem IRGTrace.norm_grad_le_of_le_r_add_eps (tr : IRGTrace f) {k : ℕ}
    (h : ‖tr.g k‖ ≤ tr.r k + tr.eps k) :
    ‖∇ f (tr.x k)‖ ≤ tr.r k + 2 * tr.eps k := by
  have hdiff : ‖tr.g k - ∇ f (tr.x k)‖ ≤ tr.eps k := tr.approx_grad_le_eps k
  have htri : ‖∇ f (tr.x k)‖ ≤ ‖tr.g k‖ + ‖tr.g k - ∇ f (tr.x k)‖ := by
    calc ‖∇ f (tr.x k)‖ = ‖tr.g k - (tr.g k - ∇ f (tr.x k))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖tr.g k‖ + ‖tr.g k - ∇ f (tr.x k)‖ := norm_sub_le _ _
  linarith

/-- Remark 4.2(iii) (`\eqref{reduced gradient}`): in the exact-gradient case `g^k = ∇ f(x^k)`,
every nonzero direction is the reduced negative gradient. -/
theorem IRGTrace.d_eq_reduced_gradient_of_exact (tr : IRGTrace f) {k : ℕ}
    (hexact : tr.g k = ∇ f (tr.x k)) (hd : tr.d k ≠ 0) :
    tr.d k = -(((‖∇ f (tr.x k)‖ - tr.eps k) / ‖∇ f (tr.x k)‖) • ∇ f (tr.x k)) := by
  have hnot : ¬ ‖tr.g k‖ ≤ tr.r k + tr.eps k := by
    intro hle
    apply hd
    rw [tr.d_eq k, ite_eq_left hle]
  rw [tr.d_eq k, ite_eq_right hnot, hexact]

/-- Remark 4.3(i) (`\ref{remark 1}`): whenever `d^k ≠ 0`, `-d^k` is the metric projection of `0`
onto the closed ball `closedBall (g^k) ε_k`. -/
theorem IRGTrace.neg_d_eq_projClosedBall_zero (tr : IRGTrace f) {k : ℕ} (hd : tr.d k ≠ 0) :
    -tr.d k = TauCeti.projClosedBall (tr.g k) (tr.eps k) 0 := by
  have hnot : ¬ ‖tr.g k‖ ≤ tr.r k + tr.eps k := by
    intro hle
    apply hd
    rw [tr.d_eq k, ite_eq_left hle]
  have hgt : tr.r k + tr.eps k < ‖tr.g k‖ := not_le.mp hnot
  have heps_lt : tr.eps k < ‖(0 : E) - tr.g k‖ := by
    rw [zero_sub, norm_neg]
    linarith [tr.r_pos k]
  have hg_pos : 0 < ‖tr.g k‖ := by linarith [tr.r_pos k, tr.eps_pos k]
  have hg_ne : ‖tr.g k‖ ≠ 0 := hg_pos.ne'
  rw [tr.d_eq k, ite_eq_right hnot, neg_neg, TauCeti.projClosedBall_of_lt_norm_sub heps_lt,
    zero_sub, norm_neg, smul_neg, ← sub_eq_add_neg]
  calc ((‖tr.g k‖ - tr.eps k) / ‖tr.g k‖) • tr.g k
      = (1 - tr.eps k / ‖tr.g k‖) • tr.g k := by
        congr 1
        field_simp [hg_ne]
    _ = tr.g k - (tr.eps k / ‖tr.g k‖) • tr.g k := by
        rw [sub_smul, one_smul]

/-- Norm identity and strict lower bound for a non-null direction (`Remark 4.3`, `main.tex:902`):
if `¬ ‖g^k‖ ≤ r_k + ε_k`, then `‖d^k‖ = ‖g^k‖ - ε_k` and `r_k < ‖d^k‖`. -/
theorem IRGTrace.norm_d_of_not_null (tr : IRGTrace f) {k : ℕ}
    (h : ¬ ‖tr.g k‖ ≤ tr.r k + tr.eps k) :
    ‖tr.d k‖ = ‖tr.g k‖ - tr.eps k ∧ tr.r k < ‖tr.d k‖ := by
  have hgt : tr.r k + tr.eps k < ‖tr.g k‖ := not_le.mp h
  have hg_pos : 0 < ‖tr.g k‖ := by linarith [tr.r_pos k, tr.eps_pos k]
  have hsub_pos : 0 < ‖tr.g k‖ - tr.eps k := by linarith [tr.r_pos k]
  have hnorm : ‖tr.d k‖ = ‖tr.g k‖ - tr.eps k := by
    rw [tr.d_eq k, ite_eq_right h, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hsub_pos.le
      hg_pos.le), div_mul_cancel₀ _ hg_pos.ne']
  exact ⟨hnorm, by linarith⟩

/-! ### Proposition 4.4 (`\ref{prop sufi holds}`): sufficient descent -/

/-- Proposition 4.4 (`\eqref{sufi des holds}`): for every `k`,
`⟪∇ f(x^k), d^k⟫ ≤ -‖d^k‖ ^ 2`. -/
theorem IRGTrace.inner_grad_d_le_neg_norm_sq (tr : IRGTrace f) (k : ℕ) :
    ⟪∇ f (tr.x k), tr.d k⟫ ≤ -‖tr.d k‖ ^ 2 := by
  by_cases hd : tr.d k = 0
  · simp [hd]
  · have hproj : -tr.d k = TauCeti.projClosedBall (tr.g k) (tr.eps k) 0 :=
      tr.neg_d_eq_projClosedBall_zero hd
    have hmem : ∇ f (tr.x k) ∈ Metric.closedBall (tr.g k) (tr.eps k) := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact tr.approx_grad_le_eps k
    have hineq := TauCeti.inner_sub_projClosedBall_nonpos (tr.g k) (tr.eps k) 0 hmem
    rw [← hproj, zero_sub, sub_neg_eq_add, neg_neg, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm] at hineq
    linarith

/-- Proposition 4.4 (`\ref{prop sufi holds}`): the direction sequence `d^k` satisfies the
sufficient descent condition with constant `κ = 1`. -/
theorem IRGTrace.isSufficientDescent_one (tr : IRGTrace f) :
    IsSufficientDescent f tr.x tr.d 1 := by
  rw [isSufficientDescent_iff]
  refine ⟨zero_lt_one, fun k ↦ ?_⟩
  simpa using tr.inner_grad_d_le_neg_norm_sq k

/-! ### Proposition 4.6 (`\ref{null properties}`): properties of null iterations -/

/-- Proposition 4.6(i) (`\eqref{alter condi for null}`): `k ∈ 𝒩 ↔ d^k = 0`. -/
theorem IRGTrace.mem_nullIter_iff_d_eq_zero (tr : IRGTrace f) {k : ℕ} :
    k ∈ nullIter tr ↔ tr.d k = 0 := by
  rw [mem_nullIter_iff, tr.x_succ k, add_eq_left, smul_eq_zero,
    or_iff_right (tr.t_pos k).ne']

/-- Proposition 4.6(i) (`\eqref{alter condi for null}`): `k ∈ 𝒩 ↔ ‖g^k‖ ≤ r_k + ε_k`. -/
theorem IRGTrace.mem_nullIter_iff_norm_g_le (tr : IRGTrace f) {k : ℕ} :
    k ∈ nullIter tr ↔ ‖tr.g k‖ ≤ tr.r k + tr.eps k := by
  rw [tr.mem_nullIter_iff_d_eq_zero]
  constructor
  · intro hd
    by_contra hnot
    have hlt := (tr.norm_d_of_not_null hnot).2
    rw [hd, norm_zero] at hlt
    linarith [tr.r_pos k]
  · intro hle
    rw [tr.d_eq k, ite_eq_left hle]

/-- Proposition 4.6(i) (`\eqref{alter condi for null}`): `k ∈ 𝒩 ↔ r_{k+1} = μ r_k`. -/
theorem IRGTrace.mem_nullIter_iff_r_succ (tr : IRGTrace f) {k : ℕ} :
    k ∈ nullIter tr ↔ tr.r (k + 1) = tr.mu * tr.r k := by
  rw [tr.mem_nullIter_iff_norm_g_le, tr.r_succ k]
  split_ifs with h
  · simp [h]
  · simp only [h, false_iff]
    intro heq
    have hlt : tr.mu * tr.r k < 1 * tr.r k :=
      mul_lt_mul_of_pos_right tr.mu_mem.2 (tr.r_pos k)
    linarith

/-- Proposition 4.6(i) (`\eqref{alter condi for null}`): `k ∈ 𝒩 ↔ ε_{k+1} = θ ε_k`. -/
theorem IRGTrace.mem_nullIter_iff_eps_succ (tr : IRGTrace f) {k : ℕ} :
    k ∈ nullIter tr ↔ tr.eps (k + 1) = tr.theta * tr.eps k := by
  rw [tr.mem_nullIter_iff_norm_g_le, tr.eps_succ k]
  split_ifs with h
  · simp [h]
  · simp only [h, false_iff]
    intro heq
    have hlt : tr.theta * tr.eps k < 1 * tr.eps k :=
      mul_lt_mul_of_pos_right tr.theta_mem.2 (tr.eps_pos k)
    linarith

/-- The null-iteration counter diverges to `+∞` if and only if the set of null iterations is
infinite. -/
theorem IRGTrace.tendsto_nullCount_atTop_iff (tr : IRGTrace f) :
    Tendsto tr.nullCount atTop atTop ↔ (nullIter tr).Infinite := by
  classical
  have hcard : ∀ k : ℕ,
      tr.nullCount k = ((Finset.range k).filter (fun i ↦ i ∈ nullIter tr)).card := by
    intro k
    rw [IRGTrace.nullCount_def]
    congr 1
    ext i
    simp [tr.mem_nullIter_iff_norm_g_le]
  constructor
  · intro htend
    by_contra hnot
    rw [Set.not_infinite] at hnot
    have hle : ∀ k : ℕ, tr.nullCount k ≤ hnot.toFinset.card := by
      intro k
      rw [hcard k]
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      exact hnot.mem_toFinset.mpr hi.2
    obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp htend) (hnot.toFinset.card + 1)
    have hcontra := hk k le_rfl
    have := hle k
    omega
  · intro hinf
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq M
    refine ⟨s.sup id + 1, fun n hn ↦ ?_⟩
    have hsub : s ⊆ (Finset.range (s.sup id + 1)).filter (fun i ↦ i ∈ nullIter tr) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), hs_sub hi⟩
    have hle1 : M ≤ tr.nullCount (s.sup id + 1) := by
      rw [← hs_card, hcard]
      exact Finset.card_le_card hsub
    exact hle1.trans (tr.nullCount_mono hn)

private theorem IRGTrace.tendsto_geom_nullCount_zero_iff (tr : IRGTrace f)
    {c a₀ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (ha₀ : 0 < a₀) :
    Tendsto (fun k ↦ c ^ tr.nullCount k * a₀) atTop (𝓝 0) ↔ (nullIter tr).Infinite := by
  constructor
  · intro htend
    by_contra hnot
    rw [Set.not_infinite] at hnot
    have hle : ∀ k : ℕ, tr.nullCount k ≤ hnot.toFinset.card := by
      intro k
      rw [IRGTrace.nullCount_def]
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      exact hnot.mem_toFinset.mpr (tr.mem_nullIter_iff_norm_g_le.mpr hi.2)
    have hlb : ∀ k : ℕ, c ^ hnot.toFinset.card * a₀ ≤ c ^ tr.nullCount k * a₀ := fun k ↦
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hc.1.le hc.2.le (hle k)) ha₀.le
    have hzero : c ^ hnot.toFinset.card * a₀ ≤ 0 :=
      ge_of_tendsto' htend hlb
    have hpos : 0 < c ^ hnot.toFinset.card * a₀ := mul_pos (pow_pos hc.1 _) ha₀
    linarith
  · intro hinf
    have hnc : Tendsto tr.nullCount atTop atTop := tr.tendsto_nullCount_atTop_iff.mpr hinf
    have hpow : Tendsto (fun n : ℕ ↦ c ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2
    simpa using (hpow.comp hnc).mul_const a₀

/-- Proposition 4.6(ii) (`\ref{null properties}`): `ε_k → 0` iff `𝒩` is infinite. -/
theorem IRGTrace.tendsto_eps_zero_iff_infinite_nullIter (tr : IRGTrace f) :
    Tendsto tr.eps atTop (𝓝 0) ↔ (nullIter tr).Infinite := by
  have heq : tr.eps = fun k ↦ tr.theta ^ tr.nullCount k * tr.eps 0 :=
    funext tr.eps_eq_pow_nullCount
  rw [heq]
  exact tr.tendsto_geom_nullCount_zero_iff tr.theta_mem tr.eps_zero_pos

/-- Proposition 4.6(ii) (`\ref{null properties}`): `r_k → 0` iff `𝒩` is infinite. -/
theorem IRGTrace.tendsto_r_zero_iff_infinite_nullIter (tr : IRGTrace f) :
    Tendsto tr.r atTop (𝓝 0) ↔ (nullIter tr).Infinite := by
  have heq : tr.r = fun k ↦ tr.mu ^ tr.nullCount k * tr.r 0 :=
    funext tr.r_eq_pow_nullCount
  rw [heq]
  exact tr.tendsto_geom_nullCount_zero_iff tr.mu_mem tr.r_zero_pos

/-- Proposition 4.6(ii) (`\ref{null properties}`): `ε_k → 0` iff `r_k → 0`. -/
theorem IRGTrace.tendsto_eps_zero_iff_tendsto_r_zero (tr : IRGTrace f) :
    Tendsto tr.eps atTop (𝓝 0) ↔ Tendsto tr.r atTop (𝓝 0) :=
  tr.tendsto_eps_zero_iff_infinite_nullIter.trans tr.tendsto_r_zero_iff_infinite_nullIter.symm

private theorem IRGTrace.tail_bounds_of_nullIter_lt (tr : IRGTrace f) {N : ℕ}
    (hN : ∀ k ∈ nullIter tr, k < N) :
    ∀ k ≥ N, tr.r k = tr.r N ∧ tr.eps k = tr.eps N ∧
      tr.r N + tr.eps N < ‖tr.g k‖ ∧ tr.r N < ‖tr.d k‖ := by
  have hnot : ∀ m ≥ N, ¬ ‖tr.g m‖ ≤ tr.r m + tr.eps m := by
    intro m hm hle
    have hmem : m ∈ nullIter tr := tr.mem_nullIter_iff_norm_g_le.mpr hle
    exact absurd (hN m hmem) (not_lt.mpr hm)
  have hconst : ∀ k ≥ N, tr.r k = tr.r N ∧ tr.eps k = tr.eps N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ m hm ih =>
      refine ⟨?_, ?_⟩
      · rw [tr.r_succ m, ite_eq_right (hnot m hm), ih.1]
      · rw [tr.eps_succ m, ite_eq_right (hnot m hm), ih.2]
  intro k hk
  obtain ⟨hr, he⟩ := hconst k hk
  have hgt : tr.r k + tr.eps k < ‖tr.g k‖ := not_le.mp (hnot k hk)
  have hd_gt : tr.r k < ‖tr.d k‖ := (tr.norm_d_of_not_null (hnot k hk)).2
  rw [hr, he] at hgt
  rw [hr] at hd_gt
  exact ⟨hr, he, hgt, hd_gt⟩

/-- Proposition 4.6(iii) (`\ref{null properties}`), explicit `N = max 𝒩 + 1` form when `𝒩` is
finite and nonempty (`main.tex:891`). -/
theorem IRGTrace.lower_bound_of_finite_nonempty_nullIter (tr : IRGTrace f)
    (hfin : (nullIter tr).Finite) (hne : (nullIter tr).Nonempty) :
    let N := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1
    ∀ k ≥ N, tr.r k = tr.r N ∧ tr.eps k = tr.eps N ∧
      tr.r N + tr.eps N < ‖tr.g k‖ ∧ tr.r N < ‖tr.d k‖ := by
  intro N
  refine tr.tail_bounds_of_nullIter_lt fun k hk ↦ ?_
  exact Nat.lt_succ_of_le (Finset.le_max' _ _ (hfin.mem_toFinset.mpr hk))

/-- Proposition 4.6(iii) (`\ref{null properties}`): if `𝒩` is finite, there exists `N` strictly
above all null iterations such that for all `k ≥ N`, `r_k = r_N`, `ε_k = ε_N`,
`r_N + ε_N < ‖g^k‖`, and `r_N < ‖d^k‖`. -/
theorem IRGTrace.exists_lower_bound_of_finite_nullIter (tr : IRGTrace f)
    (hfin : (nullIter tr).Finite) :
    ∃ N : ℕ, (∀ k ∈ nullIter tr, k < N) ∧
      (∀ k ≥ N, tr.r k = tr.r N ∧ tr.eps k = tr.eps N ∧
        tr.r N + tr.eps N < ‖tr.g k‖ ∧ tr.r N < ‖tr.d k‖) := by
  by_cases hne : (nullIter tr).Nonempty
  · let N := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1
    have hlt : ∀ k ∈ nullIter tr, k < N := fun k hk ↦
      Nat.lt_succ_of_le (Finset.le_max' _ _ (hfin.mem_toFinset.mpr hk))
    exact ⟨N, hlt, tr.tail_bounds_of_nullIter_lt hlt⟩
  · have hlt : ∀ k ∈ nullIter tr, k < 0 := fun k hk ↦ absurd ⟨k, hk⟩ hne
    exact ⟨0, hlt, tr.tail_bounds_of_nullIter_lt hlt⟩

private theorem IRGTrace.eq_of_nullIter_Ico (tr : IRGTrace f) {a b : ℕ} (hab : a ≤ b)
    (hnull : ∀ i, a ≤ i → i < b → i ∈ nullIter tr) : tr.x b = tr.x a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hm_null : m ∈ nullIter tr := hnull m hm (Nat.lt_succ_self m)
    rw [mem_nullIter_iff.mp hm_null]
    exact ih fun i hai him ↦ hnull i hai (Nat.lt_succ_of_lt him)

private theorem IRGTrace.stationary_and_eventually_const_of_active_lt (tr : IRGTrace f)
    (hfin : (nullIter tr)ᶜ.Finite) {K : ℕ} (hK : ∀ k ∈ (nullIter tr)ᶜ, k < K) :
    IsStationaryPoint f (tr.x K) ∧ ∀ k ≥ K, tr.x k = tr.x K := by
  have hnull : ∀ k ≥ K, k ∈ nullIter tr := by
    intro k hk
    by_contra hnot
    exact absurd (hK k hnot) (not_lt.mpr hk)
  have hconst : ∀ k ≥ K, tr.x k = tr.x K := fun k hk ↦
    tr.eq_of_nullIter_Ico hk fun i hi _ ↦ hnull i hi
  have hinf : (nullIter tr).Infinite := by
    simpa only [compl_compl] using hfin.infinite_compl
  have heps : Tendsto tr.eps atTop (𝓝 0) :=
    tr.tendsto_eps_zero_iff_infinite_nullIter.mpr hinf
  have hr : Tendsto tr.r atTop (𝓝 0) :=
    tr.tendsto_r_zero_iff_infinite_nullIter.mpr hinf
  have hbound : ∀ᶠ k in atTop, ‖∇ f (tr.x K)‖ ≤ tr.r k + 2 * tr.eps k := by
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [← hconst k hk]
    exact tr.norm_grad_le_of_le_r_add_eps (tr.mem_nullIter_iff_norm_g_le.mp (hnull k hk))
  have hlim : Tendsto (fun k ↦ tr.r k + 2 * tr.eps k) atTop (𝓝 0) := by
    simpa using hr.add (heps.const_mul 2)
  have hnorm_le : ‖∇ f (tr.x K)‖ ≤ 0 := ge_of_tendsto hlim hbound
  have hgrad : ∇ f (tr.x K) = 0 := norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _))
  exact ⟨isStationaryPoint_iff.mpr hgrad, hconst⟩

/-- Proposition 4.6(iv) (`\ref{null properties}`), explicit `K = max (ℕ \ 𝒩) + 1` form when
`ℕ \ 𝒩` is finite and nonempty (`main.tex:893`). -/
theorem IRGTrace.stationary_and_eventually_const_of_finite_nonempty_active (tr : IRGTrace f)
    (hfin : (nullIter tr)ᶜ.Finite) (hne : (nullIter tr)ᶜ.Nonempty) :
    let K := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1
    IsStationaryPoint f (tr.x K) ∧ ∀ k ≥ K, tr.x k = tr.x K := by
  intro K
  refine tr.stationary_and_eventually_const_of_active_lt hfin fun k hk ↦ ?_
  exact Nat.lt_succ_of_le (Finset.le_max' _ _ (hfin.mem_toFinset.mpr hk))

/-- Proposition 4.6(iv) (`\ref{null properties}`), finite active set case: `x^k` becomes constant
at a stationary point `x^K` after finitely many active iterations. -/
theorem IRGTrace.stationary_and_eventually_const_of_finite_active (tr : IRGTrace f)
    (hfin : (nullIter tr)ᶜ.Finite) :
    ∃ K : ℕ, (∀ k ∈ (nullIter tr)ᶜ, k < K) ∧
      IsStationaryPoint f (tr.x K) ∧ ∀ k ≥ K, tr.x k = tr.x K := by
  by_cases hne : (nullIter tr)ᶜ.Nonempty
  · let K := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1
    have hlt : ∀ k ∈ (nullIter tr)ᶜ, k < K := fun k hk ↦
      Nat.lt_succ_of_le (Finset.le_max' _ _ (hfin.mem_toFinset.mpr hk))
    exact ⟨K, hlt, tr.stationary_and_eventually_const_of_active_lt hfin hlt⟩
  · have hlt : ∀ k ∈ (nullIter tr)ᶜ, k < 0 := fun k hk ↦ absurd ⟨k, hk⟩ hne
    exact ⟨0, hlt, tr.stationary_and_eventually_const_of_active_lt hfin hlt⟩

private theorem IRGTrace.exists_active_ge_eq (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite)
    (n : ℕ) : ∃ m ≥ n, m ∈ (nullIter tr)ᶜ ∧ tr.x m = tr.x n := by
  classical
  have hex : ∃ m : ℕ, n ≤ m ∧ m ∈ (nullIter tr)ᶜ := by
    obtain ⟨m, hm_mem, hm_gt⟩ := hinf.exists_gt n
    exact ⟨m, hm_gt.le, hm_mem⟩
  let m := Nat.find hex
  have hm_spec : n ≤ m ∧ m ∈ (nullIter tr)ᶜ := Nat.find_spec hex
  have hmin : ∀ i, n ≤ i → i < m → i ∈ nullIter tr := by
    intro i hni him
    by_contra hnot
    exact Nat.find_min hex him ⟨hni, hnot⟩
  exact ⟨m, hm_spec.1, hm_spec.2, tr.eq_of_nullIter_Ico hm_spec.1 hmin⟩

/-- Proposition 4.6(iv) (`\ref{null properties}`), infinite active set case: accumulation points
of `x^k` coincide with accumulation points along the active indices `ℕ \ 𝒩`. -/
theorem IRGTrace.mapClusterPt_iff_active (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite)
    (xBar : E) :
    MapClusterPt xBar atTop tr.x ↔ MapClusterPt xBar (atTop ⊓ 𝓟 (nullIter tr)ᶜ) tr.x := by
  constructor
  · intro hcl
    rw [mapClusterPt_iff_frequently] at hcl ⊢
    intro U hU
    rw [frequently_inf_principal, frequently_atTop]
    intro N
    obtain ⟨K, hKN, hKU⟩ := frequently_atTop.mp (hcl U hU) N
    obtain ⟨m, hmK, hm_act, hxm⟩ := tr.exists_active_ge_eq hinf K
    exact ⟨m, hKN.trans hmK, hm_act, hxm.symm ▸ hKU⟩
  · intro hcl
    exact hcl.mono inf_le_left

/-- Proposition 4.6(iv) (`\ref{null properties}`), infinite active set case: full-sequence
convergence `x^k → xBar` is equivalent to convergence along `ℕ \ 𝒩`. -/
theorem IRGTrace.tendsto_iff_active (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite)
    (xBar : E) :
    Tendsto tr.x atTop (𝓝 xBar) ↔ Tendsto tr.x (atTop ⊓ 𝓟 (nullIter tr)ᶜ) (𝓝 xBar) := by
  constructor
  · intro htend
    exact htend.mono_left inf_le_left
  · intro htend
    rw [tendsto_def] at htend ⊢
    intro U hU
    have hev : ∀ᶠ k in atTop, k ∈ (nullIter tr)ᶜ → tr.x k ∈ U :=
      eventually_inf_principal.mp (htend U hU)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    rw [mem_atTop_sets]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨m, hmn, hm_act, hxm⟩ := tr.exists_active_ge_eq hinf n
    change tr.x n ∈ U
    rw [← hxm]
    exact hN m (hn.trans hmn) hm_act

/-! ### Proposition 4.7 (`\ref{goes to 0}`) and Corollary 4.8 (`\ref{overall}`) -/

private theorem neBot_atTop_inf_principal_of_infinite {J : Set ℕ} (hJ : J.Infinite) :
    (atTop ⊓ 𝓟 J).NeBot := by
  rw [inf_principal_neBot_iff]
  intro s hs
  obtain ⟨N, hN⟩ := mem_atTop_sets.mp hs
  obtain ⟨k, hkJ, hkN⟩ := hJ.exists_gt N
  exact ⟨k, hN k hkN.le, hkJ⟩

/-- Left inequality of Proposition 4.7 (`\eqref{nx1}`): `‖d^k‖ ≤ ‖g^k‖`. -/
theorem IRGTrace.norm_d_le_norm_g (tr : IRGTrace f) (k : ℕ) : ‖tr.d k‖ ≤ ‖tr.g k‖ := by
  by_cases h : ‖tr.g k‖ ≤ tr.r k + tr.eps k
  · rw [tr.d_eq k, ite_eq_left h, norm_zero]
    exact norm_nonneg _
  · rw [(tr.norm_d_of_not_null h).1]
    linarith [tr.eps_pos k]

/-- Right inequality of Proposition 4.7 (`\eqref{nx1}`): `‖g^k‖ ≤ ‖d^k‖ + ε_k + r_k`. -/
theorem IRGTrace.norm_g_le_norm_d_add (tr : IRGTrace f) (k : ℕ) :
    ‖tr.g k‖ ≤ ‖tr.d k‖ + tr.eps k + tr.r k := by
  by_cases h : ‖tr.g k‖ ≤ tr.r k + tr.eps k
  · rw [tr.d_eq k, ite_eq_left h, norm_zero]
    linarith
  · rw [(tr.norm_d_of_not_null h).1]
    linarith [tr.r_pos k]

/-- Proposition 4.7(i) (`\ref{goes to 0}`): `ε_k → 0` iff `g^k → 0` along some infinite index
set `J`. -/
theorem IRGTrace.tendsto_eps_zero_iff_exists_subseq_g_zero (tr : IRGTrace f) :
    Tendsto tr.eps atTop (𝓝 0) ↔
      ∃ J : Set ℕ, J.Infinite ∧ Tendsto tr.g (atTop ⊓ 𝓟 J) (𝓝 0) := by
  constructor
  · intro heps
    have hinf : (nullIter tr).Infinite := tr.tendsto_eps_zero_iff_infinite_nullIter.mp heps
    have hr : Tendsto tr.r atTop (𝓝 0) := tr.tendsto_eps_zero_iff_tendsto_r_zero.mp heps
    refine ⟨nullIter tr, hinf, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun k ↦ tr.r k + tr.eps k) (atTop ⊓ 𝓟 (nullIter tr)) (𝓝 0) := by
      simpa using (hr.add heps).mono_left (inf_le_left : atTop ⊓ 𝓟 (nullIter tr) ≤ atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun k hk ↦ tr.mem_nullIter_iff_norm_g_le.mp hk
  · rintro ⟨J, hJ, hg⟩
    by_contra hnot
    have hfin : (nullIter tr).Finite := by
      rwa [tr.tendsto_eps_zero_iff_infinite_nullIter, Set.not_infinite] at hnot
    obtain ⟨N, _, htail⟩ := tr.exists_lower_bound_of_finite_nullIter hfin
    have : (atTop ⊓ 𝓟 J).NeBot := neBot_atTop_inf_principal_of_infinite hJ
    have hnorm : Tendsto (fun k ↦ ‖tr.g k‖) (atTop ⊓ 𝓟 J) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hg
    have hlb : ∀ᶠ k in atTop ⊓ 𝓟 J, tr.r N + tr.eps N ≤ ‖tr.g k‖ := by
      filter_upwards [Filter.mem_inf_of_left (eventually_ge_atTop N)] with k hk
      exact (htail k hk).2.2.1.le
    have hle : tr.r N + tr.eps N ≤ 0 := ge_of_tendsto hnorm hlb
    linarith [tr.r_pos N, tr.eps_pos N]

/-- Proposition 4.7(ii) (`\ref{goes to 0}`): along any infinite index set `J`, `g^k → 0` if and
only if `d^k → 0`. -/
theorem IRGTrace.tendsto_g_zero_iff_tendsto_d_zero (tr : IRGTrace f) {J : Set ℕ}
    (hJ : J.Infinite) :
    Tendsto tr.g (atTop ⊓ 𝓟 J) (𝓝 0) ↔ Tendsto tr.d (atTop ⊓ 𝓟 J) (𝓝 0) := by
  constructor
  · intro hg
    rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ tr.norm_d_le_norm_g k) hg
  · intro hd
    have hinf : (nullIter tr).Infinite := by
      by_contra hnot
      rw [Set.not_infinite] at hnot
      obtain ⟨N, _, htail⟩ := tr.exists_lower_bound_of_finite_nullIter hnot
      have : (atTop ⊓ 𝓟 J).NeBot := neBot_atTop_inf_principal_of_infinite hJ
      have hnorm : Tendsto (fun k ↦ ‖tr.d k‖) (atTop ⊓ 𝓟 J) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hd
      have hlb : ∀ᶠ k in atTop ⊓ 𝓟 J, tr.r N ≤ ‖tr.d k‖ := by
        filter_upwards [Filter.mem_inf_of_left (eventually_ge_atTop N)] with k hk
        exact (htail k hk).2.2.2.le
      have hle : tr.r N ≤ 0 := ge_of_tendsto hnorm hlb
      linarith [tr.r_pos N]
    have heps : Tendsto tr.eps (atTop ⊓ 𝓟 J) (𝓝 0) :=
      (tr.tendsto_eps_zero_iff_infinite_nullIter.mpr hinf).mono_left inf_le_left
    have hr : Tendsto tr.r (atTop ⊓ 𝓟 J) (𝓝 0) :=
      (tr.tendsto_r_zero_iff_infinite_nullIter.mpr hinf).mono_left inf_le_left
    rw [tendsto_zero_iff_norm_tendsto_zero] at hd ⊢
    have hsum : Tendsto (fun k ↦ ‖tr.d k‖ + tr.eps k + tr.r k) (atTop ⊓ 𝓟 J) (𝓝 0) := by
      simpa using (hd.add heps).add hr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ tr.norm_g_le_norm_d_add k) hsum

/-- Equivalent cluster-point form of Proposition 4.7: `ε_k → 0` iff `0` is a cluster point of
the direction sequence `d^k`. -/
theorem IRGTrace.tendsto_eps_zero_iff_mapClusterPt_d_zero (tr : IRGTrace f) :
    Tendsto tr.eps atTop (𝓝 0) ↔ MapClusterPt (0 : E) atTop tr.d := by
  constructor
  · intro heps
    have hinf : (nullIter tr).Infinite := tr.tendsto_eps_zero_iff_infinite_nullIter.mp heps
    rw [mapClusterPt_iff_frequently]
    intro U hU
    rw [frequently_atTop]
    intro N
    obtain ⟨k, hk_mem, hk_gt⟩ := hinf.exists_gt N
    refine ⟨k, hk_gt.le, ?_⟩
    rw [tr.mem_nullIter_iff_d_eq_zero.mp hk_mem]
    exact mem_of_mem_nhds hU
  · intro hcl
    by_contra hnot
    have hfin : (nullIter tr).Finite := by
      rwa [tr.tendsto_eps_zero_iff_infinite_nullIter, Set.not_infinite] at hnot
    obtain ⟨N, _, htail⟩ := tr.exists_lower_bound_of_finite_nullIter hfin
    rw [mapClusterPt_iff_frequently] at hcl
    have hfreq := hcl (Metric.ball (0 : E) (tr.r N)) (Metric.ball_mem_nhds 0 (tr.r_pos N))
    obtain ⟨k, hkN, hball⟩ := frequently_atTop.mp hfreq N
    rw [Metric.mem_ball, dist_zero_right] at hball
    linarith [(htail k hkN).2.2.2]

/-- Corollary 4.8 (`\ref{overall}`): the direction sequence `d^k` generated by Algorithm 1 is
gradient associated with `x^k`. -/
theorem IRGTrace.isGradientAssociated (tr : IRGTrace f) :
    IsGradientAssociated f tr.x tr.d := by
  rw [isGradientAssociated_iff]
  intro J hJ hd
  have hg : Tendsto tr.g (atTop ⊓ 𝓟 J) (𝓝 0) :=
    (tr.tendsto_g_zero_iff_tendsto_d_zero hJ).mpr hd
  have heps : Tendsto tr.eps atTop (𝓝 0) :=
    tr.tendsto_eps_zero_iff_exists_subseq_g_zero.mpr ⟨J, hJ, hg⟩
  have hepsJ : Tendsto tr.eps (atTop ⊓ 𝓟 J) (𝓝 0) := heps.mono_left inf_le_left
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hg.add hepsJ)
  calc ‖∇ f (tr.x k)‖ = ‖tr.g k - (tr.g k - ∇ f (tr.x k))‖ := by rw [sub_sub_cancel]
    _ ≤ ‖tr.g k‖ + ‖tr.g k - ∇ f (tr.x k)‖ := norm_sub_le _ _
    _ ≤ ‖tr.g k‖ + tr.eps k := by linarith [tr.approx_grad_le_eps k]

/-! ### Active subsequence `z^k = x^{j_k}` properties (`main.tex:1177–1189`) -/

/-- Strict monotonicity of the active-index enumeration `j_k` when `ℕ \ 𝒩` is infinite. -/
theorem IRGTrace.activeIdx_strictMono (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite) :
    StrictMono (activeIdx tr) := by
  have hfun : activeIdx tr = Nat.nth (fun i ↦ i ∉ nullIter tr) := funext (activeIdx_def tr)
  rw [hfun]
  exact Nat.nth_strictMono hinf

/-- Growth bound `k ≤ j_k` for the active-index enumeration. -/
theorem IRGTrace.le_activeIdx (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite) (k : ℕ) :
    k ≤ activeIdx tr k :=
  (tr.activeIdx_strictMono hinf).id_le k

/-- Every index `j_k` in the active enumeration is non-null (`j_k ∉ 𝒩`). -/
theorem IRGTrace.activeIdx_not_mem_nullIter (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite)
    (k : ℕ) : activeIdx tr k ∉ nullIter tr := by
  rw [activeIdx_def]
  exact Nat.nth_mem_of_infinite hinf k

/-- Active-subsequence step identity (`\eqref{5 23}`): `z^{k+1} = x^{j_k + 1}`. -/
theorem IRGTrace.activeSeq_succ_eq (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite) (k : ℕ) :
    activeSeq tr (k + 1) = tr.x (activeIdx tr k + 1) := by
  rw [activeSeq_def]
  have hmono : StrictMono (activeIdx tr) := tr.activeIdx_strictMono hinf
  have hlt : activeIdx tr k < activeIdx tr (k + 1) := hmono (Nat.lt_succ_self k)
  refine tr.eq_of_nullIter_Ico (Nat.succ_le_of_lt hlt) fun i hi1 hi2 ↦ ?_
  by_contra hnot
  have hrange : Set.range (activeIdx tr) = (nullIter tr)ᶜ := by
    have hfun : activeIdx tr = Nat.nth (fun j ↦ j ∉ nullIter tr) := funext (activeIdx_def tr)
    rw [hfun]
    exact Nat.range_nth_of_infinite hinf
  have hi_mem : i ∈ Set.range (activeIdx tr) := hrange.symm ▸ hnot
  obtain ⟨m, hm⟩ := hi_mem
  have hkm : k < m := hmono.lt_iff_lt.mp (hm.symm ▸ Nat.lt_of_succ_le hi1)
  have hmk : m < k + 1 := hmono.lt_iff_lt.mp (hm.symm ▸ hi2)
  omega

/-- Consecutive active iterates are strictly distinct (`\eqref{differ}`): `z^{k+1} ≠ z^k`. -/
theorem IRGTrace.activeSeq_succ_ne (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite) (k : ℕ) :
    activeSeq tr (k + 1) ≠ activeSeq tr k := by
  rw [tr.activeSeq_succ_eq hinf k, activeSeq_def]
  exact fun h ↦ tr.activeIdx_not_mem_nullIter hinf k (mem_nullIter_iff.mpr h)

private theorem IRGTrace.map_activeIdx_atTop (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite) :
    Filter.map (activeIdx tr) atTop = atTop ⊓ 𝓟 (nullIter tr)ᶜ := by
  have hmono : StrictMono (activeIdx tr) := tr.activeIdx_strictMono hinf
  have hrange : Set.range (activeIdx tr) = (nullIter tr)ᶜ := by
    have hfun : activeIdx tr = Nat.nth (fun j ↦ j ∉ nullIter tr) := funext (activeIdx_def tr)
    rw [hfun]
    exact Nat.range_nth_of_infinite hinf
  refine le_antisymm ?_ ?_
  · refine le_inf hmono.tendsto_atTop ?_
    rw [le_principal_iff, mem_map]
    exact Eventually.of_forall fun k ↦ tr.activeIdx_not_mem_nullIter hinf k
  · intro S hS
    rw [mem_map, mem_atTop_sets] at hS
    obtain ⟨K, hK⟩ := hS
    rw [mem_inf_principal]
    refine Filter.mem_of_superset (eventually_ge_atTop (activeIdx tr K)) fun m hm hm_act ↦ ?_
    have hm_range : m ∈ Set.range (activeIdx tr) := hrange.symm ▸ hm_act
    obtain ⟨k, rfl⟩ := hm_range
    exact hK k (hmono.le_iff_le.mp hm)

/-- Accumulation points of the active subsequence `z^k` coincide with those of `x^k`
(`main.tex:1189`). -/
theorem IRGTrace.mapClusterPt_activeSeq_iff (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite)
    (xBar : E) :
    MapClusterPt xBar atTop (activeSeq tr) ↔ MapClusterPt xBar atTop tr.x := by
  have hcomp : activeSeq tr = tr.x ∘ activeIdx tr := funext (activeSeq_def tr)
  rw [hcomp, MapClusterPt, ← Filter.map_map, tr.map_activeIdx_atTop hinf]
  exact (tr.mapClusterPt_iff_active hinf xBar).symm

/-- Convergence of the active subsequence `z^k → xBar` is equivalent to full-sequence
convergence `x^k → xBar` (`main.tex:1189`). -/
theorem IRGTrace.tendsto_activeSeq_iff (tr : IRGTrace f) (hinf : (nullIter tr)ᶜ.Infinite)
    (xBar : E) :
    Tendsto (activeSeq tr) atTop (𝓝 xBar) ↔ Tendsto tr.x atTop (𝓝 xBar) := by
  have hcomp : activeSeq tr = tr.x ∘ activeIdx tr := funext (activeSeq_def tr)
  rw [hcomp, Tendsto, ← Filter.map_map, tr.map_activeIdx_atTop hinf]
  exact (tr.tendsto_iff_active hinf xBar).symm

end Papers.arxiv_2204_01806
