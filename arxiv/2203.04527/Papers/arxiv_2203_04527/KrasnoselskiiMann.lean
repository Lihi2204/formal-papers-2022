module

/-
Source paper attribution (adapted work):
Title: On the Stability of Krasnosel'skii-Mann Iterations
Authors: Hui Ouyang
Source: arXiv:2203.04527v2 (manuscript date 2022-03-25), https://arxiv.org/abs/2203.04527v2
Copyright: Copyright (c) 2022 Hui Ouyang (retained by the author under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided "as is" without warranties of any kind (Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original author is implied.
-/

public import Papers.arxiv_2203_04527.Auxiliary
public import Papers.arxiv_2203_04527.PerturbedMethod

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Relaxation Variants of Krasnosel'skiĭ–Mann Iterations

Formalization of Section 4 of *On the Stability of Krasnosel'skiĭ–Mann Iterations* by Hui Ouyang
(`arXiv:2203.04527v2`, manuscript date March 25, 2022), extending weak and strong convergence from
classical Krasnosel'skiĭ–Mann iterations to inexact, non-stationary, and metrically subregular
variants on real Hilbert spaces.

## Main declarations

- `Papers.arxiv_2203_04527.krasnoselskiiMann_weak_converges`: weak convergence of classical
  Krasnosel'skiĭ–Mann iterations of an `α`-averaged operator (`α ∈ (0, 1]`).
- `Papers.arxiv_2203_04527.inexactKM_norm_sub_le`, `Papers.arxiv_2203_04527.inexactKM_basic`,
  `Papers.arxiv_2203_04527.inexactKM_summable_residual_sq_of_liminf_lam`,
  `Papers.arxiv_2203_04527.inexactKM_quasiFejer_cor`: anchor-distance bounds, quasi-Fejér
  monotonicity, dissipation summability, `liminf` / limit / `ℓ²` vanishing of fixed-point
  residuals, boundedness, `Metric.infDist` convergence, and Opial weak-convergence equivalence for
  inexact non-stationary Krasnosel'skiĭ–Mann iterations.
- `Papers.arxiv_2203_04527.inexactKM_weak_converges`: weak convergence of inexact
  Krasnosel'skiĭ–Mann iterations.
- `Papers.arxiv_2203_04527.inexactNonstationaryKM_converges_of_translated`,
  `Papers.arxiv_2203_04527.inexactNonstationaryKM_weak_converges`: weak and strong convergence of
  inexact non-stationary Krasnosel'skiĭ–Mann iterations relative to a limiting `α`-averaged operator
  `T`.
- `Papers.arxiv_2203_04527.exactNonstationaryKM_isFejerMonotone`,
  `Papers.arxiv_2203_04527.exactNonstationaryKM_infDist_le_of_radicand_nonneg`,
  `Papers.arxiv_2203_04527.exactNonstationaryKM_infDist_le`,
  `Papers.arxiv_2203_04527.exactNonstationaryKM_subreg_of_radicand_nonneg`,
  `Papers.arxiv_2203_04527.exactNonstationaryKM_subreg`,
  `Papers.arxiv_2203_04527.exactNonstationaryKM_linear_converges`: Fejér monotonicity and R-linear
  convergence of exact non-stationary Krasnosel'skiĭ–Mann iterations under metric subregularity.
- `Papers.arxiv_2203_04527.inexactNonstationaryKM_strong_converges`,
  `Papers.arxiv_2203_04527.inexactNonstationaryKM_strong_converges_affine`: strong convergence and
  sharp affine-set limit identification for inexact non-stationary Krasnosel'skiĭ–Mann iterations.

## Source correspondence

Anchored to `main.tex` (`\label{sec:ConvergenceKMI}`):
- `\label{fact:KMIterations}`: `Papers.arxiv_2203_04527.krasnoselskiiMann_weak_converges`.
- `\label{defin:FMonotone}`: modeled by `Metric.IsFejerMonotone` and
  `Optimization.IsQuasiFejerMonotone`.
- `\label{theorem:KMBasic}`: `Papers.arxiv_2203_04527.inexactKM_norm_sub_le`,
  `Papers.arxiv_2203_04527.inexactKM_basic`,
  `Papers.arxiv_2203_04527.inexactKM_summable_residual_sq_of_liminf_lam`.
- `\label{prop:KMBasic:imply}`: `Papers.arxiv_2203_04527.inexactKM_quasiFejer_cor`.
- `\label{proposition:KMIterations}`: `Papers.arxiv_2203_04527.inexactKM_weak_converges`.
- `\label{theorem:TkxikConver}`:
  `Papers.arxiv_2203_04527.inexactNonstationaryKM_converges_of_translated`,
  `Papers.arxiv_2203_04527.inexactNonstationaryKM_weak_converges`.
- `\label{theorem:KMI}`: `Papers.arxiv_2203_04527.exactNonstationaryKM_isFejerMonotone`,
  `Papers.arxiv_2203_04527.exactNonstationaryKM_infDist_le`,
  `Papers.arxiv_2203_04527.exactNonstationaryKM_subreg` (repaired with non-containment guard on part
  `(ii)(b)(i)`), `Papers.arxiv_2203_04527.exactNonstationaryKM_linear_converges`.
- `\label{proposition:KMI}`: `Papers.arxiv_2203_04527.inexactNonstationaryKM_strong_converges`,
  `Papers.arxiv_2203_04527.inexactNonstationaryKM_strong_converges_affine` (sharp repaired affine
  limit formula).

## Formalization notes

Two statements in Section 4 require refinement and are proved in sharp repaired form here, with
explicit counterexamples in `Papers/arxiv_2203_04527/ErrataCounterexamples.lean`:
- In `\label{theorem:KMI}` part `(ii)(b)(i)`,
  `1 - \underline{\lambda}(1/\alpha - \overline{\lambda}) / \gamma^2` can be negative or `γ` can
  vanish unless `¬ (Metric.closedBall xBar δ ⊆ C)` (or explicit radicand nonnegativity) is assumed.
- In `\label{proposition:KMI}`, the second sentence asserting `xHat = P_C x_0` for affine `C` fails
  when perturbations `η_k e_k` are nonzero; the exact limit is
  `P_C x_0 + ∑' k, η_k • P_V e_k` where `V` is the direction subspace of `C`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2203_04527

private lemma ereal_lt_top_exists_coe {a : EReal} (ha : a < ⊤) :
    ∃ r : ℝ, a < (r : EReal) := by
  by_cases hbot : a = ⊥
  · exact ⟨0, hbot ▸ EReal.bot_lt_coe 0⟩
  · refine ⟨a.toReal + 1, ?_⟩
    rw [← EReal.coe_toReal ha.ne hbot]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)

private lemma ereal_pos_exists_coe {a : EReal} (ha : (0 : EReal) < a) :
    ∃ r : ℝ, 0 < r ∧ (r : EReal) < a := by
  by_cases htop : a = ⊤
  · exact ⟨1, zero_lt_one, htop ▸ EReal.coe_lt_top 1⟩
  · have hpos : 0 < a.toReal := EReal.toReal_pos ha htop
    have hbot : a ≠ ⊥ := (lt_of_le_of_lt bot_le ha).ne'
    refine ⟨a.toReal / 2, half_pos hpos, ?_⟩
    rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_lt_coe_iff.mpr (half_lt_self hpos)

private lemma ereal_lt_coe_exists_coe {a : EReal} {b : ℝ} (ha0 : (0 : EReal) ≤ a)
    (hab : a < (b : EReal)) : ∃ r : ℝ, a < (r : EReal) ∧ r < b := by
  have htop : a ≠ ⊤ := (hab.trans (EReal.coe_lt_top b)).ne
  have hbot : a ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) ha0).ne'
  have hcoe : (a.toReal : EReal) = a := EReal.coe_toReal htop hbot
  have hlt : a.toReal < b := by
    rw [← hcoe] at hab
    exact EReal.coe_lt_coe_iff.mp hab
  refine ⟨(a.toReal + b) / 2, ?_, by linarith⟩
  calc a = (a.toReal : EReal) := hcoe.symm
    _ < (((a.toReal + b) / 2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma summable_of_eventually_le {f g : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hle : ∀ᶠ k in atTop, f k ≤ g k) (hg : Summable g) : Summable f := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hle
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun k ↦ hf0 (k + N)) (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    ((summable_nat_add_iff N).mpr hg)

private lemma liminf_ereal_shift_nat (f : ℕ → EReal) (i : ℕ) :
    Filter.liminf (fun k ↦ f (k + i)) atTop = Filter.liminf f atTop := by
  conv_rhs => rw [← Filter.map_add_atTop_eq_nat i]
  rfl

private lemma limsup_ereal_shift_nat (f : ℕ → EReal) (i : ℕ) :
    Filter.limsup (fun k ↦ f (k + i)) atTop = Filter.limsup f atTop := by
  conv_rhs => rw [← Filter.map_add_atTop_eq_nat i]
  rfl

private lemma limsup_real_shift_nat (f : ℕ → ℝ) (i : ℕ) :
    Filter.limsup (fun k ↦ f (k + i)) atTop = Filter.limsup f atTop := by
  conv_rhs => rw [← Filter.map_add_atTop_eq_nat i]
  rfl

private lemma lipschitzWith_one_krasnoselskiiAvg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α lam : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / α)) :
    LipschitzWith 1 (krasnoselskiiAvg lam T) := by
  have havg := (Optimization.isAveragedOn_krasnoselskiiAvg_iff ⟨hT.pos, hT.le_one⟩ hlam
    Set.univ T).mp hT
  exact LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [dist_eq_norm] using havg.isNonexpansiveOn (Set.mem_univ u) (Set.mem_univ v)

/-! ### Classical Krasnosel'skiĭ–Mann Weak Convergence -/

section ClassicalKM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak convergence of classical Krasnosel'skiĭ–Mann iterations
`x (k + 1) = x k + lam k • (T (x k) - x k)` for an `α`-averaged operator `T : H → H`
(`α ∈ (0, 1]`) with `lam k ∈ [0, 1 / α]` and `∑ lam k * (1 - α * lam k) = ∞`. -/
theorem krasnoselskiiMann_weak_converges {α : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (hfix : (Function.fixedPoints T).Nonempty)
    {lam : ℕ → ℝ} (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∀ k, lam k ≤ 1 / α)
    (hdiv : ¬ Summable (fun k ↦ lam k * (1 - α * lam k))) {x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = x k + lam k • (T (x k) - x k)) :
    ∃ xBar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hx_eq : x = krasnoselskiiMann T lam (x 0) := by
    ext k
    induction k with
    | zero => rw [krasnoselskiiMann_zero]
    | succ k ih =>
      rw [hx_step k, krasnoselskiiMann_succ, ih]
      module
  rw [hx_eq]
  obtain ⟨xBar, ⟨hxBar_fix, hxBar_lim⟩, -⟩ :=
    hT.existsUnique_mem_and_tendsto_toWeakSpace_krasnoselskiiMann hfix hlam0 hlam1 hdiv (x 0)
  exact ⟨xBar, hxBar_fix, hxBar_lim⟩

end ClassicalKM

/-! ### Inexact Non-Stationary Krasnosel'skiĭ–Mann Properties -/

section InexactKMBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Anchor-distance growth bound for an inexact non-stationary Krasnosel'skiĭ–Mann sequence: for
every common fixed point `xBar` of `T k` and every `k : ℕ`,
`‖x (k + 1) - xBar‖ ≤ ‖x 0 - xBar‖ + ∑ i ∈ Finset.range (k + 1), η i * ‖e i‖`. -/
theorem inexactKM_norm_sub_le {α lam η : ℕ → ℝ} {T : ℕ → H → H}
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k)) (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) + η k • e k)
    {xBar : H} (hxBar : xBar ∈ ⋂ k : ℕ, Function.fixedPoints (T k)) (k : ℕ) :
    ‖x (k + 1) - xBar‖ ≤ ‖x 0 - xBar‖ + ∑ i ∈ Finset.range (k + 1), η i * ‖e i‖ := by
  have hxBar_fix : ∀ j, xBar ∈ Function.fixedPoints (T j) := fun j ↦
    (Set.mem_iInter.mp hxBar) j
  have hstep : ∀ j, ‖x (j + 1) - xBar‖ ≤ ‖x j - xBar‖ + η j * ‖e j‖ := fun j ↦ by
    have h := averaged_step_norm_le_and_residual (hT j) (x j) (e j) (hlam j) (hη j) (hxBar_fix j)
    have hxy : krasnoselskiiAvg (lam j) (T j) (x j) + η j • e j = x (j + 1) := by
      rw [hx_step j, krasnoselskiiAvg_apply]
    rw [hxy] at h
    exact h.2.1.trans h.2.2.1
  induction k with
  | zero =>
    rw [Finset.sum_range_one]
    exact hstep 0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep (k + 1)]

/-- Under `∑ η k ‖e k‖ < ∞`, the inexact non-stationary Krasnosel'skiĭ–Mann sequence is quasi-Fejér
monotone wrt `⋂ k, Fix (T k)`, satisfies dissipation summability, and has vanishing `liminf`,
limit (when existent), and `ℓ²` fixed-point residual under the corresponding weight divergences. -/
theorem inexactKM_basic {α lam η : ℕ → ℝ} {T : ℕ → H → H}
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k)) (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) + η k • e k)
    (hC_ne : (⋂ k : ℕ, Function.fixedPoints (T k)).Nonempty)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) :
    Optimization.IsQuasiFejerMonotone (⋂ k : ℕ, Function.fixedPoints (T k)) x ∧
      Summable (fun k ↦ lam k * (1 / α k - lam k) * ‖x k - T k (x k)‖ ^ 2) ∧
      ((¬ Summable (fun k ↦ lam k * (1 / α k - lam k))) →
        Filter.liminf (fun k ↦ ‖x k - T k (x k)‖) atTop = 0) ∧
      ((¬ Summable (fun k ↦ lam k * (1 / α k - lam k))) →
        (∃ l : ℝ, Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 l)) →
        Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0)) ∧
      (((0 : EReal) < Filter.liminf (fun k ↦ ((lam k * (1 / α k - lam k) : ℝ) : EReal)) atTop) →
        Summable (fun k ↦ ‖x k - T k (x k)‖ ^ 2) ∧
          Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0)) := by
  let C : Set H := ⋂ k : ℕ, Function.fixedPoints (T k)
  have he_nonneg : ∀ k, 0 ≤ η k * ‖e k‖ := fun k ↦ mul_nonneg (hη k) (norm_nonneg _)
  let M₂ : ℝ := ∑' i, η i * ‖e i‖
  have hM₂_nonneg : 0 ≤ M₂ := tsum_nonneg he_nonneg
  have hrec_z : ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k, ‖x (k + 1) - z‖ ^ 2 ≤
        ‖x k - z‖ ^ 2 - lam k * (1 / α k - lam k) * ‖x k - T k (x k)‖ ^ 2 + ε k := by
    intro z hz
    have hz_fix : ∀ k, z ∈ Function.fixedPoints (T k) := fun k ↦ (Set.mem_iInter.mp hz) k
    let y : ℕ → H := fun k ↦ krasnoselskiiAvg (lam k) (T k) (x k)
    let ε : ℕ → ℝ := fun k ↦ η k * ‖e k‖ * (2 * ‖y k - z‖ + η k * ‖e k‖)
    have hε0 : ∀ k, 0 ≤ ε k := fun k ↦
      mul_nonneg (he_nonneg k) (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (he_nonneg k))
    let M₁ : ℝ := ‖x 0 - z‖ + M₂
    have hbound_x : ∀ k, ‖x k - z‖ ≤ M₁ := fun k ↦ by
      cases k with
      | zero => linarith [hM₂_nonneg]
      | succ k =>
        have hle := inexactKM_norm_sub_le hT hlam hη hx_step hz k
        have hsum := he_sum.sum_le_tsum (Finset.range (k + 1)) fun i _ ↦ he_nonneg i
        linarith
    have hε_le : ∀ k, ε k ≤ (2 * M₁ + M₂) * (η k * ‖e k‖) := fun k ↦ by
      have hy_le : ‖y k - z‖ ≤ ‖x k - z‖ :=
        (hT k).norm_krasnoselskiiAvg_sub_le (hlam k).1 (hlam k).2 (x k) (hz_fix k)
      have he_le : η k * ‖e k‖ ≤ M₂ := he_sum.le_tsum k fun i _ ↦ he_nonneg i
      have hfac : 2 * ‖y k - z‖ + η k * ‖e k‖ ≤ 2 * M₁ + M₂ := by linarith [hbound_x k]
      dsimp only [ε]
      calc η k * ‖e k‖ * (2 * ‖y k - z‖ + η k * ‖e k‖)
          ≤ η k * ‖e k‖ * (2 * M₁ + M₂) := mul_le_mul_of_nonneg_left hfac (he_nonneg k)
        _ = (2 * M₁ + M₂) * (η k * ‖e k‖) := by ring
    have hε_sum : Summable ε :=
      Summable.of_nonneg_of_le hε0 hε_le (he_sum.mul_left (2 * M₁ + M₂))
    refine ⟨ε, hε0, hε_sum, fun k ↦ ?_⟩
    have hstep := (averaged_step_norm_sq_le (hT k) (x k) (e k) (hlam k).1 (hη k) (hz_fix k)).2
    have hxy : krasnoselskiiAvg (lam k) (T k) (x k) + η k • e k = x (k + 1) := by
      rw [hx_step k, krasnoselskiiAvg_apply]
    rwa [hxy] at hstep
  have hw_nonneg : ∀ k, 0 ≤ lam k * (1 / α k - lam k) * ‖x k - T k (x k)‖ ^ 2 := fun k ↦
    mul_nonneg (mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2)) (sq_nonneg _)
  have hqf : Optimization.IsQuasiFejerMonotone C x := by
    intro z hz
    obtain ⟨ε, hε0, hε_sum, hrec⟩ := hrec_z z hz
    refine ⟨ε, hε0, hε_sum, fun k ↦ ?_⟩
    linarith [hrec k, hw_nonneg k]
  obtain ⟨z₀, hz₀⟩ := hC_ne
  obtain ⟨ε₀, hε₀_nn, hε₀_sum, hrec₀⟩ := hrec_z z₀ hz₀
  have hrec₀' : ∀ k, ‖x (k + 1) - z₀‖ ^ 2 ≤
      (1 + (0 : ℕ → ℝ) k) * ‖x k - z₀‖ ^ 2 -
        lam k * (1 / α k - lam k) * ‖x k - T k (x k)‖ ^ 2 + ε₀ k := fun k ↦ by
    simpa only [Pi.zero_apply, add_zero, one_mul] using hrec₀ k
  have hsum_diss : Summable (fun k ↦ lam k * (1 / α k - lam k) * ‖x k - T k (x k)‖ ^ 2) :=
    (robbins_siegmund_ineq (α := fun k ↦ ‖x k - z₀‖ ^ 2) (fun _ ↦ sq_nonneg _) hw_nonneg
      (fun _ ↦ le_rfl) hε₀_nn summable_zero hε₀_sum hrec₀').2
  have hliminf_zero : (¬ Summable (fun k ↦ lam k * (1 / α k - lam k))) →
      Filter.liminf (fun k ↦ ‖x k - T k (x k)‖) atTop = 0 := by
    intro hdiv
    let r : ℕ → ℝ := fun k ↦ ‖x k - T k (x k)‖
    have hfreq : ∀ δ > (0 : ℝ), ∃ᶠ k in atTop, r k < δ := by
      intro δ hδ
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hev : ∀ᶠ k in atTop, δ ≤ r k := hnot.mono fun k hk ↦ not_lt.mp hk
      have hle : ∀ᶠ k in atTop,
          lam k * (1 / α k - lam k) ≤
            (δ ^ 2)⁻¹ * (lam k * (1 / α k - lam k) * r k ^ 2) := by
        refine hev.mono fun k hk ↦ ?_
        have hsq : δ ^ 2 ≤ r k ^ 2 := pow_le_pow_left₀ hδ.le hk 2
        have hw0 : 0 ≤ lam k * (1 / α k - lam k) :=
          mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2)
        have hmul : δ ^ 2 * (lam k * (1 / α k - lam k)) ≤
            lam k * (1 / α k - lam k) * r k ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hsq hw0]
        calc lam k * (1 / α k - lam k)
            = (δ ^ 2)⁻¹ * (δ ^ 2 * (lam k * (1 / α k - lam k))) := by
                field_simp [hδ.ne']
          _ ≤ (δ ^ 2)⁻¹ * (lam k * (1 / α k - lam k) * r k ^ 2) :=
                mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg δ))
      exact hdiv (summable_of_eventually_le
        (fun k ↦ mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2)) hle
        (hsum_diss.mul_left (δ ^ 2)⁻¹))
    have hge : 0 ≤ Filter.liminf r atTop :=
      le_liminf_of_le
        (IsCoboundedUnder.of_frequently_le ((hfreq 1 zero_lt_one).mono fun _ h ↦ h.le))
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hle : Filter.liminf r atTop ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      exact liminf_le_of_frequently_le ((hfreq δ hδ).mono fun _ h ↦ h.le)
        (isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
          (Eventually.of_forall fun _ ↦ norm_nonneg _))
    exact le_antisymm hle hge
  have hlim_zero : (¬ Summable (fun k ↦ lam k * (1 / α k - lam k))) →
      (∃ l : ℝ, Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 l)) →
      Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0) := by
    rintro hdiv ⟨l, hl⟩
    have hl_eq : l = 0 := hl.liminf_eq.symm.trans (hliminf_zero hdiv)
    rwa [hl_eq] at hl
  have hl2 : ((0 : EReal) <
      Filter.liminf (fun k ↦ ((lam k * (1 / α k - lam k) : ℝ) : EReal)) atTop) →
      Summable (fun k ↦ ‖x k - T k (x k)‖ ^ 2) ∧
        Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0) := by
    intro hpos
    obtain ⟨c, hc0, hc_lt⟩ := ereal_pos_exists_coe hpos
    have hev_c : ∀ᶠ k in atTop, c ≤ lam k * (1 / α k - lam k) := by
      have hev_ereal := Filter.eventually_lt_of_lt_liminf hc_lt
      exact hev_ereal.mono fun k hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
    have hev_le : ∀ᶠ k in atTop,
        ‖x k - T k (x k)‖ ^ 2 ≤
          c⁻¹ * (lam k * (1 / α k - lam k) * ‖x k - T k (x k)‖ ^ 2) := by
      refine hev_c.mono fun k hk ↦ ?_
      have hmul := mul_le_mul_of_nonneg_right hk (sq_nonneg ‖x k - T k (x k)‖)
      calc ‖x k - T k (x k)‖ ^ 2
          = c⁻¹ * (c * ‖x k - T k (x k)‖ ^ 2) := by field_simp [hc0.ne']
        _ ≤ c⁻¹ * (lam k * (1 / α k - lam k) * ‖x k - T k (x k)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc0.le)
    have hsum_sq : Summable (fun k ↦ ‖x k - T k (x k)‖ ^ 2) :=
      summable_of_eventually_le (fun _ ↦ sq_nonneg _) hev_le
        (hsum_diss.mul_left c⁻¹)
    have htend_sq : Tendsto (fun k ↦ ‖x k - T k (x k)‖ ^ 2) atTop (𝓝 0) :=
      hsum_sq.tendsto_atTop_zero
    have htend : Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0) := by
      have hs := (Real.continuous_sqrt.tendsto 0).comp htend_sq
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs
    exact ⟨hsum_sq, htend⟩
  exact ⟨hqf, hsum_diss, hliminf_zero, hlim_zero, hl2⟩

/-- If `(0 : EReal) < liminf lam`, `0 < limsup α`, and `limsup lam < 1 / limsup α`, then
the inexact non-stationary Krasnosel'skiĭ–Mann residuals satisfy
`∑ ‖x k - T k (x k)‖ ^ 2 < ∞` and `‖x k - T k (x k)‖ → 0`. -/
theorem inexactKM_summable_residual_sq_of_liminf_lam {α lam η : ℕ → ℝ} {T : ℕ → H → H}
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k)) (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) + η k • e k)
    (hC_ne : (⋂ k : ℕ, Function.fixedPoints (T k)).Nonempty)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hlam_inf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hα_pos : 0 < Filter.limsup α atTop)
    (hlam_sup :
      Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
        ((1 / Filter.limsup α atTop : ℝ) : EReal)) :
    Summable (fun k ↦ ‖x k - T k (x k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0) := by
  have hlam0_ereal : (0 : EReal) ≤ Filter.liminf (fun k ↦ (lam k : EReal)) atTop := hlam_inf.le
  have hlim_le_sup :
      Filter.liminf (fun k ↦ (lam k : EReal)) atTop ≤
        Filter.limsup (fun k ↦ (lam k : EReal)) atTop :=
    liminf_le_limsup
  have hlam_sup_ge0 : (0 : EReal) ≤ Filter.limsup (fun k ↦ (lam k : EReal)) atTop :=
    hlam0_ereal.trans hlim_le_sup
  obtain ⟨l₁, hl₁_pos, hl₁_lt⟩ := ereal_pos_exists_coe hlam_inf
  obtain ⟨l₂, hl₂_sup, hl₂_lt⟩ := ereal_lt_coe_exists_coe hlam_sup_ge0 hlam_sup
  have hα_bdd : IsBoundedUnder (· ≤ ·) atTop α :=
    isBoundedUnder_of_eventually_le (a := (1 : ℝ)) (Eventually.of_forall fun k ↦ (hT k).le_one)
  have hα_cobdd : IsCoboundedUnder (· ≤ ·) atTop α :=
    IsCoboundedUnder.of_frequently_ge ((Eventually.of_forall fun k ↦ (hT k).pos.le).frequently)
  let αSup : ℝ := Filter.limsup α atTop
  have hα'_ex : ∃ α' > αSup, l₂ < 1 / α' := by
    by_cases hl₂ : l₂ ≤ 0
    · exact ⟨αSup + 1, lt_add_one αSup, hl₂.trans_lt (div_pos zero_lt_one (by linarith))⟩
    · have hl₂_pos : 0 < l₂ := lt_of_not_ge hl₂
      have hinv_lt : αSup < 1 / l₂ := by
        rw [lt_div_iff₀ hl₂_pos, mul_comm]
        exact (lt_div_iff₀ hα_pos).mp hl₂_lt
      refine ⟨(αSup + 1 / l₂) / 2, by linarith, ?_⟩
      rw [lt_div_iff₀ (by linarith)]
      have hmul : ((αSup + 1 / l₂) / 2) * l₂ < (1 / l₂) * l₂ :=
        mul_lt_mul_of_pos_right (by linarith) hl₂_pos
      rwa [one_div_mul_cancel hl₂_pos.ne', mul_comm] at hmul
  obtain ⟨α', hα'_gt, hl₂_α'⟩ := hα'_ex
  have hev_α : ∀ᶠ k in atTop, α k < α' :=
    Filter.eventually_lt_of_limsup_lt hα'_gt hα_bdd
  have hev_lam1 : ∀ᶠ k in atTop, l₁ < lam k :=
    (Filter.eventually_lt_of_lt_liminf hl₁_lt).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
  have hev_lam2 : ∀ᶠ k in atTop, lam k < l₂ :=
    (Filter.eventually_lt_of_limsup_lt hl₂_sup).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
  let c₀ : ℝ := l₁ * (1 / α' - l₂)
  have hc₀_pos : 0 < c₀ := mul_pos hl₁_pos (sub_pos.mpr hl₂_α')
  have hev_c₀ : ∀ᶠ k in atTop,
      ((c₀ : ℝ) : EReal) ≤ ((lam k * (1 / α k - lam k) : ℝ) : EReal) := by
    filter_upwards [hev_α, hev_lam1, hev_lam2] with k hkα hk1 hk2
    rw [EReal.coe_le_coe_iff]
    have hαk0 : 0 < α k := (hT k).pos
    have h1 : 1 / α' < 1 / α k := one_div_lt_one_div_of_lt hαk0 hkα
    have h2 : 1 / α' - l₂ < 1 / α k - lam k := by linarith
    dsimp only [c₀]
    calc l₁ * (1 / α' - l₂) ≤ lam k * (1 / α' - l₂) :=
          mul_le_mul_of_nonneg_right hk1.le (sub_pos.mpr hl₂_α').le
      _ ≤ lam k * (1 / α k - lam k) := mul_le_mul_of_nonneg_left h2.le (hlam k).1
  have hliminf_pos : (0 : EReal) <
      Filter.liminf (fun k ↦ ((lam k * (1 / α k - lam k) : ℝ) : EReal)) atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hc₀_pos) (le_liminf_of_le (by isBoundedDefault) hev_c₀)
  exact (inexactKM_basic hT hlam hη hx_step hC_ne he_sum).2.2.2.2 hliminf_pos

/-- Under `∑ η k ‖e k‖ < ∞`, anchor distances and `Metric.infDist (x k) C` converge, `x` is
bounded, and weak convergence to a point in `C` is equivalent to `weakSeqClusterSet x ⊆ C`. -/
theorem inexactKM_quasiFejer_cor [CompleteSpace H] {α lam η : ℕ → ℝ} {T : ℕ → H → H}
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k)) (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) + η k • e k)
    (hC_ne : (⋂ k : ℕ, Function.fixedPoints (T k)).Nonempty)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) :
    let C : Set H := ⋂ k : ℕ, Function.fixedPoints (T k)
    (∀ xBar ∈ C, ∃ l ≥ 0, Tendsto (fun k ↦ ‖x k - xBar‖) atTop (𝓝 l)) ∧
      Bornology.IsBounded (Set.range x) ∧
      (∃ l ≥ 0, Tendsto (fun k ↦ Metric.infDist (x k) C) atTop (𝓝 l)) ∧
      ((∃ xBar ∈ C,
          Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar))) ↔
        Optimization.weakSeqClusterSet x ⊆ C) := by
  let C : Set H := ⋂ k : ℕ, Function.fixedPoints (T k)
  have hqf : Optimization.IsQuasiFejerMonotone C x :=
    (inexactKM_basic hT hlam hη hx_step hC_ne he_sum).1
  have hdist_add : ∀ z ∈ C, ∀ k : ℕ, dist (x (k + 1)) z ≤ dist (x k) z + η k * ‖e k‖ := by
    intro z hz k
    have hz_fix : z ∈ Function.fixedPoints (T k) := (Set.mem_iInter.mp hz) k
    have h := averaged_step_norm_le_and_residual (hT k) (x k) (e k) (hlam k) (hη k) hz_fix
    have hxy : krasnoselskiiAvg (lam k) (T k) (x k) + η k • e k = x (k + 1) := by
      rw [hx_step k, krasnoselskiiAvg_apply]
    rw [hxy] at h
    simpa only [dist_eq_norm] using h.2.1.trans h.2.2.1
  refine ⟨fun _ hz ↦ hqf.exists_tendsto_norm_sub hz, hqf.isBounded_range hC_ne,
    Optimization.exists_tendsto_infDist_of_dist_le_add hC_ne
      (fun k ↦ mul_nonneg (hη k) (norm_nonneg _)) he_sum hdist_add,
    hqf.exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset hC_ne⟩

end InexactKMBasic

/-! ### Weak Convergence of Inexact and Inexact Non-Stationary Iterations -/

section WeakStabilityKM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak convergence of the inexact Krasnosel'skiĭ–Mann iteration
`x (k + 1) = x k + lam k • (T (x k) - x k) + η k • e k` with `lam k ∈ (0, 1 / α]`,
`∑ lam k * (1 - α * lam k) = ∞`, `0 ≤ η k`, and `∑ η k ‖e k‖ < ∞`. -/
theorem inexactKM_weak_converges {α : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (hfix : (Function.fixedPoints T).Nonempty)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioc (0 : ℝ) (1 / α))
    (hdiv : ¬ Summable (fun k ↦ lam k * (1 - α * lam k))) {e x : ℕ → H} {η : ℕ → ℝ}
    (hη : ∀ k, 0 ≤ η k) (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hx_step : ∀ k, x (k + 1) = x k + lam k • (T (x k) - x k) + η k • e k) :
    ∃ xBar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  let G : ℕ → H → H := fun k ↦ krasnoselskiiAvg (lam k) T
  have hG_lip : ∀ k, LipschitzWith 1 (G k) := fun k ↦
    lipschitzWith_one_krasnoselskiiAvg hT (hlam k)
  let err : ℕ → H := fun k ↦ η k • e k
  have herr_sum : Summable (fun k ↦ ‖err k‖) := by
    have heq : (fun k ↦ ‖err k‖) = fun k ↦ η k * ‖e k‖ :=
      funext fun k ↦ norm_smul_of_nonneg (hη k) (e k)
    rwa [heq]
  have hx_G : ∀ k, x (k + 1) = G k (x k) + err k := fun k ↦ by
    rw [hx_step k]
    dsimp only [G, err]
    rw [krasnoselskiiAvg_apply]
    module
  let ξ : ℕ → ℕ → H := fun k i ↦ krasnoselskiiMann T (fun j ↦ lam (j + i)) (x i) k
  have hξ0 : ∀ i, ξ 0 i = x i := fun i ↦ by dsimp only [ξ]; rw [krasnoselskiiMann_zero]
  have hξ_step : ∀ k i, ξ (k + 1) i = G (k + i) (ξ k i) := fun k i ↦ by
    dsimp only [ξ, G]
    rw [krasnoselskiiMann_succ, krasnoselskiiAvg_apply]
  have hC_closed : IsClosed (Function.fixedPoints T) := by
    rw [← fixedPointsOn_univ T]
    exact (Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn
      hT.isNonexpansiveOn).isClosed_fixedPointsOn isClosed_univ
  have hξ_weak : ∀ i : ℕ, ∃ z ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    intro i
    have hdiv_shift : ¬ Summable (fun k ↦ lam (k + i) * (1 - α * lam (k + i))) := fun hsum ↦
      hdiv ((summable_nat_add_iff (f := fun n ↦ lam n * (1 - α * lam n)) i).mp hsum)
    exact krasnoselskiiMann_weak_converges hT hfix (fun k ↦ (hlam (k + i)).1.le)
      (fun k ↦ (hlam (k + i)).2) hdiv_shift fun k ↦ by
        dsimp only [ξ]
        rw [krasnoselskiiMann_succ]
        module
  exact (approximateMethod_converges_in_closed hG_lip ξ herr_sum hx_G hξ0 hξ_step
    hC_closed).1 hξ_weak

/-- Weak and strong convergence of inexact non-stationary Krasnosel'skiĭ–Mann iterations from
translated exact Krasnosel'skiĭ–Mann iterations of `T` whenever `∑ η k ‖e k‖ < ∞` and
`∑ lam k ‖T_seq k (x k) - T (x k)‖ < ∞`. -/
theorem inexactNonstationaryKM_converges_of_translated {α : ℝ} {lam η : ℕ → ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T)
    (hlam : ∀ k, lam k ∈ Set.Ioc (0 : ℝ) (1 / α)) (hη : ∀ k, 0 ≤ η k)
    (T_seq : ℕ → H → H) {e x : ℕ → H}
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T_seq k (x k) + η k • e k)
    (hTkT_sum : Summable (fun k ↦ lam k * ‖T_seq k (x k) - T (x k)‖))
    (ξ : ℕ → ℕ → H) (hξ0 : ∀ i, ξ 0 i = x i)
    (hξ_step : ∀ k i, ξ (k + 1) i = (1 - lam (k + i)) • ξ k i + lam (k + i) • T (ξ k i))
    (ξLim : ℕ → H)
    (hξ_weak : ∀ i,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i)))) :
    (∃ xBar : H, Tendsto ξLim atTop (𝓝 xBar)) ∧
      (∀ xBar : H, Tendsto ξLim atTop (𝓝 xBar) →
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar))) ∧
      ((∀ i, Tendsto (fun k ↦ ξ k i) atTop (𝓝 (ξLim i))) →
        ∀ xBar : H, Tendsto ξLim atTop (𝓝 xBar) → Tendsto x atTop (𝓝 xBar)) := by
  let G : ℕ → H → H := fun k ↦ krasnoselskiiAvg (lam k) T
  let F : ℕ → H → H := fun k ↦ krasnoselskiiAvg (lam k) (T_seq k)
  have hG_lip : ∀ k, LipschitzWith 1 (G k) := fun k ↦
    lipschitzWith_one_krasnoselskiiAvg hT (hlam k)
  let err : ℕ → H := fun k ↦ η k • e k
  have herr_sum : Summable (fun k ↦ ‖err k‖) := by
    have heq : (fun k ↦ ‖err k‖) = fun k ↦ η k * ‖e k‖ :=
      funext fun k ↦ norm_smul_of_nonneg (hη k) (e k)
    rwa [heq]
  have hx_F : ∀ k, x (k + 1) = F k (x k) + err k := fun k ↦ by
    rw [hx_step k]
    dsimp only [F, err]
    rw [krasnoselskiiAvg_apply]
  have hξ_G : ∀ k i, ξ (k + 1) i = G (k + i) (ξ k i) := fun k i ↦ by
    rw [hξ_step k i]
    dsimp only [G]
    rw [krasnoselskiiAvg_apply]
  have hFG_sum : Summable (fun k ↦ ‖F k (x k) - G k (x k)‖) := by
    have heq : (fun k ↦ ‖F k (x k) - G k (x k)‖) = fun k ↦ lam k * ‖T_seq k (x k) - T (x k)‖ := by
      ext k
      dsimp only [F, G]
      rw [krasnoselskiiAvg_apply, krasnoselskiiAvg_apply,
        show ((1 - lam k) • x k + lam k • T_seq k (x k)) -
            ((1 - lam k) • x k + lam k • T (x k)) =
          lam k • (T_seq k (x k) - T (x k)) by module,
        norm_smul_of_nonneg (hlam k).1.le]
    rwa [heq]
  exact perturbedMethod_converges hG_lip ξ hx_F hξ0 hξ_G herr_sum hFG_sum ξLim hξ_weak

/-- Weak convergence of `x (k + 1) = (1 - lam k) • x k + lam k • T_seq k (x k) + η k • e k`
to a point in `Function.fixedPoints T` when `∑ η k ‖e k‖ < ∞`,
`∑ lam k ‖T_seq k (x k) - T (x k)‖ < ∞`, and `∑ lam k * (1 / α - lam k) = ∞`. -/
theorem inexactNonstationaryKM_weak_converges {α : ℝ} {lam η : ℕ → ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (hfix : (Function.fixedPoints T).Nonempty)
    (hlam : ∀ k, lam k ∈ Set.Ioc (0 : ℝ) (1 / α)) (hη : ∀ k, 0 ≤ η k)
    (T_seq : ℕ → H → H) {e x : ℕ → H}
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T_seq k (x k) + η k • e k)
    (hTkT_sum : Summable (fun k ↦ lam k * ‖T_seq k (x k) - T (x k)‖))
    (hdiv : ¬ Summable (fun k ↦ lam k * (1 / α - lam k))) :
    ∃ xBar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  classical
  have hα0 : 0 < α := hT.pos
  have hdiv' : ¬ Summable (fun k ↦ lam k * (1 - α * lam k)) := fun hsum ↦ hdiv <| by
    have heq : (fun k ↦ lam k * (1 / α - lam k)) =
        fun k ↦ α⁻¹ * (lam k * (1 - α * lam k)) := by
      ext k; field_simp [hα0.ne']
    rw [heq]
    exact hsum.mul_left α⁻¹
  let ξ : ℕ → ℕ → H := fun k i ↦ krasnoselskiiMann T (fun j ↦ lam (j + i)) (x i) k
  have hξ0 : ∀ i, ξ 0 i = x i := fun i ↦ by dsimp only [ξ]; rw [krasnoselskiiMann_zero]
  have hξ_step : ∀ k i, ξ (k + 1) i = (1 - lam (k + i)) • ξ k i + lam (k + i) • T (ξ k i) :=
    fun k i ↦ by dsimp only [ξ]; rw [krasnoselskiiMann_succ]
  have hξ_ex : ∀ i : ℕ, ∃ z ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    intro i
    have hdiv_shift : ¬ Summable (fun k ↦ lam (k + i) * (1 - α * lam (k + i))) := fun hsum ↦
      hdiv' ((summable_nat_add_iff (f := fun n ↦ lam n * (1 - α * lam n)) i).mp hsum)
    exact krasnoselskiiMann_weak_converges hT hfix (fun k ↦ (hlam (k + i)).1.le)
      (fun k ↦ (hlam (k + i)).2) hdiv_shift fun k ↦ by
        dsimp only [ξ]; rw [krasnoselskiiMann_succ]; module
  let ξLim : ℕ → H := fun i ↦ (hξ_ex i).choose
  have hξ_mem : ∀ i, ξLim i ∈ Function.fixedPoints T := fun i ↦ (hξ_ex i).choose_spec.1
  have hξ_weak : ∀ i,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i))) :=
    fun i ↦ (hξ_ex i).choose_spec.2
  have hconv := inexactNonstationaryKM_converges_of_translated hT hlam hη T_seq he_sum hx_step
    hTkT_sum ξ hξ0 hξ_step ξLim hξ_weak
  obtain ⟨xBar, hxBar_lim⟩ := hconv.1
  have hfix_closed : IsClosed (Function.fixedPoints T) := by
    rw [← fixedPointsOn_univ T]
    exact (Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn
      hT.isNonexpansiveOn).isClosed_fixedPointsOn isClosed_univ
  have hxBar_mem : xBar ∈ Function.fixedPoints T :=
    hfix_closed.mem_of_tendsto hxBar_lim (Eventually.of_forall hξ_mem)
  exact ⟨xBar, hxBar_mem, hconv.2.1 xBar hxBar_lim⟩

end WeakStabilityKM

/-! ### Exact and Inexact Non-Stationary Metric-Subregularity Convergence -/

section NonstationarySubregularKM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The exact non-stationary Krasnosel'skiĭ–Mann iteration
`x (k + 1) = (1 - lam k) • x k + lam k • T k (x k)` is Fejér monotone with respect to
`⋂ k, Function.fixedPoints (T k)`. -/
theorem exactNonstationaryKM_isFejerMonotone {T : ℕ → H → H} {α lam : ℕ → ℝ}
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) {x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k)) :
    Metric.IsFejerMonotone (⋂ k : ℕ, Function.fixedPoints (T k)) x := by
  intro z hz k
  have hz_fix : z ∈ Function.fixedPoints (T k) := (Set.mem_iInter.mp hz) k
  have h := (hT k).norm_krasnoselskiiAvg_sub_le (hlam k).1.le (hlam k).2.le (x k) hz_fix
  rw [krasnoselskiiAvg_apply, ← hx_step k] at h
  simpa only [dist_eq_norm] using h

private lemma isClosed_fixedPoints_of_isAveragedOn {α : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) : IsClosed (Function.fixedPoints T) := by
  rw [← fixedPointsOn_univ T]
  exact (Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn
    hT.isNonexpansiveOn).isClosed_fixedPointsOn isClosed_univ

omit [InnerProductSpace ℝ H] in
private lemma inv_id_sub_eq_fixedPoints (T : H → H) :
    SetValuedMap.inv (fun z : H ↦ ({z - T z} : Set H)) 0 = Function.fixedPoints T := by
  ext z
  simp only [SetValuedMap.mem_inv_iff, Set.mem_singleton_iff, Function.mem_fixedPoints_iff]
  rw [eq_comm, sub_eq_zero, eq_comm]

variable [CompleteSpace H]

/-- Under explicit radicand nonnegativity `lam k * (1 - lam k * α k) ≤ α k * γ k ^ 2` and metric
subregularity of `Id - T k` at `xBar` on `B[xBar; δSeq k]`, every iterate stays in
`B[xBar; ⨅ j, δSeq j]` and `infDist (x (k + 1)) (Fix (T k)) ≤ ρ k * infDist (x k) (Fix (T k))`.
-/
theorem exactNonstationaryKM_infDist_le_of_radicand_nonneg {T : ℕ → H → H} {α lam : ℕ → ℝ}
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) {x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k))
    {xBar : H} (hxBar : xBar ∈ ⋂ k : ℕ, Function.fixedPoints (T k))
    (γ δSeq : ℕ → ℝ) (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δSeq k)
    (hSub : ∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq k),
      Metric.infDist u (SetValuedMap.inv (fun z : H ↦ ({z - T k z} : Set H)) 0) ≤
        γ k * ‖u - T k u‖)
    (hx0 : x 0 ∈ Metric.closedBall xBar (⨅ k, δSeq k))
    (hRad : ∀ k, lam k * (1 - lam k * α k) ≤ α k * γ k ^ 2) :
    ∀ k : ℕ, x k ∈ Metric.closedBall xBar (⨅ j, δSeq j) ∧
      Metric.infDist (x (k + 1)) (Function.fixedPoints (T k)) ≤
        Real.sqrt (1 - lam k * (1 - lam k * α k) / (α k * γ k ^ 2)) *
          Metric.infDist (x k) (Function.fixedPoints (T k)) := by
  have hfejer := exactNonstationaryKM_isFejerMonotone hT hlam hx_step
  have hball : ∀ k : ℕ, x k ∈ Metric.closedBall xBar (⨅ j, δSeq j) := fun k ↦ by
    induction k with
    | zero => exact hx0
    | succ k ih =>
      have hle : dist (x (k + 1)) xBar ≤ dist (x k) xBar := hfejer xBar hxBar k
      exact Metric.mem_closedBall.mpr (hle.trans (Metric.mem_closedBall.mp ih))
  intro k
  refine ⟨hball k, ?_⟩
  have hxBar_k : xBar ∈ Function.fixedPoints (T k) := (Set.mem_iInter.mp hxBar) k
  have hδ_le_k : (⨅ j, δSeq j) ≤ δSeq k :=
    ciInf_le ⟨0, Set.forall_mem_range.2 fun j ↦ (hδ_pos j).le⟩ k
  have hSub_k : ∀ u ∈ Metric.closedBall xBar (⨅ j, δSeq j),
      Metric.infDist u (Function.fixedPoints (T k)) ≤ γ k * ‖u - T k u‖ := fun u hu ↦ by
    have hu' : u ∈ Metric.closedBall xBar (δSeq k) :=
      Metric.closedBall_subset_closedBall hδ_le_k hu
    simpa only [inv_id_sub_eq_fixedPoints] using hSub k u hu'
  have hcontr := (averaged_metricSubreg_contraction_of_radicand_nonneg (hT k) ⟨xBar, hxBar_k⟩
    (hlam k) (hγ_pos k) hSub_k (hRad k)).2.2 (x k) (hball k)
  simpa only [krasnoselskiiAvg_apply, ← hx_step k] using hcontr

/-- For exact non-stationary Krasnosel'skiĭ–Mann iterations under metric subregularity of `Id - T k`
at `xBar` on `B[xBar; δSeq k]`, every iterate satisfies `x k ∈ B[xBar; ⨅ j, δSeq j]` and
`infDist (x (k + 1)) (Fix (T k)) ≤ ρ k * infDist (x k) (Fix (T k))` (without assuming
non-containment of `B[xBar; ⨅ j, δSeq j]` in `Fix (T k)`). -/
theorem exactNonstationaryKM_infDist_le {T : ℕ → H → H} {α lam : ℕ → ℝ}
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) {x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k))
    {xBar : H} (hxBar : xBar ∈ ⋂ k : ℕ, Function.fixedPoints (T k))
    (γ δSeq : ℕ → ℝ) (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δSeq k)
    (hSub : ∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq k),
      Metric.infDist u (SetValuedMap.inv (fun z : H ↦ ({z - T k z} : Set H)) 0) ≤
        γ k * ‖u - T k u‖)
    (hx0 : x 0 ∈ Metric.closedBall xBar (⨅ k, δSeq k)) :
    ∀ k : ℕ, x k ∈ Metric.closedBall xBar (⨅ j, δSeq j) ∧
      Metric.infDist (x (k + 1)) (Function.fixedPoints (T k)) ≤
        Real.sqrt (1 - lam k * (1 - lam k * α k) / (α k * γ k ^ 2)) *
          Metric.infDist (x k) (Function.fixedPoints (T k)) := by
  have hfejer := exactNonstationaryKM_isFejerMonotone hT hlam hx_step
  have hball : ∀ k : ℕ, x k ∈ Metric.closedBall xBar (⨅ j, δSeq j) := fun k ↦ by
    induction k with
    | zero => exact hx0
    | succ k ih =>
      have hle : dist (x (k + 1)) xBar ≤ dist (x k) xBar := hfejer xBar hxBar k
      exact Metric.mem_closedBall.mpr (hle.trans (Metric.mem_closedBall.mp ih))
  intro k
  refine ⟨hball k, ?_⟩
  by_cases hsub : Metric.closedBall xBar (⨅ j, δSeq j) ⊆ Function.fixedPoints (T k)
  · have hxk_fix : x k ∈ Function.fixedPoints (T k) := hsub (hball k)
    have hxsucc : x (k + 1) = x k := by
      rw [hx_step k, Function.mem_fixedPoints_iff.mp hxk_fix]
      module
    rw [hxsucc, Metric.infDist_zero_of_mem hxk_fix, mul_zero]
  · have hxBar_k : xBar ∈ Function.fixedPoints (T k) := (Set.mem_iInter.mp hxBar) k
    have hδ_le_k : (⨅ j, δSeq j) ≤ δSeq k :=
      ciInf_le ⟨0, Set.forall_mem_range.2 fun j ↦ (hδ_pos j).le⟩ k
    have hSub_k : ∀ u ∈ Metric.closedBall xBar (⨅ j, δSeq j),
        Metric.infDist u (Function.fixedPoints (T k)) ≤ γ k * ‖u - T k u‖ := fun u hu ↦ by
      simpa only [inv_id_sub_eq_fixedPoints] using
        hSub k u (Metric.closedBall_subset_closedBall hδ_le_k hu)
    have hcontr := (averaged_metricSubreg_contraction (hT k) ⟨xBar, hxBar_k⟩ (hlam k)
      (hγ_pos k) hSub_k hsub).2.2 (x k) (hball k)
    simpa only [krasnoselskiiAvg_apply, ← hx_step k] using hcontr

private lemma rad_nonneg_of_not_subset {α lam κ δ : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (hfix : (Function.fixedPoints T).Nonempty)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / α)) {xBar : H}
    (hSub : ∀ u ∈ Metric.closedBall xBar δ,
      Metric.infDist u (Function.fixedPoints T) ≤ κ * ‖u - T u‖)
    (hNonSub : ¬ (Metric.closedBall xBar δ ⊆ Function.fixedPoints T)) :
    lam * (1 - lam * α) ≤ α * κ ^ 2 := by
  have hα0 : 0 < α := hT.pos
  have hfix_closed := isClosed_fixedPoints_of_isAveragedOn hT
  rw [Set.not_subset] at hNonSub
  obtain ⟨u₀, hu₀_ball, hu₀_not⟩ := hNonSub
  have hd_pos : 0 < Metric.infDist u₀ (Function.fixedPoints T) := by
    rw [lt_iff_le_and_ne]
    refine ⟨Metric.infDist_nonneg, fun heq ↦ hu₀_not ?_⟩
    exact (hfix_closed.mem_iff_infDist_zero hfix).mpr heq.symm
  have hsub0 := hSub u₀ hu₀_ball
  have hres_pos : 0 < ‖u₀ - T u₀‖ := by
    by_contra hle
    have h0 : ‖u₀ - T u₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero] at hsub0
    linarith
  have hdesc := (averaged_metricSubreg_descent hT hfix hlam).2.1 u₀
  have hη_le : (lam * (1 - lam * α) / α) * ‖u₀ - T u₀‖ ^ 2 ≤ κ ^ 2 * ‖u₀ - T u₀‖ ^ 2 := by
    have hinf_le : Metric.infDist u₀ (Function.fixedPoints T) ^ 2 ≤ κ ^ 2 * ‖u₀ - T u₀‖ ^ 2 :=
      (pow_le_pow_left₀ Metric.infDist_nonneg hsub0 2).trans_eq (by ring)
    linarith [sq_nonneg (Metric.infDist (krasnoselskiiAvg lam T u₀) (Function.fixedPoints T))]
  have hdiv_le : lam * (1 - lam * α) / α ≤ κ ^ 2 :=
    le_of_mul_le_mul_right hη_le (sq_pos_of_pos hres_pos)
  exact ((div_le_iff₀ hα0).mp hdiv_le).trans_eq (mul_comm _ _)

/-- Under explicit radicand nonnegativity `lam k * (1 - lam k * α k) ≤ α k * γ k ^ 2`, metric
subregularity of `Id - T k` gives the sharp asymptotic rate bound on `ρ`, tail geometric
`Metric.infDist` contraction, R-linear convergence `‖x k - xHat‖ ≤ 2 μ^{k-K} infDist (x K) C`, and
`xHat = Metric.nearestPointProj C (x 0)` when `C` is affine. -/
theorem exactNonstationaryKM_subreg_of_radicand_nonneg {T : ℕ → H → H} {α lam : ℕ → ℝ} {C : Set H}
    (hFix : ∀ k, Function.fixedPoints (T k) = C) (hC_ne : C.Nonempty)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) {x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k))
    {xBar : H} (hxBar : xBar ∈ C)
    (γ δSeq : ℕ → ℝ) (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δSeq k)
    (hSub : ∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq k),
      Metric.infDist u (SetValuedMap.inv (fun z : H ↦ ({z - T k z} : Set H)) 0) ≤
        γ k * ‖u - T k u‖)
    (hx0 : x 0 ∈ Metric.closedBall xBar (⨅ k, δSeq k))
    (hRad : ∀ k, lam k * (1 - lam k * α k) ≤ α k * γ k ^ 2)
    (hlam_inf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hα_pos : 0 < Filter.limsup α atTop)
    (hlam_sup :
      Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
        ((1 / Filter.limsup α atTop : ℝ) : EReal))
    (hγ_lt : Filter.limsup (fun k ↦ (γ k : EReal)) atTop < ⊤) :
    (let αLim := Filter.limsup α atTop
    let lamInf := Filter.liminf lam atTop
    let lamSup := Filter.limsup lam atTop
    let γLim := Filter.limsup γ atTop
    let ρSeq : ℕ → ℝ := fun k ↦ Real.sqrt (1 - lam k * (1 - lam k * α k) / (α k * γ k ^ 2))
    let ρ := Filter.limsup ρSeq atTop
    (0 ≤ ρ ∧
        ρ ≤ Real.sqrt (1 - lamInf * (1 / αLim - lamSup) / γLim ^ 2) ∧
        Real.sqrt (1 - lamInf * (1 / αLim - lamSup) / γLim ^ 2) <
          1 / Real.sqrt (1 + lamInf * (1 / αLim - lamSup) / γLim ^ 2) ∧
        1 / Real.sqrt (1 + lamInf * (1 / αLim - lamSup) / γLim ^ 2) < 1) ∧
      (∃ K : ℕ, ∃ μ ∈ Set.Ioo ρ 1,
        ∀ k ≥ K, Metric.infDist (x (k + 1)) C ≤ μ * Metric.infDist (x k) C) ∧
      (∃ xHat ∈ C, ∃ K : ℕ, ∃ μ ∈ Set.Ioo ρ 1,
        Tendsto x atTop (𝓝 xHat) ∧
        (∀ k ≥ K, ‖x k - xHat‖ ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C) ∧
        Filter.limsup (fun k : ℕ ↦ ‖x k - xHat‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ μ ∧
        (Optimization.IsAffineSet C → xHat = Metric.nearestPointProj C (x 0)))) := by
  have hInter_eq : (⋂ k : ℕ, Function.fixedPoints (T k)) = C := by
    simp_rw [hFix, Set.iInter_const]
  have hxBar_iInter : xBar ∈ ⋂ k : ℕ, Function.fixedPoints (T k) := hInter_eq ▸ hxBar
  have hC_closed : IsClosed C := hFix 0 ▸ isClosed_fixedPoints_of_isAveragedOn (hT 0)
  have hfejer_C : Metric.IsFejerMonotone C x := by
    simpa only [hInter_eq] using exactNonstationaryKM_isFejerMonotone hT hlam hx_step
  have hα_bdd : IsBoundedUnder (· ≤ ·) atTop α :=
    isBoundedUnder_of_eventually_le (a := (1 : ℝ)) (Eventually.of_forall fun k ↦ (hT k).le_one)
  have hα_cobdd : IsCoboundedUnder (· ≤ ·) atTop α :=
    IsCoboundedUnder.of_frequently_ge ((Eventually.of_forall fun k ↦ (hT k).pos.le).frequently)
  have hlam0_ereal : (0 : EReal) ≤ Filter.liminf (fun k ↦ (lam k : EReal)) atTop := hlam_inf.le
  have hlam_sup_ge0 : (0 : EReal) ≤ Filter.limsup (fun k ↦ (lam k : EReal)) atTop :=
    hlam0_ereal.trans liminf_le_limsup
  obtain ⟨l₁, hl₁_pos, hl₁_lt⟩ := ereal_pos_exists_coe hlam_inf
  obtain ⟨l₂, hl₂_sup, hl₂_lt⟩ := ereal_lt_coe_exists_coe hlam_sup_ge0 hlam_sup
  have hev_lam_low : ∀ᶠ k in atTop, l₁ < lam k :=
    (Filter.eventually_lt_of_lt_liminf hl₁_lt).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
  have hev_lam_up : ∀ᶠ k in atTop, lam k < l₂ :=
    (Filter.eventually_lt_of_limsup_lt hl₂_sup).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
  have hlam_bdd_le : IsBoundedUnder (· ≤ ·) atTop lam :=
    isBoundedUnder_of_eventually_le (hev_lam_up.mono fun _ h ↦ h.le)
  have hlam_bdd_ge : IsBoundedUnder (· ≥ ·) atTop lam :=
    isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (Eventually.of_forall fun k ↦ (hlam k).1.le)
  have hlam_cobdd_le : IsCoboundedUnder (· ≤ ·) atTop lam :=
    IsCoboundedUnder.of_frequently_ge ((Eventually.of_forall fun k ↦ (hlam k).1.le).frequently)
  have hlam_cobdd_ge : IsCoboundedUnder (· ≥ ·) atTop lam :=
    IsCoboundedUnder.of_frequently_le (hev_lam_up.frequently.mono fun _ h ↦ h.le)
  obtain ⟨G, hG_lt⟩ := ereal_lt_top_exists_coe hγ_lt
  have hev_γ_up : ∀ᶠ k in atTop, γ k < G :=
    (Filter.eventually_lt_of_limsup_lt hG_lt).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
  have hγ_bdd : IsBoundedUnder (· ≤ ·) atTop γ :=
    isBoundedUnder_of_eventually_le (hev_γ_up.mono fun _ h ↦ h.le)
  have hγ_cobdd : IsCoboundedUnder (· ≤ ·) atTop γ :=
    IsCoboundedUnder.of_frequently_ge ((Eventually.of_forall fun k ↦ (hγ_pos k).le).frequently)
  set αLim : ℝ := Filter.limsup α atTop
  set lamInf : ℝ := Filter.liminf lam atTop
  set lamSup : ℝ := Filter.limsup lam atTop
  set γLim : ℝ := Filter.limsup γ atTop
  have hlamInf_pos : 0 < lamInf :=
    hl₁_pos.trans_le (le_liminf_of_le hlam_cobdd_ge (hev_lam_low.mono fun _ h ↦ h.le))
  have hlamInf_le_sup : lamInf ≤ lamSup := liminf_le_limsup hlam_bdd_le hlam_bdd_ge
  have hlamSup_le_l2 : lamSup ≤ l₂ :=
    limsup_le_of_le hlam_cobdd_le (hev_lam_up.mono fun _ h ↦ h.le)
  have hlamSup_lt : lamSup < 1 / αLim := hlamSup_le_l2.trans_lt hl₂_lt
  have hγLim_nonneg : 0 ≤ γLim :=
    le_limsup_of_frequently_le ((Eventually.of_forall fun k ↦ (hγ_pos k).le).frequently) hγ_bdd
  have hprod_lt : αLim * lamSup < 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ hα_pos).mp hlamSup_lt
  let margin : ℝ := (1 - αLim * lamSup) / 2
  have hmargin_pos : 0 < margin := half_pos (sub_pos.mpr hprod_lt)
  let ε₁ : ℝ := min 1 (margin / (αLim + lamSup + 1))
  have hε₁_pos : 0 < ε₁ :=
    lt_min zero_lt_one (div_pos hmargin_pos (by linarith [hα_pos, hlamInf_pos]))
  let ε₀ : ℝ := min (lamInf / 2) ε₁
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hlamInf_pos) hε₁_pos
  have hsmall_prod : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, (αLim + ε) * (lamSup + ε) < 1 := by
    intro ε ⟨hε_pos, hε_lt⟩
    have hle1 : ε ≤ 1 := (hε_lt.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
    have hle2 : ε * (αLim + lamSup + 1) ≤ margin := by
      have hdiv : ε ≤ margin / (αLim + lamSup + 1) :=
        (hε_lt.trans_le (min_le_right _ _)).le.trans (min_le_right _ _)
      exact (le_div_iff₀ (by linarith [hα_pos, hlamInf_pos])).mp hdiv
    have hsq : ε * ε ≤ ε := by nlinarith
    calc (αLim + ε) * (lamSup + ε)
        = αLim * lamSup + ε * (αLim + lamSup) + ε * ε := by ring
      _ ≤ αLim * lamSup + ε * (αLim + lamSup + 1) := by linarith
      _ ≤ αLim * lamSup + margin := by linarith
      _ < 1 := by dsimp only [margin]; linarith
  have hev_bounds : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ᶠ k in atTop,
      lamInf - ε < lam k ∧ lam k < lamSup + ε ∧ α k < αLim + ε ∧ γ k < γLim + ε := by
    intro ε ⟨hε_pos, _⟩
    have h1 := Filter.eventually_lt_of_lt_liminf (sub_lt_self lamInf hε_pos) hlam_bdd_ge
    have h2 := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right lamSup hε_pos) hlam_bdd_le
    have h3 := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right αLim hε_pos) hα_bdd
    have h4 := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right γLim hε_pos) hγ_bdd
    filter_upwards [h1, h2, h3, h4] with k hk1 hk2 hk3 hk4
    exact ⟨hk1, hk2, hk3, hk4⟩
  have hRad_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) ≤ (γLim + ε) ^ 2 := by
    intro ε hε
    have hprod := hsmall_prod ε hε
    have hε_lt_half : ε < lamInf / 2 := hε.2.trans_le (min_le_left _ _)
    have hlam_l_pos : 0 < lamInf - ε := by linarith
    have hα_u_pos : 0 < αLim + ε := by linarith [hε.1]
    have hdiff_pos : 0 < 1 / (αLim + ε) - (lamSup + ε) := by
      rw [sub_pos, lt_div_iff₀ hα_u_pos]
      linarith
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (hev_bounds ε hε).exists
    have hαk_pos : 0 < α k := (hT k).pos
    have hinv_le : 1 / (αLim + ε) ≤ 1 / α k := (one_div_lt_one_div_of_lt hαk_pos hk3).le
    have hdiff_le : 1 / (αLim + ε) - (lamSup + ε) ≤ 1 / α k - lam k := by linarith
    have hrad_k : lam k * (1 / α k - lam k) ≤ γ k ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right (hRad k) hαk_pos.le
      calc lam k * (1 / α k - lam k)
          = lam k * (1 - lam k * α k) / α k := by field_simp [hαk_pos.ne']
        _ ≤ α k * γ k ^ 2 / α k := hdiv
        _ = γ k ^ 2 := by field_simp [hαk_pos.ne']
    have hmul_le : (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) ≤ lam k * (1 / α k - lam k) :=
      mul_le_mul hk1.le hdiff_le hdiff_pos.le (hlam k).1.le
    have hγ_le : γ k ^ 2 ≤ (γLim + ε) ^ 2 :=
      pow_le_pow_left₀ (hγ_pos k).le hk4.le 2
    exact hmul_le.trans (hrad_k.trans hγ_le)
  have htend_eps_Ioi : Tendsto (fun ε : ℝ ↦ (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (lamInf * (1 / αLim - lamSup))) := by
    have ht1 : Tendsto (fun ε : ℝ ↦ lamInf - ε) (𝓝 (0 : ℝ)) (𝓝 (lamInf - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    have ht2 : Tendsto (fun ε : ℝ ↦ 1 / (αLim + ε) - (lamSup + ε)) (𝓝 (0 : ℝ))
        (𝓝 (1 / (αLim + 0) - (lamSup + 0))) :=
      (tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by linarith [hα_pos])).sub
        (tendsto_const_nhds.add tendsto_id)
    simpa only [sub_zero, add_zero] using (ht1.mul ht2).mono_left nhdsWithin_le_nhds
  have htend_γ_Ioi : Tendsto (fun ε : ℝ ↦ (γLim + ε) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (γLim ^ 2)) := by
    have ht : Tendsto (fun ε : ℝ ↦ (γLim + ε) ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((γLim + 0) ^ 2)) :=
      ((tendsto_const_nhds (x := γLim)).add tendsto_id).pow 2
    simpa only [add_zero] using ht.mono_left nhdsWithin_le_nhds
  have hRad_lim : lamInf * (1 / αLim - lamSup) ≤ γLim ^ 2 := by
    have hev_Ioi : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) ≤ (γLim + ε) ^ 2 := by
      have hmem : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀_pos
      exact Filter.eventually_of_mem hmem fun ε hε ↦ hRad_eps ε hε
    exact le_of_tendsto_of_tendsto htend_eps_Ioi htend_γ_Ioi hev_Ioi
  have hnum_pos : 0 < lamInf * (1 / αLim - lamSup) :=
    mul_pos hlamInf_pos (sub_pos.mpr hlamSup_lt)
  have hγLim_pos : 0 < γLim := by
    rcases hγLim_nonneg.eq_or_lt with heq | hpos
    · exfalso; rw [← heq, zero_pow two_ne_zero] at hRad_lim; linarith
    · exact hpos
  let ρSeq : ℕ → ℝ := fun k ↦ Real.sqrt (1 - lam k * (1 - lam k * α k) / (α k * γ k ^ 2))
  have hρSeq_nonneg : ∀ k, 0 ≤ ρSeq k := fun k ↦ Real.sqrt_nonneg _
  have hρSeq_le_one : ∀ k, ρSeq k ≤ 1 := fun k ↦ by
    have hαk0 : 0 < α k := (hT k).pos
    have ht_nn : 0 ≤ lam k * (1 - lam k * α k) / (α k * γ k ^ 2) := by
      have h1 : lam k * α k < 1 := (lt_div_iff₀ hαk0).mp (hlam k).2
      exact div_nonneg (mul_nonneg (hlam k).1.le (sub_nonneg.mpr h1.le))
        (mul_nonneg hαk0.le (sq_nonneg _))
    exact Real.sqrt_le_one.mpr (by linarith)
  have hρSeq_bdd : IsBoundedUnder (· ≤ ·) atTop ρSeq :=
    isBoundedUnder_of_eventually_le (a := (1 : ℝ)) (Eventually.of_forall hρSeq_le_one)
  have hρSeq_cobdd : IsCoboundedUnder (· ≤ ·) atTop ρSeq :=
    IsCoboundedUnder.of_frequently_ge ((Eventually.of_forall hρSeq_nonneg).frequently)
  set ρ : ℝ := Filter.limsup ρSeq atTop
  have hρ_nonneg : 0 ≤ ρ :=
    le_limsup_of_frequently_le ((Eventually.of_forall hρSeq_nonneg).frequently) hρSeq_bdd
  have hρ_le_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ρ ≤ Real.sqrt (1 - (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) / (γLim + ε) ^ 2) := by
    intro ε hε
    have hprod := hsmall_prod ε hε
    have hε_lt_half : ε < lamInf / 2 := hε.2.trans_le (min_le_left _ _)
    have hlam_l_pos : 0 < lamInf - ε := by linarith
    have hα_u_pos : 0 < αLim + ε := by linarith [hε.1]
    have hdiff_pos : 0 < 1 / (αLim + ε) - (lamSup + ε) := by
      rw [sub_pos, lt_div_iff₀ hα_u_pos]; linarith
    have hγ_u_pos : 0 < γLim + ε := by linarith [hε.1, hγLim_pos]
    have hev_ρ : ∀ᶠ k in atTop,
        ρSeq k ≤
          Real.sqrt (1 - (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) / (γLim + ε) ^ 2) := by
      refine (hev_bounds ε hε).mono fun k ⟨hk1, hk2, hk3, hk4⟩ ↦ ?_
      have hαk0 : 0 < α k := (hT k).pos
      have hinv_le : 1 / (αLim + ε) ≤ 1 / α k := (one_div_lt_one_div_of_lt hαk0 hk3).le
      have hdiff_le : 1 / (αLim + ε) - (lamSup + ε) ≤ 1 / α k - lam k := by linarith
      have hnum_le : (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) ≤ lam k * (1 / α k - lam k) :=
        mul_le_mul hk1.le hdiff_le hdiff_pos.le (hlam k).1.le
      have hγ_sq_le : γ k ^ 2 ≤ (γLim + ε) ^ 2 := pow_le_pow_left₀ (hγ_pos k).le hk4.le 2
      have hdiv_le :
          (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) / (γLim + ε) ^ 2 ≤
            lam k * (1 - lam k * α k) / (α k * γ k ^ 2) := by
        rw [show lam k * (1 - lam k * α k) / (α k * γ k ^ 2) =
            lam k * (1 / α k - lam k) / γ k ^ 2 by field_simp [hαk0.ne']]
        calc ((lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε))) / (γLim + ε) ^ 2
            ≤ (lam k * (1 / α k - lam k)) / (γLim + ε) ^ 2 :=
              div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
          _ ≤ (lam k * (1 / α k - lam k)) / γ k ^ 2 :=
              div_le_div_of_nonneg_left
                ((mul_nonneg hlam_l_pos.le hdiff_pos.le).trans hnum_le)
                (sq_pos_of_pos (hγ_pos k)) hγ_sq_le
      exact Real.sqrt_le_sqrt (by linarith)
    exact limsup_le_of_le hρSeq_cobdd hev_ρ
  have htend_sqrt : Tendsto
      (fun ε : ℝ ↦ Real.sqrt (1 - (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) / (γLim + ε) ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (1 - lamInf * (1 / αLim - lamSup) / γLim ^ 2))) := by
    have hdiv_t : Tendsto
        (fun ε : ℝ ↦ 1 - (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) / (γLim + ε) ^ 2)
        (𝓝 (0 : ℝ))
        (𝓝 (1 - lamInf * (1 / αLim - lamSup) / γLim ^ 2)) := by
      have ht_num : Tendsto (fun ε : ℝ ↦ (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)))
          (𝓝 (0 : ℝ)) (𝓝 (lamInf * (1 / αLim - lamSup))) := by
        have ht1 : Tendsto (fun ε : ℝ ↦ lamInf - ε) (𝓝 (0 : ℝ)) (𝓝 (lamInf - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        have ht2 : Tendsto (fun ε : ℝ ↦ 1 / (αLim + ε) - (lamSup + ε)) (𝓝 (0 : ℝ))
            (𝓝 (1 / (αLim + 0) - (lamSup + 0))) :=
          (tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by linarith [hα_pos])).sub
            (tendsto_const_nhds.add tendsto_id)
        simpa only [sub_zero, add_zero] using ht1.mul ht2
      have ht_den : Tendsto (fun ε : ℝ ↦ (γLim + ε) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (γLim ^ 2)) := by
        have ht : Tendsto (fun ε : ℝ ↦ (γLim + ε) ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((γLim + 0) ^ 2)) :=
          ((tendsto_const_nhds (x := γLim)).add tendsto_id).pow 2
        simpa only [add_zero] using ht
      exact tendsto_const_nhds.sub (ht_num.div ht_den (pow_ne_zero 2 hγLim_pos.ne'))
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv_t).mono_left nhdsWithin_le_nhds
  have hρ_le_ub : ρ ≤ Real.sqrt (1 - lamInf * (1 / αLim - lamSup) / γLim ^ 2) := by
    have hev_Ioi : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ρ ≤ Real.sqrt (1 - (lamInf - ε) * (1 / (αLim + ε) - (lamSup + ε)) / (γLim + ε) ^ 2) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₀_pos) fun ε hε ↦ hρ_le_eps ε hε
    exact ge_of_tendsto htend_sqrt hev_Ioi
  let t : ℝ := lamInf * (1 / αLim - lamSup) / γLim ^ 2
  have ht_pos : 0 < t := div_pos hnum_pos (sq_pos_of_pos hγLim_pos)
  have ht_le_one : t ≤ 1 := (div_le_one (sq_pos_of_pos hγLim_pos)).mpr hRad_lim
  have hub_lt : Real.sqrt (1 - t) < 1 / Real.sqrt (1 + t) := by
    have hsq : (Real.sqrt (1 - t) * Real.sqrt (1 + t)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht_le_one), Real.sq_sqrt (by linarith)]
      nlinarith [sq_pos_of_pos ht_pos]
    have hmul : Real.sqrt (1 - t) * Real.sqrt (1 + t) < 1 := by
      nlinarith [Real.sqrt_nonneg (1 - t), Real.sqrt_nonneg (1 + t)]
    exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr hmul
  have hinv_lt_one : 1 / Real.sqrt (1 + t) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by linarith))]
    have h1 : 1 < 1 + t := by linarith
    have hsq : 1 ^ 2 < Real.sqrt (1 + t) ^ 2 := by
      rw [one_pow, Real.sq_sqrt (by linarith)]; exact h1
    nlinarith [Real.sqrt_nonneg (1 + t)]
  have hρ_lt_one : ρ < 1 := hρ_le_ub.trans_lt (hub_lt.trans hinv_lt_one)
  let μ : ℝ := (ρ + 1) / 2
  have hμ_mem : μ ∈ Set.Ioo ρ 1 := by dsimp only [μ]; exact ⟨by linarith, by linarith⟩
  have hμ_nonneg : 0 ≤ μ := hρ_nonneg.trans hμ_mem.1.le
  have hev_ρ_lt : ∀ᶠ k in atTop, ρSeq k < μ :=
    Filter.eventually_lt_of_limsup_lt hμ_mem.1 hρSeq_bdd
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev_ρ_lt
  have hcontr_k := exactNonstationaryKM_infDist_le_of_radicand_nonneg hT hlam hx_step hxBar_iInter
    γ δSeq hγ_pos hδ_pos hSub hx0 hRad
  have hcontr_tail : ∀ k ≥ K, Metric.infDist (x (k + 1)) C ≤ μ * Metric.infDist (x k) C := by
    intro k hk
    have hck := (hcontr_k k).2
    rw [hFix k] at hck
    exact hck.trans (mul_le_mul_of_nonneg_right (hK k hk).le Metric.infDist_nonneg)
  obtain ⟨xHat, hxHat_mem, hxHat_lim, hbound⟩ :=
    hfejer_C.exists_mem_and_dist_le_two_mul_pow hC_ne hC_closed hμ_nonneg hμ_mem.2 hcontr_tail
  obtain ⟨xHat', _, hxHat'_lim, hlimsup⟩ :=
    hfejer_C.limsup_dist_rpow_inv_le_of_tail_infDist hC_ne hC_closed hμ_nonneg hμ_mem.2 hcontr_tail
  have hlimsup_eq :
      Filter.limsup (fun k : ℕ ↦ ‖x k - xHat‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ μ := by
    have heq : xHat' = xHat := tendsto_nhds_unique hxHat'_lim hxHat_lim
    rw [heq] at hlimsup
    simpa only [dist_eq_norm] using hlimsup
  have hbound_norm : ∀ k ≥ K, ‖x k - xHat‖ ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C := by
    intro k hk
    simpa only [dist_eq_norm] using hbound k hk
  have haff : Optimization.IsAffineSet C → xHat = Metric.nearestPointProj C (x 0) := fun hC_aff ↦
    hC_aff.eq_nearestPointProj_of_isFejerMonotone_of_tendsto_toWeakSpace hC_closed hfejer_C
      hxHat_mem (((toWeakSpaceCLM ℝ H).continuous.tendsto xHat).comp hxHat_lim)
  exact ⟨⟨hρ_nonneg, hρ_le_ub, hub_lt, hinv_lt_one⟩, ⟨K, μ, hμ_mem, hcontr_tail⟩,
    ⟨xHat, hxHat_mem, K, μ, hμ_mem, hxHat_lim, hbound_norm, hlimsup_eq, haff⟩⟩

/-- Asymptotic metric-subregularity rate bound and R-linear convergence for exact non-stationary
Krasnosel'skiĭ–Mann iterations under the non-containment guard
`¬ (Metric.closedBall xBar (⨅ k, δSeq k) ⊆ C)`. -/
theorem exactNonstationaryKM_subreg {T : ℕ → H → H} {α lam : ℕ → ℝ} {C : Set H}
    (hFix : ∀ k, Function.fixedPoints (T k) = C) (hC_ne : C.Nonempty)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) {x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k))
    {xBar : H} (hxBar : xBar ∈ C)
    (γ δSeq : ℕ → ℝ) (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δSeq k)
    (hSub : ∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq k),
      Metric.infDist u (SetValuedMap.inv (fun z : H ↦ ({z - T k z} : Set H)) 0) ≤
        γ k * ‖u - T k u‖)
    (hx0 : x 0 ∈ Metric.closedBall xBar (⨅ k, δSeq k))
    (hNonSub : ¬ (Metric.closedBall xBar (⨅ k, δSeq k) ⊆ C))
    (hlam_inf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hα_pos : 0 < Filter.limsup α atTop)
    (hlam_sup :
      Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
        ((1 / Filter.limsup α atTop : ℝ) : EReal))
    (hγ_lt : Filter.limsup (fun k ↦ (γ k : EReal)) atTop < ⊤) :
    (let αLim := Filter.limsup α atTop
    let lamInf := Filter.liminf lam atTop
    let lamSup := Filter.limsup lam atTop
    let γLim := Filter.limsup γ atTop
    let ρSeq : ℕ → ℝ := fun k ↦ Real.sqrt (1 - lam k * (1 - lam k * α k) / (α k * γ k ^ 2))
    let ρ := Filter.limsup ρSeq atTop
    (0 ≤ ρ ∧
        ρ ≤ Real.sqrt (1 - lamInf * (1 / αLim - lamSup) / γLim ^ 2) ∧
        Real.sqrt (1 - lamInf * (1 / αLim - lamSup) / γLim ^ 2) <
          1 / Real.sqrt (1 + lamInf * (1 / αLim - lamSup) / γLim ^ 2) ∧
        1 / Real.sqrt (1 + lamInf * (1 / αLim - lamSup) / γLim ^ 2) < 1) ∧
      (∃ K : ℕ, ∃ μ ∈ Set.Ioo ρ 1,
        ∀ k ≥ K, Metric.infDist (x (k + 1)) C ≤ μ * Metric.infDist (x k) C) ∧
      (∃ xHat ∈ C, ∃ K : ℕ, ∃ μ ∈ Set.Ioo ρ 1,
        Tendsto x atTop (𝓝 xHat) ∧
        (∀ k ≥ K, ‖x k - xHat‖ ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C) ∧
        Filter.limsup (fun k : ℕ ↦ ‖x k - xHat‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ μ ∧
        (Optimization.IsAffineSet C → xHat = Metric.nearestPointProj C (x 0)))) := by
  have hRad : ∀ k, lam k * (1 - lam k * α k) ≤ α k * γ k ^ 2 := fun k ↦ by
    have hxBar_k : xBar ∈ Function.fixedPoints (T k) := hFix k ▸ hxBar
    have hδ_le_k : (⨅ j, δSeq j) ≤ δSeq k :=
      ciInf_le ⟨0, Set.forall_mem_range.2 fun j ↦ (hδ_pos j).le⟩ k
    have hSub_k : ∀ u ∈ Metric.closedBall xBar (⨅ j, δSeq j),
        Metric.infDist u (Function.fixedPoints (T k)) ≤ γ k * ‖u - T k u‖ := fun u hu ↦ by
      simpa only [inv_id_sub_eq_fixedPoints] using
        hSub k u (Metric.closedBall_subset_closedBall hδ_le_k hu)
    have hNonSub_k : ¬ (Metric.closedBall xBar (⨅ j, δSeq j) ⊆ Function.fixedPoints (T k)) := by
      rwa [hFix k]
    exact rad_nonneg_of_not_subset (hT k) ⟨xBar, hxBar_k⟩ (hlam k) hSub_k hNonSub_k
  exact exactNonstationaryKM_subreg_of_radicand_nonneg hFix hC_ne hT hlam hx_step hxBar γ δSeq
    hγ_pos hδ_pos hSub hx0 hRad hlam_inf hα_pos hlam_sup hγ_lt

/-- Unconditional tail geometric distance contraction, R-linear convergence `x k → xHat ∈ C`, and
`xHat = Metric.nearestPointProj C (x 0)` for affine `C` for exact non-stationary
Krasnosel'skiĭ–Mann iterations, proved without assuming `¬ (B[xBar; ⨅ k, δSeq k] ⊆ C)`. -/
theorem exactNonstationaryKM_linear_converges {T : ℕ → H → H} {α lam : ℕ → ℝ} {C : Set H}
    (hFix : ∀ k, Function.fixedPoints (T k) = C) (hC_ne : C.Nonempty)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) {x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k))
    {xBar : H} (hxBar : xBar ∈ C)
    (γ δSeq : ℕ → ℝ) (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δSeq k)
    (hSub : ∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq k),
      Metric.infDist u (SetValuedMap.inv (fun z : H ↦ ({z - T k z} : Set H)) 0) ≤
        γ k * ‖u - T k u‖)
    (hx0 : x 0 ∈ Metric.closedBall xBar (⨅ k, δSeq k))
    (hlam_inf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hα_pos : 0 < Filter.limsup α atTop)
    (hlam_sup :
      Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
        ((1 / Filter.limsup α atTop : ℝ) : EReal))
    (hγ_lt : Filter.limsup (fun k ↦ (γ k : EReal)) atTop < ⊤) :
    (let ρSeq : ℕ → ℝ := fun k ↦ Real.sqrt (1 - lam k * (1 - lam k * α k) / (α k * γ k ^ 2))
    let ρ := Filter.limsup ρSeq atTop
    (∃ K : ℕ, ∃ μ ∈ Set.Ioo ρ 1,
        ∀ k ≥ K, Metric.infDist (x (k + 1)) C ≤ μ * Metric.infDist (x k) C) ∧
      (∃ xHat ∈ C, ∃ K : ℕ, ∃ μ ∈ Set.Ioo ρ 1,
        Tendsto x atTop (𝓝 xHat) ∧
        (∀ k ≥ K, ‖x k - xHat‖ ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C) ∧
        Filter.limsup (fun k : ℕ ↦ ‖x k - xHat‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ μ ∧
        (Optimization.IsAffineSet C → xHat = Metric.nearestPointProj C (x 0)))) := by
  by_cases hsub : Metric.closedBall xBar (⨅ k, δSeq k) ⊆ C
  · have hx0_C : x 0 ∈ C := hsub hx0
    have hx_const : ∀ k, x k = x 0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hfix_k : T k (x 0) = x 0 :=
          Function.mem_fixedPoints_iff.mp ((hFix k).symm ▸ hx0_C)
        rw [hx_step k, ih, hfix_k]
        module
    have hα_bdd : IsBoundedUnder (· ≤ ·) atTop α :=
      isBoundedUnder_of_eventually_le (a := (1 : ℝ)) (Eventually.of_forall fun k ↦ (hT k).le_one)
    have hlam0_ereal : (0 : EReal) ≤ Filter.liminf (fun k ↦ (lam k : EReal)) atTop := hlam_inf.le
    obtain ⟨l₁, hl₁_pos, hl₁_lt⟩ := ereal_pos_exists_coe hlam_inf
    obtain ⟨l₂, hl₂_sup, hl₂_lt⟩ :=
      ereal_lt_coe_exists_coe (hlam0_ereal.trans liminf_le_limsup) hlam_sup
    have hev_lam1 : ∀ᶠ k in atTop, l₁ < lam k :=
      (Filter.eventually_lt_of_lt_liminf hl₁_lt).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
    have hev_lam2 : ∀ᶠ k in atTop, lam k < l₂ :=
      (Filter.eventually_lt_of_limsup_lt hl₂_sup).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
    let αLim : ℝ := Filter.limsup α atTop
    have hα'_ex : ∃ α' > αLim, l₂ < 1 / α' := by
      by_cases hl₂ : l₂ ≤ 0
      · exact ⟨αLim + 1, lt_add_one αLim, hl₂.trans_lt (div_pos zero_lt_one (by linarith))⟩
      · have hl₂_pos : 0 < l₂ := lt_of_not_ge hl₂
        have hinv_lt : αLim < 1 / l₂ := by
          rw [lt_div_iff₀ hl₂_pos, mul_comm]
          exact (lt_div_iff₀ hα_pos).mp hl₂_lt
        refine ⟨(αLim + 1 / l₂) / 2, by linarith, ?_⟩
        rw [lt_div_iff₀ (by linarith)]
        have hmul : ((αLim + 1 / l₂) / 2) * l₂ < (1 / l₂) * l₂ :=
          mul_lt_mul_of_pos_right (by linarith) hl₂_pos
        rwa [one_div_mul_cancel hl₂_pos.ne', mul_comm] at hmul
    obtain ⟨α', hα'_gt, hl₂_α'⟩ := hα'_ex
    have hev_α : ∀ᶠ k in atTop, α k < α' := Filter.eventually_lt_of_limsup_lt hα'_gt hα_bdd
    obtain ⟨G, hG_lt⟩ := ereal_lt_top_exists_coe hγ_lt
    have hev_γ : ∀ᶠ k in atTop, γ k < G :=
      (Filter.eventually_lt_of_limsup_lt hG_lt).mono fun k hk ↦ EReal.coe_lt_coe_iff.mp hk
    have hev_γ_pos : ∀ᶠ k in atTop, 0 < G := hev_γ.mono fun k hk ↦ (hγ_pos k).trans hk
    obtain ⟨k₀, hk₀⟩ := hev_γ_pos.exists
    let t₀ : ℝ := l₁ * (1 / α' - l₂) / G ^ 2
    have ht₀_pos : 0 < t₀ := div_pos (mul_pos hl₁_pos (sub_pos.mpr hl₂_α')) (sq_pos_of_pos hk₀)
    let ρSeq : ℕ → ℝ := fun k ↦ Real.sqrt (1 - lam k * (1 - lam k * α k) / (α k * γ k ^ 2))
    have hev_ρ : ∀ᶠ k in atTop, ρSeq k ≤ Real.sqrt (1 - t₀) := by
      filter_upwards [hev_lam1, hev_lam2, hev_α, hev_γ] with k hk1 hk2 hk3 hk4
      have hαk0 : 0 < α k := (hT k).pos
      have hdiff_pos : 0 < 1 / α' - l₂ := sub_pos.mpr hl₂_α'
      have hinv_le : 1 / α' ≤ 1 / α k := (one_div_lt_one_div_of_lt hαk0 hk3).le
      have hnum_le : l₁ * (1 / α' - l₂) ≤ lam k * (1 / α k - lam k) :=
        mul_le_mul hk1.le (by linarith) hdiff_pos.le (hlam k).1.le
      have hγ_le : γ k ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (hγ_pos k).le hk4.le 2
      have ht_le : t₀ ≤ lam k * (1 - lam k * α k) / (α k * γ k ^ 2) := by
        rw [show lam k * (1 - lam k * α k) / (α k * γ k ^ 2) =
            lam k * (1 / α k - lam k) / γ k ^ 2 by field_simp [hαk0.ne']]
        calc t₀ = (l₁ * (1 / α' - l₂)) / G ^ 2 := rfl
          _ ≤ (lam k * (1 / α k - lam k)) / G ^ 2 :=
              div_le_div_of_nonneg_right hnum_le (sq_nonneg G)
          _ ≤ (lam k * (1 / α k - lam k)) / γ k ^ 2 :=
              div_le_div_of_nonneg_left
                ((mul_nonneg hl₁_pos.le hdiff_pos.le).trans hnum_le)
                (sq_pos_of_pos (hγ_pos k)) hγ_le
      exact Real.sqrt_le_sqrt (by linarith)
    have hρ_cobdd : IsCoboundedUnder (· ≤ ·) atTop ρSeq :=
      IsCoboundedUnder.of_frequently_ge
        ((Eventually.of_forall fun k ↦ Real.sqrt_nonneg _).frequently)
    have hρ_le_ub : Filter.limsup ρSeq atTop ≤ Real.sqrt (1 - t₀) :=
      limsup_le_of_le hρ_cobdd hev_ρ
    have hub_lt_one : Real.sqrt (1 - t₀) < 1 := by
      rcases le_or_gt (1 - t₀) 0 with hle0 | hpos0
      · rw [Real.sqrt_eq_zero_of_nonpos hle0]; exact zero_lt_one
      · have hsq : Real.sqrt (1 - t₀) ^ 2 < 1 ^ 2 := by
          rw [Real.sq_sqrt hpos0.le, one_pow]; linarith
        nlinarith [Real.sqrt_nonneg (1 - t₀)]
    have hρ_lt_one : Filter.limsup ρSeq atTop < 1 := hρ_le_ub.trans_lt hub_lt_one
    let μ : ℝ := (Filter.limsup ρSeq atTop + 1) / 2
    have hμ_mem : μ ∈ Set.Ioo (Filter.limsup ρSeq atTop) 1 := by
      dsimp only [μ]; exact ⟨by linarith, by linarith⟩
    have hdist0 : ∀ k, Metric.infDist (x k) C = 0 := fun k ↦ by
      rw [hx_const k]; exact Metric.infDist_zero_of_mem hx0_C
    have hnorm0 : ∀ k, ‖x k - x 0‖ = 0 := fun k ↦ by rw [hx_const k, sub_self, norm_zero]
    have hlim : Tendsto x atTop (𝓝 (x 0)) := by
      have hconst : x = fun _ ↦ x 0 := funext hx_const
      rw [hconst]; exact tendsto_const_nhds
    have hlimsup0 :
        Filter.limsup (fun k : ℕ ↦ ‖x k - x 0‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ μ := by
      have hρ_nn : 0 ≤ Filter.limsup ρSeq atTop :=
        le_limsup_of_frequently_le ((Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _).frequently)
          (isBoundedUnder_of_eventually_le (a := (1 : ℝ))
            (hev_ρ.mono fun _ h ↦ h.trans hub_lt_one.le))
      have hμ_nn : 0 ≤ μ := by dsimp only [μ]; linarith
      have hev_0 : ∀ᶠ k : ℕ in atTop, ‖x k - x 0‖ ^ ((1 : ℝ) / (k : ℝ)) ≤ 0 := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [hnorm0 k, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
      have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
          (fun k : ℕ ↦ ‖x k - x 0‖ ^ ((1 : ℝ) / (k : ℝ))) :=
        IsCoboundedUnder.of_frequently_ge
          ((Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _).frequently)
      exact (limsup_le_of_le hcobdd hev_0).trans hμ_nn
    refine ⟨⟨0, μ, hμ_mem, fun k _ ↦ by rw [hdist0, hdist0, mul_zero]⟩,
      ⟨x 0, hx0_C, 0, μ, hμ_mem, hlim, fun k _ ↦ by
        rw [hnorm0 k, hdist0 0, mul_zero], hlimsup0,
        fun _ ↦ (Metric.nearestPointProj_of_mem hx0_C).symm⟩⟩
  · have hsubreg :=
      exactNonstationaryKM_subreg hFix hC_ne hT hlam hx_step hxBar γ δSeq hγ_pos hδ_pos
        hSub hx0 hsub hlam_inf hα_pos hlam_sup hγ_lt
    exact hsubreg.2

/-- Strong convergence of the inexact non-stationary Krasnosel'skiĭ–Mann iteration
`x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) + η k • e k` to a point `xHat ∈ C` under
metric subregularity of `Id - T k` on `B[xBar; δSeq k]`, `Summable (fun k ↦ η k * ‖e k‖)`,
`τ ≤ (⨅ k, δSeq k) - ∑' k, η k * ‖e k‖`, and `x 0 ∈ B[xBar; τ]`. -/
theorem inexactNonstationaryKM_strong_converges {T : ℕ → H → H} {α lam η : ℕ → ℝ} {e x : ℕ → H}
    {C : Set H} (hFix : ∀ k, Function.fixedPoints (T k) = C) (hC_ne : C.Nonempty)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    {xBar : H} (hxBar : xBar ∈ C)
    (γ δSeq : ℕ → ℝ) (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δSeq k)
    (hSub : ∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq k),
      Metric.infDist u (SetValuedMap.inv (fun z : H ↦ ({z - T k z} : Set H)) 0) ≤
        γ k * ‖u - T k u‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hlam_inf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hα_pos : 0 < Filter.limsup α atTop)
    (hlam_sup :
      Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
        ((1 / Filter.limsup α atTop : ℝ) : EReal))
    (hγ_lt : Filter.limsup (fun k ↦ (γ k : EReal)) atTop < ⊤)
    {τ : ℝ} (hτ_le : τ ≤ (⨅ k, δSeq k) - ∑' k, η k * ‖e k‖)
    (hx0 : x 0 ∈ Metric.closedBall xBar τ)
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) + η k • e k) :
    ∃ xHat ∈ C, Tendsto x atTop (𝓝 xHat) := by
  have hInter_eq : (⋂ k : ℕ, Function.fixedPoints (T k)) = C := by
    simp_rw [hFix, Set.iInter_const]
  have hxBar_iInter : xBar ∈ ⋂ k : ℕ, Function.fixedPoints (T k) := hInter_eq ▸ hxBar
  have hlam_icc : ∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k) := fun k ↦
    ⟨(hlam k).1.le, (hlam k).2.le⟩
  have he_nn : ∀ k, 0 ≤ η k * ‖e k‖ := fun k ↦ mul_nonneg (hη k) (norm_nonneg _)
  have hx_ball : ∀ i : ℕ, x i ∈ Metric.closedBall xBar (⨅ k, δSeq k) := fun i ↦ by
    cases i with
    | zero =>
      have htsum_nn : (0 : ℝ) ≤ ∑' k, η k * ‖e k‖ := tsum_nonneg he_nn
      have hτ_le_δ : τ ≤ ⨅ k, δSeq k := by linarith
      exact Metric.closedBall_subset_closedBall hτ_le_δ hx0
    | succ i =>
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hle := inexactKM_norm_sub_le hT hlam_icc hη hx_step hxBar_iInter i
      have hx0_norm : ‖x 0 - xBar‖ ≤ τ := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hx0
      have hsum_le : ∑ j ∈ Finset.range (i + 1), η j * ‖e j‖ ≤ ∑' j, η j * ‖e j‖ :=
        he_sum.sum_le_tsum (Finset.range (i + 1)) fun j _ ↦ he_nn j
      linarith
  let G : ℕ → H → H := fun k ↦ krasnoselskiiAvg (lam k) (T k)
  have hG_lip : ∀ k, LipschitzWith 1 (G k) := fun k ↦
    lipschitzWith_one_krasnoselskiiAvg (hT k) ⟨(hlam k).1, (hlam k).2.le⟩
  let err : ℕ → H := fun k ↦ η k • e k
  have herr_sum : Summable (fun k ↦ ‖err k‖) := by
    have heq : (fun k ↦ ‖err k‖) = fun k ↦ η k * ‖e k‖ :=
      funext fun k ↦ norm_smul_of_nonneg (hη k) (e k)
    rwa [heq]
  have hx_G : ∀ k, x (k + 1) = G k (x k) + err k := fun k ↦ by
    rw [hx_step k]
    dsimp only [G, err]
    rw [krasnoselskiiAvg_apply]
  let ξ : ℕ → ℕ → H := fun k i ↦ Nat.rec (x i) (fun m acc ↦ G (m + i) acc) k
  have hξ0 : ∀ i, ξ 0 i = x i := fun _ ↦ rfl
  have hξ_step : ∀ k i, ξ (k + 1) i = G (k + i) (ξ k i) := fun _ _ ↦ rfl
  have hC_closed : IsClosed C := hFix 0 ▸ isClosed_fixedPoints_of_isAveragedOn (hT 0)
  have hξ_strong : ∀ i : ℕ, ∃ z ∈ C, Tendsto (fun k ↦ ξ k i) atTop (𝓝 z) := by
    intro i
    have hFix_i : ∀ k, Function.fixedPoints (T (k + i)) = C := fun k ↦ hFix (k + i)
    have hSub_i : ∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq (k + i)),
        Metric.infDist u (SetValuedMap.inv (fun z : H ↦ ({z - T (k + i) z} : Set H)) 0) ≤
          γ (k + i) * ‖u - T (k + i) u‖ := fun k ↦ hSub (k + i)
    have hδ_le_i : (⨅ k, δSeq k) ≤ ⨅ k, δSeq (k + i) := by
      refine le_ciInf fun k ↦ ?_
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun j ↦ (hδ_pos j).le⟩ (k + i)
    have hx0_i : ξ 0 i ∈ Metric.closedBall xBar (⨅ k, δSeq (k + i)) := by
      rw [hξ0 i]
      exact Metric.closedBall_subset_closedBall hδ_le_i (hx_ball i)
    have hlam_inf_i : (0 : EReal) < Filter.liminf (fun k ↦ (lam (k + i) : EReal)) atTop := by
      rw [liminf_ereal_shift_nat (fun k ↦ (lam k : EReal)) i]
      exact hlam_inf
    have hα_pos_i : 0 < Filter.limsup (fun k ↦ α (k + i)) atTop := by
      rw [limsup_real_shift_nat α i]
      exact hα_pos
    have hlam_sup_i :
        Filter.limsup (fun k ↦ (lam (k + i) : EReal)) atTop <
          ((1 / Filter.limsup (fun k ↦ α (k + i)) atTop : ℝ) : EReal) := by
      rw [limsup_ereal_shift_nat (fun k ↦ (lam k : EReal)) i, limsup_real_shift_nat α i]
      exact hlam_sup
    have hγ_lt_i : Filter.limsup (fun k ↦ (γ (k + i) : EReal)) atTop < ⊤ := by
      rw [limsup_ereal_shift_nat (fun k ↦ (γ k : EReal)) i]
      exact hγ_lt
    have hxi_step : ∀ k,
        ξ (k + 1) i = (1 - lam (k + i)) • ξ k i + lam (k + i) • T (k + i) (ξ k i) :=
      fun k ↦ by rw [hξ_step k i]; dsimp only [G]; rw [krasnoselskiiAvg_apply]
    obtain ⟨_, xHat, hxHat_mem, _, _, _, hxHat_lim, -⟩ :=
      exactNonstationaryKM_linear_converges (x := fun k ↦ ξ k i) hFix_i hC_ne (fun k ↦ hT (k + i))
        (fun k ↦ hlam (k + i)) hxi_step hxBar (fun k ↦ γ (k + i)) (fun k ↦ δSeq (k + i))
        (fun k ↦ hγ_pos (k + i)) (fun k ↦ hδ_pos (k + i)) hSub_i hx0_i
        hlam_inf_i hα_pos_i hlam_sup_i hγ_lt_i
    exact ⟨xHat, hxHat_mem, hxHat_lim⟩
  exact (approximateMethod_converges_in_closed hG_lip ξ herr_sum hx_G hξ0 hξ_step
    hC_closed).2 hξ_strong

/-- Sharp affine-set limit formula: when `C` is closed and affine with direction subspace
`V = hC_aff.direction`, any strongly convergent inexact non-stationary Krasnosel'skiĭ–Mann sequence
`x k → xHat ∈ C` satisfies
`xHat = Metric.nearestPointProj C (x 0) + ∑' k : ℕ, η k • V.starProjection (e k)`. -/
theorem inexactNonstationaryKM_strong_converges_affine {T : ℕ → H → H} {α lam η : ℕ → ℝ}
    {e x : ℕ → H} {C : Set H} (hFix : ∀ k, Function.fixedPoints (T k) = C)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) + η k • e k)
    (hC_aff : Optimization.IsAffineSet C)
    {xHat : H} (hxHat_mem : xHat ∈ C) (hxHat_lim : Tendsto x atTop (𝓝 xHat)) :
    let _inst : hC_aff.direction.HasOrthogonalProjection :=
      hC_aff.hasOrthogonalProjection_direction
        (hFix 0 ▸ fixedPointsOn_univ (T 0) ▸
          (Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn
            (hT 0).isNonexpansiveOn).isClosed_fixedPointsOn isClosed_univ)
    xHat =
      Metric.nearestPointProj C (x 0) + ∑' k : ℕ, η k • hC_aff.direction.starProjection (e k) := by
  have hC_closed : IsClosed C := hFix 0 ▸ isClosed_fixedPoints_of_isAveragedOn (hT 0)
  let _inst : hC_aff.direction.HasOrthogonalProjection :=
    hC_aff.hasOrthogonalProjection_direction hC_closed
  have hproj_step : ∀ k : ℕ,
      Metric.nearestPointProj C (x (k + 1)) =
        Metric.nearestPointProj C (x k) + η k • hC_aff.direction.starProjection (e k) := by
    intro k
    let yk : H := krasnoselskiiAvg (lam k) (T k) (x k)
    have hyk_dist : ∀ w ∈ C, ‖yk - w‖ ≤ ‖x k - w‖ := fun w hw ↦ by
      have hw_fix : w ∈ Function.fixedPoints (T k) := (hFix k).symm ▸ hw
      exact (hT k).norm_krasnoselskiiAvg_sub_le (hlam k).1 (hlam k).2 (x k) hw_fix
    have hyk_proj : Metric.nearestPointProj C yk = Metric.nearestPointProj C (x k) :=
      hC_aff.nearestPointProj_eq_of_dist_le hC_closed hyk_dist
    have hx_eq : x (k + 1) = yk + η k • e k := by
      rw [hx_step k]
      dsimp only [yk]
      rw [krasnoselskiiAvg_apply]
    rw [hx_eq, hC_aff.nearestPointProj_add hC_closed yk (η k • e k), hyk_proj,
      map_smul]
  have hproj_sum : ∀ n : ℕ,
      Metric.nearestPointProj C (x n) =
        Metric.nearestPointProj C (x 0) +
          ∑ k ∈ Finset.range n, η k • hC_aff.direction.starProjection (e k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, hproj_step n]
  have hproj_summable : Summable (fun k : ℕ ↦ η k • hC_aff.direction.starProjection (e k)) := by
    refine Summable.of_norm_bounded he_sum fun k ↦ ?_
    rw [norm_smul_of_nonneg (hη k)]
    have hnorm : ‖hC_aff.direction.starProjection (e k)‖ ≤ ‖e k‖ :=
      hC_aff.direction.norm_starProjection_apply_le (e k)
    exact mul_le_mul_of_nonneg_left hnorm (hη k)
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ Metric.nearestPointProj C (x n)) atTop
        (𝓝 (Metric.nearestPointProj C (x 0) +
          ∑' k : ℕ, η k • hC_aff.direction.starProjection (e k))) :=
    (tendsto_const_nhds.add hproj_summable.hasSum.tendsto_sum_nat).congr fun n ↦
      (hproj_sum n).symm
  have htend_lhs : Tendsto (fun n : ℕ ↦ Metric.nearestPointProj C (x n)) atTop (𝓝 xHat) := by
    have hunp : ∀ z : H, z ∈ Metric.unpSet C := fun z ↦ by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_aff.nonempty hC_closed hC_aff.convex]
      trivial
    have hbound : ∀ n : ℕ, dist (Metric.nearestPointProj C (x n)) xHat ≤ 2 * dist (x n) xHat :=
      fun n ↦ by
        have hdist_p : dist (x n) (Metric.nearestPointProj C (x n)) = Metric.infDist (x n) C :=
          Metric.dist_nearestPointProj_of_mem_unpSet (hunp (x n))
        have hinf : Metric.infDist (x n) C ≤ dist (x n) xHat :=
          Metric.infDist_le_dist_of_mem hxHat_mem
        calc dist (Metric.nearestPointProj C (x n)) xHat
            ≤ dist (Metric.nearestPointProj C (x n)) (x n) + dist (x n) xHat :=
              dist_triangle _ _ _
          _ = dist (x n) (Metric.nearestPointProj C (x n)) + dist (x n) xHat := by rw [dist_comm]
          _ ≤ dist (x n) xHat + dist (x n) xHat := by linarith
          _ = 2 * dist (x n) xHat := by ring
    rw [tendsto_iff_dist_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ ↦ 2 * dist (x n) xHat) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hxHat_lim).const_mul 2
    exact squeeze_zero (fun _ ↦ dist_nonneg) hbound h2
  exact tendsto_nhds_unique htend_lhs htend_rhs

end NonstationarySubregularKM

end Papers.arxiv_2203_04527
