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
public import Papers.arxiv_2203_04527.KrasnoselskiiMann
public import Papers.arxiv_2203_04527.PerturbedMethod

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Generalized Proximal Point Algorithms

Formalization of Section 5 of *On the Stability of Krasnosel'skiĭ–Mann Iterations* by Hui Ouyang
(`arXiv:2203.04527v2`, manuscript date March 25, 2022), applying the stability and
metric-subregularity machinery of Sections 2–4 to exact and inexact generalized proximal point
algorithms for maximally monotone operators in real Hilbert spaces.

## Main declarations

- `Papers.arxiv_2203_04527.gppa_step_norm_sq_le`, `Papers.arxiv_2203_04527.gppa_quasiFejer_props`,
  `Papers.arxiv_2203_04527.gppa_divergent_weights`,
  `Papers.arxiv_2203_04527.gppa_liminf_yosida_zero`: one-step quasi-Fejér inequalities,
  error-weight summability, anchor-distance convergence, resolvent residual summability, and
  `liminf` vanishing of the Yosida approximation residual.
- `Papers.arxiv_2203_04527.resolvent_reflection_diff_le`,
  `Papers.arxiv_2203_04527.resolvent_residual_succ_le`,
  `Papers.arxiv_2203_04527.resolvent_residual_div_succ_le`,
  `Papers.arxiv_2203_04527.resolvent_yosida_tendsto_zero`: reflected-resolvent displacement bounds
  and full convergence of `(c k)⁻¹ • (x k - J_{c_k A} x k)` when `c k ≤ c (k + 1)`.
- `Papers.arxiv_2203_04527.resolvent_infDist_zero_apply_le`,
  `Papers.arxiv_2203_04527.exactGPPA_yosida_norm_antitone`,
  `Papers.arxiv_2203_04527.exactGPPA_yosida_tendsto_zero`: antitonicity and convergence to `0` of
  Yosida residuals for exact GPPA under nondecreasing `(c k)` or `∑ c k ^ 2 = ∞`, `lam k ≡ 1`.
- `Papers.arxiv_2203_04527.exactGPPA_weak_converges`: weak convergence of exact GPPA.
- `Papers.arxiv_2203_04527.exactGPPA_isFejerMonotone`,
  `Papers.arxiv_2203_04527.exactGPPA_infDist_le`,
  `Papers.arxiv_2203_04527.exactGPPA_linear_converges`: Fejér monotonicity and unconditional
  R-linear convergence of exact GPPA under metric subregularity of `A` at `xBar` for `0`.
- `Papers.arxiv_2203_04527.inexactGPPA_converges_of_translated`,
  `Papers.arxiv_2203_04527.inexactGPPA_weak_converges_of_summable`: weak and strong stability of
  inexact GPPA when `∑ |c k / cBar - 1| < ∞`.
- `Papers.arxiv_2203_04527.inexactGPPA_weak_converges`,
  `Papers.arxiv_2203_04527.inexactPPA_weak_converges`: weak convergence of inexact GPPA and
  inexact PPA (including `c k → 0` with `∑ c k ^ 2 = ∞`).
- `Papers.arxiv_2203_04527.inexactGPPA_strong_converges`: strong convergence of inexact GPPA under
  metric subregularity of `A` at `xBar` for `0`.

## Source correspondence

Anchored to `main.tex` (`\label{section:GPPA}`):
- `\label{lemma:GPPAPro}`: `Papers.arxiv_2203_04527.gppa_step_norm_sq_le`,
  `Papers.arxiv_2203_04527.gppa_quasiFejer_props`,
  `Papers.arxiv_2203_04527.gppa_divergent_weights`,
  `Papers.arxiv_2203_04527.gppa_liminf_yosida_zero`.
- `\label{lemma:RkJckINEQ}`: `Papers.arxiv_2203_04527.resolvent_reflection_diff_le`,
  `Papers.arxiv_2203_04527.resolvent_residual_succ_le`,
  `Papers.arxiv_2203_04527.resolvent_residual_div_succ_le`,
  `Papers.arxiv_2203_04527.resolvent_yosida_tendsto_zero`.
- `\label{prop:exacGPPAck}`: `Papers.arxiv_2203_04527.resolvent_infDist_zero_apply_le`,
  `Papers.arxiv_2203_04527.exactGPPA_yosida_norm_antitone`,
  `Papers.arxiv_2203_04527.exactGPPA_yosida_tendsto_zero`.
- `\label{prop:weaklyconvergePPA}`: `Papers.arxiv_2203_04527.exactGPPA_weak_converges`.
- `\label{theorem:exactGPPA}`: `Papers.arxiv_2203_04527.exactGPPA_isFejerMonotone`,
  `Papers.arxiv_2203_04527.exactGPPA_infDist_le`,
  `Papers.arxiv_2203_04527.exactGPPA_linear_converges`.
- `\label{theorem:JckAweakconverckc}`:
  `Papers.arxiv_2203_04527.inexactGPPA_converges_of_translated`,
  `Papers.arxiv_2203_04527.inexactGPPA_weak_converges_of_summable`.
- `\label{theorem:GPPAWeakStability}`: `Papers.arxiv_2203_04527.inexactGPPA_weak_converges`.
- `\label{corollary:PPAinexact}`: `Papers.arxiv_2203_04527.inexactPPA_weak_converges`.
- `\label{theorem:inexactGPPAstrong}`: `Papers.arxiv_2203_04527.inexactGPPA_strong_converges`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2203_04527

private lemma isAveragedOn_half_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    Optimization.IsAveragedOn (1 / 2 : ℝ) Set.univ (MonotoneOperator.resolvent A γ) :=
  Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half.mp
    (Optimization.isFirmlyNonexpansiveOn_univ_iff.mpr (hA.isFirmlyNonexpansive_resolvent hγ))

private lemma summable_of_eventually_le_ppa {f g : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hle : ∀ᶠ k in atTop, f k ≤ g k) (hg : Summable g) : Summable f := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hle
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun k ↦ hf0 (k + N)) (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    ((summable_nat_add_iff N).mpr hg)

private lemma real_coe_liminf_pos {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (h : 0 < Filter.liminf f atTop) :
    (0 : EReal) < Filter.liminf (fun k ↦ (f k : EReal)) atTop := by
  have hev : ∀ᶠ k in atTop, ((Filter.liminf f atTop / 2 : ℝ) : EReal) ≤ (f k : EReal) := by
    have hlt := eventually_lt_of_lt_liminf (half_lt_self h)
      (isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (Eventually.of_forall hf0))
    exact hlt.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk.le
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (half_pos h))
    (le_liminf_of_le (by isBoundedDefault) hev)

private lemma real_coe_limsup_lt {f : ℕ → ℝ} {b : ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop f) (h : Filter.limsup f atTop < b) :
    Filter.limsup (fun k ↦ (f k : EReal)) atTop < (b : EReal) := by
  let m : ℝ := (Filter.limsup f atTop + b) / 2
  have hm_gt : Filter.limsup f atTop < m := by dsimp only [m]; linarith
  have hm_lt : m < b := by dsimp only [m]; linarith
  have hev : ∀ᶠ k in atTop, (f k : EReal) ≤ (m : EReal) :=
    (eventually_lt_of_limsup_lt hm_gt hbdd).mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le
  exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt (EReal.coe_lt_coe_iff.mpr hm_lt)

/-! ### Properties of GPPA Iteration Sequences -/

section GPPAProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step squared norm inequalities for `y k = (1 - lam k) x k + lam k J_{c_k A} x k` and
`x (k + 1) = y k + η k e k` at any anchor `xBar ∈ MonotoneOperator.zeroSet A`. -/
theorem gppa_step_norm_sq_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    {xBar : H} (hxBar : xBar ∈ MonotoneOperator.zeroSet A) :
    (let y : ℕ → H := fun k ↦ (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k)
    let ε : ℕ → ℝ := fun k ↦ η k * ‖e k‖ * (2 * ‖y k - xBar‖ + η k * ‖e k‖)
    (∀ k, ‖y k - xBar‖ ^ 2 ≤
        ‖x k - xBar‖ ^ 2 -
          lam k * (2 - lam k) * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ ^ 2) ∧
      (∀ k, ‖x (k + 1) - xBar‖ ^ 2 ≤
        ‖x k - xBar‖ ^ 2 - lam k * (2 - lam k) *
          ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ ^ 2 + ε k)) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have h := (resolvent_step_norm_sq_le hA (x k) (e k) (hc k) (hlam k).1 (hη k) hxBar).1
    simpa only [krasnoselskiiAvg_apply] using h
  · have h := (resolvent_step_norm_sq_le hA (x k) (e k) (hc k) (hlam k).1 (hη k) hxBar).2
    simpa only [krasnoselskiiAvg_apply, ← hx_step k] using h

/-- Under `∑ η k ‖e k‖ < ∞` and `(zeroSet A).Nonempty`, the GPPA perturbation terms `ε k` are
summable, `‖x k - xBar‖` converges for every `xBar ∈ zeroSet A`, and
`∑ lam k * (2 - lam k) * ‖x k - J_{c_k A} (x k)‖ ^ 2 < ∞`. -/
theorem gppa_quasiFejer_props {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty) {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) :
    (∀ xBar ∈ MonotoneOperator.zeroSet A,
      Summable (fun k ↦ η k * ‖e k‖ *
        (2 * ‖((1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k)) - xBar‖ +
          η k * ‖e k‖))) ∧
      (∀ xBar ∈ MonotoneOperator.zeroSet A,
        ∃ l ≥ 0, Tendsto (fun k ↦ ‖x k - xBar‖) atTop (𝓝 l)) ∧
      Summable (fun k ↦ lam k * (2 - lam k) *
        ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ ^ 2) := by
  let T : ℕ → H → H := fun k ↦ MonotoneOperator.resolvent A (c k)
  let α : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k) := fun k ↦
    isAveragedOn_half_resolvent hA (hc k)
  have hlam' : ∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k) := fun k ↦ by
    simpa only [α, one_div_div, div_one] using hlam k
  have hC_eq : (⋂ k : ℕ, Function.fixedPoints (T k)) = MonotoneOperator.zeroSet A := by
    have hfix : ∀ k, Function.fixedPoints (T k) = MonotoneOperator.zeroSet A := fun k ↦
      hA.fixedPoints_resolvent (hc k)
    simp_rw [hfix, Set.iInter_const]
  have hC_ne : (⋂ k : ℕ, Function.fixedPoints (T k)).Nonempty := hC_eq ▸ hzer
  have hcor := inexactKM_quasiFejer_cor hT hlam' hη hx_step hC_ne he_sum
  have hbasic := inexactKM_basic hT hlam' hη hx_step hC_ne he_sum
  have hsum_lam : Summable (fun k ↦ lam k * (2 - lam k) * ‖x k - T k (x k)‖ ^ 2) := by
    have h2 := hbasic.2.1
    simpa only [α, one_div_div, div_one] using h2
  have he_nn : ∀ k, 0 ≤ η k * ‖e k‖ := fun k ↦ mul_nonneg (hη k) (norm_nonneg _)
  let M₂ : ℝ := ∑' i, η i * ‖e i‖
  have hM₂_nn : 0 ≤ M₂ := tsum_nonneg he_nn
  have hsum_eps : ∀ xBar ∈ MonotoneOperator.zeroSet A,
      Summable (fun k ↦ η k * ‖e k‖ *
        (2 * ‖((1 - lam k) • x k + lam k • T k (x k)) - xBar‖ + η k * ‖e k‖)) := by
    intro xBar hxBar
    have hxBar_iInter : xBar ∈ ⋂ k : ℕ, Function.fixedPoints (T k) := hC_eq ▸ hxBar
    let M₁ : ℝ := ‖x 0 - xBar‖ + M₂
    have hbound_x : ∀ k, ‖x k - xBar‖ ≤ M₁ := fun k ↦ by
      cases k with
      | zero => linarith [hM₂_nn]
      | succ k =>
        have hle := inexactKM_norm_sub_le hT hlam' hη hx_step hxBar_iInter k
        have hsum := he_sum.sum_le_tsum (Finset.range (k + 1)) fun i _ ↦ he_nn i
        linarith
    have hbound_y : ∀ k, ‖((1 - lam k) • x k + lam k • T k (x k)) - xBar‖ ≤ M₁ := fun k ↦ by
      have hxBar_fix : xBar ∈ Function.fixedPoints (T k) := (Set.mem_iInter.mp hxBar_iInter) k
      have hy := (hT k).norm_krasnoselskiiAvg_sub_le (hlam' k).1 (hlam' k).2 (x k) hxBar_fix
      rw [krasnoselskiiAvg_apply] at hy
      exact hy.trans (hbound_x k)
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (he_nn k)
        (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (he_nn k)))
      (fun k ↦ ?_) (he_sum.mul_left (2 * M₁ + M₂))
    have he_le : η k * ‖e k‖ ≤ M₂ := he_sum.le_tsum k fun i _ ↦ he_nn i
    have hfac : 2 * ‖((1 - lam k) • x k + lam k • T k (x k)) - xBar‖ + η k * ‖e k‖ ≤
        2 * M₁ + M₂ := by linarith [hbound_y k]
    calc η k * ‖e k‖ * (2 * ‖((1 - lam k) • x k + lam k • T k (x k)) - xBar‖ + η k * ‖e k‖)
        ≤ η k * ‖e k‖ * (2 * M₁ + M₂) := mul_le_mul_of_nonneg_left hfac (he_nn k)
      _ = (2 * M₁ + M₂) * (η k * ‖e k‖) := by ring
  refine ⟨hsum_eps, fun xBar hxBar ↦ hcor.1 xBar (hC_eq ▸ hxBar), hsum_lam⟩

omit [CompleteSpace H] in
/-- Divergence of `∑ c k ^ 2 * lam k * (2 - lam k)` when `∑ lam k * (2 - lam k) = ∞` and either
`0 < ⨅ k, c k` or `∑ c k ^ 2 = ∞` with `lam k ≡ 1`. -/
theorem gppa_divergent_weights {c lam : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2)
    (hdiv_lam : ¬ Summable (fun k ↦ lam k * (2 - lam k)))
    (hc_cond : (0 < ⨅ k, c k) ∨ ((¬ Summable (fun k ↦ c k ^ 2)) ∧ ∀ k, lam k = 1)) :
    ¬ Summable (fun k ↦ c k ^ 2 * lam k * (2 - lam k)) := by
  rcases hc_cond with hc_inf | ⟨hc_div, hlam1⟩
  · intro hsum
    have hc_le : ∀ k, ⨅ j, c j ≤ c k := fun k ↦
      ciInf_le ⟨0, Set.forall_mem_range.2 fun j ↦ (hc j).le⟩ k
    have hle : ∀ k, lam k * (2 - lam k) ≤
        ((⨅ j, c j) ^ 2)⁻¹ * (c k ^ 2 * lam k * (2 - lam k)) := fun k ↦ by
      have hw0 : 0 ≤ lam k * (2 - lam k) := mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2)
      have hsq : (⨅ j, c j) ^ 2 ≤ c k ^ 2 := pow_le_pow_left₀ hc_inf.le (hc_le k) 2
      have hmul : (⨅ j, c j) ^ 2 * (lam k * (2 - lam k)) ≤ c k ^ 2 * lam k * (2 - lam k) := by
        linarith [mul_le_mul_of_nonneg_right hsq hw0]
      calc lam k * (2 - lam k)
          = ((⨅ j, c j) ^ 2)⁻¹ * ((⨅ j, c j) ^ 2 * (lam k * (2 - lam k))) := by
              field_simp [(sq_pos_of_pos hc_inf).ne']
        _ ≤ ((⨅ j, c j) ^ 2)⁻¹ * (c k ^ 2 * lam k * (2 - lam k)) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg _))
    exact hdiv_lam (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2)) hle
      (hsum.mul_left ((⨅ j, c j) ^ 2)⁻¹))
  · intro hsum
    have heq : (fun k ↦ c k ^ 2 * lam k * (2 - lam k)) = fun k ↦ c k ^ 2 := by
      ext k; rw [hlam1 k]; ring
    rw [heq] at hsum
    exact hc_div hsum

/-- Vanishing `liminf ‖(c k)⁻¹ • (x k - J_{c_k A} x k)‖ = 0` under `∑ η k ‖e k‖ < ∞`,
`∑ lam k * (2 - lam k) = ∞`, and either `0 < ⨅ k, c k` or `∑ c k ^ 2 = ∞` with `lam k ≡ 1`. -/
theorem gppa_liminf_yosida_zero {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty) {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hdiv_lam : ¬ Summable (fun k ↦ lam k * (2 - lam k)))
    (hc_cond : (0 < ⨅ k, c k) ∨ ((¬ Summable (fun k ↦ c k ^ 2)) ∧ ∀ k, lam k = 1)) :
    Filter.liminf (fun k ↦ ‖(c k)⁻¹ • (x k - MonotoneOperator.resolvent A (c k) (x k))‖) atTop =
      0 := by
  have hsum_lam := (gppa_quasiFejer_props hA hzer hc hlam hη hx_step he_sum).2.2
  have hdiv_w := gppa_divergent_weights hc hlam hdiv_lam hc_cond
  let r : ℕ → ℝ := fun k ↦ ‖(c k)⁻¹ • (x k - MonotoneOperator.resolvent A (c k) (x k))‖
  have heq_term : ∀ k,
      c k ^ 2 * lam k * (2 - lam k) * r k ^ 2 =
        lam k * (2 - lam k) * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ ^ 2 := by
    intro k
    dsimp only [r]
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (hc k).le), mul_pow]
    field_simp [(hc k).ne']
  have hsum_cr : Summable (fun k ↦ c k ^ 2 * lam k * (2 - lam k) * r k ^ 2) := by
    simp_rw [heq_term]; exact hsum_lam
  have hfreq : ∀ δ > (0 : ℝ), ∃ᶠ k in atTop, r k < δ := by
    intro δ hδ
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev : ∀ᶠ k in atTop, δ ≤ r k := hnot.mono fun k hk ↦ not_lt.mp hk
    have hw_nn : ∀ k, 0 ≤ c k ^ 2 * lam k * (2 - lam k) := fun k ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (hlam k).1) (sub_nonneg.mpr (hlam k).2)
    have hle : ∀ᶠ k in atTop,
        c k ^ 2 * lam k * (2 - lam k) ≤
          (δ ^ 2)⁻¹ * (c k ^ 2 * lam k * (2 - lam k) * r k ^ 2) := by
      refine hev.mono fun k hk ↦ ?_
      have hsq : δ ^ 2 ≤ r k ^ 2 := pow_le_pow_left₀ hδ.le hk 2
      have hmul : δ ^ 2 * (c k ^ 2 * lam k * (2 - lam k)) ≤
          c k ^ 2 * lam k * (2 - lam k) * r k ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hsq (hw_nn k)]
      calc c k ^ 2 * lam k * (2 - lam k)
          = (δ ^ 2)⁻¹ * (δ ^ 2 * (c k ^ 2 * lam k * (2 - lam k))) := by
              field_simp [hδ.ne']
        _ ≤ (δ ^ 2)⁻¹ * (c k ^ 2 * lam k * (2 - lam k) * r k ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg δ))
    exact hdiv_w (summable_of_eventually_le_ppa hw_nn hle (hsum_cr.mul_left (δ ^ 2)⁻¹))
  have hge : 0 ≤ Filter.liminf r atTop :=
    le_liminf_of_le
      (IsCoboundedUnder.of_frequently_le ((hfreq 1 zero_lt_one).mono fun _ h ↦ h.le))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hle : Filter.liminf r atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le ((hfreq δ hδ).mono fun _ h ↦ h.le)
      (isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (Eventually.of_forall fun _ ↦ norm_nonneg _))
  exact le_antisymm hle hge

end GPPAProperties

/-! ### Reflected-Resolvent Estimates and Yosida Convergence -/

section ReflectedResolventBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Reflected-resolvent displacement bound: for `R k = 2 • J_{c_k A} - Id` and any `u : H`,
`(1 / 2) * ‖R (k + 1) u - R k u‖ ≤ |1 - c (k + 1) / c k| * ‖u - J_{c_k A} u‖`. -/
theorem resolvent_reflection_diff_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (k : ℕ) (u : H) :
    (1 / 2 : ℝ) *
        ‖((2 : ℝ) • MonotoneOperator.resolvent A (c (k + 1)) u - u) -
          ((2 : ℝ) • MonotoneOperator.resolvent A (c k) u - u)‖ ≤
      |1 - c (k + 1) / c k| * ‖u - MonotoneOperator.resolvent A (c k) u‖ := by
  have hdiff : ((2 : ℝ) • MonotoneOperator.resolvent A (c (k + 1)) u - u) -
      ((2 : ℝ) • MonotoneOperator.resolvent A (c k) u - u) =
      (2 : ℝ) • (MonotoneOperator.resolvent A (c (k + 1)) u -
        MonotoneOperator.resolvent A (c k) u) := by
    rw [smul_sub]; abel
  rw [show (1 / 2 : ℝ) * ‖((2 : ℝ) • MonotoneOperator.resolvent A (c (k + 1)) u - u) -
      ((2 : ℝ) • MonotoneOperator.resolvent A (c k) u - u)‖ =
      ‖MonotoneOperator.resolvent A (c (k + 1)) u - MonotoneOperator.resolvent A (c k) u‖ by
        rw [hdiff, norm_smul, Real.norm_ofNat]; ring]
  have hid := resolvent_comp_id_eq hA u (hc k) (hc (k + 1))
  nth_rw 1 [hid]
  have hne := (hA.isFirmlyNonexpansive_resolvent (hc (k + 1))).lipschitzWith_one.dist_le_mul u
    ((c (k + 1) / c k) • u + (1 - c (k + 1) / c k) • MonotoneOperator.resolvent A (c k) u)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hne
  have hvec : u - ((c (k + 1) / c k) • u +
      (1 - c (k + 1) / c k) • MonotoneOperator.resolvent A (c k) u) =
      (1 - c (k + 1) / c k) • (u - MonotoneOperator.resolvent A (c k) u) := by
    module
  rw [hvec, norm_smul, Real.norm_eq_abs] at hne
  exact hne

/-- One-step resolvent residual bound for GPPA iterates:
`‖x (k + 1) - J_{c_{k+1} A} x (k + 1)‖ ≤ (1 + |1 - c (k + 1) / c k|) ‖x k - J_{c_k A} x k‖ +
η k ‖e k‖`. -/
theorem resolvent_residual_succ_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2)
    (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    (k : ℕ) :
    ‖x (k + 1) - MonotoneOperator.resolvent A (c (k + 1)) (x (k + 1))‖ ≤
      (1 + |1 - c (k + 1) / c k|) * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ +
        η k * ‖e k‖ := by
  let R : ℕ → H → H := fun j z ↦ (2 : ℝ) • MonotoneOperator.resolvent A (c j) z - z
  have hR_nonexp : ∀ j, IsNonexpansiveOn Set.univ (R j) := fun j ↦
    Optimization.isFirmlyNonexpansiveOn_iff_two_smul_sub_id.mp
      (Optimization.isFirmlyNonexpansiveOn_univ_iff.mpr (hA.isFirmlyNonexpansive_resolvent (hc j)))
  have hR_sub_self : ∀ j z, z - MonotoneOperator.resolvent A (c j) z =
      (1 / 2 : ℝ) • (z - R j z) := fun j z ↦ by
    dsimp only [R]; module
  have hRx_norm : ∀ j z, ‖z - MonotoneOperator.resolvent A (c j) z‖ = (1 / 2 : ℝ) * ‖R j z - z‖ :=
    fun j z ↦ by
      rw [hR_sub_self j z, norm_sub_rev (R j z) z, norm_smul_of_nonneg (by norm_num)]
  have hstep_R : x (k + 1) - R k (x k) =
      (1 - lam k / 2) • (x k - R k (x k)) + η k • e k := by
    rw [hx_step k]
    dsimp only [R]
    module
  have hstep_J : x (k + 1) - x k =
      lam k • (MonotoneOperator.resolvent A (c k) (x k) - x k) + η k • e k := by
    rw [hx_step k]
    module
  have h1 : ‖R (k + 1) (x (k + 1)) - R (k + 1) (x k)‖ ≤ ‖x (k + 1) - x k‖ :=
    hR_nonexp (k + 1) (Set.mem_univ _) (Set.mem_univ _)
  have h2 : ‖x (k + 1) - x k‖ ≤ lam k * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ +
      η k * ‖e k‖ := by
    rw [hstep_J]
    calc ‖lam k • (MonotoneOperator.resolvent A (c k) (x k) - x k) + η k • e k‖
        ≤ ‖lam k • (MonotoneOperator.resolvent A (c k) (x k) - x k)‖ + ‖η k • e k‖ :=
          norm_add_le _ _
      _ = lam k * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ + η k * ‖e k‖ := by
          rw [norm_smul_of_nonneg (hlam k).1, norm_sub_rev, norm_smul_of_nonneg (hη k)]
  have h3 : ‖R k (x k) - x (k + 1)‖ ≤
      (1 - lam k / 2) * ‖R k (x k) - x k‖ + η k * ‖e k‖ := by
    rw [norm_sub_rev (R k (x k)) (x (k + 1)), hstep_R]
    have h1lam : 0 ≤ 1 - lam k / 2 := by linarith [(hlam k).2]
    calc ‖(1 - lam k / 2) • (x k - R k (x k)) + η k • e k‖
        ≤ ‖(1 - lam k / 2) • (x k - R k (x k))‖ + ‖η k • e k‖ := norm_add_le _ _
      _ = (1 - lam k / 2) * ‖R k (x k) - x k‖ + η k * ‖e k‖ := by
          rw [norm_smul_of_nonneg h1lam, norm_sub_rev, norm_smul_of_nonneg (hη k)]
  have h4 : (1 / 2 : ℝ) * ‖R (k + 1) (x k) - R k (x k)‖ ≤
      |1 - c (k + 1) / c k| * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ := by
    simpa only [R] using resolvent_reflection_diff_le hA hc k (x k)
  have htri : ‖R (k + 1) (x (k + 1)) - x (k + 1)‖ ≤
      ‖R (k + 1) (x (k + 1)) - R (k + 1) (x k)‖ + ‖R (k + 1) (x k) - R k (x k)‖ +
        ‖R k (x k) - x (k + 1)‖ := by
    calc ‖R (k + 1) (x (k + 1)) - x (k + 1)‖
        = ‖(R (k + 1) (x (k + 1)) - R (k + 1) (x k)) + (R (k + 1) (x k) - R k (x k)) +
            (R k (x k) - x (k + 1))‖ := by abel_nf
      _ ≤ ‖(R (k + 1) (x (k + 1)) - R (k + 1) (x k)) + (R (k + 1) (x k) - R k (x k))‖ +
            ‖R k (x k) - x (k + 1)‖ := norm_add_le _ _
      _ ≤ ‖R (k + 1) (x (k + 1)) - R (k + 1) (x k)‖ + ‖R (k + 1) (x k) - R k (x k)‖ +
            ‖R k (x k) - x (k + 1)‖ := add_le_add (norm_add_le _ _) le_rfl
  have hRk_eq : ‖R k (x k) - x k‖ = 2 * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ := by
    linarith [hRx_norm k (x k)]
  rw [hRx_norm (k + 1) (x (k + 1))]
  rw [hRk_eq] at h3
  rw [show (1 - lam k / 2) * (2 * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖) =
      2 * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ -
        lam k * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ by ring] at h3
  linarith

/-- One-step Yosida residual bound when `c k ≤ c (k + 1)`:
`(c (k + 1))⁻¹ ‖x (k + 1) - J_{c_{k+1} A} x (k + 1)‖ ≤ (c k)⁻¹ ‖x k - J_{c_k A} x k‖ +
(η k / c (k + 1)) ‖e k‖`. -/
theorem resolvent_residual_div_succ_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2)
    (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    (hc_mono : ∀ k, c k ≤ c (k + 1)) (k : ℕ) :
    (c (k + 1))⁻¹ * ‖x (k + 1) - MonotoneOperator.resolvent A (c (k + 1)) (x (k + 1))‖ ≤
      (c k)⁻¹ * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ +
        (η k / c (k + 1)) * ‖e k‖ := by
  have hres := resolvent_residual_succ_le hA hc hlam hη hx_step k
  have hratio_ge : 1 ≤ c (k + 1) / c k := (one_le_div (hc k)).mpr (hc_mono k)
  have habs_eq : 1 + |1 - c (k + 1) / c k| = c (k + 1) / c k := by
    rw [abs_of_nonpos (sub_nonpos.mpr hratio_ge)]
    ring
  rw [habs_eq] at hres
  have hmul := mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr (hc (k + 1)).le)
  have hlhs : (c (k + 1))⁻¹ *
      ((c (k + 1) / c k) * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ + η k * ‖e k‖) =
      (c k)⁻¹ * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ +
        (η k / c (k + 1)) * ‖e k‖ := by
    field_simp [(hc k).ne', (hc (k + 1)).ne']
  exact hmul.trans_eq hlhs

/-- Strong convergence of the Yosida approximation residual `(c k)⁻¹ • (x k - J_{c_k A} x k)` to
`0` under `(zeroSet A).Nonempty`, `∑ η k ‖e k‖ < ∞`, `∑ lam k * (2 - lam k) = ∞`, and
`c k ≤ c (k + 1)`. -/
theorem resolvent_yosida_tendsto_zero {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty) {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hdiv_lam : ¬ Summable (fun k ↦ lam k * (2 - lam k)))
    (hc_mono : ∀ k, c k ≤ c (k + 1)) :
    Tendsto (fun k ↦ (c k)⁻¹ • (x k - MonotoneOperator.resolvent A (c k) (x k))) atTop (𝓝 0) := by
  have hc0_le : ∀ k, c 0 ≤ c k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hc_mono k)
  have hc_inf_pos : 0 < ⨅ k, c k :=
    lt_of_lt_of_le (hc 0) (le_ciInf hc0_le)
  have hliminf := gppa_liminf_yosida_zero hA hzer hc hlam hη hx_step he_sum hdiv_lam
    (Or.inl hc_inf_pos)
  let r : ℕ → ℝ := fun k ↦ ‖(c k)⁻¹ • (x k - MonotoneOperator.resolvent A (c k) (x k))‖
  have hr_eq : ∀ k, r k = (c k)⁻¹ * ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖ := fun k ↦ by
    dsimp only [r]
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (hc k).le)]
  have heps_le : ∀ k, (η k / c (k + 1)) * ‖e k‖ ≤ (c 0)⁻¹ * (η k * ‖e k‖) := fun k ↦ by
    have hinv_le : (c (k + 1))⁻¹ ≤ (c 0)⁻¹ :=
      (inv_le_inv₀ (hc (k + 1)) (hc 0)).mpr (hc0_le (k + 1))
    calc (η k / c (k + 1)) * ‖e k‖
        = (c (k + 1))⁻¹ * (η k * ‖e k‖) := by ring
      _ ≤ (c 0)⁻¹ * (η k * ‖e k‖) :=
          mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (hη k) (norm_nonneg _))
  have heps_sum : Summable (fun k ↦ (η k / c (k + 1)) * ‖e k‖) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (div_nonneg (hη k) (hc (k + 1)).le) (norm_nonneg _))
      heps_le (he_sum.mul_left (c 0)⁻¹)
  have hrec : ∀ k, r (k + 1) ≤ (1 + (0 : ℕ → ℝ) k) * r k - 0 + (η k / c (k + 1)) * ‖e k‖ :=
    fun k ↦ by
      rw [Pi.zero_apply, add_zero, one_mul, sub_zero, hr_eq (k + 1), hr_eq k]
      exact resolvent_residual_div_succ_le hA hc hlam hη hx_step hc_mono k
  obtain ⟨l, _, hl⟩ := (robbins_siegmund_ineq (α := r) (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) (fun k ↦ mul_nonneg (div_nonneg (hη k) (hc (k + 1)).le) (norm_nonneg _))
    summable_zero heps_sum hrec).1
  have hl0 : l = 0 := hl.liminf_eq.symm.trans hliminf
  rw [hl0] at hl
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hl

end ReflectedResolventBounds

/-! ### Exact and Inexact GPPA Convergence -/

section GPPAConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For any maximally monotone operator `A`, `c k > 0`, and sequence `x : ℕ → H`,
`Metric.infDist 0 (A (J_{c_k A} (x k))) ≤ ‖(c k)⁻¹ • (J_{c_k A} (x k) - x k)‖`. -/
theorem resolvent_infDist_zero_apply_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (x : ℕ → H) (k : ℕ) :
    Metric.infDist 0 (A (MonotoneOperator.resolvent A (c k) (x k))) ≤
      ‖(c k)⁻¹ • (MonotoneOperator.resolvent A (c k) (x k) - x k)‖ := by
  have hmem := sub_resolvent_mem_graph hA (x k) (hc k)
  rw [MonotoneOperator.mem_graph_iff] at hmem
  calc Metric.infDist 0 (A (MonotoneOperator.resolvent A (c k) (x k)))
      ≤ dist 0 ((c k)⁻¹ • (x k - MonotoneOperator.resolvent A (c k) (x k))) :=
        Metric.infDist_le_dist_of_mem hmem
    _ = ‖(c k)⁻¹ • (MonotoneOperator.resolvent A (c k) (x k) - x k)‖ := by
        rw [dist_zero_left, norm_smul_of_nonneg (inv_nonneg.mpr (hc k).le),
          norm_smul_of_nonneg (inv_nonneg.mpr (hc k).le), norm_sub_rev]

/-- Monotonicity of the Yosida residual norms `(c k)⁻¹ ‖J_{c_k A} x_k - x_k‖` for exact GPPA
under either `c k ≤ c (k + 1)` or `∑ c k ^ 2 = ∞` with `lam k ≡ 1`. -/
theorem exactGPPA_yosida_norm_antitone {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c lam : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) {x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k))
    (hc_cond : (∀ k, c k ≤ c (k + 1)) ∨ ((¬ Summable (fun k ↦ c k ^ 2)) ∧ ∀ k, lam k = 1))
    (k : ℕ) :
    (c (k + 1))⁻¹ * ‖MonotoneOperator.resolvent A (c (k + 1)) (x (k + 1)) - x (k + 1)‖ ≤
      (c k)⁻¹ * ‖MonotoneOperator.resolvent A (c k) (x k) - x k‖ := by
  rcases hc_cond with hc_mono | ⟨_, hlam1⟩
  · have hx_inexact : ∀ j,
        x (j + 1) = (1 - lam j) • x j + lam j • MonotoneOperator.resolvent A (c j) (x j) +
          (0 : ℝ) • (0 : H) := fun j ↦ by
      rw [hx_step j, zero_smul, add_zero]
    have hres := resolvent_residual_div_succ_le hA hc hlam (fun _ ↦ le_rfl) hx_inexact hc_mono k
    simp only [zero_div, zero_mul, add_zero] at hres
    rwa [norm_sub_rev (MonotoneOperator.resolvent A (c (k + 1)) (x (k + 1))),
      norm_sub_rev (MonotoneOperator.resolvent A (c k) (x k))]
  · have hx_res : x (k + 1) = MonotoneOperator.resolvent A (c k) (x k) := by
      rw [hx_step k, hlam1 k]; module
    let u₀ : H := (c k)⁻¹ • (x k - MonotoneOperator.resolvent A (c k) (x k))
    let u₁ : H := (c (k + 1))⁻¹ • (x (k + 1) - MonotoneOperator.resolvent A (c (k + 1)) (x (k + 1)))
    have hu₀_mem : u₀ ∈ A (x (k + 1)) := by
      rw [hx_res]; exact hA.sub_resolvent_mem (hc k) (x k)
    have hu₁_mem : u₁ ∈ A (MonotoneOperator.resolvent A (c (k + 1)) (x (k + 1))) :=
      hA.sub_resolvent_mem (hc (k + 1)) (x (k + 1))
    have hmono := hA.isSetMonotone hu₀_mem hu₁_mem
    have hdiff_eq : x (k + 1) - MonotoneOperator.resolvent A (c (k + 1)) (x (k + 1)) =
        c (k + 1) • u₁ := by
      dsimp only [u₁]
      rw [smul_smul, mul_inv_cancel₀ (hc (k + 1)).ne', one_smul]
    rw [hdiff_eq, real_inner_smul_left] at hmono
    have hinner_nn : 0 ≤ ⟪u₁, u₀ - u₁⟫_ℝ :=
      nonneg_of_mul_nonneg_right hmono (hc (k + 1))
    rw [inner_sub_right, sub_nonneg, real_inner_self_eq_norm_sq] at hinner_nn
    have hcs : ‖u₁‖ ^ 2 ≤ ‖u₁‖ * ‖u₀‖ := hinner_nn.trans (real_inner_le_norm u₁ u₀)
    have hnorm_le : ‖u₁‖ ≤ ‖u₀‖ := by
      rcases eq_or_lt_of_le (norm_nonneg u₁) with h0 | hpos
      · rw [← h0]; exact norm_nonneg u₀
      · nlinarith
    have h1 : ‖u₁‖ = (c (k + 1))⁻¹ *
        ‖MonotoneOperator.resolvent A (c (k + 1)) (x (k + 1)) - x (k + 1)‖ := by
      dsimp only [u₁]
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (hc (k + 1)).le), norm_sub_rev]
    have h0 : ‖u₀‖ = (c k)⁻¹ * ‖MonotoneOperator.resolvent A (c k) (x k) - x k‖ := by
      dsimp only [u₀]
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (hc k).le), norm_sub_rev]
    rwa [← h1, ← h0]

/-- Convergence `(c k)⁻¹ • (J_{c_k A} x_k - x_k) → 0` for exact GPPA when
`(zeroSet A).Nonempty`, `∑ lam k * (2 - lam k) = ∞`, and either `c k ≤ c (k + 1)` or
`∑ c k ^ 2 = ∞` with `lam k ≡ 1`. -/
theorem exactGPPA_yosida_tendsto_zero {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty) {c lam : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) {x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k))
    (hdiv_lam : ¬ Summable (fun k ↦ lam k * (2 - lam k)))
    (hc_cond : (∀ k, c k ≤ c (k + 1)) ∨ ((¬ Summable (fun k ↦ c k ^ 2)) ∧ ∀ k, lam k = 1)) :
    Tendsto (fun k ↦ (c k)⁻¹ • (MonotoneOperator.resolvent A (c k) (x k) - x k)) atTop (𝓝 0) := by
  have hx_inexact : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        (0 : ℝ) • (0 : H) := fun k ↦ by
    rw [hx_step k, zero_smul, add_zero]
  have hc_cond' : (0 < ⨅ k, c k) ∨ ((¬ Summable (fun k ↦ c k ^ 2)) ∧ ∀ k, lam k = 1) := by
    rcases hc_cond with hc_mono | h2
    · refine Or.inl (lt_of_lt_of_le (hc 0) (le_ciInf fun k ↦ ?_))
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (hc_mono k)
    · exact Or.inr h2
  have he_sum : Summable (fun _ : ℕ ↦ (0 : ℝ) * ‖(0 : H)‖) := by
    simpa only [zero_mul] using (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
  have hliminf := gppa_liminf_yosida_zero hA hzer hc hlam (fun _ ↦ le_rfl) hx_inexact he_sum
    hdiv_lam hc_cond'
  let r : ℕ → ℝ := fun k ↦ ‖(c k)⁻¹ • (MonotoneOperator.resolvent A (c k) (x k) - x k)‖
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [r]
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (hc (k + 1)).le),
      norm_smul_of_nonneg (inv_nonneg.mpr (hc k).le)]
    exact exactGPPA_yosida_norm_antitone hA hc hlam hx_step hc_cond k
  have hr_lim : Tendsto r atTop (𝓝 (⨅ k, r k)) :=
    tendsto_atTop_ciInf hr_anti ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
  have hliminf' : Filter.liminf r atTop = 0 := by
    simpa only [r, norm_smul_of_nonneg (inv_nonneg.mpr (hc _).le), norm_sub_rev] using hliminf
  have hinf0 : (⨅ k, r k) = 0 := hr_lim.liminf_eq.symm.trans hliminf'
  rw [hinf0] at hr_lim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hr_lim

/-- Weak convergence of exact GPPA to a point in `zeroSet A` under either
`∑ c k ^ 2 = ∞ ∧ ∀ k, lam k = 1` or
`∑ lam k * (2 - lam k) = ∞ ∧ BddAbove (Set.range c) ∧ ∀ k, c k ≤ c (k + 1)`. -/
theorem exactGPPA_weak_converges {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty) {c lam : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) {x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k))
    (hA12 : ((¬ Summable (fun k ↦ c k ^ 2)) ∧ ∀ k, lam k = 1) ∨
      ((¬ Summable (fun k ↦ lam k * (2 - lam k))) ∧ BddAbove (Set.range c) ∧
        ∀ k, c k ≤ c (k + 1))) :
    ∃ xBar ∈ MonotoneOperator.zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hx_inexact : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        (0 : ℝ) • (0 : H) := fun k ↦ by
    rw [hx_step k, zero_smul, add_zero]
  have he_sum : Summable (fun _ : ℕ ↦ (0 : ℝ) * ‖(0 : H)‖) := by
    simpa only [zero_mul] using (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
  have hnorm_lim := (gppa_quasiFejer_props hA hzer hc hlam (fun _ ↦ le_rfl) hx_inexact he_sum).2.1
  have hdiv_lam : ¬ Summable (fun k ↦ lam k * (2 - lam k)) := by
    rcases hA12 with ⟨_, hlam1⟩ | ⟨hdiv, -⟩
    · intro hsum
      have heq : (fun k ↦ lam k * (2 - lam k)) = fun _ ↦ (1 : ℝ) := by
        ext k; rw [hlam1 k]; ring
      rw [heq] at hsum
      have h0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hsum.tendsto_atTop_zero
      have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
      norm_num at h10
    · exact hdiv
  have hc_cond : (∀ k, c k ≤ c (k + 1)) ∨ ((¬ Summable (fun k ↦ c k ^ 2)) ∧ ∀ k, lam k = 1) := by
    rcases hA12 with h1 | ⟨_, _, hc_mono⟩
    · exact Or.inr h1
    · exact Or.inl hc_mono
  have hyos_zero :
      Tendsto (fun k ↦ (c k)⁻¹ • (x k - MonotoneOperator.resolvent A (c k) (x k))) atTop (𝓝 0) := by
    have ht := (exactGPPA_yosida_tendsto_zero hA hzer hc hlam hx_step hdiv_lam hc_cond).neg
    rw [neg_zero] at ht
    refine ht.congr fun k ↦ ?_
    rw [← smul_neg, neg_sub]
  have hA12_aux :
      BddAbove (Set.range c) ∨ ∀ k, x (k + 1) = MonotoneOperator.resolvent A (c k) (x k) := by
    rcases hA12 with ⟨_, hlam1⟩ | ⟨_, hbdd, _⟩
    · refine Or.inr fun k ↦ ?_
      rw [hx_step k, hlam1 k]; module
    · exact Or.inl hbdd
  have hcl : Optimization.weakSeqClusterSet x ⊆ MonotoneOperator.zeroSet A :=
    weakSeqClusterSet_subset_zeroSet_of_tendsto_yosida hA hc hyos_zero hA12_aux
  obtain ⟨xBar, hxBar, -⟩ :=
    Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub
      hzer (fun z hz ↦ let ⟨l, _, hl⟩ := hnorm_lim z hz; ⟨l, hl⟩) hcl
  exact ⟨xBar, hxBar⟩

private lemma gppa_resolvent_setup {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) :
    (∀ k, Optimization.IsAveragedOn ((fun _ : ℕ ↦ (1 / 2 : ℝ)) k) Set.univ
        (MonotoneOperator.resolvent A (c k))) ∧
      (∀ k, Function.fixedPoints (MonotoneOperator.resolvent A (c k)) =
        MonotoneOperator.zeroSet A) ∧
      ((⋂ k : ℕ, Function.fixedPoints (MonotoneOperator.resolvent A (c k))) =
        MonotoneOperator.zeroSet A) := by
  have hT : ∀ k, Optimization.IsAveragedOn (1 / 2 : ℝ) Set.univ
      (MonotoneOperator.resolvent A (c k)) := fun k ↦ isAveragedOn_half_resolvent hA (hc k)
  have hFix : ∀ k, Function.fixedPoints (MonotoneOperator.resolvent A (c k)) =
      MonotoneOperator.zeroSet A := fun k ↦ hA.fixedPoints_resolvent (hc k)
  have hC_eq : (⋂ k : ℕ, Function.fixedPoints (MonotoneOperator.resolvent A (c k))) =
      MonotoneOperator.zeroSet A := by
    simp_rw [hFix, Set.iInter_const]
  exact ⟨hT, hFix, hC_eq⟩

private lemma gppa_subreg_setup {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c : ℕ → ℝ} (lam : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    {xBar : H} (hxBar : xBar ∈ MonotoneOperator.zeroSet A)
    {κ δ : ℝ} (hκ : 0 < κ)
    (hSub : ∀ u ∈ Metric.closedBall xBar δ, (A u).Nonempty →
      Metric.infDist u (SetValuedMap.inv A 0) ≤ κ * Metric.infDist 0 (A u)) :
    (∀ k, ∀ u ∈ Metric.closedBall xBar δ,
        Metric.infDist u
            (SetValuedMap.inv (fun z : H ↦ ({z - MonotoneOperator.resolvent A (c k) z} : Set H))
              0) ≤ (1 + κ / c k) * ‖u - MonotoneOperator.resolvent A (c k) u‖) ∧
      (∀ k, lam k * (1 - lam k * (1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) * (1 + κ / c k) ^ 2) := by
  refine ⟨fun k u hu ↦ ?_, fun k ↦ ?_⟩
  · have hres := metricallySubregular_resolvent_of_op hA hxBar (hc k) hκ hSub u hu
    simpa only [Metric.infDist_singleton, dist_zero_left] using hres
  · have hlam_k : lam k * (2 - lam k) ≤ 1 := by
      have hsq : 0 ≤ (lam k - 1) ^ 2 := sq_nonneg _
      linarith
    have hγ_ge : 1 ≤ 1 + κ / c k := by linarith [div_pos hκ (hc k)]
    have hγ_sq : 1 ≤ (1 + κ / c k) ^ 2 := by nlinarith
    linarith

/-- Exact GPPA with `lam k ∈ Set.Ioo 0 2` is Fejér monotone with respect to
`MonotoneOperator.zeroSet A`. -/
theorem exactGPPA_isFejerMonotone {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c lam : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) {x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k)) :
    Metric.IsFejerMonotone (MonotoneOperator.zeroSet A) x := by
  obtain ⟨hT, -, hC_eq⟩ := gppa_resolvent_setup hA hc
  have hlam' : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / (1 / 2 : ℝ)) := fun k ↦ by
    simpa only [one_div_div, div_one] using hlam k
  simpa only [hC_eq] using exactNonstationaryKM_isFejerMonotone hT hlam' hx_step

/-- Under metric subregularity of `A` at `xBar ∈ zeroSet A` for `0` on `B[xBar; δ]`, every exact
GPPA iterate stays in `B[xBar; δ]` and satisfies
`infDist (x (k + 1)) (zeroSet A) ≤ ρ_k * infDist (x k) (zeroSet A)`. -/
theorem exactGPPA_infDist_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c lam : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) {x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k))
    {xBar : H} (hxBar : xBar ∈ MonotoneOperator.zeroSet A) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hSub : ∀ u ∈ Metric.closedBall xBar δ, (A u).Nonempty →
      Metric.infDist u (SetValuedMap.inv A 0) ≤ κ * Metric.infDist 0 (A u))
    (hx0 : x 0 ∈ Metric.closedBall xBar δ) :
    ∀ k : ℕ, x k ∈ Metric.closedBall xBar δ ∧
      Metric.infDist (x (k + 1)) (MonotoneOperator.zeroSet A) ≤
        Real.sqrt (1 - lam k * (2 - lam k) / (1 + κ / c k) ^ 2) *
          Metric.infDist (x k) (MonotoneOperator.zeroSet A) := by
  obtain ⟨hT, hFix, hC_eq⟩ := gppa_resolvent_setup hA hc
  have hlam' : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / (1 / 2 : ℝ)) := fun k ↦ by
    simpa only [one_div_div, div_one] using hlam k
  let γ : ℕ → ℝ := fun k ↦ 1 + κ / c k
  let δSeq : ℕ → ℝ := fun _ ↦ δ
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ add_pos zero_lt_one (div_pos hκ (hc k))
  have hδ_pos : ∀ _ : ℕ, 0 < δ := fun _ ↦ hδ
  have hδ_inf : (⨅ _ : ℕ, δ) = δ := ciInf_const
  obtain ⟨hSub_T, hRad⟩ := gppa_subreg_setup hA lam hc hxBar hκ hSub
  have hres := exactNonstationaryKM_infDist_le_of_radicand_nonneg hT hlam' hx_step (hC_eq ▸ hxBar)
    γ δSeq hγ_pos hδ_pos hSub_T (hδ_inf.symm ▸ hx0) hRad
  intro k
  obtain ⟨hk_ball, hk_dist⟩ := hres k
  rw [hδ_inf] at hk_ball
  rw [hFix k] at hk_dist
  have hrad_eq : lam k * (1 - lam k * (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * γ k ^ 2) =
      lam k * (2 - lam k) / (1 + κ / c k) ^ 2 := by
    dsimp only [γ]
    field_simp [(hc k).ne']
  rw [hrad_eq] at hk_dist
  exact ⟨hk_ball, hk_dist⟩

/-- Unconditional R-linear convergence and affine-set limit identification for exact GPPA under
metric subregularity of `A` at `xBar ∈ zeroSet A` for `0` on `B[xBar; δ]` with `0 < ⨅ k, c k` and
`0 < liminf lam ≤ limsup lam < 2`. -/
theorem exactGPPA_linear_converges {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c lam : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_inf : 0 < ⨅ k, c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) {x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k))
    {xBar : H} (hxBar : xBar ∈ MonotoneOperator.zeroSet A) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hSub : ∀ u ∈ Metric.closedBall xBar δ, (A u).Nonempty →
      Metric.infDist u (SetValuedMap.inv A 0) ≤ κ * Metric.infDist 0 (A u))
    (hx0 : x 0 ∈ Metric.closedBall xBar δ)
    (hlam_inf : 0 < Filter.liminf lam atTop) (hlam_sup : Filter.limsup lam atTop < 2) :
    (let lamInf := Filter.liminf lam atTop
    let lamSup := Filter.limsup lam atTop
    let γSeq : ℕ → ℝ := fun k ↦ 1 + κ / c k
    let γLim := Filter.limsup γSeq atTop
    let ρSeq : ℕ → ℝ := fun k ↦ Real.sqrt (1 - lam k * (2 - lam k) / γSeq k ^ 2)
    let ρ := Filter.limsup ρSeq atTop
    (0 ≤ ρ ∧
        ρ ≤ Real.sqrt (1 - lamInf * (2 - lamSup) / γLim ^ 2) ∧
        Real.sqrt (1 - lamInf * (2 - lamSup) / γLim ^ 2) <
          1 / Real.sqrt (1 + lamInf * (2 - lamSup) / γLim ^ 2) ∧
        1 / Real.sqrt (1 + lamInf * (2 - lamSup) / γLim ^ 2) < 1) ∧
      (∃ K : ℕ, ∃ μ ∈ Set.Ioo ρ 1,
        ∀ k ≥ K, Metric.infDist (x (k + 1)) (MonotoneOperator.zeroSet A) ≤
          μ * Metric.infDist (x k) (MonotoneOperator.zeroSet A)) ∧
      (∃ xHat ∈ MonotoneOperator.zeroSet A, ∃ K : ℕ, ∃ μ ∈ Set.Ioo ρ 1,
        Tendsto x atTop (𝓝 xHat) ∧
        (∀ k ≥ K, ‖x k - xHat‖ ≤ 2 * μ ^ (k - K) *
          Metric.infDist (x K) (MonotoneOperator.zeroSet A)) ∧
        Filter.limsup (fun k : ℕ ↦ ‖x k - xHat‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ μ ∧
        (Optimization.IsAffineSet (MonotoneOperator.zeroSet A) →
          xHat = Metric.nearestPointProj (MonotoneOperator.zeroSet A) (x 0)))) := by
  obtain ⟨hT, hFix, -⟩ := gppa_resolvent_setup hA hc
  have hlam' : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / (1 / 2 : ℝ)) := fun k ↦ by
    simpa only [one_div_div, div_one] using hlam k
  let γSeq : ℕ → ℝ := fun k ↦ 1 + κ / c k
  let δSeq : ℕ → ℝ := fun _ ↦ δ
  have hγ_pos : ∀ k, 0 < γSeq k := fun k ↦ add_pos zero_lt_one (div_pos hκ (hc k))
  have hδ_pos : ∀ _ : ℕ, 0 < δ := fun _ ↦ hδ
  have hδ_inf : (⨅ _ : ℕ, δ) = δ := ciInf_const
  obtain ⟨hSub_T, hRad⟩ := gppa_subreg_setup hA lam hc hxBar hκ hSub
  have hα_lim : Filter.limsup (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop = (1 / 2 : ℝ) :=
    limsup_const (1 / 2 : ℝ)
  have hα_pos : 0 < Filter.limsup (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop := by rw [hα_lim]; norm_num
  have hlam_bdd : IsBoundedUnder (· ≤ ·) atTop lam :=
    isBoundedUnder_of_eventually_le (a := (2 : ℝ)) (Eventually.of_forall fun k ↦ (hlam k).2.le)
  have hlam_inf_ereal : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop :=
    real_coe_liminf_pos (fun k ↦ (hlam k).1.le) hlam_inf
  have hlam_sup_ereal :
      Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
        ((1 / Filter.limsup (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop : ℝ) : EReal) := by
    rw [hα_lim, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
    exact real_coe_limsup_lt hlam_bdd hlam_sup
  have hγ_bdd : ∀ k, γSeq k ≤ 1 + κ / (⨅ j, c j) := fun k ↦ by
    have hc_le : ⨅ j, c j ≤ c k := ciInf_le ⟨0, Set.forall_mem_range.2 fun j ↦ (hc j).le⟩ k
    have hdiv : κ / c k ≤ κ / (⨅ j, c j) :=
      div_le_div_of_nonneg_left hκ.le hc_inf hc_le
    dsimp only [γSeq]
    linarith
  have hγ_lt_ereal : Filter.limsup (fun k ↦ (γSeq k : EReal)) atTop < ⊤ := by
    have hev : ∀ᶠ k in atTop, (γSeq k : EReal) ≤ ((1 + κ / (⨅ j, c j) : ℝ) : EReal) :=
      Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hγ_bdd k)
    exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt (EReal.coe_lt_top _)
  have hkm := exactNonstationaryKM_subreg_of_radicand_nonneg hFix ⟨xBar, hxBar⟩ hT hlam' hx_step
    hxBar γSeq δSeq hγ_pos hδ_pos hSub_T (hδ_inf.symm ▸ hx0) hRad
    hlam_inf_ereal hα_pos hlam_sup_ereal hγ_lt_ereal
  have hrad_eq : ∀ k, lam k * (1 - lam k * (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * γSeq k ^ 2) =
      lam k * (2 - lam k) / γSeq k ^ 2 := fun k ↦ by
    field_simp
  have hlim_eq : 1 / Filter.limsup (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop = 2 := by
    rw [hα_lim]; norm_num
  simpa only [hrad_eq, hlim_eq] using hkm

/-- Weak and strong stability of inexact GPPA relative to the translated constant-step basic
method `ξ (k + 1) i = (1 - lam (k + i)) ξ k i + lam (k + i) J_{cBar A} (ξ k i)` whenever
`(zeroSet A).Nonempty`, `0 < cBar`, `∑ |c k / cBar - 1| < ∞`, and `∑ η k ‖e k‖ < ∞`. -/
theorem inexactGPPA_converges_of_translated {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioc (0 : ℝ) 2)
    (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H} (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    {cBar : ℝ} (hcBar : 0 < cBar) (hc_sum : Summable (fun k ↦ |c k / cBar - 1|))
    (ξ : ℕ → ℕ → H) (hξ0 : ∀ i, ξ 0 i = x i)
    (hξ_step : ∀ k i,
      ξ (k + 1) i = (1 - lam (k + i)) • ξ k i +
        lam (k + i) • MonotoneOperator.resolvent A cBar (ξ k i))
    (ξLim : ℕ → H)
    (hξ_weak : ∀ i,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i)))) :
    (∃ xBar : H, Tendsto ξLim atTop (𝓝 xBar)) ∧
      (∀ xBar : H, Tendsto ξLim atTop (𝓝 xBar) →
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar))) ∧
      ((∀ i, Tendsto (fun k ↦ ξ k i) atTop (𝓝 (ξLim i))) →
        ∀ xBar : H, Tendsto ξLim atTop (𝓝 xBar) → Tendsto x atTop (𝓝 xBar)) := by
  let T : H → H := MonotoneOperator.resolvent A cBar
  let T_seq : ℕ → H → H := fun k ↦ MonotoneOperator.resolvent A (c k)
  have hT : Optimization.IsAveragedOn (1 / 2 : ℝ) Set.univ T :=
    isAveragedOn_half_resolvent hA hcBar
  have hlam' : ∀ k, lam k ∈ Set.Ioc (0 : ℝ) (1 / (1 / 2 : ℝ)) := fun k ↦ by
    simpa only [one_div_div, div_one] using hlam k
  have hlam_icc : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2 := fun k ↦ ⟨(hlam k).1.le, (hlam k).2⟩
  obtain ⟨z, hz⟩ := hzer
  have hnorm_lim :=
    (gppa_quasiFejer_props hA ⟨z, hz⟩ hc hlam_icc hη hx_step he_sum).2.1 z hz
  obtain ⟨l, _, hl⟩ := hnorm_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl 1 zero_lt_one
  let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun k ↦ ‖x k - z‖)
  let M : ℝ := max M₀ (l + 1)
  have hbound : ∀ k, ‖x k - z‖ ≤ M := fun k ↦ by
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' (fun j ↦ ‖x j - z‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hkN : N ≤ k := Nat.le_of_not_ge hk
      have hdist := hN k hkN
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_trans (by linarith) (le_max_right _ _)
  have hM_nn : 0 ≤ M := (norm_nonneg (x 0 - z)).trans (hbound 0)
  have hdiff_le : ∀ k, lam k * ‖T_seq k (x k) - T (x k)‖ ≤ (2 * M) * |c k / cBar - 1| := by
    intro k
    have hid := resolvent_comp_id_eq hA (x k) hcBar (hc k)
    have hnonexp := (hA.isFirmlyNonexpansive_resolvent (hc k)).lipschitzWith_one.dist_le_mul (x k)
      ((c k / cBar) • x k + (1 - c k / cBar) • T (x k))
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hnonexp
    dsimp only [T_seq, T] at hnonexp ⊢
    rw [← hid] at hnonexp
    have hvec : x k - ((c k / cBar) • x k + (1 - c k / cBar) • T (x k)) =
        (1 - c k / cBar) • (x k - T (x k)) := by
      module
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_sub_comm] at hnonexp
    have hres_le : ‖x k - T (x k)‖ ≤ ‖x k - z‖ := by
      have hsq := norm_resolvent_sub_sq_add_le hA hcBar (x k) hz
      have hsq' : ‖x k - T (x k)‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by
        linarith [sq_nonneg ‖T (x k) - z‖]
      nlinarith [norm_nonneg (x k - T (x k)), norm_nonneg (x k - z)]
    calc lam k * ‖T_seq k (x k) - T (x k)‖
        ≤ 2 * (|c k / cBar - 1| * ‖x k - T (x k)‖) :=
          mul_le_mul (hlam k).2 hnonexp (norm_nonneg _) (by norm_num)
      _ ≤ 2 * (|c k / cBar - 1| * M) := by
          gcongr
          exact hres_le.trans (hbound k)
      _ = (2 * M) * |c k / cBar - 1| := by ring
  have hTkT_sum : Summable (fun k ↦ lam k * ‖T_seq k (x k) - T (x k)‖) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hlam k).1.le (norm_nonneg _)) hdiff_le
      (hc_sum.mul_left (2 * M))
  exact inexactNonstationaryKM_converges_of_translated hT hlam' hη T_seq he_sum hx_step
    hTkT_sum ξ hξ0 hξ_step ξLim hξ_weak

/-- Weak convergence of inexact GPPA to a point in `zeroSet A` when `(zeroSet A).Nonempty`,
`0 < cBar`, `∑ |c k / cBar - 1| < ∞`, `∑ η k ‖e k‖ < ∞`, and `∑ lam k * (2 - lam k) = ∞`. -/
theorem inexactGPPA_weak_converges_of_summable {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioc (0 : ℝ) 2)
    (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H} (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    {cBar : ℝ} (hcBar : 0 < cBar) (hc_sum : Summable (fun k ↦ |c k / cBar - 1|))
    (hdiv_lam : ¬ Summable (fun k ↦ lam k * (2 - lam k))) :
    ∃ xBar ∈ MonotoneOperator.zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  classical
  let T : H → H := MonotoneOperator.resolvent A cBar
  have hT : Optimization.IsAveragedOn (1 / 2 : ℝ) Set.univ T :=
    isAveragedOn_half_resolvent hA hcBar
  have hfix : (Function.fixedPoints T).Nonempty := by
    rwa [hA.fixedPoints_resolvent hcBar]
  have hlam' : ∀ k, lam k ∈ Set.Ioc (0 : ℝ) (1 / (1 / 2 : ℝ)) := fun k ↦ by
    simpa only [one_div_div, div_one] using hlam k
  have hdiv' : ¬ Summable (fun k ↦ lam k * (1 - (1 / 2 : ℝ) * lam k)) := fun hsum ↦ hdiv_lam <| by
    have heq : (fun k ↦ lam k * (2 - lam k)) =
        fun k ↦ 2 * (lam k * (1 - (1 / 2 : ℝ) * lam k)) := by
      ext k; ring
    rw [heq]
    exact hsum.mul_left 2
  let ξ : ℕ → ℕ → H := fun k i ↦ krasnoselskiiMann T (fun j ↦ lam (j + i)) (x i) k
  have hξ0 : ∀ i, ξ 0 i = x i := fun i ↦ by dsimp only [ξ]; rw [krasnoselskiiMann_zero]
  have hξ_step : ∀ k i,
      ξ (k + 1) i = (1 - lam (k + i)) • ξ k i +
        lam (k + i) • MonotoneOperator.resolvent A cBar (ξ k i) :=
    fun k i ↦ by dsimp only [ξ]; rw [krasnoselskiiMann_succ]
  have hξ_ex : ∀ i : ℕ, ∃ z ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H z)) := fun i ↦ by
    have hdiv_shift : ¬ Summable (fun k ↦ lam (k + i) * (1 - (1 / 2 : ℝ) * lam (k + i))) :=
      fun hsum ↦
        hdiv' ((summable_nat_add_iff (f := fun n ↦ lam n * (1 - (1 / 2 : ℝ) * lam n)) i).mp hsum)
    exact krasnoselskiiMann_weak_converges hT hfix (fun k ↦ (hlam (k + i)).1.le)
      (fun k ↦ (hlam' (k + i)).2) hdiv_shift fun k ↦ by
        dsimp only [ξ]; rw [krasnoselskiiMann_succ]; module
  let ξLim : ℕ → H := fun i ↦ (hξ_ex i).choose
  have hξ_mem : ∀ i, ξLim i ∈ Function.fixedPoints T := fun i ↦ (hξ_ex i).choose_spec.1
  have hξ_weak : ∀ i,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i))) :=
    fun i ↦ (hξ_ex i).choose_spec.2
  have hconv := inexactGPPA_converges_of_translated hA hzer hc hlam hη he_sum hx_step hcBar hc_sum ξ
    hξ0 hξ_step ξLim hξ_weak
  obtain ⟨xBar, hxBar_lim⟩ := hconv.1
  have hfix_closed : IsClosed (Function.fixedPoints T) := by
    rw [hA.fixedPoints_resolvent hcBar]; exact hA.isClosed_zeroSet
  have hxBar_mem : xBar ∈ MonotoneOperator.zeroSet A := by
    rw [← hA.fixedPoints_resolvent hcBar]
    exact hfix_closed.mem_of_tendsto hxBar_lim (Eventually.of_forall hξ_mem)
  exact ⟨xBar, hxBar_mem, hconv.2.1 xBar hxBar_lim⟩

/-- Weak convergence of inexact GPPA to a point in `zeroSet A` when `(zeroSet A).Nonempty`,
`∑ η k ‖e k‖ < ∞`, and either `∑ c k ^ 2 = ∞ ∧ ∀ k, lam k = 1` or
`∑ lam k * (2 - lam k) = ∞ ∧ BddAbove (range c) ∧ (∀ k, lam k ∈ Ioc 0 2) ∧ ∀ k, c k ≤ c (k + 1)`.
-/
theorem inexactGPPA_weak_converges {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty) {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k) {e x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hA12 : ((¬ Summable (fun k ↦ c k ^ 2)) ∧ ∀ k, lam k = 1) ∨
      ((¬ Summable (fun k ↦ lam k * (2 - lam k))) ∧ BddAbove (Set.range c) ∧
        (∀ k, lam k ∈ Set.Ioc (0 : ℝ) 2) ∧ ∀ k, c k ≤ c (k + 1))) :
    ∃ xBar ∈ MonotoneOperator.zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  let G : ℕ → H → H := fun k ↦ krasnoselskiiAvg (lam k) (MonotoneOperator.resolvent A (c k))
  have hlam_ioc : ∀ k, lam k ∈ Set.Ioc (0 : ℝ) 2 := fun k ↦ by
    rcases hA12 with ⟨_, hlam1⟩ | ⟨_, _, hlam_ioc', _⟩
    · rw [hlam1 k]; exact ⟨zero_lt_one, by norm_num⟩
    · exact hlam_ioc' k
  have hG_lip : ∀ k, LipschitzWith 1 (G k) := fun k ↦ by
    have hT := isAveragedOn_half_resolvent hA (hc k)
    have hlam' : lam k ∈ Set.Ioc (0 : ℝ) (1 / (1 / 2 : ℝ)) := by
      simpa only [one_div_div, div_one] using hlam_ioc k
    have havg := (Optimization.isAveragedOn_krasnoselskiiAvg_iff ⟨hT.pos, hT.le_one⟩ hlam'
      Set.univ (MonotoneOperator.resolvent A (c k))).mp hT
    exact LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [G, dist_eq_norm] using havg.isNonexpansiveOn (Set.mem_univ u) (Set.mem_univ v)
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
  have hξ_weak : ∀ i : ℕ, ∃ z ∈ MonotoneOperator.zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H z)) := fun i ↦ by
    have hxi_step : ∀ k,
        ξ (k + 1) i = (1 - lam (k + i)) • ξ k i +
          lam (k + i) • MonotoneOperator.resolvent A (c (k + i)) (ξ k i) := fun k ↦ by
      rw [hξ_step k i]; dsimp only [G]; rw [krasnoselskiiAvg_apply]
    have hA12_i : ((¬ Summable (fun k ↦ c (k + i) ^ 2)) ∧ ∀ k, lam (k + i) = 1) ∨
        ((¬ Summable (fun k ↦ lam (k + i) * (2 - lam (k + i)))) ∧
          BddAbove (Set.range fun k ↦ c (k + i)) ∧ ∀ k, c (k + i) ≤ c (k + 1 + i)) := by
      rcases hA12 with ⟨hc_div, hlam1⟩ | ⟨hdiv_lam, ⟨B, hB⟩, _, hc_mono⟩
      · refine Or.inl ⟨fun hsum ↦ hc_div ?_, fun k ↦ hlam1 (k + i)⟩
        exact (summable_nat_add_iff (f := fun n ↦ c n ^ 2) i).mp hsum
      · refine Or.inr ⟨fun hsum ↦ hdiv_lam ?_, ⟨B, ?_⟩, fun k ↦
            by simpa only [add_right_comm] using hc_mono (k + i)⟩
        · exact (summable_nat_add_iff (f := fun n ↦ lam n * (2 - lam n)) i).mp hsum
        · rintro _ ⟨k, rfl⟩; exact hB (Set.mem_range_self (k + i))
    exact exactGPPA_weak_converges hA hzer (fun k ↦ hc (k + i)) (fun k ↦ hlam (k + i))
      hxi_step hA12_i
  exact (approximateMethod_converges_in_closed hG_lip ξ herr_sum hx_G hξ0 hξ_step
    hA.isClosed_zeroSet).1 hξ_weak

/-- Weak convergence of the inexact proximal point algorithm
`y (k + 1) = J_{c_k A} y k + η k • e k` without requiring `0 < ⨅ k, c k`. -/
theorem inexactPPA_weak_converges {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty) {c η : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hη : ∀ k, 0 ≤ η k) {e y : ℕ → H}
    (hy_step : ∀ k, y (k + 1) = MonotoneOperator.resolvent A (c k) (y k) + η k • e k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hc_div : ¬ Summable (fun k ↦ c k ^ 2)) :
    ∃ xBar ∈ MonotoneOperator.zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hy_step' : ∀ k,
      y (k + 1) = (1 - (1 : ℝ)) • y k + (1 : ℝ) • MonotoneOperator.resolvent A (c k) (y k) +
        η k • e k := fun k ↦ by
    rw [hy_step k]; module
  exact inexactGPPA_weak_converges hA hzer hc (fun _ ↦ ⟨zero_le_one, by norm_num⟩) hη hy_step'
    he_sum (Or.inl ⟨hc_div, fun _ ↦ rfl⟩)

/-- Strong convergence of inexact GPPA to a point in `zeroSet A` under metric subregularity of
`A` at `xBar ∈ zeroSet A` for `0` on `B[xBar; δ]` when `Summable (fun k ↦ η k * ‖e k‖)`,
`τ + ∑' k, η k * ‖e k‖ ≤ δ`, `x 0 ∈ B[xBar; τ]`, `0 < ⨅ k, c k`, and
`0 < liminf lam ≤ limsup lam < 2`. -/
theorem inexactGPPA_strong_converges {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {c lam η : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_inf : 0 < ⨅ k, c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    {e x : ℕ → H}
    (hx_step : ∀ k,
      x (k + 1) = (1 - lam k) • x k + lam k • MonotoneOperator.resolvent A (c k) (x k) +
        η k • e k)
    {xBar : H} (hxBar : xBar ∈ MonotoneOperator.zeroSet A) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hSub : ∀ u ∈ Metric.closedBall xBar δ, (A u).Nonempty →
      Metric.infDist u (SetValuedMap.inv A 0) ≤ κ * Metric.infDist 0 (A u))
    {τ : ℝ} (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτδ : τ + ∑' k, η k * ‖e k‖ ≤ δ) (hx0 : x 0 ∈ Metric.closedBall xBar τ)
    (hlam_inf : 0 < Filter.liminf lam atTop) (hlam_sup : Filter.limsup lam atTop < 2) :
    ∃ xHat ∈ MonotoneOperator.zeroSet A, Tendsto x atTop (𝓝 xHat) := by
  let T : ℕ → H → H := fun k ↦ MonotoneOperator.resolvent A (c k)
  let α : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k) := fun k ↦
    isAveragedOn_half_resolvent hA (hc k)
  have hlam' : ∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k) := fun k ↦ by
    have := hlam k; simp only [α, one_div_div, div_one]; exact ⟨this.1.le, this.2.le⟩
  have hC_eq : (⋂ k : ℕ, Function.fixedPoints (T k)) = MonotoneOperator.zeroSet A := by
    have hfix : ∀ k, Function.fixedPoints (T k) = MonotoneOperator.zeroSet A := fun k ↦
      hA.fixedPoints_resolvent (hc k)
    simp_rw [hfix, Set.iInter_const]
  have he_nn : ∀ k, 0 ≤ η k * ‖e k‖ := fun k ↦ mul_nonneg (hη k) (norm_nonneg _)
  have hx_ball : ∀ i : ℕ, x i ∈ Metric.closedBall xBar δ := fun i ↦ by
    cases i with
    | zero =>
      have htsum_nn : (0 : ℝ) ≤ ∑' k, η k * ‖e k‖ := tsum_nonneg he_nn
      exact Metric.closedBall_subset_closedBall (by linarith) hx0
    | succ i =>
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hle := inexactKM_norm_sub_le hT hlam' hη hx_step (hC_eq ▸ hxBar) i
      have hx0_norm : ‖x 0 - xBar‖ ≤ τ := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hx0
      have hsum_le : ∑ j ∈ Finset.range (i + 1), η j * ‖e j‖ ≤ ∑' j, η j * ‖e j‖ :=
        he_sum.sum_le_tsum (Finset.range (i + 1)) fun j _ ↦ he_nn j
      linarith
  let G : ℕ → H → H := fun k ↦ krasnoselskiiAvg (lam k) (T k)
  have hG_lip : ∀ k, LipschitzWith 1 (G k) := fun k ↦ by
    have hTk := hT k
    have hlamk : lam k ∈ Set.Ioc (0 : ℝ) (1 / (1 / 2 : ℝ)) := by
      have := hlam k; simp only [one_div_div, div_one]; exact ⟨this.1, this.2.le⟩
    have havg := (Optimization.isAveragedOn_krasnoselskiiAvg_iff ⟨hTk.pos, hTk.le_one⟩ hlamk
      Set.univ (T k)).mp hTk
    exact LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [G, dist_eq_norm] using havg.isNonexpansiveOn (Set.mem_univ u) (Set.mem_univ v)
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
  have hξ_strong : ∀ i : ℕ, ∃ z ∈ MonotoneOperator.zeroSet A,
      Tendsto (fun k ↦ ξ k i) atTop (𝓝 z) := fun i ↦ by
    have hc_inf_i : 0 < ⨅ k, c (k + i) :=
      lt_of_lt_of_le hc_inf (le_ciInf fun k ↦
        ciInf_le ⟨0, Set.forall_mem_range.2 fun j ↦ (hc j).le⟩ (k + i))
    have hxi_step : ∀ k,
        ξ (k + 1) i = (1 - lam (k + i)) • ξ k i +
          lam (k + i) • MonotoneOperator.resolvent A (c (k + i)) (ξ k i) := fun k ↦ by
      rw [hξ_step k i]; dsimp only [G]; rw [krasnoselskiiAvg_apply]
    have hlam_inf_i : 0 < Filter.liminf (fun k ↦ lam (k + i)) atTop := by
      have hshift : Filter.liminf (fun k ↦ lam (k + i)) atTop = Filter.liminf lam atTop := by
        conv_rhs => rw [← Filter.map_add_atTop_eq_nat i]
        rfl
      rwa [hshift]
    have hlam_sup_i : Filter.limsup (fun k ↦ lam (k + i)) atTop < 2 := by
      have hshift : Filter.limsup (fun k ↦ lam (k + i)) atTop = Filter.limsup lam atTop := by
        conv_rhs => rw [← Filter.map_add_atTop_eq_nat i]
        rfl
      rwa [hshift]
    obtain ⟨_, _, xHat, hxHat_mem, _, _, _, hxHat_lim, -⟩ :=
      exactGPPA_linear_converges (x := fun k ↦ ξ k i) hA (fun k ↦ hc (k + i)) hc_inf_i
        (fun k ↦ hlam (k + i)) hxi_step hxBar hκ hδ hSub (hx_ball i) hlam_inf_i hlam_sup_i
    exact ⟨xHat, hxHat_mem, hxHat_lim⟩
  exact (approximateMethod_converges_in_closed hG_lip ξ herr_sum hx_G hξ0 hξ_step
    hA.isClosed_zeroSet).2 hξ_strong

end GPPAConvergence

end Papers.arxiv_2203_04527
