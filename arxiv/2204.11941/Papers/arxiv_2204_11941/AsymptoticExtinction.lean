module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam H Nguyen, Marek Kimmel, "Stochastic
   Models of Stem Cells and Their Descendants under Different Criticality Assumptions",
   arXiv:2204.11941, https://arxiv.org/abs/2204.11941v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11941.HypergeometricPGF
public import Papers.arxiv_2204_11941.Theorem2bAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Large-Time Supercritical $B$-Cell Extinction Asymptotics (Theorem 2(c))

Formalizes the large-time asymptotic extinction probability and exponential convergence rates from
Section 4.3 and the Supplement (`Proof of Theorem 2c`) of Nam H. Nguyen and Marek Kimmel,
*Stochastic Models of Stem Cells and Their Descendants under Different Criticality Assumptions*
(`arXiv:2204.11941`), in the supercritical $B$-cell regime ($0 < p < q$, $\alpha \ne 1$).

Using analyticity of Gauss's hypergeometric function ${}_2 F_1$ at $0$ as
$z_0(t) = p^2 e^{\lambda_B(p - q)t} \to 0$, the extinction probability $E(t) = F_A(0, 0, t)$
converges to `supercriticalBExtinctionLimit P` $\in [0, 1]$, with exponential convergence rate
$e^{\lambda_B(p - q)\theta_1 t}$ for $-1 < \theta_1 < 0$ and rate $e^{-\lambda_B(p - q)t}$ for
$\theta_1 < -1$. Coupling with `theorem1c_noncriticalB_pgf` and ODE uniqueness on $[0, \infty)$
(`satisfiesBackwardSystem_unique_of_Ici`) transfers the asymptotics directly to any solution of
`SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_11941.supercriticalBExtinctionProb`,
  `Papers.arxiv_2204_11941.supercriticalBExtinctionProb_def`: extinction probability
  $E(t) = F_A(0, 0, t)$ in the supercritical $B$-cell regime.
- `Papers.arxiv_2204_11941.supercriticalBExtinctionLimit`,
  `Papers.arxiv_2204_11941.supercriticalBExtinctionLimit_def`,
  `Papers.arxiv_2204_11941.supercriticalBExtinctionLimit_mem_Icc`: limiting extinction
  probability in $[0, 1]$.
- `Papers.arxiv_2204_11941.noncriticalBTheta1Real`,
  `Papers.arxiv_2204_11941.noncriticalBTheta1Real_def`: real-valued parameter
  $\theta_1 = \mu \sqrt{q^2 - 4\alpha(1 - \alpha)p^2} / q$.
- `Papers.arxiv_2204_11941.theorem2c_supercriticalB_extinction_prob`: convergence of $E(t)$ to
  `supercriticalBExtinctionLimit P`.
- `Papers.arxiv_2204_11941.theorem2c_supercriticalB_rate_gt_neg_one`,
  `Papers.arxiv_2204_11941.theorem2c_supercriticalB_rate_lt_neg_one`,
  `Papers.arxiv_2204_11941.theorem2c_supercriticalB_asymptotics`: exponential convergence rates
  for $-1 < \theta_1 < 0$ and $\theta_1 < -1$ and unified Theorem 2(c).
- `Papers.arxiv_2204_11941.theorem2c_supercriticalB_backward_asymptotics`: ODE-coupled
  Theorem 2(c) for any solution of `SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB`.

## Source correspondence

- `arxiv.tex`:
  - Section 4.3, Theorem 2(c) and Supplement (`Proof of Theorem 2c`):
    `supercriticalBExtinctionProb`, `supercriticalBExtinctionLimit`,
    `supercriticalBExtinctionLimit_mem_Icc`, `noncriticalBTheta1Real`,
    `theorem2c_supercriticalB_extinction_prob`, `theorem2c_supercriticalB_rate_gt_neg_one`,
    `theorem2c_supercriticalB_rate_lt_neg_one`, `theorem2c_supercriticalB_asymptotics`,
    `theorem2c_supercriticalB_backward_asymptotics`.

## Formalization Notes

- Supplement (`Proof of Theorem 2c`) writes $(1 + \theta_2^2)$ in $\kappa_0$, $p^2$ instead of
  $(p^2)^{-\theta_1}$ for $-1 < \theta_1 < 0$, and $e^{-\lambda_B(p - q)\theta_1 t}$ instead of
  $e^{\lambda_B(p - q)t}$ (omitting the $-\mu\alpha(1 - \alpha)(q^2 - p^2)/q^4$ term) for
  $\theta_1 < -1$; `theorem2c_supercriticalB_rate_gt_neg_one` and
  `theorem2c_supercriticalB_rate_lt_neg_one` prove the exact formulas, and concrete counterexamples
  are separated into `SourceErrata.lean`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_11941

/-! ### 1. Super-critical $B$-cell extinction probability and limit ($0 < p < q$) -/

/-- Extinction probability $E(t) = F_A(0, 0, t)$ by time $t$ in the supercritical $B$-cell regime
($p < q$, Theorem 2(c)). -/
@[nolint defsWithUnderscore]
def supercriticalBExtinctionProb (P : StemCellParams) (t : ℝ) : ℂ :=
  noncriticalBFA P 0 0 t

/-- Definitional unfolding of `supercriticalBExtinctionProb`. -/
theorem supercriticalBExtinctionProb_def (P : StemCellParams) (t : ℝ) :
    supercriticalBExtinctionProb P t = noncriticalBFA P 0 0 t := by rfl

/-- Limiting large-time extinction probability
$\frac{1}{2(1 - \alpha)^2}\bigl(1 - \frac{2\alpha(1 - \alpha)p^2}{q^2} -
\frac{\sqrt{q^2 - 4\alpha(1 - \alpha)p^2}}{q}\bigr)$ in Theorem 2(c). -/
@[nolint defsWithUnderscore]
def supercriticalBExtinctionLimit (P : StemCellParams) : ℝ :=
  (1 / (2 * (1 - P.alpha) ^ 2)) *
    (1 - 2 * P.alpha * (1 - P.alpha) * P.p ^ 2 / P.q ^ 2 -
      Real.sqrt (P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2) / P.q)

/-- Definitional unfolding of `supercriticalBExtinctionLimit`. -/
theorem supercriticalBExtinctionLimit_def (P : StemCellParams) :
    supercriticalBExtinctionLimit P =
      (1 / (2 * (1 - P.alpha) ^ 2)) *
        (1 - 2 * P.alpha * (1 - P.alpha) * P.p ^ 2 / P.q ^ 2 -
          Real.sqrt (P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2) / P.q) := by rfl

/-- Real-valued parameter $\theta_1 = \mu \sqrt{q^2 - 4\alpha(1 - \alpha)p^2} / q$ in the
supercritical $B$-cell regime ($p < q$). -/
@[nolint defsWithUnderscore]
def noncriticalBTheta1Real (P : StemCellParams) : ℝ :=
  noncriticalBMu P * Real.sqrt (P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2) / P.q

/-- Definitional unfolding of `noncriticalBTheta1Real`. -/
theorem noncriticalBTheta1Real_def (P : StemCellParams) :
    noncriticalBTheta1Real P =
      noncriticalBMu P * Real.sqrt (P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2) / P.q := by rfl

private def z0Real (P : StemCellParams) (t : ℝ) : ℝ :=
  P.p ^ 2 * Real.exp (P.lamB * (P.p - P.q) * t)

private lemma z0Real_pos {P : StemCellParams} (hp : 0 < P.p) (t : ℝ) : 0 < z0Real P t :=
  mul_pos (sq_pos_of_pos hp) (Real.exp_pos _)

private lemma noncriticalBZ_zero_eq_z0Real (P : StemCellParams) (t : ℝ) :
    noncriticalBZ P 0 t = (z0Real P t : ℂ) := by
  rw [noncriticalBZ_def, noncriticalBP_def]
  dsimp only [z0Real]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
  push_cast; simp

private lemma tendsto_z0Real_zero {P : StemCellParams} (h : P.IsSupercriticalB) :
    Tendsto (z0Real P) atTop (𝓝 0) := by
  have hr : P.lamB * (P.p - P.q) < 0 :=
    mul_neg_of_pos_of_neg P.lamB_pos h.p_sub_q_neg
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (P.lamB * (P.p - P.q) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)
  have hmul := hexp.const_mul (P.p ^ 2)
  rw [mul_zero] at hmul
  exact hmul.congr fun _ ↦ rfl

private lemma z0Real_cpow_eq {P : StemCellParams} (hp : 0 < P.p) (t : ℝ) (s : ℂ) :
    (z0Real P t : ℂ) ^ s =
      ((P.p ^ 2 : ℝ) : ℂ) ^ s * Complex.exp ((P.lamB * (P.p - P.q) : ℝ) * (t : ℂ) * s) := by
  have hp2 : 0 < P.p ^ 2 := sq_pos_of_pos hp
  have he : 0 < Real.exp (P.lamB * (P.p - P.q) * t) := Real.exp_pos _
  have hz : 0 < z0Real P t := mul_pos hp2 he
  have hzC : (z0Real P t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hp2C : ((P.p ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp2.ne'
  rw [Complex.cpow_def_of_ne_zero hzC, Complex.cpow_def_of_ne_zero hp2C, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log hz.le, ← Complex.ofReal_log hp2.le]
  dsimp only [z0Real]
  rw [Real.log_mul hp2.ne' he.ne', Real.log_exp]
  push_cast; ring

private lemma supercriticalB_disc_pos {P : StemCellParams} (h : P.IsSupercriticalB) :
    0 < P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2 := by
  have hq : 0 < P.q := h.q_pos
  have hpq : P.p < P.q := h
  have hα0 : 0 ≤ P.alpha := P.alpha_nonneg
  have hα1 : 0 ≤ 1 - P.alpha := sub_nonneg.mpr P.alpha_le_one
  have h4α : 4 * P.alpha * (1 - P.alpha) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * P.alpha)]
  have hp2 : 0 ≤ P.p ^ 2 := sq_nonneg P.p
  have hpq2 : P.p ^ 2 < P.q ^ 2 := by nlinarith [P.p_nonneg]
  nlinarith

/-- In the supercritical $B$-cell regime ($p < q$, $\alpha \ne 1$), the limiting extinction
probability `supercriticalBExtinctionLimit P` lies in $[0, 1]$ (Supplement, Proof of Theorem 2c). -/
theorem supercriticalBExtinctionLimit_mem_Icc {P : StemCellParams} (h : P.IsSupercriticalB)
    (hα_one : P.alpha ≠ 1) :
    supercriticalBExtinctionLimit P ∈ Icc (0 : ℝ) 1 := by
  have hq : 0 < P.q := h.q_pos
  have hpq : P.p < P.q := h
  have hα0 : 0 ≤ P.alpha := P.alpha_nonneg
  have hα1 : 0 < 1 - P.alpha := sub_pos.mpr (lt_of_le_of_ne P.alpha_le_one hα_one)
  have hΔ : 0 ≤ P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2 :=
    (supercriticalB_disc_pos h).le
  set Δ : ℝ := P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2
  have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  have hsqrt_nonneg : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
  have hden_pos : 0 < 2 * (1 - P.alpha) ^ 2 := by positivity
  rw [mem_Icc, supercriticalBExtinctionLimit_def]
  refine ⟨mul_nonneg (one_div_nonneg.mpr hden_pos.le) ?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hq]
    have h1 : (1 - 2 * P.alpha * (1 - P.alpha) * P.p ^ 2 / P.q ^ 2) * P.q =
        (P.q ^ 2 - 2 * P.alpha * (1 - P.alpha) * P.p ^ 2) / P.q := by
      field_simp [hq.ne']
    rw [h1, le_div_iff₀ hq]
    have h_amgm : 2 * P.q * Real.sqrt Δ ≤ P.q ^ 2 + Δ := by
      nlinarith [sq_nonneg (P.q - Real.sqrt Δ)]
    dsimp only [Δ] at h_amgm
    linarith
  · rw [one_div, inv_mul_le_iff₀ hden_pos, mul_one, sub_le_iff_le_add]
    have h_lhs : 1 - 2 * P.alpha * (1 - P.alpha) * P.p ^ 2 / P.q ^ 2 =
        (P.q ^ 2 - 2 * P.alpha * (1 - P.alpha) * P.p ^ 2) / P.q ^ 2 := by
      field_simp [hq.ne']
    set B : ℝ := (2 * P.alpha - 1) * P.q ^ 2 + 2 * P.alpha * (1 - P.alpha) * (P.q ^ 2 - P.p ^ 2)
    have h_diff : P.q ^ 2 - 2 * P.alpha * (1 - P.alpha) * P.p ^ 2 -
        2 * (1 - P.alpha) ^ 2 * P.q ^ 2 = B := by
      dsimp only [B]; ring
    have h_rhs :
        Real.sqrt (P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2) / P.q * P.q ^ 2 =
        Real.sqrt Δ * P.q := by
      dsimp only [Δ]; field_simp [hq.ne']
    rw [h_lhs, div_le_iff₀ (sq_pos_of_pos hq), add_mul, ← sub_le_iff_le_add', h_diff, h_rhs]
    rcases le_or_gt B 0 with hB | hB
    · exact hB.trans (by positivity)
    · have hB_sq : B ^ 2 ≤ (Real.sqrt Δ * P.q) ^ 2 := by
        have hpq2 : 0 ≤ P.q ^ 2 - P.p ^ 2 := by nlinarith [P.p_nonneg]
        have h_id : (Real.sqrt Δ * P.q) ^ 2 - B ^ 2 =
            4 * P.alpha * (1 - P.alpha) ^ 2 * (P.q ^ 2 - P.p ^ 2) *
              (P.q ^ 2 * (2 - P.alpha) + P.alpha * P.p ^ 2) := by
          rw [mul_pow, hsqΔ]; dsimp only [B, Δ]; ring
        have h_nonneg : 0 ≤ 4 * P.alpha * (1 - P.alpha) ^ 2 * (P.q ^ 2 - P.p ^ 2) *
            (P.q ^ 2 * (2 - P.alpha) + P.alpha * P.p ^ 2) := by
          have : 0 ≤ 2 - P.alpha := by linarith [P.alpha_le_one]
          positivity
        linarith
      nlinarith [mul_nonneg hsqrt_nonneg hq.le]

/-! ### 2. Asymptotic expansion and Theorem 2(c) convergence rates -/

private lemma noncriticalBTheta1_eq_ofReal {P : StemCellParams} (h : P.IsSupercriticalB) :
    noncriticalBTheta1 P = (noncriticalBTheta1Real P : ℂ) := by
  have hΔ : 0 ≤ P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2 :=
    (supercriticalB_disc_pos h).le
  have hsqrt :
      (((P.q : ℂ) ^ 2 - 4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (P.p : ℂ) ^ 2) ^
        ((1 : ℂ) / 2)) =
      ((Real.sqrt (P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2) : ℝ) : ℂ) := by
    have hcast :
        ((P.q : ℂ) ^ 2 - 4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (P.p : ℂ) ^ 2) =
        ((P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hhalf : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast, hhalf, ← Complex.ofReal_cpow hΔ, Real.sqrt_eq_rpow]
  rw [noncriticalBTheta1_def, noncriticalBTheta1Real_def, hsqrt]; push_cast; ring

private lemma noncriticalBTheta1Real_neg {P : StemCellParams} (h : P.IsSupercriticalB) :
    noncriticalBTheta1Real P < 0 := by
  have hμ : noncriticalBMu P < 0 := by
    rw [noncriticalBMu_def]
    exact div_neg_of_pos_of_neg P.lamA_pos (mul_neg_of_pos_of_neg P.lamB_pos h.p_sub_q_neg)
  have hs : 0 < Real.sqrt (P.q ^ 2 - 4 * P.alpha * (1 - P.alpha) * P.p ^ 2) :=
    Real.sqrt_pos.mpr (supercriticalB_disc_pos h)
  rw [noncriticalBTheta1Real_def]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hμ hs) h.q_pos

private lemma tendsto_hg_at_z0 {P : StemCellParams} (h : P.IsSupercriticalB) (a b c : ℂ) :
    Tendsto (fun t : ℝ ↦ ordinaryHypergeometric a b c (noncriticalBZ P 0 t / (P.q : ℂ) ^ 2))
      atTop (𝓝 1) := by
  have hz : Tendsto (fun t : ℝ ↦ noncriticalBZ P 0 t / (P.q : ℂ) ^ 2) atTop (𝓝 0) := by
    have h0 := (tendsto_z0Real_zero h).ofReal.div_const ((P.q : ℂ) ^ 2)
    rw [Complex.ofReal_zero, zero_div] at h0
    exact h0.congr fun t ↦ by rw [noncriticalBZ_zero_eq_z0Real]
  have hcont : ContinuousAt (ordinaryHypergeometric a b c : ℂ → ℂ) 0 :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c 0
      (Metric.mem_ball_self zero_lt_one)).continuousAt
  rw [← ordinaryHypergeometric_zero a b c]
  exact hcont.tendsto.comp hz

private lemma tendsto_supercriticalB_components {P : StemCellParams}
    (h : P.IsSupercriticalB) (hp : 0 < P.p) :
    Tendsto (fun t : ℝ ↦ (z0Real P t : ℂ)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ noncriticalBF0Plus P (z0Real P t : ℂ)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ noncriticalBF0Minus P (z0Real P t : ℂ)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ noncriticalBF1Plus P (z0Real P t : ℂ)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ noncriticalBF1Minus P (z0Real P t : ℂ)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦
          noncriticalBF0Plus P (z0Real P t : ℂ) +
            noncriticalBConstC P 0 0 * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P) *
              noncriticalBF0Minus P (z0Real P t : ℂ))
        atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (z0Real P t : ℂ) - (P.q : ℂ) ^ 2) atTop (𝓝 (-((P.q : ℂ) ^ 2))) := by
  have hz_lim : Tendsto (z0Real P) atTop (𝓝 0) := tendsto_z0Real_zero h
  have hzC_lim : Tendsto (fun t : ℝ ↦ (z0Real P t : ℂ)) atTop (𝓝 0) := hz_lim.ofReal
  have hθ1_neg : noncriticalBTheta1Real P < 0 := noncriticalBTheta1Real_neg h
  have hzm_lim : Tendsto (fun t : ℝ ↦ (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hpow : Tendsto (fun t : ℝ ↦ (z0Real P t) ^ (-noncriticalBTheta1Real P)) atTop (𝓝 0) := by
      have hcont :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ -noncriticalBTheta1Real P)).tendsto 0
      rw [Real.zero_rpow (by linarith : -noncriticalBTheta1Real P ≠ 0)] at hcont
      exact hcont.comp hz_lim
    refine hpow.congr fun t ↦ ?_
    rw [noncriticalBTheta1_eq_ofReal h, Complex.norm_cpow_eq_rpow_re_of_pos (z0Real_pos hp t)]
    simp
  have hF0p : Tendsto (fun t : ℝ ↦ noncriticalBF0Plus P (z0Real P t : ℂ)) atTop (𝓝 1) := by
    rw [funext fun t ↦ noncriticalBF0Plus_def P (z0Real P t : ℂ)]
    exact (tendsto_hg_at_z0 h _ _ _).congr fun t ↦ by rw [noncriticalBZ_zero_eq_z0Real]
  have hF0m : Tendsto (fun t : ℝ ↦ noncriticalBF0Minus P (z0Real P t : ℂ)) atTop (𝓝 1) := by
    rw [funext fun t ↦ noncriticalBF0Minus_def P (z0Real P t : ℂ)]
    exact (tendsto_hg_at_z0 h _ _ _).congr fun t ↦ by rw [noncriticalBZ_zero_eq_z0Real]
  have hF1p : Tendsto (fun t : ℝ ↦ noncriticalBF1Plus P (z0Real P t : ℂ)) atTop (𝓝 1) := by
    rw [funext fun t ↦ noncriticalBF1Plus_def P (z0Real P t : ℂ)]
    exact (tendsto_hg_at_z0 h _ _ _).congr fun t ↦ by rw [noncriticalBZ_zero_eq_z0Real]
  have hF1m : Tendsto (fun t : ℝ ↦ noncriticalBF1Minus P (z0Real P t : ℂ)) atTop (𝓝 1) := by
    rw [funext fun t ↦ noncriticalBF1Minus_def P (z0Real P t : ℂ)]
    exact (tendsto_hg_at_z0 h _ _ _).congr fun t ↦ by rw [noncriticalBZ_zero_eq_z0Real]
  have hD_lim : Tendsto (fun t : ℝ ↦
      noncriticalBF0Plus P (z0Real P t : ℂ) +
        noncriticalBConstC P 0 0 * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P) *
          noncriticalBF0Minus P (z0Real P t : ℂ))
      atTop (𝓝 1) := by
    simpa using hF0p.add ((hzm_lim.const_mul (noncriticalBConstC P 0 0)).mul hF0m)
  have hzq_lim : Tendsto (fun t : ℝ ↦ (z0Real P t : ℂ) - (P.q : ℂ) ^ 2) atTop
      (𝓝 (-((P.q : ℂ) ^ 2))) := by
    simpa using hzC_lim.sub_const ((P.q : ℂ) ^ 2)
  exact ⟨hzC_lim, hzm_lim, hF0p, hF0m, hF1p, hF1m, hD_lim, hzq_lim⟩

private lemma supercriticalBExtinctionProb_sub_limit {P : StemCellParams}
    (h : P.IsSupercriticalB) (hp : 0 < P.p) (hα_one : P.alpha ≠ 1) (t : ℝ)
    (hzq : (z0Real P t : ℂ) - (P.q : ℂ) ^ 2 ≠ 0)
    (hD : noncriticalBF0Plus P (z0Real P t : ℂ) +
      noncriticalBConstC P 0 0 * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P) *
        noncriticalBF0Minus P (z0Real P t : ℂ) ≠ 0) :
    let θ₁ := noncriticalBTheta1 P
    let θ₂ := noncriticalBTheta2 P
    let θ₃ := noncriticalBTheta3 P
    let C₀ := noncriticalBConstC P 0 0
    let z := (z0Real P t : ℂ)
    let cPlus := ((1 + θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * (P.q : ℂ) ^ 2 * (1 + θ₁))
    let cMinus := ((1 - θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * (P.q : ℂ) ^ 2 * (1 - θ₁))
    let D := noncriticalBF0Plus P z + C₀ * z ^ (-θ₁) * noncriticalBF0Minus P z
    supercriticalBExtinctionProb P t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ) =
      (-1 / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
        ((-C₀ * θ₁ * z ^ (-θ₁) * noncriticalBF0Minus P z +
            cPlus * z * noncriticalBF1Plus P z +
            C₀ * cMinus * z * z ^ (-θ₁) * noncriticalBF1Minus P z) / D +
          z * ((1 + θ₂) / (2 * (z - (P.q : ℂ) ^ 2))) +
          z * ((noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) / ((P.q : ℂ) ^ 2 * (z - (P.q : ℂ) ^ 2)))) := by
  intro θ₁ θ₂ θ₃ C₀ z cPlus cMinus D
  have hq : (P.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.q_pos.ne'
  have hq2 : (P.q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hz_pos : 0 < z0Real P t := z0Real_pos hp t
  have hz0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
  have h1α : 1 - (P.alpha : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h0 ↦ hα_one (Complex.ofReal_injective h0.symm)
  have hμ : (noncriticalBMu P : ℂ) ≠ 0 := by
    rw [noncriticalBMu_def]
    exact Complex.ofReal_ne_zero.mpr
      (div_ne_zero P.lamA_pos.ne' (mul_ne_zero P.lamB_pos.ne' h.p_sub_q_neg.ne))
  have hp_pos : z ^ ((1 + θ₁) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hpow1 : z ^ (-(1 - θ₁) / 2) = z ^ ((1 + θ₁) / 2) * z⁻¹ := by
    rw [show -(1 - θ₁) / 2 = (1 + θ₁) / 2 - 1 by ring, Complex.cpow_sub _ _ hz0,
      Complex.cpow_one, div_eq_mul_inv]
  have hpow2 : z ^ (-(1 + θ₁) / 2) = z ^ ((1 + θ₁) / 2) * z ^ (-θ₁) * z⁻¹ := by
    rw [show -(1 + θ₁) / 2 = (1 + θ₁) / 2 + (-θ₁) - 1 by ring, Complex.cpow_sub _ _ hz0,
      Complex.cpow_add _ _ hz0, Complex.cpow_one, div_eq_mul_inv]
  have hpow3 : z ^ ((1 - θ₁) / 2) = z ^ ((1 + θ₁) / 2) * z ^ (-θ₁) := by
    rw [show (1 - θ₁) / 2 = (1 + θ₁) / 2 + (-θ₁) by ring, Complex.cpow_add _ _ hz0]
  have hlim_eq :
      ((supercriticalBExtinctionLimit P : ℝ) : ℂ) =
      (-1 / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
        (θ₁ / 2 +
          (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            (P.p : ℂ) ^ 2 / (P.q : ℂ) ^ 2 -
          (noncriticalBMu P : ℂ) / 2) := by
    dsimp only [θ₁]
    rw [noncriticalBTheta1_eq_ofReal h, supercriticalBExtinctionLimit_def,
      noncriticalBTheta1Real_def]
    push_cast; field_simp [hμ, h1α, hq, hq2]; ring
  rw [supercriticalBExtinctionProb_def, noncriticalBFA_def, noncriticalBFAOfConst_def,
    noncriticalBZ_zero_eq_z0Real, hlim_eq]
  change (-z / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
    (((1 + θ₁) / 2 * z ^ (-(1 - θ₁) / 2) * noncriticalBF0Plus P z +
        cPlus * z ^ ((1 + θ₁) / 2) * noncriticalBF1Plus P z +
      C₀ * ((1 - θ₁) / 2 * z ^ (-(1 + θ₁) / 2) * noncriticalBF0Minus P z +
        cMinus * z ^ ((1 - θ₁) / 2) * noncriticalBF1Minus P z)) /
      (z ^ ((1 + θ₁) / 2) * noncriticalBF0Plus P z +
        C₀ * z ^ ((1 - θ₁) / 2) * noncriticalBF0Minus P z) +
      (1 + θ₂) / (2 * (z - (P.q : ℂ) ^ 2)) -
      (1 / z - ((noncriticalBMu P : ℂ) / z) *
        (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
          ((z - (P.p : ℂ) ^ 2) / (z - (P.q : ℂ) ^ 2)) - 1)) / 2) - _ = _
  rw [hpow1, hpow2, hpow3]
  dsimp only [D] at hD ⊢
  generalize noncriticalBF0Plus P z = F0p at hD ⊢
  generalize noncriticalBF0Minus P z = F0m at hD ⊢
  generalize noncriticalBF1Plus P z = F1p
  generalize noncriticalBF1Minus P z = F1m
  generalize z ^ ((1 + θ₁) / 2) = zp at hp_pos
  generalize z ^ (-θ₁) = zm at hD ⊢
  generalize (noncriticalBMu P : ℂ) = μ at hμ ⊢
  generalize (P.alpha : ℂ) = α at h1α ⊢
  generalize (P.p : ℂ) = p
  generalize (P.q : ℂ) = q at hq hq2 hzq ⊢
  change z - q ^ 2 ≠ 0 at hzq
  change F0p + C₀ * zm * F0m ≠ 0 at hD
  clear_value z
  field_simp [hz0, hzq, hq2, h1α, hμ, hp_pos, hD]; ring

private lemma tendsto_scaled_supercriticalB_sub_limit {P : StemCellParams}
    (h : P.IsSupercriticalB) (hp : 0 < P.p) (hα_one : P.alpha ≠ 1)
    {r : ℝ} {L_zm L_z : ℂ}
    (hzm : Tendsto (fun t : ℝ ↦ (Real.exp (r * t) : ℂ) * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P))
      atTop (𝓝 L_zm))
    (hz : Tendsto (fun t : ℝ ↦ (Real.exp (r * t) : ℂ) * (z0Real P t : ℂ)) atTop (𝓝 L_z))
    (hprod : Tendsto (fun t : ℝ ↦
        (Real.exp (r * t) : ℂ) * (z0Real P t : ℂ) * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P))
      atTop (𝓝 0)) :
    let θ₁ := noncriticalBTheta1 P
    let θ₂ := noncriticalBTheta2 P
    let θ₃ := noncriticalBTheta3 P
    let C₀ := noncriticalBConstC P 0 0
    let cPlus := ((1 + θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * (P.q : ℂ) ^ 2 * (1 + θ₁))
    let cPre := -1 / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)
    Tendsto (fun t : ℝ ↦
        (Real.exp (r * t) : ℂ) *
          (supercriticalBExtinctionProb P t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ)))
      atTop
      (𝓝 (cPre *
        (-C₀ * θ₁ * L_zm +
          L_z * (cPlus - (1 + θ₂) / (2 * (P.q : ℂ) ^ 2) -
            (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
              ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) / (P.q : ℂ) ^ 4)))) := by
  intro θ₁ θ₂ θ₃ C₀ cPlus cPre
  obtain ⟨_, _, _, hF0m, hF1p, hF1m, hD_lim, hzq_lim⟩ :=
    tendsto_supercriticalB_components h hp
  let cMinus := ((1 - θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * (P.q : ℂ) ^ 2 * (1 - θ₁))
  have hq : (P.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.q_pos.ne'
  have hq2 : (P.q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hnum_lim : Tendsto (fun t : ℝ ↦
      (Real.exp (r * t) : ℂ) *
        (-C₀ * θ₁ * (z0Real P t : ℂ) ^ (-θ₁) * noncriticalBF0Minus P (z0Real P t : ℂ) +
          cPlus * (z0Real P t : ℂ) * noncriticalBF1Plus P (z0Real P t : ℂ) +
          C₀ * cMinus * (z0Real P t : ℂ) * (z0Real P t : ℂ) ^ (-θ₁) *
            noncriticalBF1Minus P (z0Real P t : ℂ)))
      atTop (𝓝 (-C₀ * θ₁ * L_zm + cPlus * L_z)) := by
    have h1 := ((hzm.const_mul (-C₀ * θ₁)).mul hF0m)
    have h2 := ((hz.const_mul cPlus).mul hF1p)
    have h3 := ((hprod.const_mul (C₀ * cMinus)).mul hF1m)
    have hlim := (h1.add h2).add h3
    simp only [mul_one, mul_zero, add_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    set E := (Real.exp (r * t) : ℂ)
    ring
  have hbr_lim : Tendsto (fun t : ℝ ↦
      (Real.exp (r * t) : ℂ) *
        ((-C₀ * θ₁ * (z0Real P t : ℂ) ^ (-θ₁) * noncriticalBF0Minus P (z0Real P t : ℂ) +
            cPlus * (z0Real P t : ℂ) * noncriticalBF1Plus P (z0Real P t : ℂ) +
            C₀ * cMinus * (z0Real P t : ℂ) * (z0Real P t : ℂ) ^ (-θ₁) *
              noncriticalBF1Minus P (z0Real P t : ℂ)) /
          (noncriticalBF0Plus P (z0Real P t : ℂ) +
            C₀ * (z0Real P t : ℂ) ^ (-θ₁) * noncriticalBF0Minus P (z0Real P t : ℂ)) +
          (z0Real P t : ℂ) * ((1 + θ₂) / (2 * ((z0Real P t : ℂ) - (P.q : ℂ) ^ 2))) +
          (z0Real P t : ℂ) * ((noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) /
            ((P.q : ℂ) ^ 2 * ((z0Real P t : ℂ) - (P.q : ℂ) ^ 2)))))
      atTop
      (𝓝 (-C₀ * θ₁ * L_zm +
        L_z * (cPlus - (1 + θ₂) / (2 * (P.q : ℂ) ^ 2) -
          (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) / (P.q : ℂ) ^ 4))) := by
    have h1 := hnum_lim.div hD_lim one_ne_zero
    have h2 := hz.mul ((tendsto_const_nhds (x := 1 + θ₂)).div (hzq_lim.const_mul 2)
      (mul_ne_zero two_ne_zero (neg_ne_zero.mpr hq2)))
    have h3 := hz.mul ((tendsto_const_nhds
        (x := (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
          ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2))).div
      (hzq_lim.const_mul ((P.q : ℂ) ^ 2))
      (mul_ne_zero hq2 (neg_ne_zero.mpr hq2)))
    have hlim := (h1.add h2).add h3
    have hlim_val :
        (-C₀ * θ₁ * L_zm + cPlus * L_z) / 1 +
          L_z * ((1 + θ₂) / (2 * -((P.q : ℂ) ^ 2))) +
          L_z * ((noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) / ((P.q : ℂ) ^ 2 * -((P.q : ℂ) ^ 2))) =
        -C₀ * θ₁ * L_zm +
          L_z * (cPlus - (1 + θ₂) / (2 * (P.q : ℂ) ^ 2) -
            (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
              ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) / (P.q : ℂ) ^ 4) := by
      field_simp [hq, hq2]; ring
    rw [hlim_val] at hlim
    refine hlim.congr fun t ↦ ?_
    simp only [Pi.div_apply]
    set E := (Real.exp (r * t) : ℂ)
    ring
  have hlim := hbr_lim.const_mul cPre
  refine hlim.congr' ?_
  filter_upwards [hzq_lim.eventually_ne (neg_ne_zero.mpr hq2),
    hD_lim.eventually_ne one_ne_zero] with t hzq hD
  rw [supercriticalBExtinctionProb_sub_limit h hp hα_one t hzq hD]
  dsimp only [cPre, C₀, θ₁, θ₂, θ₃, cPlus, cMinus]; ring

/-- **Theorem 2(c) (Supercritical $B$-cell extinction probability)**: When $0 < p < q$ and
$\alpha \ne 1$, the extinction probability $E(t) = F_A(0, 0, t)$ converges to
`supercriticalBExtinctionLimit P`. -/
theorem theorem2c_supercriticalB_extinction_prob {P : StemCellParams} (h : P.IsSupercriticalB)
    (hp : 0 < P.p) (hα_one : P.alpha ≠ 1) :
    Tendsto (supercriticalBExtinctionProb P) atTop
      (𝓝 ((supercriticalBExtinctionLimit P : ℝ) : ℂ)) := by
  obtain ⟨hzC_lim, hzm_lim, _, _, _, _, _, _⟩ := tendsto_supercriticalB_components h hp
  have hzm0 : Tendsto (fun t : ℝ ↦
      (Real.exp (0 * t) : ℂ) * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P)) atTop (𝓝 0) := by
    simpa using hzm_lim
  have hz0 : Tendsto (fun t : ℝ ↦ (Real.exp (0 * t) : ℂ) * (z0Real P t : ℂ)) atTop (𝓝 0) := by
    simpa using hzC_lim
  have hprod0 : Tendsto (fun t : ℝ ↦
      (Real.exp (0 * t) : ℂ) * (z0Real P t : ℂ) * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P))
      atTop (𝓝 0) := by
    simpa using hzC_lim.mul hzm_lim
  have hdiff := tendsto_scaled_supercriticalB_sub_limit h hp hα_one hzm0 hz0 hprod0
  simp only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, mul_zero, zero_add] at hdiff
  simpa using hdiff.add_const ((supercriticalBExtinctionLimit P : ℝ) : ℂ)

/-- **Theorem 2(c) (Supercritical $B$-cell convergence rate, $-1 < \theta_1 < 0$)**: When
$0 < p < q$, $\alpha \ne 1$, and $-1 < \theta_1$, $E(t) - E(\infty)$ decays at rate
$e^{\lambda_B(p - q)\theta_1 t}$ with prefactor
$C_0 \theta_1 (p^2)^{-\theta_1} / (\mu (1 - \alpha)^2)$. -/
theorem theorem2c_supercriticalB_rate_gt_neg_one {P : StemCellParams} (h : P.IsSupercriticalB)
    (hp : 0 < P.p) (hα_one : P.alpha ≠ 1) (hθ1 : -1 < noncriticalBTheta1Real P) :
    Tendsto (fun t : ℝ ↦
        (Real.exp (P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t) : ℂ) *
          (supercriticalBExtinctionProb P t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ)))
      atTop
      (𝓝 (noncriticalBConstC P 0 0 * (noncriticalBTheta1Real P : ℂ) *
        ((P.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P : ℂ)) /
        ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2))) := by
  have hr : P.lamB * (P.p - P.q) < 0 := mul_neg_of_pos_of_neg P.lamB_pos h.p_sub_q_neg
  obtain ⟨_, hzm_lim, _, _, _, _, _, _⟩ := tendsto_supercriticalB_components h hp
  have hexp_zm : ∀ t : ℝ,
      (Real.exp (P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t) : ℂ) *
        (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P) =
      ((P.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P : ℂ)) := by
    intro t
    rw [noncriticalBTheta1_eq_ofReal h, z0Real_cpow_eq hp t, Complex.ofReal_exp,
      mul_left_comm, ← Complex.exp_add]
    have h0 : ((P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t : ℝ) : ℂ) +
        (P.lamB * (P.p - P.q) : ℝ) * (t : ℂ) * -(noncriticalBTheta1Real P : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, mul_one]
  have hexp_z : Tendsto (fun t : ℝ ↦
      (Real.exp (P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t) : ℂ) *
        (z0Real P t : ℂ)) atTop (𝓝 0) := by
    have hr1 : P.lamB * (P.p - P.q) * (1 + noncriticalBTheta1Real P) < 0 :=
      mul_neg_of_neg_of_pos hr (by linarith)
    have hlim := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hr1)).const_mul (P.p ^ 2)).ofReal
    rw [mul_zero, Complex.ofReal_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    dsimp only [Function.comp_def, id_eq, z0Real]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp]
    rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hprod : Tendsto (fun t : ℝ ↦
      (Real.exp (P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t) : ℂ) *
        (z0Real P t : ℂ) * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P)) atTop (𝓝 0) := by
    simpa using hexp_z.mul hzm_lim
  have hlim := tendsto_scaled_supercriticalB_sub_limit h hp hα_one
    (tendsto_const_nhds.congr fun t ↦ (hexp_zm t).symm) hexp_z hprod
  dsimp only at hlim
  rw [zero_mul] at hlim
  have htarget :
      (-1 / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
        (-noncriticalBConstC P 0 0 * noncriticalBTheta1 P *
          ((P.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P : ℂ)) + 0) =
      noncriticalBConstC P 0 0 * (noncriticalBTheta1Real P : ℂ) *
        ((P.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P : ℂ)) /
        ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2) := by
    rw [noncriticalBTheta1_eq_ofReal h]; ring
  rwa [htarget] at hlim

/-- **Theorem 2(c) (Supercritical $B$-cell convergence rate, $\theta_1 < -1$)**: When
$0 < p < q$, $\alpha \ne 1$, and $\theta_1 < -1$, $E(t) - E(\infty)$ decays at rate
$e^{-\lambda_B(p - q)t}$ (equivalently $O(z_0(t))$). -/
theorem theorem2c_supercriticalB_rate_lt_neg_one {P : StemCellParams} (h : P.IsSupercriticalB)
    (hp : 0 < P.p) (hα_one : P.alpha ≠ 1) (hθ1 : noncriticalBTheta1Real P < -1) :
    Tendsto (fun t : ℝ ↦
        (Real.exp (-P.lamB * (P.p - P.q) * t) : ℂ) *
          (supercriticalBExtinctionProb P t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ)))
      atTop
      (𝓝 (-((P.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2) *
        (((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - noncriticalBTheta3 P ^ 2) /
            (4 * (P.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P)) -
          (1 + noncriticalBTheta2 P) / (2 * (P.q : ℂ) ^ 2) -
          (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) / (P.q : ℂ) ^ 4))) := by
  have hexp_z : ∀ t : ℝ,
      (Real.exp (-P.lamB * (P.p - P.q) * t) : ℂ) * (z0Real P t : ℂ) = ((P.p ^ 2 : ℝ) : ℂ) := by
    intro t
    dsimp only [z0Real]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← mul_left_comm,
      ← Complex.exp_add]
    have h0 : ((-P.lamB * (P.p - P.q) * t : ℝ) : ℂ) +
        ((P.lamB * (P.p - P.q) * t : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, mul_one]
  have hexp_zm : Tendsto (fun t : ℝ ↦
      (Real.exp (-P.lamB * (P.p - P.q) * t) : ℂ) * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P))
      atTop (𝓝 0) := by
    have hr : P.lamB * (P.p - P.q) < 0 := mul_neg_of_pos_of_neg P.lamB_pos h.p_sub_q_neg
    have hr1 : -P.lamB * (P.p - P.q) * (1 + noncriticalBTheta1Real P) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hlim := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hr1)).ofReal).const_mul
      (((P.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P : ℂ)))
    rw [Complex.ofReal_zero, mul_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    dsimp only [Function.comp_def, id_eq]
    rw [noncriticalBTheta1_eq_ofReal h, z0Real_cpow_eq hp t]
    simp only [Complex.ofReal_exp]
    rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hprod : Tendsto (fun t : ℝ ↦
      (Real.exp (-P.lamB * (P.p - P.q) * t) : ℂ) *
        (z0Real P t : ℂ) * (z0Real P t : ℂ) ^ (-noncriticalBTheta1 P)) atTop (𝓝 0) := by
    have hlim := ((tendsto_supercriticalB_components h hp).2.1).const_mul ((P.p ^ 2 : ℝ) : ℂ)
    rw [mul_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    rw [← hexp_z t]
  have hlim := tendsto_scaled_supercriticalB_sub_limit h hp hα_one
    hexp_zm (tendsto_const_nhds.congr fun t ↦ (hexp_z t).symm) hprod
  dsimp only at hlim
  rw [mul_zero, zero_add] at hlim
  convert hlim using 2
  ring

/-- **Theorem 2(c) (`arXiv:2204.11941`)**: Unified asymptotic extinction probability and
exponential convergence rate in the supercritical $B$-cell regime ($0 < p < q$, $\alpha \ne 1$,
$\theta_1 \ne -1$). -/
theorem theorem2c_supercriticalB_asymptotics {P : StemCellParams} (h : P.IsSupercriticalB)
    (hp : 0 < P.p) (hα_one : P.alpha ≠ 1) (hθ1 : noncriticalBTheta1Real P ≠ -1) :
    Tendsto (supercriticalBExtinctionProb P) atTop
        (𝓝 ((supercriticalBExtinctionLimit P : ℝ) : ℂ)) ∧
      ((-1 < noncriticalBTheta1Real P ∧
          Tendsto (fun t : ℝ ↦
              (Real.exp (P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t) : ℂ) *
                (supercriticalBExtinctionProb P t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ)))
            atTop
            (𝓝 (noncriticalBConstC P 0 0 * (noncriticalBTheta1Real P : ℂ) *
              ((P.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P : ℂ)) /
              ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)))) ∨
        (noncriticalBTheta1Real P < -1 ∧
          Tendsto (fun t : ℝ ↦
              (Real.exp (-P.lamB * (P.p - P.q) * t) : ℂ) *
                (supercriticalBExtinctionProb P t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ)))
            atTop
            (𝓝 (-((P.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2) *
              (((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - noncriticalBTheta3 P ^ 2) /
                  (4 * (P.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P)) -
                (1 + noncriticalBTheta2 P) / (2 * (P.q : ℂ) ^ 2) -
                (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
                  ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) / (P.q : ℂ) ^ 4))))) := by
  refine ⟨theorem2c_supercriticalB_extinction_prob h hp hα_one, ?_⟩
  rcases lt_or_gt_of_ne hθ1 with hlt | hgt
  · exact Or.inr ⟨hlt, theorem2c_supercriticalB_rate_lt_neg_one h hp hα_one hlt⟩
  · exact Or.inl ⟨hgt, theorem2c_supercriticalB_rate_gt_neg_one h hp hα_one hgt⟩

/-- **Theorem 2(c) (`arXiv:2204.11941`, ODE-coupled)**: For any solution `(FA, FB)` to the
backward Kolmogorov differential equation system `SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB` in
the supercritical $B$-cell regime ($0 < p < q$, $\alpha \ne 1$, $\theta_1 \ne -1$) satisfying the
non-degeneracy conditions of Theorem 1(c) at $x = 0$, $y = 0$ on $[0, \infty)$, the extinction
probability $E(t) = F_A(0, 0, t)$ converges to `supercriticalBExtinctionLimit P` with the exact
exponential rate $e^{\lambda_B(p - q)\theta_1 t}$ for $-1 < \theta_1 < 0$ and
$e^{-\lambda_B(p - q)t}$ for $\theta_1 < -1$. -/
theorem theorem2c_supercriticalB_backward_asymptotics {P : StemCellParams}
    (h : P.IsSupercriticalB) (hp : 0 < P.p) (hα_one : P.alpha ≠ 1)
    (hθ1 : noncriticalBTheta1Real P ≠ -1)
    (hc_plus : ∀ n : ℕ, 1 + noncriticalBTheta1 P + n ≠ 0)
    (hC_denom :
      ((1 - noncriticalBTheta1 P) / 2 * (noncriticalBP P 0) ^ (-(1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P 0) +
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 P)) *
          (noncriticalBP P 0) ^ ((1 - noncriticalBTheta1 P) / 2) *
          noncriticalBF1Minus P (noncriticalBP P 0)) -
      (noncriticalBP P 0) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P 0) * noncriticalBKappa P 0 0 ≠ 0)
    (hwronsk :
      (noncriticalBP P 0) ^ ((1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBP P 0) *
      ((1 - noncriticalBTheta1 P) / 2 * (noncriticalBP P 0) ^ (-(1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P 0) +
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 P)) *
          (noncriticalBP P 0) ^ ((1 - noncriticalBTheta1 P) / 2) *
          noncriticalBF1Minus P (noncriticalBP P 0)) -
      ((1 + noncriticalBTheta1 P) / 2 * (noncriticalBP P 0) ^ (-(1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBP P 0) +
        ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P)) *
          (noncriticalBP P 0) ^ ((1 + noncriticalBTheta1 P) / 2) *
          noncriticalBF1Plus P (noncriticalBP P 0)) *
      ((noncriticalBP P 0) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P 0)) ≠ 0)
    (hS_denom : ∀ t ∈ Ici (0 : ℝ),
      (noncriticalBZ P 0 t) ^ ((1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBZ P 0 t) +
      noncriticalBConstC P 0 0 * (noncriticalBZ P 0 t) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBZ P 0 t) ≠ 0)
    {FA FB : ℝ → ℂ} (hsys : SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB) :
    Tendsto FA atTop
        (𝓝 ((supercriticalBExtinctionLimit P : ℝ) : ℂ)) ∧
      ((-1 < noncriticalBTheta1Real P ∧
          Tendsto (fun t : ℝ ↦
              (Real.exp (P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t) : ℂ) *
                (FA t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ)))
            atTop
            (𝓝 (noncriticalBConstC P 0 0 * (noncriticalBTheta1Real P : ℂ) *
              ((P.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P : ℂ)) /
              ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)))) ∨
        (noncriticalBTheta1Real P < -1 ∧
          Tendsto (fun t : ℝ ↦
              (Real.exp (-P.lamB * (P.p - P.q) * t) : ℂ) *
                (FA t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ)))
            atTop
            (𝓝 (-((P.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2) *
              (((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - noncriticalBTheta3 P ^ 2) /
                  (4 * (P.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P)) -
                (1 + noncriticalBTheta2 P) / (2 * (P.q : ℂ) ^ 2) -
                (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
                  ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) / (P.q : ℂ) ^ 4))))) := by
  have hzBar : noncriticalBP P 0 ≠ 0 := by
    simp only [noncriticalBP_def, zero_mul, sub_zero, div_one]
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp.ne')
  have hc_minus : ∀ n : ℕ, 1 - noncriticalBTheta1 P + n ≠ 0 := by
    intro n
    rw [noncriticalBTheta1_eq_ofReal h]
    have hθ1_neg : noncriticalBTheta1Real P < 0 := noncriticalBTheta1Real_neg h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < 1 - noncriticalBTheta1Real P + n := by linarith
    have hcast : (1 : ℂ) - (noncriticalBTheta1Real P : ℂ) + (n : ℂ) =
        ((1 - noncriticalBTheta1Real P + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hS : ∀ t ∈ Ici (0 : ℝ),
      ‖noncriticalBZ P 0 t / (P.q : ℂ) ^ 2‖ < 1 ∧
      noncriticalBZ P 0 t ∈ Complex.slitPlane ∧
      (noncriticalBZ P 0 t) ^ ((1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBZ P 0 t) +
      noncriticalBConstC P 0 0 * (noncriticalBZ P 0 t) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBZ P 0 t) ≠ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hz_pos : 0 < z0Real P t := z0Real_pos hp t
    have hq_pos : 0 < P.q := h.q_pos
    have hq2_pos : 0 < P.q ^ 2 := sq_pos_of_pos hq_pos
    refine ⟨?_, ?_, hS_denom t ht⟩
    · rw [noncriticalBZ_zero_eq_z0Real]
      have hdiv_eq : (z0Real P t : ℂ) / (P.q : ℂ) ^ 2 = ((z0Real P t / P.q ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hdiv_eq, Complex.norm_of_nonneg (div_nonneg hz_pos.le hq2_pos.le), div_lt_one hq2_pos]
      have hexp_le : Real.exp (P.lamB * (P.p - P.q) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg P.lamB_pos h.p_sub_q_neg).le ht0)
      have hz_le : z0Real P t ≤ P.p ^ 2 := by
        dsimp only [z0Real]
        exact mul_le_of_le_one_right (sq_nonneg P.p) hexp_le
      have hpq2 : P.p ^ 2 < P.q ^ 2 := sq_lt_sq' (by linarith) h
      exact hz_le.trans_lt hpq2
    · rw [noncriticalBZ_zero_eq_z0Real]
      exact Complex.ofReal_mem_slitPlane.mpr hz_pos
  have h1c : SatisfiesBackwardSystem P 0 0 (Ici 0) (noncriticalBFA P 0 0) (noncriticalBFB P 0 0) :=
    theorem1c_noncriticalB_pgf h.ne h.q_pos.ne' hα_one zero_ne_one hzBar hc_plus hc_minus
      hC_denom hwronsk hS
  have hev : ∀ᶠ t : ℝ in atTop, FA t = supercriticalBExtinctionProb P t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [supercriticalBExtinctionProb_def]
    exact (satisfiesBackwardSystem_unique_of_Ici hsys h1c ht).1
  obtain ⟨hlim, hrate⟩ := theorem2c_supercriticalB_asymptotics h hp hα_one hθ1
  refine ⟨hlim.congr' (hev.mono fun t ht ↦ ht.symm), ?_⟩
  rcases hrate with ⟨hgt, hr⟩ | ⟨hlt, hr⟩
  · exact Or.inl ⟨hgt, hr.congr' (hev.mono fun t ht ↦ by dsimp only; rw [ht])⟩
  · exact Or.inr ⟨hlt, hr.congr' (hev.mono fun t ht ↦ by dsimp only; rw [ht])⟩

end Papers.arxiv_2204_11941

end
