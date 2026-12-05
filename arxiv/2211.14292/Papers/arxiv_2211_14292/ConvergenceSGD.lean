/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "Analysis of Error
   Feedback in Federated Non-Convex Optimization with Biased Compression", arXiv:2211.14292
   (v1), https://arxiv.org/abs/2211.14292. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14292.Convergence

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Convergence Rate of Fed-EF-SGD (Theorem 2 and Corollary 1 Part 1)

Formalization of the convergence rate of Fed-EF-SGD (`\label{theo:rate SGD}`, Appendix
`\ref{app sec:SGD}`) and its tuned step-size rate (`\label{coro:rates}`, Part 1) from Xiaoyun Li
and Ping Li (*Analysis of Error Feedback in Federated Non-Convex Optimization with Biased
Compression*, `arXiv:2211.14292v1`), together with explicit finite-horizon counterexamples
witnessing the omitted local-drift term in both displays:

- **Abstract virtual-iterate descent**: `virtual_sgd_convergence`.
- **Theorem 2 (`\label{theo:rate SGD}`, repaired)**: `fedEfSgd_convergence`, proving the
  `O(1 / (η η_l T K) + η η_l C₁ L σ^2 / n + η η_l^3 C₁ K^2 L^3 (σ^2 + 6 K σ_g^2) +
  η_l^2 K L^2 (σ^2 + 6 K σ_g^2))` convergence bound for all $L \ge 0$ and $q \in [0, 1)$.
- **Corollary 1 Part 1 (`\label{coro:rates}`, repaired)**: `fedEfSgd_coro_rate`, specializing to
  $\eta = \sqrt{K n}$ and $\eta_l = \frac{1}{2 K L \sqrt{T} \max\{4, C_1 + 1\}}$ ($T \ge K n$).
- **Counterexamples to un-repaired displays**: `exists_fedEfSgd_missing_drift_counterexample` and
  `exists_fedEfSgd_coro_missing_drift_counterexample`.

## Main declarations

- **Convergence rates**: `virtual_sgd_convergence`, `fedEfSgd_convergence`, `fedEfSgd_coro_rate`.
- **Counterexamples**: `exists_fedEfSgd_missing_drift_counterexample`,
  `exists_fedEfSgd_coro_missing_drift_counterexample`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{theo:rate SGD}` & `\label{app sec:SGD}`: `fedEfSgd_convergence`.
- `\label{coro:rates}` (Fed-EF-SGD): `fedEfSgd_coro_rate`.

## Formalization Notes

- **Omitted local-drift term in Theorem 2 and Corollary 1 Part 1**: In `\label{app sec:SGD}`
  (`arxiv.tex:1432`), applying Lemma 3 produces `+(5/2) η η_l^3 K^2 L^2 (σ^2 + 6 K σ_g^2)`, which
  after dividing by `η η_l T K` gives `+(5/2) η_l^2 K L^2 (σ^2 + 6 K σ_g^2)` (and `+1/(T K) *
  (σ^2 + 6 K σ_g^2)` in Corollary 1 Part 1). Because `10 η η_l^3 C₁ K^2 L^3` vanishes linearly in
  `η` as `η → 0`, omitting `+(5/2) η_l^2 K L^2 (σ^2 + 6 K σ_g^2)` leaves no universal constant
  validating Theorem 2 (`exists_fedEfSgd_missing_drift_counterexample`) or Corollary 1 Part 1
  (`exists_fedEfSgd_coro_missing_drift_counterexample`) under client heterogeneity (`σ_g > 0`).
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2211_14292

/-! ### Abstract virtual-iterate convergence for error-compensated SGD -/

section VirtualSgdConvergence

private lemma pointwise_sq_completion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v d : E) {a b β : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hβ : 2 * β ≤ 1) :
    -b * ⟪v, a • v + d⟫ + (β * b / a) * ‖a • v + d‖ ^ 2 ≤
      -(1 / 2 : ℝ) * (b * a) * ‖v‖ ^ 2 + (b / (2 * a)) * ‖d‖ ^ 2 := by
  have hsq : 0 ≤ ((1 - 2 * β) / 2) *
      ‖Real.sqrt (b * a) • v + Real.sqrt (b / a) • d‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg hb ha.le), Real.sq_sqrt (div_nonneg hb ha.le),
    inner_smul_left, inner_smul_right] at hsq
  simp only [conj_trivial] at hsq
  have hrt : Real.sqrt (b * a) * Real.sqrt (b / a) = b := by
    rw [← Real.sqrt_mul (mul_nonneg hb ha.le)]
    have hmul : (b * a) * (b / a) = b ^ 2 := by
      field_simp [ha.ne']
    rw [hmul, Real.sqrt_sq hb]
  have hinner : Real.sqrt (b * a) * (Real.sqrt (b / a) * ⟪v, d⟫) = b * ⟪v, d⟫ := by
    rw [← mul_assoc, hrt]
  rw [hinner] at hsq
  rw [inner_add_right, inner_smul_right, norm_add_sq_real, norm_smul,
    Real.norm_of_nonneg ha.le, mul_pow, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  have hid1 : (β * b / a) * (a ^ 2 * ‖v‖ ^ 2 + 2 * (a * ⟪v, d⟫) + ‖d‖ ^ 2) =
      (β * b * a) * ‖v‖ ^ 2 + 2 * β * b * ⟪v, d⟫ + (β * b / a) * ‖d‖ ^ 2 := by
    field_simp [ha.ne']
  have hid2 : ((1 - 2 * β) / 2) * ((b * a) * ‖v‖ ^ 2 + 2 * (b * ⟪v, d⟫) + (b / a) * ‖d‖ ^ 2) =
      ((1 - 2 * β) / 2) * (b * a) * ‖v‖ ^ 2 + (1 - 2 * β) * b * ⟪v, d⟫ +
        ((1 - 2 * β) * b / (2 * a)) * ‖d‖ ^ 2 := by
    ring
  have hid3 :
      -b * (a * ‖v‖ ^ 2 + ⟪v, d⟫) +
        ((β * b * a) * ‖v‖ ^ 2 + 2 * β * b * ⟪v, d⟫ + (β * b / a) * ‖d‖ ^ 2) +
        (((1 - 2 * β) / 2) * (b * a) * ‖v‖ ^ 2 + (1 - 2 * β) * b * ⟪v, d⟫ +
          ((1 - 2 * β) * b / (2 * a)) * ‖d‖ ^ 2) =
        -(1 / 2 : ℝ) * (b * a) * ‖v‖ ^ 2 + (b / (2 * a)) * ‖d‖ ^ 2 := by
    field_simp [ha.ne']
    ring
  rw [hid1]
  rw [hid2] at hsq
  linarith

private lemma poly_u_ineq {u : ℝ} (hu : 0 ≤ u) :
    (2 * u ^ 2 + 3 * u + 2) / (2 * (u + 1)) ≤ (7 / 16 : ℝ) * (3 + u ^ 2) := by
  have hu1 : 0 < u + 1 := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hsq : 0 ≤ (u - 1) ^ 2 * (7 * u + 5) := by positivity
  linarith

/-- Virtual-iterate convergence theorem for error-compensated federated SGD: whenever a virtual
sequence $x_t$ satisfies $x_0 = \theta_0$, $x_{t+1} = x_t - \eta \overline{\Delta}_t$, and
$\sum_{t < T} \mathbb{E}[\|\theta_t - x_t\|^2] \le \eta^2 u^2 \sum_{t < T}
\mathbb{E}[\|\overline{\Delta}_t\|^2]$, the averaged expected squared gradient norm is bounded
with universal constant `16` for all $L \ge 0$ and $u \ge 0$. -/
theorem virtual_sgd_convergence {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) {η η_l σ σ_g u : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hsmooth : IsSmoothClients L f gradF)
    (hη_pos : 0 < η) (hη_l_pos : 0 < η_l) (hu_nonneg : 0 ≤ u)
    (hx0 : ∀ ω, x 0 ω = θ 0 ω)
    (hx_succ : ∀ t < T, ∀ ω, x (t + 1) ω = x t ω - η • avgDelta (θ t) g t η_l K ω)
    (hx_lp : ∀ t ≤ T, MemLp (x t) 2 P)
    (herr_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P ≤
      η ^ 2 * u ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P)
    (hstep : 2 * (K : ℝ) * L * max 4 (η * (2 + u ^ 2 + 1)) * η_l ≤ 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar) :
    let C₁ : ℝ := 2 + u ^ 2
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
      16 * ((∫ ω, clientAvgObj f (θ 0 ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (2 * η * η_l * C₁ * L / (n : ℝ)) * σ ^ 2 +
        10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
  intro C₁
  have hL := hsmooth.1
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hηK_pos : 0 < η_l * (K : ℝ) := mul_pos hη_l_pos hK_pos
  have hη_l_8 : 8 * (K : ℝ) * L * η_l ≤ 1 := by
    have hmax : (4 : ℝ) ≤ max 4 (η * (C₁ + 1)) := le_max_left _ _
    have hnonneg : 0 ≤ 2 * (K : ℝ) * L * η_l := by positivity
    calc 8 * (K : ℝ) * L * η_l
        = 2 * (K : ℝ) * L * 4 * η_l := by ring
      _ ≤ 2 * (K : ℝ) * L * max 4 (η * (C₁ + 1)) * η_l := by gcongr
      _ ≤ 1 := hstep
  have hstep_C1 : 2 * (K : ℝ) * L * (η * (C₁ + 1)) * η_l ≤ 1 := by
    have hmax : η * (C₁ + 1) ≤ max 4 (η * (C₁ + 1)) := le_max_right _ _
    have hnonneg : 0 ≤ 2 * (K : ℝ) * L * η_l := by positivity
    calc 2 * (K : ℝ) * L * (η * (C₁ + 1)) * η_l
        ≤ 2 * (K : ℝ) * L * max 4 (η * (C₁ + 1)) * η_l := by gcongr
      _ ≤ 1 := hstep
  let r : ℝ := u + 1
  have hr_pos : 0 < r := by positivity
  have hround_desc : ∀ t < T,
      ∫ ω, clientAvgObj f (x (t + 1) ω) ∂P - ∫ ω, clientAvgObj f (x t ω) ∂P ≤
        -(η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P) +
          (L / (2 * r)) * ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P +
          (η ^ 2 * L * (r + 1) / 2) * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
    intro t ht
    have hdesc := smooth_descent_step_le hsmooth (hx_lp t ht.le) (hx_lp (t + 1) ht)
    have hth_lp := (hvar.2.2.1 t ht).2
    have hd_lp := memLp_avgDelta hvar ht
    have hg_th_lp : MemLp (fun ω ↦ clientAvgGrad gradF (θ t ω)) 2 P :=
      memLp_clientAvgGrad_of_memLp hsmooth
        ((hvar.2.2.1 t ht).1.mono (ℱ.le _)).aestronglyMeasurable hth_lp
    have hg_x_lp : MemLp (fun ω ↦ clientAvgGrad gradF (x t ω)) 2 P :=
      memLp_clientAvgGrad_of_memLp hsmooth (hx_lp t ht.le).aestronglyMeasurable (hx_lp t ht.le)
    have hdiff_eq : ∀ ω, x (t + 1) ω - x t ω = -(η • avgDelta (θ t) g t η_l K ω) := by
      intro ω
      rw [hx_succ t ht ω]
      abel
    have hstep_sq : ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂P =
        η ^ 2 * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      have hpt : (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ 2) =
          fun ω ↦ η ^ 2 * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 := by
        ext ω
        rw [hdiff_eq ω, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
      rw [hpt, integral_const_mul]
    have hinner_split :
        ∫ ω, ⟪clientAvgGrad gradF (x t ω), x (t + 1) ω - x t ω⟫ ∂P =
          -(η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P) +
            η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
              avgDelta (θ t) g t η_l K ω⟫ ∂P := by
      have hint1 : Integrable (fun ω ↦
          ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫) P :=
        integrable_inner_of_memLp hg_th_lp hd_lp
      have hint2 : Integrable (fun ω ↦
          ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
            avgDelta (θ t) g t η_l K ω⟫) P :=
        integrable_inner_of_memLp (hg_th_lp.sub hg_x_lp) hd_lp
      have hpt : (fun ω ↦ ⟪clientAvgGrad gradF (x t ω), x (t + 1) ω - x t ω⟫) =
          fun ω ↦ -(η * ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫) +
            η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
              avgDelta (θ t) g t η_l K ω⟫ := by
        ext ω
        rw [hdiff_eq ω, inner_neg_right, inner_smul_right, inner_sub_left]
        ring
      have hint1' : Integrable (fun ω ↦
          -(η * ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫)) P :=
        (hint1.const_mul η).neg
      have hint2' : Integrable (fun ω ↦
          η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
            avgDelta (θ t) g t η_l K ω⟫) P :=
        hint2.const_mul η
      rw [hpt, integral_add hint1' hint2', integral_neg, integral_const_mul, integral_const_mul]
    have hcross :
        η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
          avgDelta (θ t) g t η_l K ω⟫ ∂P ≤
          (L / (2 * r)) * ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P +
            (η ^ 2 * L * r / 2) * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      have hpt : ∀ ω,
          η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
            avgDelta (θ t) g t η_l K ω⟫ ≤
          (L / (2 * r)) * ‖θ t ω - x t ω‖ ^ 2 +
            (η ^ 2 * L * r / 2) * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 := by
        intro ω
        have hcs := real_inner_le_norm
          (clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω))
          (avgDelta (θ t) g t η_l K ω)
        have hlip := (hasLipschitzGrad_clientAvg hsmooth).lipschitz (θ t ω) (x t ω)
        have hd_nn : 0 ≤ ‖avgDelta (θ t) g t η_l K ω‖ := norm_nonneg _
        have hmul1 : η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
            avgDelta (θ t) g t η_l K ω⟫ ≤
            L * (η * (‖θ t ω - x t ω‖ * ‖avgDelta (θ t) g t η_l K ω‖)) := by
          calc η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
                avgDelta (θ t) g t η_l K ω⟫
              ≤ η * (‖clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω)‖ *
                  ‖avgDelta (θ t) g t η_l K ω‖) :=
                  mul_le_mul_of_nonneg_left hcs hη_pos.le
            _ ≤ η * ((L * ‖θ t ω - x t ω‖) * ‖avgDelta (θ t) g t η_l K ω‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hlip hd_nn) hη_pos.le
            _ = L * (η * (‖θ t ω - x t ω‖ * ‖avgDelta (θ t) g t η_l K ω‖)) := by ring
        have hyoung : η * (‖θ t ω - x t ω‖ * ‖avgDelta (θ t) g t η_l K ω‖) ≤
            (1 / (2 * r)) * ‖θ t ω - x t ω‖ ^ 2 +
              (η ^ 2 * r / 2) * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 := by
          have hsq : 0 ≤ (1 / Real.sqrt r * ‖θ t ω - x t ω‖ -
              η * Real.sqrt r * ‖avgDelta (θ t) g t η_l K ω‖) ^ 2 := sq_nonneg _
          have hid : (1 / Real.sqrt r * ‖θ t ω - x t ω‖ -
              η * Real.sqrt r * ‖avgDelta (θ t) g t η_l K ω‖) ^ 2 =
              2 * ((1 / (2 * r)) * ‖θ t ω - x t ω‖ ^ 2 +
                (η ^ 2 * r / 2) * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 -
                η * (‖θ t ω - x t ω‖ * ‖avgDelta (θ t) g t η_l K ω‖)) := by
            field_simp [Real.sqrt_ne_zero'.mpr hr_pos]
            rw [Real.sq_sqrt hr_pos.le]
            ring
          linarith
        have hmul2 := mul_le_mul_of_nonneg_left hyoung hL
        have hid_l : L * ((1 / (2 * r)) * ‖θ t ω - x t ω‖ ^ 2 +
            (η ^ 2 * r / 2) * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) =
            (L / (2 * r)) * ‖θ t ω - x t ω‖ ^ 2 +
              (η ^ 2 * L * r / 2) * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 := by
          ring
        linarith
      have hint_l : Integrable (fun ω ↦
          η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
            avgDelta (θ t) g t η_l K ω⟫) P :=
        (integrable_inner_of_memLp (hg_th_lp.sub hg_x_lp) hd_lp).const_mul η
      have hint_r1 : Integrable (fun ω ↦ (L / (2 * r)) * ‖θ t ω - x t ω‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp_conv (hth_lp.sub (hx_lp t ht.le))).const_mul _
      have hint_r2 : Integrable
          (fun ω ↦ (η ^ 2 * L * r / 2) * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp_conv hd_lp).const_mul _
      have hint_r : Integrable (fun ω ↦
          (L / (2 * r)) * ‖θ t ω - x t ω‖ ^ 2 +
            (η ^ 2 * L * r / 2) * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
        hint_r1.add hint_r2
      rw [← integral_const_mul]
      refine (integral_mono hint_l hint_r hpt).trans_eq ?_
      rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul]
    rw [hstep_sq, hinner_split] at hdesc
    linarith
  have hsum_desc :
      ∫ ω, clientAvgObj f (x T ω) ∂P - ∫ ω, clientAvgObj f (x 0 ω) ∂P ≤
        -(η * ∑ t ∈ Finset.range T,
            ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P) +
          ((7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1)) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
    have hsum1 := Finset.sum_le_sum fun t ht ↦ hround_desc t (Finset.mem_range.mp ht)
    have htel : (∑ t ∈ Finset.range T,
        (∫ ω, clientAvgObj f (x (t + 1) ω) ∂P - ∫ ω, clientAvgObj f (x t ω) ∂P)) =
        ∫ ω, clientAvgObj f (x T ω) ∂P - ∫ ω, clientAvgObj f (x 0 ω) ∂P :=
      Finset.sum_range_sub (fun t ↦ ∫ ω, clientAvgObj f (x t ω) ∂P) T
    rw [htel] at hsum1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] at hsum1
    have hsum_d_nn : 0 ≤ ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hcomb_d :
        (L / (2 * r)) * ∑ t ∈ Finset.range T, ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P +
          (η ^ 2 * L * (r + 1) / 2) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P ≤
        ((7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1)) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      have hLr : 0 ≤ L / (2 * r) := by positivity
      have h1 := mul_le_mul_of_nonneg_left herr_sum hLr
      have hpoly : (L / (2 * r)) * (η ^ 2 * u ^ 2) + η ^ 2 * L * (r + 1) / 2 ≤
          (7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1) := by
        have hid : (L / (2 * r)) * (η ^ 2 * u ^ 2) + η ^ 2 * L * (r + 1) / 2 =
            η ^ 2 * L * ((2 * u ^ 2 + 3 * u + 2) / (2 * (u + 1))) := by
          dsimp only [r]
          field_simp [hr_pos.ne']
          ring
        have hC1_eq : (7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1) =
            η ^ 2 * L * ((7 / 16 : ℝ) * (3 + u ^ 2)) := by
          dsimp only [C₁]
          ring
        rw [hid, hC1_eq]
        exact mul_le_mul_of_nonneg_left (poly_u_ineq hu_nonneg) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hpoly hsum_d_nn
      linarith
    linarith
  let β' : ℝ := (7 / 8 : ℝ) * η * η_l * (K : ℝ) * L * (C₁ + 1)
  have hβ'_nn : 0 ≤ β' := by positivity
  have h2β' : 2 * β' ≤ 1 := by
    dsimp only [β']
    linarith
  have hround_quad : ∀ t < T,
      -(η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P) +
        ((7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1)) * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P ≤
      -(η * η_l * (K : ℝ) / 16) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        (2 * η ^ 2 * η_l ^ 2 * C₁ * (K : ℝ) * L / (n : ℝ)) * σ ^ 2 +
        (5 / 2 : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    intro t ht
    obtain ⟨hsplit, hdet_lp, hnoise_lp, horth, hnoise_bd, hdet_bd⟩ :=
      avgDelta_split_det_noise hn hK hsmooth hvar hη_l_pos.le hη_l_8 ht
    set detDiff : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (η_l / (n : ℝ)) • ∑ i : Fin n, ∑ k ∈ Finset.range K,
        (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))
    set noiseDiff : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (η_l / (n : ℝ)) • ∑ i : Fin n, ∑ k ∈ Finset.range K,
        (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))
    have hth_lp := (hvar.2.2.1 t ht).2
    have hg_lp : MemLp (fun ω ↦ clientAvgGrad gradF (θ t ω)) 2 P :=
      memLp_clientAvgGrad_of_memLp hsmooth
        ((hvar.2.2.1 t ht).1.mono (ℱ.le _)).aestronglyMeasurable hth_lp
    have hgd_lp : MemLp (fun ω ↦
        (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω) 2 P :=
      (hg_lp.const_smul (η_l * (K : ℝ))).add hdet_lp
    have hd_lp := memLp_avgDelta hvar ht
    have hnorm_d :
        ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P ≤
          2 * ∫ ω, ‖(η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω‖ ^ 2 ∂P +
            2 * ∫ ω, ‖noiseDiff ω‖ ^ 2 ∂P := by
      have hint_l : Integrable (fun ω ↦ ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp_conv hd_lp
      have hint_r1 : Integrable (fun ω ↦
          2 * ‖(η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp_conv hgd_lp).const_mul 2
      have hint_r2 : Integrable (fun ω ↦ 2 * ‖noiseDiff ω‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp_conv hnoise_lp).const_mul 2
      have hint_r : Integrable (fun ω ↦
          2 * ‖(η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω‖ ^ 2 +
            2 * ‖noiseDiff ω‖ ^ 2) P :=
        hint_r1.add hint_r2
      refine (integral_mono hint_l hint_r fun ω ↦ ?_).trans_eq ?_
      · rw [hsplit ω]
        exact norm_add_sq_le_two_conv _ _
      · rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul]
    have hinner_d :
        ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P =
          ∫ ω, ⟪clientAvgGrad gradF (θ t ω),
            (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω⟫ ∂P := by
      have hint1 : Integrable (fun ω ↦ ⟪clientAvgGrad gradF (θ t ω),
          (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω⟫) P :=
        integrable_inner_of_memLp hg_lp hgd_lp
      have hint2 : Integrable (fun ω ↦
          ⟪clientAvgGrad gradF (θ t ω), noiseDiff ω⟫) P :=
        integrable_inner_of_memLp hg_lp hnoise_lp
      have hpt : (fun ω ↦ ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫) =
          fun ω ↦ ⟪clientAvgGrad gradF (θ t ω),
            (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω⟫ +
            ⟪clientAvgGrad gradF (θ t ω), noiseDiff ω⟫ := by
        ext ω
        rw [hsplit ω, inner_add_right]
      rw [hpt, integral_add hint1 hint2, horth, add_zero]
    have hquad_pt :
        -(η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω),
            (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω⟫ ∂P) +
          (β' * η / (η_l * (K : ℝ))) *
            ∫ ω, ‖(η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω‖ ^ 2 ∂P ≤
        -(1 / 2 : ℝ) * (η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
          (η / (2 * η_l * (K : ℝ))) * ∫ ω, ‖detDiff ω‖ ^ 2 ∂P := by
      have hint_l1 : Integrable (fun ω ↦ -η * ⟪clientAvgGrad gradF (θ t ω),
          (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω⟫) P :=
        (integrable_inner_of_memLp hg_lp hgd_lp).const_mul (-η)
      have hint_l2 : Integrable (fun ω ↦ (β' * η / (η_l * (K : ℝ))) *
          ‖(η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp_conv hgd_lp).const_mul _
      have hint_r1 : Integrable (fun ω ↦
          -(1 / 2 : ℝ) * (η * (η_l * (K : ℝ))) * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp_conv hg_lp).const_mul _
      have hint_r2 : Integrable (fun ω ↦ (η / (2 * (η_l * (K : ℝ)))) * ‖detDiff ω‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp_conv hdet_lp).const_mul _
      have hint_l : Integrable (fun ω ↦
          -η * ⟪clientAvgGrad gradF (θ t ω),
            (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω⟫ +
            (β' * η / (η_l * (K : ℝ))) *
              ‖(η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω‖ ^ 2) P :=
        hint_l1.add hint_l2
      have hint_r : Integrable (fun ω ↦
          -(1 / 2 : ℝ) * (η * (η_l * (K : ℝ))) * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 +
            (η / (2 * (η_l * (K : ℝ)))) * ‖detDiff ω‖ ^ 2) P :=
        hint_r1.add hint_r2
      have hmono := integral_mono hint_l hint_r fun ω ↦
        pointwise_sq_completion (clientAvgGrad gradF (θ t ω)) (detDiff ω)
          hηK_pos hη_pos.le h2β'
      rw [integral_add hint_l1 hint_l2, integral_add hint_r1 hint_r2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      have hid_l : -η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω),
            (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω⟫ ∂P =
          -(η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω),
            (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω⟫ ∂P) := by
        ring
      have hid_r :
          -(1 / 2 : ℝ) * (η * (η_l * (K : ℝ))) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            (η / (2 * (η_l * (K : ℝ)))) * ∫ ω, ‖detDiff ω‖ ^ 2 ∂P =
          -(1 / 2 : ℝ) * (η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            (η / (2 * η_l * (K : ℝ))) * ∫ ω, ‖detDiff ω‖ ^ 2 ∂P := by
        ring
      linarith
    have hdet_mul :
        (η / (2 * η_l * (K : ℝ))) * ∫ ω, ‖detDiff ω‖ ^ 2 ∂P ≤
          (15 / 64 : ℝ) * (η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            (5 / 2 : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 *
              (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hdet_bd
        (by positivity : 0 ≤ η / (2 * η_l * (K : ℝ)))
      have hid1 : (η / (2 * η_l * (K : ℝ))) *
          (η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
            (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
              30 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P)) =
          15 * (η * η_l * (K : ℝ)) * ((K : ℝ) * L * η_l) ^ 2 *
            ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            (5 / 2 : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 *
              (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
        field_simp [hη_l_pos.ne', hK_pos.ne']
        ring
      have hkl_sq : ((K : ℝ) * L * η_l) ^ 2 ≤ 1 / 64 := by
        have hsq : (8 * (K : ℝ) * L * η_l) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) hη_l_8 2
        linarith
      have hg_nn : 0 ≤ ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h15 : 15 * (η * η_l * (K : ℝ)) * ((K : ℝ) * L * η_l) ^ 2 *
          ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
          (15 / 64 : ℝ) * (η * η_l * (K : ℝ)) *
            ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
        calc 15 * (η * η_l * (K : ℝ)) * ((K : ℝ) * L * η_l) ^ 2 *
              ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P
            ≤ 15 * (η * η_l * (K : ℝ)) * (1 / 64) *
                ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by gcongr
          _ = (15 / 64 : ℝ) * (η * η_l * (K : ℝ)) *
                ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by ring
      linarith
    have hnoise_mul :
        (2 * ((7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1))) * ∫ ω, ‖noiseDiff ω‖ ^ 2 ∂P ≤
          (2 * η ^ 2 * η_l ^ 2 * C₁ * (K : ℝ) * L / (n : ℝ)) * σ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hnoise_bd
        (by positivity : 0 ≤ 2 * ((7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1)))
      have hC1_ge2 : 2 ≤ C₁ := by
        dsimp only [C₁]
        linarith [sq_nonneg u]
      have hid2 : (2 * ((7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1))) *
          ((η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2) =
          ((7 / 8 : ℝ) * (C₁ + 1)) * ((η ^ 2 * η_l ^ 2 * (K : ℝ) * L / (n : ℝ)) * σ ^ 2) := by
        ring
      have hle2 : ((7 / 8 : ℝ) * (C₁ + 1)) * ((η ^ 2 * η_l ^ 2 * (K : ℝ) * L / (n : ℝ)) * σ ^ 2) ≤
          (2 * C₁) * ((η ^ 2 * η_l ^ 2 * (K : ℝ) * L / (n : ℝ)) * σ ^ 2) := by
        have hfac : 0 ≤ (η ^ 2 * η_l ^ 2 * (K : ℝ) * L / (n : ℝ)) * σ ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) hfac
      have hid3 : (2 * C₁) * ((η ^ 2 * η_l ^ 2 * (K : ℝ) * L / (n : ℝ)) * σ ^ 2) =
          (2 * η ^ 2 * η_l ^ 2 * C₁ * (K : ℝ) * L / (n : ℝ)) * σ ^ 2 := by
        ring
      linarith
    have hβ_eq : 2 * ((7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1)) = β' * η / (η_l * (K : ℝ)) := by
      dsimp only [β']
      field_simp [hη_l_pos.ne', hK_pos.ne']
      ring
    have hg_nn : 0 ≤ ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hgrad_step :
        -(1 / 2 : ℝ) * (η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
          (15 / 64 : ℝ) * (η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
        -(η * η_l * (K : ℝ) / 16) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
      have hid : -(1 / 2 : ℝ) * (η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
          (15 / 64 : ℝ) * (η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P =
          -(17 / 64 : ℝ) * ((η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
        ring
      have hid' : -(η * η_l * (K : ℝ) / 16) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P =
          -(1 / 16 : ℝ) * ((η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
        ring
      have hnonneg : 0 ≤ (η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
        positivity
      linarith
    have hmul_d := mul_le_mul_of_nonneg_left hnorm_d
      (by positivity : 0 ≤ (7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1))
    have hid_d : ((7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1)) *
        (2 * ∫ ω, ‖(η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω‖ ^ 2 ∂P +
          2 * ∫ ω, ‖noiseDiff ω‖ ^ 2 ∂P) =
        (β' * η / (η_l * (K : ℝ))) *
          ∫ ω, ‖(η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω‖ ^ 2 ∂P +
        (2 * ((7 / 16 : ℝ) * η ^ 2 * L * (C₁ + 1))) * ∫ ω, ‖noiseDiff ω‖ ^ 2 ∂P := by
      rw [← hβ_eq]
      ring
    rw [hinner_d]
    linarith
  have hsum_rounds := Finset.sum_le_sum fun t ht ↦ hround_quad t (Finset.mem_range.mp ht)
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_rounds
  have hsub_min : ∫ ω, clientAvgObj f (x 0 ω) ∂P - ∫ ω, clientAvgObj f (x T ω) ∂P ≤
      ∫ ω, clientAvgObj f (θ 0 ω) ∂P - clientAvgObj f θStar := by
    have h0_fn : (fun ω ↦ clientAvgObj f (x 0 ω)) = fun ω ↦ clientAvgObj f (θ 0 ω) :=
      funext fun ω ↦ by rw [hx0 ω]
    have h0_eq : ∫ ω, clientAvgObj f (x 0 ω) ∂P = ∫ ω, clientAvgObj f (θ 0 ω) ∂P := by
      rw [h0_fn]
    rw [← h0_eq]
    exact sub_integral_le_sub_isMin hsmooth (hx_lp 0 (Nat.zero_le T)) (hx_lp T le_rfl) hmin
  have hden_pos : 0 < η * η_l * (T : ℝ) * (K : ℝ) := by positivity
  have h16 : (η * η_l * (K : ℝ) / 16) *
      ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
      (∫ ω, clientAvgObj f (θ 0 ω) ∂P - clientAvgObj f θStar) +
        (T : ℝ) * ((2 * η ^ 2 * η_l ^ 2 * C₁ * (K : ℝ) * L / (n : ℝ)) * σ ^ 2) +
        (T : ℝ) * ((5 / 2 : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
    have hneg_desc :
        -(η * ∑ t ∈ Finset.range T,
            ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P) =
          -∑ t ∈ Finset.range T,
            η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P := by
      rw [Finset.mul_sum]
    have hneg_eq : -(η * η_l * (K : ℝ) / 16) *
        (∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) =
        -((η * η_l * (K : ℝ) / 16) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
      ring
    linarith
  have hcubic_nn :
      0 ≤ 10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    positivity
  have hmul16 := mul_le_mul_of_nonneg_left h16
    (by positivity : 0 ≤ 16 / (η * η_l * (T : ℝ) * (K : ℝ)))
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P
      = (16 / (η * η_l * (T : ℝ) * (K : ℝ))) * ((η * η_l * (K : ℝ) / 16) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
          field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne']
    _ ≤ (16 / (η * η_l * (T : ℝ) * (K : ℝ))) *
          ((∫ ω, clientAvgObj f (θ 0 ω) ∂P - clientAvgObj f θStar) +
            (T : ℝ) * ((2 * η ^ 2 * η_l ^ 2 * C₁ * (K : ℝ) * L / (n : ℝ)) * σ ^ 2) +
            (T : ℝ) * ((5 / 2 : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 *
              (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2))) := hmul16
    _ = 16 * ((∫ ω, clientAvgObj f (θ 0 ω) ∂P - clientAvgObj f θStar) /
            (η * η_l * (T : ℝ) * (K : ℝ)) +
          (2 * η * η_l * C₁ * L / (n : ℝ)) * σ ^ 2 +
          (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
          field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne', hn_pos.ne']
    _ ≤ 16 * ((∫ ω, clientAvgObj f (θ 0 ω) ∂P - clientAvgObj f θStar) /
            (η * η_l * (T : ℝ) * (K : ℝ)) +
          (2 * η * η_l * C₁ * L / (n : ℝ)) * σ ^ 2 +
          10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
          linarith

end VirtualSgdConvergence

/-! ### Theorem 2 and Corollary 1 Part 1 -/

section Theorem2FedEfSgd

private lemma memLp_fedEfSgdSeq {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g)
    (hT : 1 ≤ T) :
    ∀ t ≤ T,
      MemLp (fun ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta) 2 P ∧
        ∀ i : Fin n, MemLp (fun ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) 2 P := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [fedEfSgdSeq_zero]
      exact (hvar.2.2.1 0 hT).2
    · simp [fedEfSgdSeq_zero]
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hth_t, herr_t⟩ := ih ht_lt.le
    have hΔ : ∀ i : Fin n, MemLp (localDelta (fun ω' ↦
        (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i) 2 P :=
      fun i ↦ memLp_localDelta hvar ht_lt i
    have hΔtilde : ∀ i : Fin n, MemLp (fun ω ↦
        C (localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
          (fedEfSgdSeq θ₀ C g K η η_l t ω).err i)) 2 P :=
      fun i ↦ memLp_comp_deviate_of_memLp hC_meas hC ((hΔ i).add (herr_t i))
    refine ⟨?_, fun i ↦ ?_⟩
    · have hfun : (fun ω ↦ (fedEfSgdSeq θ₀ C g K η η_l (t + 1) ω).theta) =
          fun ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta -
            η • ((n : ℝ)⁻¹ • ∑ i : Fin n,
              C (localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
                (fedEfSgdSeq θ₀ C g K η η_l t ω).err i)) := by
        ext ω
        rw [fedEfSgdSeq_succ]
      rw [hfun]
      exact hth_t.sub ((memLp_finsetSum_conv Finset.univ fun i _ ↦ hΔtilde i).const_smul
        (n : ℝ)⁻¹ |>.const_smul η)
    · have hfun : (fun ω ↦ (fedEfSgdSeq θ₀ C g K η η_l (t + 1) ω).err i) =
          fun ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).err i +
            localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω -
            C (localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
              (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) := by
        ext ω
        rw [fedEfSgdSeq_succ]
      rw [hfun]
      exact ((herr_t i).add (hΔ i)).sub (hΔtilde i)

/-- **Theorem 2**: Convergence rate of Fed-EF-SGD (`fedEfSgdSeq`) under
smoothness, bounded variance, compression discrepancy, and step size
$\eta_l \le \frac{1}{2 K L \max\{4, \eta (C_1 + 1)\}}$ where
$C_1 = 2 + \frac{4 q^2}{(1 - q^2)^2}$, including the local-drift term
$\frac{5}{2} \eta_l^2 K L^2 (\sigma^2 + 6 K \sigma_g^2)$ from Lemma 3. -/
theorem fedEfSgd_convergence {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g)
    (hη_pos : 0 < η) (hη_l_pos : 0 < η_l)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦
        localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) T q_A)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    (hstep : 2 * (K : ℝ) * L * max 4 (η * (2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2 + 1)) * η_l ≤ 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar) :
    let C₁ : ℝ := 2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfSgdSeq θ₀ C g K η η_l t ω).theta)‖ ^ 2 ∂P ≤
      16 * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (2 * η * η_l * C₁ * L / (n : ℝ)) * σ ^ 2 +
        10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
  intro C₁
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  let θ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    (fedEfSgdSeq θ₀ C g K η η_l t ω).theta
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fedEfSgdVirtual θ₀ C g K η η_l
  let u : ℝ := 2 * q / (1 - q ^ 2)
  have hu_nonneg : 0 ≤ u := by positivity
  have hu_sq : u ^ 2 = 4 * q ^ 2 / (1 - q ^ 2) ^ 2 := by
    dsimp only [u]
    rw [div_pow]
    ring
  have hx_lp : ∀ t ≤ T, MemLp (x t) 2 P := by
    intro t ht
    obtain ⟨hth, herr⟩ := memLp_fedEfSgdSeq θ₀ hC_meas hC g hvar hT t ht
    have hfun : x t = fun ω ↦ θ t ω -
        η • ((n : ℝ)⁻¹ • ∑ i : Fin n, (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) := by
      funext ω
      dsimp only [x]
      rw [fedEfSgdVirtual_def]
    rw [hfun]
    exact hth.sub ((memLp_finsetSum_conv Finset.univ fun i _ ↦ herr i).const_smul
      (n : ℝ)⁻¹ |>.const_smul η)
  have herr_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P ≤
      η ^ 2 * u ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
    let avgErr : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, (fedEfSgdSeq θ₀ C g K η η_l s ω).err i
    have hdiff_eq : ∀ s ω, ‖θ s ω - x s ω‖ ^ 2 = η ^ 2 * ‖avgErr s ω‖ ^ 2 := by
      intro s ω
      have hsub : θ s ω - x s ω = η • avgErr s ω := by
        dsimp only [θ, x, avgErr]
        rw [fedEfSgdVirtual_def]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
    simp_rw [hdiff_eq, integral_const_mul, ← Finset.mul_sum]
    have hshift : ∑ t ∈ Finset.range T, ∫ ω, ‖avgErr t ω‖ ^ 2 ∂P ≤
        ∑ t ∈ Finset.range T, ∫ ω, ‖avgErr (t + 1) ω‖ ^ 2 ∂P := by
      have h0 : ∫ ω, ‖avgErr 0 ω‖ ^ 2 ∂P = 0 := by
        simp [avgErr, fedEfSgdSeq_zero]
      have hT_nn : 0 ≤ ∫ ω, ‖avgErr T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : ∑ t ∈ Finset.range T, ∫ ω, ‖avgErr t ω‖ ^ 2 ∂P + ∫ ω, ‖avgErr T ω‖ ^ 2 ∂P =
          ∫ ω, ‖avgErr 0 ω‖ ^ 2 ∂P +
            ∑ t ∈ Finset.range T, ∫ ω, ‖avgErr (t + 1) ω‖ ^ 2 ∂P := by
        rw [← Finset.sum_range_succ, Finset.sum_range_succ']
        ring
      linarith
    have hrec := sum_avgErr_norm_sq_le_avgDelta hC_meas hC hvar
      (fun s ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l s ω').err)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hdisc hqA hq1
    have hcomb : ∑ t ∈ Finset.range T, ∫ ω, ‖avgErr t ω‖ ^ 2 ∂P ≤
        u ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      rw [hu_sq]
      exact hshift.trans hrec
    calc η ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgErr t ω‖ ^ 2 ∂P
        ≤ η ^ 2 * (u ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left hcomb (sq_nonneg η)
      _ = η ^ 2 * u ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
            ring
  have hstep' : 2 * (K : ℝ) * L * max 4 (η * (2 + u ^ 2 + 1)) * η_l ≤ 1 := by
    simpa only [hu_sq] using hstep
  have hvirt := virtual_sgd_convergence θ x g hT hK hn hvar hsmooth hη_pos hη_l_pos hu_nonneg
    (fun ω ↦ fedEfSgdVirtual_zero θ₀ C g K η η_l ω)
    (fun t _ ω ↦ fedEfSgdVirtual_succ θ₀ C g K η η_l t ω)
    hx_lp herr_sum hstep' hmin
  simpa only [θ, fedEfSgdSeq_zero, hu_sq] using hvirt

/-- **Corollary 1 Part 1**: Tuned step-size convergence rate of Fed-EF-SGD
with $\eta = \sqrt{K n}$ and $\eta_l = \frac{1}{2 K L \sqrt{T} \max\{4, C_1 + 1\}}$ in the
linear-speedup regime $T \ge K n$, establishing the $O(1 / \sqrt{T K n})$ linear speedup in the
number of clients $n$ together with the $O(1 / (T K) + \sqrt{n} / (T^{3/2} \sqrt{K}))$
heterogeneity/drift decay. -/
theorem fedEfSgd_coro_rate {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF) (hL_pos : 0 < L)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) (hKn_T : K * n ≤ T) {σ σ_g : ℝ}
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar)
    (hvar : let C₁ : ℝ := 2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ :=
        1 / (2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1))
      HasBoundedVariance P ℱ gradF g
        (fun t ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g)
    (hdisc : let C₁ : ℝ := 2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ :=
        1 / (2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1))
      HasCompressionDiscrepancy P C
        (fun t i ω ↦
          localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
        (fun t i ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) T q_A) :
    let C₁ : ℝ := 2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2
    let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
    let η_l : ℝ :=
      1 / (2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1))
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfSgdSeq θ₀ C g K η η_l t ω).theta)‖ ^ 2 ∂P ≤
      16 * ((2 * L * max 4 (C₁ + 1) *
          (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
            Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) +
          (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 +
          (1 / ((T : ℝ) * (K : ℝ)) + Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
            (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
  intro C₁ η η_l
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ Real.sqrt T := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hT)
  have hC1_nn : 0 ≤ C₁ := by positivity
  have hmax_pos : 0 < max 4 (C₁ + 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (mul_pos hK_pos hn_pos)
  have hη_l_pos : 0 < η_l := by positivity
  have hη_le_T : η ≤ Real.sqrt T := Real.sqrt_le_sqrt (by exact_mod_cast hKn_T)
  have hstep : 2 * (K : ℝ) * L * max 4 (η * (C₁ + 1)) * η_l ≤ 1 := by
    rcases le_total 4 (η * (C₁ + 1)) with h4 | h4
    · rw [max_eq_right h4]
      have heq : 2 * (K : ℝ) * L * (η * (C₁ + 1)) * η_l =
          (η / Real.sqrt T) * ((C₁ + 1) / max 4 (C₁ + 1)) := by
        dsimp only [η_l]
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hmax_pos.ne']
      rw [heq]
      have h1 : η / Real.sqrt T ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hT_pos)).mpr hη_le_T
      have h2 : (C₁ + 1) / max 4 (C₁ + 1) ≤ 1 := (div_le_one hmax_pos).mpr (le_max_right _ _)
      nlinarith only [h1, h2, show 0 ≤ η / Real.sqrt T by positivity,
        show 0 ≤ (C₁ + 1) / max 4 (C₁ + 1) by positivity]
    · rw [max_eq_left h4]
      have heq : 2 * (K : ℝ) * L * 4 * η_l = (1 / Real.sqrt T) * (4 / max 4 (C₁ + 1)) := by
        dsimp only [η_l]
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hmax_pos.ne']
      rw [heq]
      have h1 : 1 / Real.sqrt T ≤ 1 := div_le_one_of_le₀ hT_ge1 (Real.sqrt_nonneg _)
      have h2 : 4 / max 4 (C₁ + 1) ≤ 1 := (div_le_one hmax_pos).mpr (le_max_left _ _)
      nlinarith only [h1, h2, show 0 ≤ 1 / Real.sqrt T by positivity,
        show 0 ≤ 4 / max 4 (C₁ + 1) by positivity]
  have hthm := fedEfSgd_convergence θ₀ hC_meas hC hsmooth g hT hK hn hvar hη_pos hη_l_pos
    hdisc hqC hqA hq1 hstep hmin
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hinit : (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
      (η * η_l * (T : ℝ) * (K : ℝ)) =
      (2 * L * max 4 (C₁ + 1) *
        (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
          Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by
    have hsqrt_T : (T : ℝ) = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT_pos.le).symm
    have hsqrt_TKn : Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) = Real.sqrt T * η := by
      dsimp only [η]
      rw [mul_assoc, Real.sqrt_mul hT_pos.le]
    dsimp only [η_l]
    rw [hsqrt_TKn]
    nth_rw 2 [hsqrt_T]
    field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hmax_pos.ne', hη_pos.ne']
  have hvar_term : (2 * η * η_l * C₁ * L / (n : ℝ)) * σ ^ 2 ≤
      (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 := by
    have hC1_le : C₁ ≤ max 4 (C₁ + 1) :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hsqrt_Kn : η = Real.sqrt K * Real.sqrt n := Real.sqrt_mul hK_pos.le (n : ℝ)
    have hsqrt_TKn : Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) =
        Real.sqrt T * Real.sqrt K * Real.sqrt n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hT_pos.le]
    have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
    have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
    have heq : 2 * η * η_l * C₁ * L / (n : ℝ) =
        (C₁ / max 4 (C₁ + 1)) / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by
      dsimp only [η_l]
      rw [hsqrt_TKn, hsqrt_Kn]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne',
        (Real.sqrt_pos.mpr hK_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne', hmax_pos.ne']
      rw [hsqK, hsqn]
      ring
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ)
    rw [heq]
    exact div_le_div_of_nonneg_right ((div_le_one hmax_pos).mpr hC1_le) (Real.sqrt_nonneg _)
  have hη_l_8 : η_l ≤ 1 / (8 * (K : ℝ) * L * Real.sqrt T) := by
    dsimp only [η_l]
    have hden : 8 * (K : ℝ) * L * Real.sqrt T ≤
        2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1) := by
      calc 8 * (K : ℝ) * L * Real.sqrt T
          = (2 * (K : ℝ) * L * Real.sqrt T) * 4 := by ring
        _ ≤ (2 * (K : ℝ) * L * Real.sqrt T) * max 4 (C₁ + 1) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    exact one_div_le_one_div_of_le (by positivity) hden
  have hsq_ηl : η_l ^ 2 ≤ (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 :=
    pow_le_pow_left₀ hη_l_pos.le hη_l_8 2
  have hdrift1 : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 ≤ 1 / ((T : ℝ) * (K : ℝ)) := by
    have hcalc : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 ≤
        (5 / 2 : ℝ) * (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) * L ^ 2 := by
      gcongr
    have heq : (5 / 2 : ℝ) * (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) * L ^ 2 =
        (5 / 128 : ℝ) * (1 / ((T : ℝ) * (K : ℝ))) := by
      have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne']
      rw [hsqT]
      ring
    calc (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2
        ≤ (5 / 2 : ℝ) * (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) * L ^ 2 := hcalc
      _ = (5 / 128 : ℝ) * (1 / ((T : ℝ) * (K : ℝ))) := heq
      _ ≤ 1 * (1 / ((T : ℝ) * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / ((T : ℝ) * (K : ℝ)) := one_mul _
  have hdrift2 : 10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 ≤
      Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K) := by
    have h1 : η * η_l * C₁ * L ≤ η / (2 * (K : ℝ) * Real.sqrt T) := by
      dsimp only [η_l]
      have heq : η * (1 / (2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1))) * C₁ * L =
          (C₁ / max 4 (C₁ + 1)) * (η / (2 * (K : ℝ) * Real.sqrt T)) := by
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hmax_pos.ne']
      have hle : C₁ / max 4 (C₁ + 1) ≤ 1 :=
        (div_le_one hmax_pos).mpr ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
      calc η * η_l * C₁ * L
          = (C₁ / max 4 (C₁ + 1)) * (η / (2 * (K : ℝ) * Real.sqrt T)) := heq
        _ ≤ 1 * (η / (2 * (K : ℝ) * Real.sqrt T)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = η / (2 * (K : ℝ) * Real.sqrt T) := one_mul _
    have hmul : 10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 ≤
        10 * (η / (2 * (K : ℝ) * Real.sqrt T)) *
          (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 := by
      have hid : 10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 =
          10 * (η * η_l * C₁ * L) * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 := by ring
      rw [hid]
      gcongr
    have hT32 : (T : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) * Real.sqrt T := by
      have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [hsplit, Real.rpow_add hT_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have heq : 10 * (η / (2 * (K : ℝ) * Real.sqrt T)) *
        (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 =
        (5 / 64 : ℝ) * (Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) := by
      have hsqrt_Kn : η = Real.sqrt K * Real.sqrt n := Real.sqrt_mul hK_pos.le (n : ℝ)
      have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
      have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
      rw [hT32, hsqrt_Kn]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne',
        (Real.sqrt_pos.mpr hK_pos).ne']
      rw [hsqT, hsqK]
      ring
    calc 10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3
        ≤ _ := hmul
      _ = (5 / 64 : ℝ) * (Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) := heq
      _ ≤ 1 * (Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K) := one_mul _
  have hdrift_sum :
      10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) ≤
      (1 / ((T : ℝ) * (K : ℝ)) + Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    have hid :
        10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) =
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right (add_le_add hdrift1 hdrift2) (by positivity)
  refine hthm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [hinit]
  linarith [hvar_term, hdrift_sum]

end Theorem2FedEfSgd

/-! ### Counterexamples to un-repaired Theorem 2 and Corollary 1 Part 1 -/

section Theorem2Counterexamples

private noncomputable def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ a

private lemma norm_vec1 (a : ℝ) : ‖vec1 a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [vec1, Real.sqrt_sq_eq_abs]

private noncomputable def driftObj (S : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun i θ ↦ if i = 0 then S * θ 0 + (min (θ 0) 0) ^ 2 / 2 else -(S - 2) * θ 0

private noncomputable def driftGrad (S : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i θ ↦ if i = 0 then vec1 (S + min (θ 0) 0) else vec1 (-(S - 2))

private noncomputable def driftOracle (S : ℝ) :
    ℕ → Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ i _ _ θ ↦ driftGrad S i θ

private lemma avg_driftGrad_zero (S : ℝ) : clientAvgGrad (driftGrad S) 0 = vec1 1 := by
  ext j
  fin_cases j
  simp only [clientAvgGrad_def, Fin.sum_univ_two, Fin.isValue, driftGrad, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, PiLp.zero_apply, min_self, add_zero, vec1,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

private lemma min_zero_sq_half_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (min y 0) ^ 2 / 2) (min x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hfun : (fun y : ℝ ↦ (min y 0) ^ 2 / 2) =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ 2 / 2 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [min_eq_left (le_of_lt hy)]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    rw [min_eq_left hx.le]
    exact hd.congr_of_eventuallyEq hfun
  · rw [min_self, hasDerivAt_iff_tendsto_slope]
    have hbound : ∀ t : ℝ, ‖slope (fun y : ℝ ↦ (min y 0) ^ 2 / 2) 0 t‖ ≤ |t| / 2 := by
      intro t
      rw [slope_def_field, min_self, zero_pow two_ne_zero, zero_div, sub_zero,
        div_div, Real.norm_eq_abs, abs_div, abs_sq, abs_mul, abs_two]
      rcases le_total t 0 with ht | ht
      · by_cases h0 : t = 0
        · simp [h0]
        · have ht_neg : t < 0 := lt_of_le_of_ne ht h0
          rw [min_eq_left ht, sub_zero, abs_of_neg ht_neg]
          have heq : t ^ 2 / (2 * -t) = -t / 2 := by
            field_simp [h0]
          exact heq.le
      · rw [min_eq_right ht, zero_pow two_ne_zero, zero_div]
        positivity
    have hzero : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using
        ((continuous_abs.div_const 2).continuousWithinAt (s := {0}ᶜ) (x := (0 : ℝ))).tendsto
    exact squeeze_zero_norm hbound hzero
  · have hfun : (fun y : ℝ ↦ (min y 0) ^ 2 / 2) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [min_eq_right (le_of_lt hy), zero_pow two_ne_zero, zero_div]
    rw [min_eq_right hx.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hfun

private lemma hinge_quad_hasLipschitzGrad (S : ℝ) :
    TauCeti.HasLipschitzGrad 1
      (fun θ : EuclideanSpace ℝ (Fin 1) ↦ S * θ 0 + (min (θ 0) 0) ^ 2 / 2)
      (fun θ : EuclideanSpace ℝ (Fin 1) ↦ vec1 (S + min (θ 0) 0)) := by
  refine ⟨zero_le_one, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · have hcoord : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) θ :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have hd1 := hcoord.const_smul S
    have hd2 := HasDerivAt.comp_hasFDerivAt θ (min_zero_sq_half_hasDerivAt (θ 0)) hcoord
    refine (hd1.add hd2).congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply, PiLp.inner_apply, vec1, mul_comm, add_mul]
  · have hsub :
        vec1 (S + min (θ₁ 0) 0) - vec1 (S + min (θ₂ 0) 0) =
          vec1 (min (θ₁ 0) 0 - min (θ₂ 0) 0) := by
      ext j
      fin_cases j
      simp [vec1]
    rw [hsub, norm_vec1, one_mul]
    have hmin_lip : |min (θ₁ 0) 0 - min (θ₂ 0) 0| ≤ |θ₁ 0 - θ₂ 0| := by
      rcases le_total (θ₁ 0) 0 with h1 | h1 <;> rcases le_total (θ₂ 0) 0 with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2, sub_zero, abs_of_nonpos h1,
          abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h1, min_eq_left h2, zero_sub, abs_neg, abs_of_nonpos h2,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]
        exact abs_nonneg _
    exact hmin_lip.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) 0)

private lemma linear_hasLipschitzGrad (a : ℝ) :
    TauCeti.HasLipschitzGrad 1
      (fun θ : EuclideanSpace ℝ (Fin 1) ↦ a * θ 0)
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ vec1 a) := by
  refine ⟨zero_le_one, fun θ ↦ ?_, fun _ _ ↦ by simp⟩
  have hcoord : HasFDerivAt (EuclideanSpace.proj (0 : Fin 1))
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) θ :=
    ContinuousLinearMap.hasFDerivAt _
  refine (hcoord.const_smul a).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, PiLp.inner_apply, vec1, mul_comm]

private lemma stationary_drift_setup {S η_l : ℝ} (hS : S = 4 / η_l)
    (hη_l_pos : 0 < η_l) (hη_l_lt : η_l < 4) :
    let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let θStar : EuclideanSpace ℝ (Fin 1) := vec1 (-2)
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
      { seq := fun _ ↦ ⊤
        mono' := fun _ _ _ ↦ le_rfl
        le' := fun _ ↦ le_rfl }
    IsSmoothClients 1 (driftObj S) (driftGrad S) ∧
      IsMinOn (clientAvgObj (driftObj S)) Set.univ θStar ∧
      clientAvgObj (driftObj S) (θ₀ ()) - clientAvgObj (driftObj S) θStar = 1 ∧
      ∀ η : ℝ,
        (∀ t : ℕ, fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t () = ⟨0, fun _ ↦ 0⟩) ∧
        (∀ T : ℕ, HasBoundedVariance P ℱ (driftGrad S) (driftOracle S)
          (fun t ω ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω).theta) T 2 η_l 0 (S - 1)) ∧
        (∀ T : ℕ, HasCompressionDiscrepancy P id
          (fun t i ω ↦
            localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω').theta)
              (driftOracle S) t η_l 2 i ω)
          (fun t i ω ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω).err i) T 0) := by
  intro θ₀ θStar P ℱ
  have hS_ge1 : 1 ≤ S := by
    rw [hS]
    exact (one_le_div hη_l_pos).mpr hη_l_lt.le
  have hsmooth : IsSmoothClients 1 (driftObj S) (driftGrad S) := by
    refine ⟨zero_le_one, fun i ↦ ?_⟩
    fin_cases i
    · exact hinge_quad_hasLipschitzGrad S
    · exact linear_hasLipschitzGrad (-(S - 2))
  have hstar_val : clientAvgObj (driftObj S) θStar = -1 := by
    simp only [clientAvgObj_def, Fin.sum_univ_two, Fin.isValue, driftObj, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, θStar, vec1]
    rw [min_eq_left (by norm_num : (-2 : ℝ) ≤ 0)]
    ring
  have hmin : IsMinOn (clientAvgObj (driftObj S)) Set.univ θStar := by
    intro x _
    change clientAvgObj (driftObj S) θStar ≤ clientAvgObj (driftObj S) x
    have hx_val : clientAvgObj (driftObj S) x = x 0 + (min (x 0) 0) ^ 2 / 4 := by
      simp only [clientAvgObj_def, Fin.sum_univ_two, Fin.isValue, driftObj, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      ring
    rw [hstar_val, hx_val]
    rcases le_total (x 0) 0 with hx0 | hx0
    · rw [min_eq_left hx0]
      nlinarith [sq_nonneg (x 0 + 2)]
    · rw [min_eq_right hx0]
      linarith
  have hgap : clientAvgObj (driftObj S) (θ₀ ()) - clientAvgObj (driftObj S) θStar = 1 := by
    have h0 : clientAvgObj (driftObj S) (θ₀ ()) = 0 := by
      simp [clientAvgObj_def, driftObj, θ₀]
    linarith
  refine ⟨hsmooth, hmin, hgap, fun η ↦ ?_⟩
  have htraj : ∀ t : ℕ, fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t () = ⟨0, fun _ ↦ 0⟩ := by
    intro t
    induction t with
    | zero => simp [fedEfSgdSeq_zero, θ₀]
    | succ t ih =>
      have hth_eq :
          (fun ω' : Unit ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω').theta) =
            fun _ ↦ 0 := by
        ext ω'
        cases ω'
        rw [ih]
      have herr_eq : ∀ i : Fin 2, (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ()).err i = 0 :=
        fun i ↦ by rw [ih]
      have hΔ0 : localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω').theta)
          (driftOracle S) t η_l 2 0 () = vec1 (η_l * (2 * S - 4)) := by
        rw [hth_eq]
        have hloc1 : localTheta (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1)))
            (driftOracle S) t η_l 0 1 () = vec1 (-4) := by
          ext j
          fin_cases j
          simp only [localTheta_succ, localTheta_zero, driftOracle, driftGrad, ↓reduceIte,
            PiLp.zero_apply, min_self, add_zero, PiLp.neg_apply, PiLp.smul_apply, vec1,
            smul_eq_mul, zero_sub]
          rw [hS]
          field_simp [hη_l_pos.ne']
        ext j
        fin_cases j
        simp only [localDelta_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, localGrad_def, hloc1, driftOracle, driftGrad, ↓reduceIte, localTheta_zero,
          PiLp.zero_apply, min_self, add_zero, vec1, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        rw [min_eq_left (by norm_num : (-4 : ℝ) ≤ 0)]
        ring
      have hΔ1 : localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω').theta)
          (driftOracle S) t η_l 2 1 () = vec1 (-(η_l * (2 * S - 4))) := by
        rw [hth_eq]
        ext j
        fin_cases j
        simp only [localDelta_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, localGrad_def, driftOracle, driftGrad, show (1 : Fin 2) ≠ 0 by decide,
          ↓reduceIte, vec1, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        ring
      have hsumΔ :
          (∑ i : Fin 2, localDelta (fun ω' ↦
            (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω').theta)
            (driftOracle S) t η_l 2 i ()) = 0 := by
        rw [Fin.sum_univ_two, hΔ0, hΔ1]
        ext j
        fin_cases j
        simp [vec1]
      rw [fedEfSgdSeq_succ]
      dsimp only [id_eq]
      simp_rw [herr_eq, add_zero]
      rw [hsumΔ, smul_zero, smul_zero]
      refine FedEfSgdState.ext ?_ (funext fun i ↦ ?_)
      · rw [ih]
        simp
      · fin_cases i <;> simp [ih]
  have hvarT : ∀ T : ℕ, HasBoundedVariance P ℱ (driftGrad S) (driftOracle S)
      (fun t ω ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω).theta) T 2 η_l 0 (S - 1) := by
    intro T
    refine ⟨le_rfl, by linarith, fun t _ ↦ ⟨StronglyMeasurable.of_discrete, ?_⟩,
      fun t _ i k _ ↦ ⟨StronglyMeasurable.of_discrete, ?_, ?_, ?_⟩,
      fun t _ k _ i j _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hc : (fun ω ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω).theta) =
          fun _ ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ()).theta := by
        ext ω
        cases ω
        rfl
      change MemLp (fun ω ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω).theta) 2 P
      rw [hc]
      exact memLp_const _
    · have hc : localGrad (fun ω ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω).theta)
          (driftOracle S) t η_l i k =
          fun _ ↦ localGrad (fun ω ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω).theta)
            (driftOracle S) t η_l i k () := by
        ext ω
        cases ω
        rfl
      rw [hc]
      exact memLp_const _
    · have hfn : localGrad (fun ω ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω).theta)
          (driftOracle S) t η_l i k =
          fun _ ↦ driftGrad S i (localTheta (fun ω' ↦
            (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω').theta)
            (driftOracle S) t η_l i k ()) := by
        ext ω
        cases ω
        rfl
      rw [hfn]
      exact Filter.EventuallyEq.of_eq (condExp_const le_rfl _)
    · simp [P, driftOracle]
    · simp [P, driftOracle]
    · have hth0 : (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ()).theta = 0 := by
        rw [htraj t]
      have hg0 : ‖driftGrad S 0 0 - clientAvgGrad (driftGrad S) 0‖ ^ 2 = (S - 1) ^ 2 := by
        rw [avg_driftGrad_zero]
        have hsub : driftGrad S 0 0 - vec1 1 = vec1 (S - 1) := by
          ext j
          fin_cases j
          simp [driftGrad, vec1]
        rw [hsub, norm_vec1, abs_of_nonneg (by linarith)]
      have hg1 : ‖driftGrad S 1 0 - clientAvgGrad (driftGrad S) 0‖ ^ 2 = (S - 1) ^ 2 := by
        rw [avg_driftGrad_zero]
        have hsub : driftGrad S 1 0 - vec1 1 = vec1 (-(S - 1)) := by
          ext j
          fin_cases j
          simp [driftGrad, vec1]
          ring
        rw [hsub, norm_vec1, abs_neg, abs_of_nonneg (by linarith)]
      simp only [P, integral_dirac, hth0, Fin.sum_univ_two, hg0, hg1]
      ring_nf
      exact le_rfl
  have hdiscT : ∀ T : ℕ, HasCompressionDiscrepancy P id
      (fun t i ω ↦
        localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω').theta)
          (driftOracle S) t η_l 2 i ω)
      (fun t i ω ↦ (fedEfSgdSeq θ₀ id (driftOracle S) 2 η η_l t ω).err i) T 0 := by
    intro T
    refine ⟨le_rfl, zero_lt_one, fun t _ ↦ ?_⟩
    simp
  exact ⟨htraj, hvarT, hdiscT⟩

private lemma dirac_drift_grad_sq_avg (S η η_l : ℝ) {T : ℕ} (hT_pos : (0 : ℝ) < T)
    (htraj : ∀ t : ℕ, fedEfSgdSeq (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      id (driftOracle S) 2 η η_l t () = ⟨0, fun _ ↦ 0⟩) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖clientAvgGrad (driftGrad S)
        ((fedEfSgdSeq (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          id (driftOracle S) 2 η η_l t ω).theta)‖ ^ 2
        ∂(Measure.dirac ()) = 1 := by
  have hterm : ∀ t : ℕ, ‖clientAvgGrad (driftGrad S)
      ((fedEfSgdSeq (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        id (driftOracle S) 2 η η_l t ()).theta)‖ ^ 2 = 1 := fun t ↦ by
    rw [htraj t, avg_driftGrad_zero, norm_vec1, abs_one, one_pow]
  simp only [integral_dirac, hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hT_pos.ne']

/-- Counterexample witnessing the omitted local-drift term `+(5/2) η_l^2 K L^2 (σ^2 + 6 K σ_g^2)`
in Theorem 2: for any candidate constant `M : ℝ`, choosing
$n = 2, d = 1, K = 2, L = 1, q = 0$ ($\mathcal{C} = \mathrm{id}, C_1 = 2$), $\sigma = 0$,
$\eta_l = 1/16$, a sufficiently small $\eta > 0$, and sufficiently large $T \ge 1$ satisfies every
hypothesis of Theorem 2 while the un-repaired right-hand side multiplied by `M` is strictly less
than $1$, whereas $\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}[\|\nabla f(\theta_t)\|^2] = 1$. -/
theorem exists_fedEfSgd_missing_drift_counterexample (M : ℝ) :
    ∃ (n d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (θ₀ : Unit → EuclideanSpace ℝ (Fin d))
      (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : ℕ → Fin n → ℕ → Unit → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (T K : ℕ) (L q η η_l σ σ_g : ℝ) (θStar : EuclideanSpace ℝ (Fin d)),
      1 ≤ T ∧ 1 ≤ K ∧ 1 ≤ n ∧ Measurable C ∧ IsDeviateCompressor C q ∧
      IsSmoothClients L f gradF ∧
      HasBoundedVariance (Measure.dirac ())
        { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
        gradF g (fun t ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g ∧
      0 < η ∧ 0 < η_l ∧
      HasCompressionDiscrepancy (Measure.dirac ()) C
        (fun t i ω ↦
          localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
        (fun t i ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) T q ∧
      2 * (K : ℝ) * L * max 4 (η * (2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2 + 1)) * η_l ≤ 1 ∧
      IsMinOn (clientAvgObj f) Set.univ θStar ∧
      M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂(Measure.dirac ()) - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (2 * η * η_l * (2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2) * L / (n : ℝ)) * σ ^ 2 +
        10 * η * η_l ^ 3 * (2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2) * (K : ℝ) ^ 2 * L ^ 3 *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) <
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖clientAvgGrad gradF ((fedEfSgdSeq θ₀ C g K η η_l t ω).theta)‖ ^ 2
            ∂(Measure.dirac ()) := by
  let η_l : ℝ := 1 / 16
  let S : ℝ := 64
  have hS : S = 4 / η_l := by norm_num [S, η_l]
  obtain ⟨hsmooth, hmin, hgap, hrest⟩ :=
    stationary_drift_setup hS (by norm_num [η_l]) (by norm_num [η_l])
  let M' : ℝ := max M 0
  let B : ℝ := 10 * η_l ^ 3 * 2 * 4 * 1 * (12 * (S - 1) ^ 2)
  have hB_pos : 0 < B := by norm_num [B, η_l, S]
  let η : ℝ := min 1 (1 / (4 * (M' + 1) * B))
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_leB : η ≤ 1 / (4 * (M' + 1) * B) := min_le_right _ _
  let T : ℕ := Nat.floor (32 * M' / η) + 1
  have hT : 1 ≤ T := Nat.le_add_left 1 _
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_gt : 32 * M' / η < (T : ℝ) := by
    simpa [T, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (32 * M' / η)
  obtain ⟨htraj, hvarT, hdiscT⟩ := hrest η
  let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hC : IsDeviateCompressor (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 0 :=
    isDeviateCompressor_id
  have hstep : 2 * (2 : ℝ) * 1 *
      max 4 (η * (2 + 4 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) ^ 2 + 1)) * η_l ≤ 1 := by
    have hmax : max 4 (η * (2 + 4 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) ^ 2 + 1)) = 4 := by
      rw [max_eq_left]; nlinarith
    rw [hmax]; norm_num [η_l]
  have hlhs := dirac_drift_grad_sq_avg S η η_l hT_pos htraj
  have hrhs_eval :
      (∫ ω, clientAvgObj (driftObj S) (θ₀ ω) ∂(Measure.dirac ()) -
          clientAvgObj (driftObj S) (vec1 (-2))) / (η * η_l * (T : ℝ) * (2 : ℝ)) +
        (2 * η * η_l * (2 + 4 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) ^ 2) * 1 / (2 : ℝ)) *
          (0 : ℝ) ^ 2 +
        10 * η * η_l ^ 3 * (2 + 4 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) ^ 2) * (2 : ℝ) ^ 2 *
          (1 : ℝ) ^ 3 * ((0 : ℝ) ^ 2 + 6 * (2 : ℝ) * (S - 1) ^ 2) =
      8 / (η * (T : ℝ)) + η * B := by
    rw [integral_dirac, hgap]; dsimp only [B, η_l]; ring
  have h1 : M' * (8 / (η * (T : ℝ))) < 1 / 4 := by
    have hmul : 32 * M' < (T : ℝ) * η := (div_lt_iff₀ hη_pos).mp hT_gt
    have heq : M' * (8 / (η * (T : ℝ))) = (8 * M') / (η * (T : ℝ)) := by ring
    rw [heq, div_lt_div_iff₀ (mul_pos hη_pos hT_pos) (by norm_num)]; linarith
  have h2 : M' * (η * B) < 1 / 4 := by
    have hmul : η * B ≤ 1 / (4 * (M' + 1)) :=
      (mul_le_mul_of_nonneg_right hη_leB hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
    calc M' * (η * B)
        ≤ M' * (1 / (4 * (M' + 1))) := mul_le_mul_of_nonneg_left hmul (le_max_right M 0)
      _ = M' / (4 * (M' + 1)) := by ring
      _ < 1 / 4 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hrhs_nn : 0 ≤ 8 / (η * (T : ℝ)) + η * B := by positivity
  have hM_lt : M * (8 / (η * (T : ℝ)) + η * B) < 1 := by
    have hMM' : M * (8 / (η * (T : ℝ)) + η * B) ≤ M' * (8 / (η * (T : ℝ)) + η * B) :=
      mul_le_mul_of_nonneg_right (le_max_left M 0) hrhs_nn
    linarith
  refine ⟨2, 1, driftObj S, driftGrad S, θ₀, id, driftOracle S, T, 2, 1, 0, η, η_l, 0, S - 1,
    vec1 (-2), hT, by decide, by decide, measurable_id, hC, hsmooth, hvarT T, hη_pos,
    by norm_num [η_l], hdiscT T, hstep, hmin, ?_⟩
  push_cast; rw [hlhs, hrhs_eval]; exact hM_lt

/-- Counterexample witnessing the omitted `+ 1 / (T * K) * (σ^2 + 6 K σ_g^2)` drift term in
Corollary 1 Part 1: for any candidate constant `M : ℝ`, choosing
$n = 2, d = 1, K = 2, L = 1, q = 0, \sigma = 0$, $T = N^2$ for sufficiently large $N \ge 2$
(so $K n = 4 \le T$), $\eta = \sqrt{K n} = 2$, $\eta_l = \frac{1}{16 N}$, and $S = 64 N$
satisfies the exact tuned step-size schedule of Corollary 1 Part 1 while the un-repaired right-hand
side multiplied by `M` is strictly less than $1$, whereas the averaged expected squared gradient
norm equals $1$. -/
theorem exists_fedEfSgd_coro_missing_drift_counterexample (M : ℝ) :
    ∃ (n d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (θ₀ : Unit → EuclideanSpace ℝ (Fin d))
      (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : ℕ → Fin n → ℕ → Unit → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (T K : ℕ) (L q σ σ_g : ℝ) (θStar : EuclideanSpace ℝ (Fin d)),
      1 ≤ T ∧ 1 ≤ K ∧ 1 ≤ n ∧ K * n ≤ T ∧ Measurable C ∧ IsDeviateCompressor C q ∧
      IsSmoothClients L f gradF ∧ 0 < L ∧ q < 1 ∧
      IsMinOn (clientAvgObj f) Set.univ θStar ∧
      (let C₁ : ℝ := 2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2
       let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
       let η_l : ℝ := 1 / (2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1))
       HasBoundedVariance (Measure.dirac ())
         { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
         gradF g (fun t ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g ∧
       HasCompressionDiscrepancy (Measure.dirac ()) C
         (fun t i ω ↦
           localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
         (fun t i ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) T q ∧
       M * ((2 * L * max 4 (C₁ + 1) *
           (∫ ω, clientAvgObj f (θ₀ ω) ∂(Measure.dirac ()) - clientAvgObj f θStar)) /
             Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) +
           (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 +
           (Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
             (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) <
         (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
           ∫ ω, ‖clientAvgGrad gradF ((fedEfSgdSeq θ₀ C g K η η_l t ω).theta)‖ ^ 2
             ∂(Measure.dirac ())) := by
  let M' : ℝ := max M 0
  let N : ℕ := Nat.floor (250000 * (M' + 1)) + 2
  have hN : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_gt : 250000 * (M' + 1) < (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (250000 * (M' + 1))
    have hcast : ((Nat.floor (250000 * (M' + 1)) + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (by omega)
    push_cast at hlt hcast; linarith
  let T : ℕ := N * N
  have hT : 1 ≤ T := Nat.mul_pos (by omega) (by omega)
  have hKn_T : 2 * 2 ≤ T := by dsimp only [T]; nlinarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT : Real.sqrt T = N := by
    have hcast : (T : ℝ) = (N : ℝ) * (N : ℝ) := by push_cast [T]; ring
    rw [hcast, Real.sqrt_mul_self hN_pos.le]
  let η : ℝ := Real.sqrt ((2 : ℝ) * (2 : ℝ))
  let C₁ : ℝ := 2 + 4 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) ^ 2
  have hC1_eq : C₁ = 2 := by norm_num [C₁]
  have hmax_eq : max 4 (C₁ + 1) = 4 := by
    rw [hC1_eq, max_eq_left (by norm_num)]
  let η_l : ℝ := 1 / (2 * (2 : ℝ) * 1 * Real.sqrt T * max 4 (C₁ + 1))
  have hη_l_eq : η_l = 1 / (16 * (N : ℝ)) := by dsimp only [η_l]; rw [hsqrtT, hmax_eq]; ring
  have hη_l_pos : 0 < η_l := by rw [hη_l_eq]; positivity
  have hη_l_lt : η_l < 4 := by
    rw [hη_l_eq]
    have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32)
      (by linarith : 32 ≤ 16 * (N : ℝ))]
  let S : ℝ := 64 * (N : ℝ)
  have hS : S = 4 / η_l := by rw [hη_l_eq]; field_simp [hN_pos.ne']; ring
  obtain ⟨hsmooth, hmin, hgap, hrest⟩ := stationary_drift_setup hS hη_l_pos hη_l_lt
  obtain ⟨htraj, hvarT, hdiscT⟩ := hrest η
  let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hC : IsDeviateCompressor (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 0 :=
    isDeviateCompressor_id
  refine ⟨2, 1, driftObj S, driftGrad S, θ₀, id, driftOracle S, T, 2, 1, 0, 0, S - 1,
    vec1 (-2), hT, by decide, by decide, hKn_T, measurable_id, hC, hsmooth, one_pos, zero_lt_one,
    hmin, ?_⟩
  dsimp only
  refine ⟨hvarT T, hdiscT T, ?_⟩
  have hlhs := dirac_drift_grad_sq_avg S η η_l hT_pos htraj
  have hsqrt_TKn : Real.sqrt ((T : ℝ) * (2 : ℝ) * (2 : ℝ)) = 2 * (N : ℝ) := by
    have hcast : (T : ℝ) * (2 : ℝ) * (2 : ℝ) = (2 * (N : ℝ)) * (2 * (N : ℝ)) := by
      push_cast [T]; ring
    rw [hcast, Real.sqrt_mul_self (by positivity)]
  have hT32 : (T : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ 3 := by
    have hcast : (T : ℝ) = (N : ℝ) * (N : ℝ) := by push_cast [T]; ring
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hT_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow, hsqrtT, hcast]
    ring
  let rhs : ℝ :=
    (2 * (1 : ℝ) * max 4 (C₁ + 1) *
        (∫ ω, clientAvgObj (driftObj S) (θ₀ ω) ∂(Measure.dirac ()) -
          clientAvgObj (driftObj S) (vec1 (-2)))) /
          Real.sqrt ((T : ℝ) * (2 : ℝ) * (2 : ℝ)) +
      (1 / Real.sqrt ((T : ℝ) * (2 : ℝ) * (2 : ℝ))) * (0 : ℝ) ^ 2 +
      (Real.sqrt 2 / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt 2)) *
        ((0 : ℝ) ^ 2 + 6 * (2 : ℝ) * (S - 1) ^ 2)
  have hrhs_le : rhs ≤ 125000 / (N : ℝ) := by
    dsimp only [rhs]
    rw [integral_dirac, hgap, hmax_eq, hsqrt_TKn, hT32]
    have hS1 : 1 ≤ S := by dsimp only [S]; linarith [show (2 : ℝ) ≤ N from Nat.cast_le.mpr hN]
    have hS_sq : (S - 1) ^ 2 ≤ S ^ 2 := by nlinarith
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hid1 : (2 * (1 : ℝ) * 4 * 1) / (2 * (N : ℝ)) +
        (1 / (2 * (N : ℝ))) * (0 : ℝ) ^ 2 = 4 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
    have hid2 : (Real.sqrt 2 / ((N : ℝ) ^ 3 * Real.sqrt 2)) *
        ((0 : ℝ) ^ 2 + 6 * (2 : ℝ) * (S - 1) ^ 2) = 12 * (S - 1) ^ 2 / (N : ℝ) ^ 3 := by
      field_simp [hN_pos.ne', hsqrt2]; ring
    have hcubic : 12 * (S - 1) ^ 2 / (N : ℝ) ^ 3 ≤ 49152 / (N : ℝ) := by
      calc 12 * (S - 1) ^ 2 / (N : ℝ) ^ 3
          ≤ 12 * S ^ 2 / (N : ℝ) ^ 3 := by gcongr
        _ = 49152 / (N : ℝ) := by dsimp only [S]; field_simp [hN_pos.ne']; ring
    have hdiv : (49156 : ℝ) / (N : ℝ) ≤ 125000 / (N : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hN_pos.le
    linarith [show (4 : ℝ) / (N : ℝ) + 49152 / (N : ℝ) = (49156 : ℝ) / (N : ℝ) by ring]
  have hrhs_nn : 0 ≤ rhs := by dsimp only [rhs]; rw [integral_dirac, hgap]; positivity
  have hM_lt : M' * (125000 / (N : ℝ)) < 1 := by
    rw [show M' * (125000 / (N : ℝ)) = (125000 * M') / (N : ℝ) by ring, div_lt_one hN_pos]
    linarith
  push_cast
  rw [hlhs]
  calc M * rhs
      ≤ M' * rhs := mul_le_mul_of_nonneg_right (le_max_left M 0) hrhs_nn
    _ ≤ M' * (125000 / (N : ℝ)) := mul_le_mul_of_nonneg_left hrhs_le (le_max_right M 0)
    _ < 1 := hM_lt

end Theorem2Counterexamples

end Papers.arxiv_2211_14292
