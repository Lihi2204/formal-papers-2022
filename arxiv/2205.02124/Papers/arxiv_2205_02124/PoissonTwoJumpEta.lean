module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v3), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02124.PoissonFixedPoints

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Peak Analysis of $\eta_\lambda = \lambda c_{2,\lambda}$ and Critical Slope Threshold $\lambda_c$

Unimodal peak analysis and rational enclosures for $\eta_\lambda = \lambda c_{2,\lambda}$
(`etaPoisson`), monotonicity and lower bounds for the auxiliary $\eta_\lambda$-expressions used in
the $2$-jump convexity proof, and strict monotonicity and unique critical root $\lambda_c$
(`lambdaCrit`) of the fixed-point slope $H'_{2,\lambda}(c_{2,\lambda})$ on $[1, \infty)$ under
$\mathrm{Poisson}(\lambda)$ offspring, proved under standard Lean axioms.

## Main declarations

- **Taylor bounds**: `exp_neg_ge_taylor5`, `exp_neg_le_taylor6`, `exp_neg_ge_taylor7`,
  `exp_neg_le_taylor8`.
- **Peak $\lambda_0$ & unimodality**: `etaPoisson`, `deriv_etaPoisson_eq`, `etaPsi`,
  `existsUnique_etaPeakLambda`, `etaPeakLambda`, `etaPoisson_strictMonoOn`,
  `etaPoisson_strictAntiOn`, `isGreatest_etaPoisson`.
- **Enclosures & convexity bounds**: `etaPoisson_etaPeakLambda_mem_Ioo`, `etaPeakLambda_mem_Ioo`,
  `etaPoisson_lt_ub`, `cPoisson_two_two_mem_Ioo`, `etaPoisson_two_mem_Ioo`,
  `etaPoisson_five_halves_mem_Ioo`, `mul_etaPoisson_exp_neg_add_four_eta_gt_two`,
  `eta_endpoint_lem1_gt_one`, `eta_endpoint_lem1_gt_at_two`, `eta_endpoint_lem2_gt`,
  `eta_endpoint_lem3_gt`.
- **Critical slope threshold $\lambda_c$**: `deriv_jumpNormalMap_two_cPoisson_eq`,
  `strictMonoOn_deriv_jumpNormalMap_two_cPoisson`, `existsUnique_lambdaCrit`, `lambdaCrit`,
  `lambdaCrit_mem_Ioo`, `deriv_jumpNormalMap_two_cPoisson_lt_one`,
  `one_lt_deriv_jumpNormalMap_two_cPoisson`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v3`):
  Lemma `\ref{lem:lambda c_{2,lambda} behaviour}` (L830–833), `\S 7.2`–`7.3` (L883–931),
  Appendix C (L1350–1620).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 1. Certified alternating Taylor polynomial bounds on $\exp(-x)$ for $x \ge 0$ -/
section TaylorBounds

private lemma nonneg_of_deriv_nonneg_Ici (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hd t).deriv]; exact hnn t (le_of_lt (by rwa [interior_Ici] at ht))
  simpa [hf0] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
private lemma taylor_step_ub {P P' : ℝ → ℝ} (hP0 : P 0 = 1)
    (hdP : ∀ t : ℝ, HasDerivAt P (-P' t) t) (hlb : ∀ t : ℝ, 0 ≤ t → P' t ≤ Real.exp (-t))
    {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ P x := by
  suffices h : 0 ≤ P x - Real.exp (-x) by linarith
  refine nonneg_of_deriv_nonneg_Ici (fun t ↦ P t - Real.exp (-t)) (fun t ↦ Real.exp (-t) - P' t)
    (by simp [hP0]) (fun t ↦ ((hdP t).sub (hasDerivAt_neg' t).exp).congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (hlb t ht)) hx
private lemma taylor_step_lb {P P' : ℝ → ℝ} (hP0 : P 0 = 1)
    (hdP : ∀ t : ℝ, HasDerivAt P (-P' t) t) (hub : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ P' t)
    {x : ℝ} (hx : 0 ≤ x) : P x ≤ Real.exp (-x) := by
  suffices h : 0 ≤ Real.exp (-x) - P x by linarith
  refine nonneg_of_deriv_nonneg_Ici (fun t ↦ Real.exp (-t) - P t) (fun t ↦ P' t - Real.exp (-t))
    (by simp [hP0]) (fun t ↦ ((hasDerivAt_neg' t).exp.sub (hdP t)).congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (hub t ht)) hx
private lemma exp_neg_ge_taylor1 (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]
private lemma hd_taylor2 (t : ℝ) : HasDerivAt (fun x ↦ 1 - x + x ^ 2 / 2) (-(1 - t)) t :=
  (((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
private lemma hd_taylor3 (t : ℝ) :
    HasDerivAt (fun x ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6) (-(1 - t + t ^ 2 / 2)) t :=
  ((hd_taylor2 t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
private lemma hd_taylor4 (t : ℝ) :
    HasDerivAt (fun x ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
      (-(1 - t + t ^ 2 / 2 - t ^ 3 / 6)) t :=
  ((hd_taylor3 t).add ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by ring)
private lemma hd_taylor5 (t : ℝ) :
    HasDerivAt (fun x ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)
      (-(1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24)) t :=
  ((hd_taylor4 t).sub ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by ring)
private lemma hd_taylor6 (t : ℝ) :
    HasDerivAt (fun x ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720)
      (-(1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) t :=
  ((hd_taylor5 t).add ((hasDerivAt_pow 6 t).div_const 720)).congr_deriv (by ring)
private lemma hd_taylor7 (t : ℝ) :
    HasDerivAt (fun x ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 -
      x ^ 7 / 5040)
      (-(1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720)) t :=
  ((hd_taylor6 t).sub ((hasDerivAt_pow 7 t).div_const 5040)).congr_deriv (by ring)
private lemma hd_taylor8 (t : ℝ) :
    HasDerivAt (fun x ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 -
      x ^ 7 / 5040 + x ^ 8 / 40320)
      (-(1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720 -
        t ^ 7 / 5040)) t :=
  ((hd_taylor7 t).add ((hasDerivAt_pow 8 t).div_const 40320)).congr_deriv (by ring)
private lemma exp_neg_le_taylor2 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 :=
  taylor_step_ub (by norm_num) hd_taylor2 (fun t _ ↦ exp_neg_ge_taylor1 t) hx
private lemma exp_neg_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) :=
  taylor_step_lb (by norm_num) hd_taylor3 (fun _ ht ↦ exp_neg_le_taylor2 ht) hx
private lemma exp_neg_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 :=
  taylor_step_ub (by norm_num) hd_taylor4 (fun _ ht ↦ exp_neg_ge_taylor3 ht) hx
/-- Degree-$5$ alternating Taylor lower bound on $\exp(-x)$ for $x \ge 0$. -/
theorem exp_neg_ge_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ Real.exp (-x) :=
  taylor_step_lb (by norm_num) hd_taylor5 (fun _ ht ↦ exp_neg_le_taylor4 ht) hx
/-- Degree-$6$ alternating Taylor upper bound on $\exp(-x)$ for $x \ge 0$. -/
theorem exp_neg_le_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 :=
  taylor_step_ub (by norm_num) hd_taylor6 (fun _ ht ↦ exp_neg_ge_taylor5 ht) hx
/-- Degree-$7$ alternating Taylor lower bound on $\exp(-x)$ for $x \ge 0$. -/
theorem exp_neg_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040 ≤
      Real.exp (-x) :=
  taylor_step_lb (by norm_num) hd_taylor7 (fun _ ht ↦ exp_neg_le_taylor6 ht) hx
/-- Degree-$8$ alternating Taylor upper bound on $\exp(-x)$ for $x \ge 0$. -/
theorem exp_neg_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 -
      x ^ 7 / 5040 + x ^ 8 / 40320 :=
  taylor_step_ub (by norm_num) hd_taylor8 (fun _ ht ↦ exp_neg_ge_taylor7 ht) hx

end TaylorBounds

/-! ### 2. Definition, derivative, and peak analysis of $\eta_\lambda = \lambda c_{2,\lambda}$ -/
section EtaPeakAnalysis

/-- Product function $\eta_\lambda = \lambda c_{2,\lambda}$ governing the $2$-jump Poisson
survival-difference fixed point. -/
def etaPoisson (lam : ℝ) : ℝ := lam * cPoisson 2 lam
/-- Definitional unfolding of `etaPoisson`. -/
theorem etaPoisson_def : etaPoisson = fun lam ↦ lam * cPoisson 2 lam := rfl
/-- Pointwise unfolding of `etaPoisson`. -/
@[simp, grind =] theorem etaPoisson_apply (lam : ℝ) : etaPoisson lam = lam * cPoisson 2 lam := rfl
/-- Strict positivity $0 < \eta_\lambda$ for all $\lambda > 0$. -/
theorem etaPoisson_pos {lam : ℝ} (hlam : 0 < lam) : 0 < etaPoisson lam :=
  mul_pos hlam (cPoisson_pos hlam 2)
/-- Continuity of $\lambda \mapsto \eta_\lambda$ on $(0, \infty)$. -/
theorem continuousOn_etaPoisson : ContinuousOn etaPoisson (Ioi 0) :=
  continuousOn_id.mul (continuousOn_cPoisson (by omega))
/-- Differentiability of $\lambda \mapsto \eta_\lambda$ at every $\lambda > 0$. -/
theorem differentiableAt_etaPoisson {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableAt ℝ etaPoisson lam :=
  differentiableAt_id.mul (differentiableAt_cPoisson (by omega) hlam)
private lemma etaPoisson_denom_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < 1 + lam * etaPoisson lam * Real.exp (-etaPoisson lam) + etaPoisson lam := by
  have heta := etaPoisson_pos hlam; positivity
/-- Explicit `HasDerivAt` formula for $\eta_\lambda = \lambda c_{2,\lambda}$ at $\lambda > 0$. -/
theorem hasDerivAt_etaPoisson {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt etaPoisson
      (cPoisson 2 lam * (1 + lam * Real.exp (-etaPoisson lam) - lam) /
        (1 + lam * etaPoisson lam * Real.exp (-etaPoisson lam) + etaPoisson lam)) lam := by
  refine ((hasDerivAt_id' lam).mul (hasDerivAt_cPoisson_two hlam)).congr_deriv ?_
  have hden := etaPoisson_denom_pos hlam
  have hD_eq : 1 + lam ^ 2 * cPoisson 2 lam * Real.exp (-(lam * cPoisson 2 lam)) +
      lam * cPoisson 2 lam =
      1 + lam * etaPoisson lam * Real.exp (-etaPoisson lam) + etaPoisson lam := by
    simp only [etaPoisson_apply]; ring
  rw [hD_eq, eq_div_iff hden.ne']
  have hcancel := div_mul_cancel₀ ((Real.exp (-(lam * cPoisson 2 lam)) - cPoisson 2 lam - 1 -
    lam * cPoisson 2 lam * Real.exp (-(lam * cPoisson 2 lam))) * cPoisson 2 lam) hden.ne'
  simp only [etaPoisson_apply] at hcancel ⊢
  linear_combination lam * hcancel
/-- Explicit derivative identity for $\eta_\lambda$ at $\lambda > 0$. -/
theorem deriv_etaPoisson_eq {lam : ℝ} (hlam : 0 < lam) :
    deriv etaPoisson lam =
      cPoisson 2 lam * (1 + lam * Real.exp (-etaPoisson lam) - lam) /
        (1 + lam * etaPoisson lam * Real.exp (-etaPoisson lam) + etaPoisson lam) :=
  (hasDerivAt_etaPoisson hlam).deriv
/-- Auxiliary strictly decreasing map $\psi(\lambda) = c_{2,\lambda} \exp(\eta_\lambda + 1)$. -/
def etaPsi (lam : ℝ) : ℝ := cPoisson 2 lam * Real.exp (etaPoisson lam + 1)
/-- Definitional unfolding of `etaPsi`. -/
theorem etaPsi_def : etaPsi = fun lam ↦ cPoisson 2 lam * Real.exp (etaPoisson lam + 1) := rfl
/-- Pointwise unfolding of `etaPsi`. -/
@[simp, grind =] theorem etaPsi_apply (lam : ℝ) :
    etaPsi lam = cPoisson 2 lam * Real.exp (etaPoisson lam + 1) := rfl
/-- Fixed-point simplification
$c_{2,\lambda} \exp(\eta_\lambda + 1) = \exp(\lambda e^{-\eta_\lambda} - \lambda + 1)$ for
$\lambda > 0$. -/
theorem etaPsi_eq_exp {lam : ℝ} (hlam : 0 < lam) :
    etaPsi lam = Real.exp (lam * Real.exp (-etaPoisson lam) - lam + 1) := by
  rw [etaPsi_apply]; nth_rw 1 [← extPoissonF_cPoisson_eq hlam 2]
  rw [extPoissonF_succ, extPoissonF_one, ← Real.exp_add, etaPoisson_apply]; congr 1; ring
private lemma hasDerivAt_neg_eta_exp {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t ↦ Real.exp (-etaPoisson t))
      (Real.exp (-etaPoisson lam) *
        -(cPoisson 2 lam * (1 + lam * Real.exp (-etaPoisson lam) - lam) /
          (1 + lam * etaPoisson lam * Real.exp (-etaPoisson lam) + etaPoisson lam))) lam :=
  ((hasDerivAt_etaPoisson hlam).neg).exp
private lemma hasDerivAt_mul_exp_neg_eta {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t ↦ t * Real.exp (-etaPoisson t))
      (Real.exp (-etaPoisson lam) * (1 + lam * etaPoisson lam) /
        (1 + lam * etaPoisson lam * Real.exp (-etaPoisson lam) + etaPoisson lam)) lam := by
  refine ((hasDerivAt_id' lam).mul (hasDerivAt_neg_eta_exp hlam)).congr_deriv ?_
  have hden := etaPoisson_denom_pos hlam
  have hmul : lam * cPoisson 2 lam = etaPoisson lam := rfl
  rw [eq_div_iff hden.ne']
  have hcancel := div_mul_cancel₀
    (cPoisson 2 lam * (1 + lam * Real.exp (-etaPoisson lam) - lam)) hden.ne'
  linear_combination -lam * Real.exp (-etaPoisson lam) * hcancel -
    Real.exp (-etaPoisson lam) * (1 + lam * Real.exp (-etaPoisson lam) - lam) * hmul
/-- Global strict increase of $\lambda \mapsto \lambda e^{-\eta_\lambda}$ on $(0, \infty)$. -/
theorem strictMonoOn_mul_exp_neg_eta :
    StrictMonoOn (fun lam ↦ lam * Real.exp (-etaPoisson lam)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuousOn_id.mul (Real.continuous_exp.comp_continuousOn continuousOn_etaPoisson.neg))
    fun lam hlam ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hlam; rw [(hasDerivAt_mul_exp_neg_eta hlam).deriv]
  exact div_pos (mul_pos (Real.exp_pos _) (by nlinarith [etaPoisson_pos hlam]))
    (etaPoisson_denom_pos hlam)
/-- Global strict decrease of $\lambda \mapsto \lambda e^{-\eta_\lambda} - \lambda$ on
$(0, \infty)$. -/
theorem strictAntiOn_mul_exp_neg_eta_sub :
    StrictAntiOn (fun lam ↦ lam * Real.exp (-etaPoisson lam) - lam) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    ((continuousOn_id.mul
      (Real.continuous_exp.comp_continuousOn continuousOn_etaPoisson.neg)).sub continuousOn_id)
    fun lam hlam ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hlam; have hden := etaPoisson_denom_pos hlam
  have hd : HasDerivAt (fun t ↦ t * Real.exp (-etaPoisson t) - t)
      ((Real.exp (-etaPoisson lam) - 1 - etaPoisson lam) /
        (1 + lam * etaPoisson lam * Real.exp (-etaPoisson lam) + etaPoisson lam)) lam :=
    ((hasDerivAt_mul_exp_neg_eta hlam).sub (hasDerivAt_id' lam)).congr_deriv
      (by rw [div_sub_one hden.ne']; ring)
  rw [hd.deriv]
  have hexp_lt : Real.exp (-etaPoisson lam) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (etaPoisson_pos hlam))
  exact div_neg_of_neg_of_pos (by linarith [etaPoisson_pos hlam]) hden
/-- Global strict decrease of $\psi(\lambda) = c_{2,\lambda} \exp(\eta_\lambda + 1)$ on
$(0, \infty)$. -/
theorem strictAntiOn_etaPsi : StrictAntiOn etaPsi (Ioi 0) := fun a ha b hb hab ↦ by
  rw [etaPsi_eq_exp ha, etaPsi_eq_exp hb, Real.exp_lt_exp]
  linarith [strictAntiOn_mul_exp_neg_eta_sub ha hb hab]
/-- Right-hand limit $\lim_{\lambda \to 0^+} c_{2,\lambda} \exp(\eta_\lambda + 1) = e$. -/
theorem tendsto_etaPsi_nhdsGT_zero : Tendsto etaPsi (𝓝[>] 0) (𝓝 (Real.exp 1)) := by
  have heta0 : Tendsto etaPoisson (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hlam; exact (etaPoisson_pos hlam).le
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact (mul_lt_of_lt_one_right hlam (cPoisson_lt_one hlam (by omega))).le
  have hexp_arg : Tendsto (fun lam ↦ lam * Real.exp (-etaPoisson lam) - lam + 1)
      (𝓝[>] 0) (𝓝 (0 * Real.exp (-0) - 0 + 1)) :=
    (((tendsto_id.mono_left nhdsWithin_le_nhds).mul
      (Real.continuous_exp.continuousAt.tendsto.comp heta0.neg)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
  simp only [zero_mul, sub_zero, zero_add] at hexp_arg
  exact (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg).congr'
    (by filter_upwards [self_mem_nhdsWithin] with lam hlam; exact (etaPsi_eq_exp hlam).symm)
/-- Asymptotic vanishing $\lim_{\lambda \to \infty} c_{2,\lambda} \exp(\eta_\lambda + 1) = 0$. -/
theorem tendsto_etaPsi_atTop : Tendsto etaPsi atTop (𝓝 0) := by
  have hc0 : Tendsto (cPoisson 2) atTop (𝓝 0) := tendsto_cPoisson_zero (by omega)
  have heta0 : Tendsto etaPoisson atTop (𝓝 0) := by
    simpa [etaPoisson_def] using
      tendsto_pow_mul_cPoisson_zero (k := 2) (i := 1) (by omega) (by omega)
  simpa [etaPsi_def] using hc0.mul (Real.continuous_exp.continuousAt.tendsto.comp
    (heta0.add tendsto_const_nhds (b := (1 : ℝ))))
/-- Existence and uniqueness of $\lambda_0 > 0$ with
$c_{2,\lambda_0} \exp(\eta_{\lambda_0} + 1) = 1$. -/
theorem existsUnique_etaPeakLambda :
    ∃! lam ∈ Ioi (0 : ℝ), cPoisson 2 lam * Real.exp (etaPoisson lam + 1) = 1 := by
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    ((tendsto_etaPsi_nhdsGT_zero.eventually (lt_mem_nhds he1)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hab⟩ := ((tendsto_etaPsi_atTop.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn etaPsi (Icc a b) :=
    (continuousOn_cPoisson (by omega)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_etaPoisson.add continuousOn_const))
      |>.mono fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨lam₀, hmem, hroot⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_lt.le, ha_gt.le⟩
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le ha_pos hmem.1
  exact ⟨lam₀, ⟨hlam₀_pos, hroot⟩,
    fun _ ⟨hy_pos, hy_root⟩ ↦ strictAntiOn_etaPsi.injOn hy_pos hlam₀_pos (hy_root.trans hroot.symm)⟩
/-- Unique peak point $\lambda_0 > 0$ maximizing $\eta_\lambda = \lambda c_{2,\lambda}$ on
$(0, \infty)$. -/
def etaPeakLambda : ℝ := Classical.choose existsUnique_etaPeakLambda.exists
/-- Definitional unfolding of `etaPeakLambda`. -/
theorem etaPeakLambda_def : etaPeakLambda = Classical.choose existsUnique_etaPeakLambda.exists :=
  rfl
/-- Positivity $0 < \lambda_0$. -/
theorem etaPeakLambda_pos : 0 < etaPeakLambda :=
  (Classical.choose_spec existsUnique_etaPeakLambda.exists).1
/-- Defining equation $c_{2,\lambda_0} \exp(\eta_{\lambda_0} + 1) = 1$. -/
theorem cPoisson_mul_exp_etaPeakLambda :
    cPoisson 2 etaPeakLambda * Real.exp (etaPoisson etaPeakLambda + 1) = 1 :=
  (Classical.choose_spec existsUnique_etaPeakLambda.exists).2
/-- Critical-point equation $1 + \lambda_0 e^{-\eta_{\lambda_0}} - \lambda_0 = 0$. -/
theorem one_add_mul_exp_neg_etaPeakLambda :
    1 + etaPeakLambda * Real.exp (-etaPoisson etaPeakLambda) - etaPeakLambda = 0 := by
  have hpsi : etaPsi etaPeakLambda = 1 := cPoisson_mul_exp_etaPeakLambda
  rw [etaPsi_eq_exp etaPeakLambda_pos, Real.exp_eq_one_iff] at hpsi; linarith
/-- Strict lower bound $1 < \lambda_0$. -/
theorem etaPeakLambda_gt_one : 1 < etaPeakLambda := by
  have hexp_lt : Real.exp (-etaPoisson etaPeakLambda) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (etaPoisson_pos etaPeakLambda_pos))
  nlinarith [one_add_mul_exp_neg_etaPeakLambda, Real.exp_pos (-etaPoisson etaPeakLambda),
    etaPeakLambda_pos]
/-- Closed-form relation $\eta_{\lambda_0} = \log(\lambda_0 / (\lambda_0 - 1))$. -/
theorem etaPoisson_etaPeakLambda_eq_log :
    etaPoisson etaPeakLambda = Real.log (etaPeakLambda / (etaPeakLambda - 1)) := by
  have heq : Real.exp (-etaPoisson etaPeakLambda) = (etaPeakLambda - 1) / etaPeakLambda := by
    rw [eq_div_iff etaPeakLambda_pos.ne']; linarith [one_add_mul_exp_neg_etaPeakLambda]
  have hinv : Real.exp (etaPoisson etaPeakLambda) = etaPeakLambda / (etaPeakLambda - 1) := by
    rw [← inv_inv (Real.exp _), ← Real.exp_neg, heq, inv_div]
  rw [← hinv, Real.log_exp]
private lemma deriv_etaPoisson_pos_of_lt {lam : ℝ} (h0 : 0 < lam) (hlt : lam < etaPeakLambda) :
    0 < deriv etaPoisson lam := by
  rw [deriv_etaPoisson_eq h0]
  have hgt : 0 < 1 + lam * Real.exp (-etaPoisson lam) - lam := by
    linarith [strictAntiOn_mul_exp_neg_eta_sub h0 etaPeakLambda_pos hlt,
      one_add_mul_exp_neg_etaPeakLambda]
  exact div_pos (mul_pos (cPoisson_pos h0 2) hgt) (etaPoisson_denom_pos h0)
private lemma deriv_etaPoisson_neg_of_gt {lam : ℝ} (hgt : etaPeakLambda < lam) :
    deriv etaPoisson lam < 0 := by
  have h0 : 0 < lam := etaPeakLambda_pos.trans hgt
  rw [deriv_etaPoisson_eq h0]
  have hlt : 1 + lam * Real.exp (-etaPoisson lam) - lam < 0 := by
    linarith [strictAntiOn_mul_exp_neg_eta_sub etaPeakLambda_pos h0 hgt,
      one_add_mul_exp_neg_etaPeakLambda]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (cPoisson_pos h0 2) hlt)
    (etaPoisson_denom_pos h0)
/-- Strict increase of $\eta_\lambda$ on $(0, \lambda_0]$. -/
theorem etaPoisson_strictMonoOn : StrictMonoOn etaPoisson (Ioc 0 etaPeakLambda) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 etaPeakLambda)
    (continuousOn_etaPoisson.mono Ioc_subset_Ioi_self) fun lam hlam ↦ ?_
  rw [interior_Ioc] at hlam; exact deriv_etaPoisson_pos_of_lt hlam.1 hlam.2
/-- Strict increase of $\eta_\lambda$ on $(0, \lambda_0)$. -/
theorem etaPoisson_strictMonoOn_Ioo : StrictMonoOn etaPoisson (Ioo 0 etaPeakLambda) :=
  etaPoisson_strictMonoOn.mono Ioo_subset_Ioc_self
/-- Strict decrease of $\eta_\lambda$ on $[\lambda_0, \infty)$. -/
theorem etaPoisson_strictAntiOn : StrictAntiOn etaPoisson (Ici etaPeakLambda) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici etaPeakLambda)
    (continuousOn_etaPoisson.mono fun x hx ↦ lt_of_lt_of_le etaPeakLambda_pos hx)
    fun lam hlam ↦ ?_
  rw [interior_Ici, mem_Ioi] at hlam; exact deriv_etaPoisson_neg_of_gt hlam
/-- Strict decrease of $\eta_\lambda$ on $(\lambda_0, \infty)$. -/
theorem etaPoisson_strictAntiOn_Ioi : StrictAntiOn etaPoisson (Ioi etaPeakLambda) :=
  etaPoisson_strictAntiOn.mono Ioi_subset_Ici_self
/-- Global maximization of $\eta_\lambda$ on $(0, \infty)$ at $\lambda_0$. -/
theorem isGreatest_etaPoisson : IsGreatest (etaPoisson '' Ioi 0) (etaPoisson etaPeakLambda) := by
  refine ⟨mem_image_of_mem _ etaPeakLambda_pos, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  rcases le_or_gt lam etaPeakLambda with hle | hgt
  · exact etaPoisson_strictMonoOn.monotoneOn ⟨hlam, hle⟩ ⟨etaPeakLambda_pos, le_rfl⟩ hle
  · exact etaPoisson_strictAntiOn.antitoneOn (le_rfl : etaPeakLambda ∈ Ici etaPeakLambda)
      hgt.le hgt.le

end EtaPeakAnalysis

/-! ### 3. Certified numerical enclosures and convexity endpoint lower bounds -/
section NumericalEnclosures

private def taylor7Poly (x : ℝ) : ℝ :=
  1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040
private def taylor8Poly (x : ℝ) : ℝ :=
  1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040 +
    x ^ 8 / 40320
private lemma exp_neg_ge_pow4_taylor7 {u : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ taylor7Poly (u / 4)) :
    taylor7Poly (u / 4) ^ 4 ≤ Real.exp (-u) :=
  calc taylor7Poly (u / 4) ^ 4
      ≤ Real.exp (-(u / 4)) ^ 4 := pow_le_pow_left₀ ht (exp_neg_ge_taylor7 (by linarith)) 4
    _ = Real.exp (-u) := by rw [← Real.exp_nat_mul]; congr 1; ring
private lemma exp_neg_le_pow4_taylor8 {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ taylor8Poly (u / 4) ^ 4 :=
  calc Real.exp (-u)
      = Real.exp (-(u / 4)) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ taylor8Poly (u / 4) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_taylor8 (by linarith)) 4
private lemma cPoisson_two_gt_of_cert {lam r : ℝ} (u : ℝ) (hlam : 0 < lam := by norm_num)
    (hr0 : 0 ≤ r := by norm_num) (hu0 : 0 ≤ u := by norm_num)
    (hu : lam * (1 + r - taylor7Poly (lam * r)) ≤ u := by unfold taylor7Poly; norm_num)
    (ht : 0 ≤ taylor7Poly (u / 4) := by unfold taylor7Poly; norm_num)
    (hr : r < taylor7Poly (u / 4) ^ 4 := by unfold taylor7Poly; norm_num) :
    r < cPoisson 2 lam := by
  by_contra hle; push Not at hle
  have hanti := extPoissonF_antitone hlam.le 2 hle
  rw [extPoissonF_cPoisson_eq hlam 2] at hanti
  have hexp_inner : taylor7Poly (lam * r) ≤ Real.exp (-(lam * r)) :=
    exp_neg_ge_taylor7 (mul_nonneg hlam.le hr0)
  have harg : -u ≤ lam * (Real.exp (-(lam * r)) - r - 1) := by
    have := le_trans (mul_le_mul_of_nonneg_left (by linarith : 1 + r - Real.exp (-(lam * r)) ≤
      1 + r - taylor7Poly (lam * r)) hlam.le) hu
    linarith
  have houter : Real.exp (-u) ≤ extPoissonF lam 2 r := by
    rw [extPoissonF_succ, extPoissonF_one, Real.exp_le_exp]; exact harg
  linarith [exp_neg_ge_pow4_taylor7 hu0 ht]
private lemma cPoisson_two_lt_of_cert {lam r : ℝ} (u : ℝ) (hlam : 0 < lam := by norm_num)
    (hr0 : 0 ≤ r := by norm_num) (hu0 : 0 ≤ u := by norm_num)
    (hu : u ≤ lam * (1 + r - taylor8Poly (lam * r)) := by unfold taylor8Poly; norm_num)
    (hr : taylor8Poly (u / 4) ^ 4 < r := by unfold taylor8Poly; norm_num) :
    cPoisson 2 lam < r := by
  by_contra hge; push Not at hge
  have hanti := extPoissonF_antitone hlam.le 2 hge
  rw [extPoissonF_cPoisson_eq hlam 2] at hanti
  have hexp_inner : Real.exp (-(lam * r)) ≤ taylor8Poly (lam * r) :=
    exp_neg_le_taylor8 (mul_nonneg hlam.le hr0)
  have harg : lam * (Real.exp (-(lam * r)) - r - 1) ≤ -u := by
    have := le_trans hu (mul_le_mul_of_nonneg_left (by linarith : 1 + r - taylor8Poly (lam * r) ≤
      1 + r - Real.exp (-(lam * r))) hlam.le)
    linarith
  have houter : extPoissonF lam 2 r ≤ Real.exp (-u) := by
    rw [extPoissonF_succ, extPoissonF_one, Real.exp_le_exp]; exact harg
  linarith [exp_neg_le_pow4_taylor8 hu0]
private lemma exp_neg_one_mem_Ioo :
    Real.exp (-1) ∈ Ioo (367879 / 1000000 : ℝ) (367880 / 1000000) := by
  have heq : Real.exp (-1) = Real.exp (-(1 / 2 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo_sq : taylor7Poly (1 / 2) ^ 2 ≤ Real.exp (-1) := by
    rw [heq]; exact pow_le_pow_left₀ (by norm_num) (exp_neg_ge_taylor7 (by norm_num)) 2
  have hhi_sq : Real.exp (-1) ≤ taylor8Poly (1 / 2) ^ 2 := by
    rw [heq]; exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_taylor8 (by norm_num)) 2
  exact ⟨lt_of_lt_of_le (by unfold taylor7Poly; norm_num) hlo_sq,
    lt_of_le_of_lt hhi_sq (by unfold taylor8Poly; norm_num)⟩
private lemma etaPeakLambda_sub_one_mul_exp_neg_one :
    (etaPeakLambda - 1) * Real.exp (-1) = etaPoisson etaPeakLambda := by
  have hc : cPoisson 2 etaPeakLambda = Real.exp (-etaPoisson etaPeakLambda) * Real.exp (-1) := by
    have hmul := cPoisson_mul_exp_etaPeakLambda
    have hexp : Real.exp (etaPoisson etaPeakLambda + 1) *
        (Real.exp (-etaPoisson etaPeakLambda) * Real.exp (-1)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    exact mul_right_cancel₀ (Real.exp_pos (etaPoisson etaPeakLambda + 1)).ne'
      (by linear_combination hmul - hexp)
  have hlam : etaPeakLambda * Real.exp (-etaPoisson etaPeakLambda) = etaPeakLambda - 1 := by
    linarith [one_add_mul_exp_neg_etaPeakLambda]
  calc (etaPeakLambda - 1) * Real.exp (-1)
      = etaPeakLambda * Real.exp (-etaPoisson etaPeakLambda) * Real.exp (-1) := by rw [hlam]
    _ = etaPeakLambda * cPoisson 2 etaPeakLambda := by rw [hc]; ring
    _ = etaPoisson etaPeakLambda := rfl
private lemma etaPeak_char_eq :
    etaPoisson etaPeakLambda * (1 - Real.exp (-etaPoisson etaPeakLambda)) =
      Real.exp (-etaPoisson etaPeakLambda) * Real.exp (-1) := by
  have h1 : etaPeakLambda * (1 - Real.exp (-etaPoisson etaPeakLambda)) = 1 := by
    linarith [one_add_mul_exp_neg_etaPeakLambda]
  linear_combination -(1 - Real.exp (-etaPoisson etaPeakLambda)) *
    etaPeakLambda_sub_one_mul_exp_neg_one + Real.exp (-1) * h1
/-- Tight rational enclosure $\eta_{\lambda_0} \in (0.52839, 0.5284)$ for the global maximum value
of $\eta_\lambda$. -/
theorem etaPoisson_etaPeakLambda_mem_Ioo :
    etaPoisson etaPeakLambda ∈ Ioo (52839 / 100000 : ℝ) (5284 / 10000) := by
  set η₀ := etaPoisson etaPeakLambda
  have hη₀_pos : 0 < η₀ := etaPoisson_pos etaPeakLambda_pos
  have hchar : η₀ * (1 - Real.exp (-η₀)) - Real.exp (-η₀) * Real.exp (-1) = 0 := by
    linarith [etaPeak_char_eq]
  obtain ⟨he1_lo, he1_hi⟩ := exp_neg_one_mem_Ioo
  let g : ℝ → ℝ := fun u ↦ u * (1 - Real.exp (-u)) - Real.exp (-u) * Real.exp (-1)
  have hstrict : StrictMonoOn g (Ici 0) := fun a ha b hb hab ↦ by
    rw [mem_Ici] at ha hb
    have hea : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
    have h1a : 0 ≤ 1 - Real.exp (-a) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hprod : a * (1 - Real.exp (-a)) ≤ b * (1 - Real.exp (-b)) :=
      mul_le_mul hab.le (by linarith) h1a (by linarith)
    have he_mul := mul_lt_mul_of_pos_right hea (Real.exp_pos (-1))
    dsimp only [g]; linarith
  constructor
  · by_contra hle; push Not at hle
    have hmono := hstrict.monotoneOn hη₀_pos.le (by norm_num : (0 : ℝ) ≤ 52839 / 100000) hle
    have ht7 : taylor7Poly (52839 / 100000) ≤ Real.exp (-(52839 / 100000 : ℝ)) :=
      exp_neg_ge_taylor7 (by norm_num)
    have ht7_pos : 0 < taylor7Poly (52839 / 100000) := by unfold taylor7Poly; norm_num
    have hnum : (52839 / 100000 : ℝ) * (1 - taylor7Poly (52839 / 100000)) <
        taylor7Poly (52839 / 100000) * (367879 / 1000000) := by unfold taylor7Poly; norm_num
    dsimp only [g] at hmono; nlinarith [Real.exp_pos (-1)]
  · by_contra hge; push Not at hge
    have hmono := hstrict.monotoneOn (by norm_num : (0 : ℝ) ≤ 5284 / 10000) hη₀_pos.le hge
    have ht8 : Real.exp (-(5284 / 10000 : ℝ)) ≤ taylor8Poly (5284 / 10000) :=
      exp_neg_le_taylor8 (by norm_num)
    have hnum : taylor8Poly (5284 / 10000) * (367880 / 1000000) <
        (5284 / 10000 : ℝ) * (1 - taylor8Poly (5284 / 10000)) := by unfold taylor8Poly; norm_num
    dsimp only [g] at hmono; nlinarith [Real.exp_pos (-(5284 / 10000 : ℝ)), Real.exp_pos (-1)]
/-- Certified rational enclosure $\lambda_0 \in (2.4363, 2.4364)$ for `etaPeakLambda`. -/
theorem etaPeakLambda_mem_Ioo : etaPeakLambda ∈ Ioo (24363 / 10000 : ℝ) (24364 / 10000) := by
  obtain ⟨hη_lo, hη_hi⟩ := etaPoisson_etaPeakLambda_mem_Ioo
  obtain ⟨he1_lo, he1_hi⟩ := exp_neg_one_mem_Ioo
  have hrel := etaPeakLambda_sub_one_mul_exp_neg_one
  have hsub_pos : 0 < etaPeakLambda - 1 := sub_pos.mpr etaPeakLambda_gt_one
  exact ⟨by linarith [mul_lt_mul_of_pos_left he1_hi hsub_pos],
    by linarith [mul_lt_mul_of_pos_left he1_lo hsub_pos]⟩
/-- Global upper bound $\eta_\lambda < 0.5284$ for all $\lambda > 0$. -/
theorem etaPoisson_lt_ub {lam : ℝ} (hlam : 0 < lam) : etaPoisson lam < 5284 / 10000 :=
  (isGreatest_etaPoisson.2 (mem_image_of_mem _ hlam)).trans_lt etaPoisson_etaPeakLambda_mem_Ioo.2
/-- Global upper bound $\eta_\lambda < 1$ for all $\lambda > 0$. -/
theorem etaPoisson_lt_one {lam : ℝ} (hlam : 0 < lam) : etaPoisson lam < 1 :=
  (etaPoisson_lt_ub hlam).trans (by norm_num)
/-- Strict inequality $c_{2,\lambda} < 1 / \lambda$ for all $\lambda > 0$. -/
theorem cPoisson_two_lt_inv {lam : ℝ} (hlam : 0 < lam) : cPoisson 2 lam < 1 / lam := by
  rw [lt_div_iff₀ hlam, mul_comm]; exact etaPoisson_lt_one hlam
/-- Certified enclosure $c_{2,2} \in (0.26196, 0.26197)$. -/
theorem cPoisson_two_two_mem_Ioo : cPoisson 2 2 ∈ Ioo (26196 / 100000 : ℝ) (26197 / 100000) :=
  ⟨cPoisson_two_gt_of_cert (66977 / 50000), cPoisson_two_lt_of_cert (133957 / 100000)⟩
/-- Certified enclosure $\eta_2 \in (0.52392, 0.52394)$. -/
theorem etaPoisson_two_mem_Ioo : etaPoisson 2 ∈ Ioo (52392 / 100000 : ℝ) (52394 / 100000) := by
  obtain ⟨hlo, hhi⟩ := cPoisson_two_two_mem_Ioo
  rw [mem_Ioo, etaPoisson_apply]; exact ⟨by linarith, by linarith⟩
private lemma exp_neg_eta_two_gt : 592182 / 1000000 < Real.exp (-etaPoisson 2) :=
  lt_of_lt_of_le (by norm_num) ((exp_neg_ge_taylor7 (by norm_num)).trans
    (Real.exp_le_exp.mpr (neg_le_neg etaPoisson_two_mem_Ioo.2.le)))
/-- Certified enclosure $\eta_{5/2} \in (0.52832, 0.52833)$. -/
theorem etaPoisson_five_halves_mem_Ioo :
    etaPoisson (5 / 2) ∈ Ioo (52832 / 100000 : ℝ) (52833 / 100000) := by
  have hc_lo : (52832 / 250000 : ℝ) < cPoisson 2 (5 / 2) :=
    cPoisson_two_gt_of_cert (777167 / 500000)
  have hc_hi : cPoisson 2 (5 / 2) < 52833 / 250000 := cPoisson_two_lt_of_cert (777179 / 500000)
  rw [mem_Ioo, etaPoisson_apply]; exact ⟨by linarith, by linarith⟩
/-- Uniform lower bound $0.5239 < \eta_\lambda$ for all $\lambda \in [2, 5/2]$. -/
theorem etaPoisson_ge_at_two_on_Ico {lam : ℝ} (h2 : 2 ≤ lam) (h25 : lam ≤ 5 / 2) :
    5239 / 10000 < etaPoisson lam := by
  obtain ⟨hpeak_lo, hpeak_hi⟩ := etaPeakLambda_mem_Ioo
  rcases le_or_gt lam etaPeakLambda with hle | hgt
  · linarith [etaPoisson_strictMonoOn.monotoneOn ⟨by norm_num, by linarith⟩ ⟨by linarith, hle⟩ h2,
      etaPoisson_two_mem_Ioo.1]
  · linarith [etaPoisson_strictAntiOn.antitoneOn hgt.le (by linarith : etaPeakLambda ≤ 5 / 2) h25,
      etaPoisson_five_halves_mem_Ioo.1]
/-- Uniform lower bound $0.3584 < \exp(\lambda e^{-\eta_\lambda} - \lambda)$ for all
$\lambda \in [2, 5/2]$. -/
theorem exp_mul_exp_neg_eta_sub_gt {lam : ℝ} (h2 : 2 ≤ lam) (h25 : lam ≤ 5 / 2) :
    3584 / 10000 < Real.exp (lam * Real.exp (-etaPoisson lam) - lam) := by
  have hge := strictAntiOn_mul_exp_neg_eta_sub.antitoneOn (by linarith : (0 : ℝ) < lam)
    (by norm_num : (0 : ℝ) < 5 / 2) h25
  have hexp_eta : taylor7Poly (52833 / 100000) ≤ Real.exp (-etaPoisson (5 / 2)) :=
    (exp_neg_ge_taylor7 (by norm_num)).trans
      (Real.exp_le_exp.mpr (neg_le_neg etaPoisson_five_halves_mem_Ioo.2.le))
  have harg : -(10261 / 10000 : ℝ) ≤ (5 / 2 : ℝ) * Real.exp (-etaPoisson (5 / 2)) - 5 / 2 :=
    le_trans (b := (5 / 2 : ℝ) * taylor7Poly (52833 / 100000) - 5 / 2)
      (by unfold taylor7Poly; norm_num) (by linarith)
  have hsq : taylor7Poly (10261 / 20000) ^ 2 ≤ Real.exp (-(10261 / 10000 : ℝ)) := by
    rw [show Real.exp (-(10261 / 10000 : ℝ)) = Real.exp (-(10261 / 20000 : ℝ)) ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (by norm_num) (exp_neg_ge_taylor7 (by norm_num)) 2
  exact lt_of_lt_of_le (by unfold taylor7Poly; norm_num)
    (hsq.trans (Real.exp_le_exp.mpr (harg.trans hge)))
/-- Uniform lower bound $1.1843 < \lambda e^{-\eta_\lambda}$ for all $\lambda \ge 2$. -/
theorem mul_exp_neg_eta_gt {lam : ℝ} (h2 : 2 ≤ lam) :
    11843 / 10000 < lam * Real.exp (-etaPoisson lam) := by
  linarith [strictMonoOn_mul_exp_neg_eta.monotoneOn (by norm_num : (0 : ℝ) < 2)
    (by linarith : (0 : ℝ) < lam) h2, exp_neg_eta_two_gt]
private lemma exp_neg_eta_gt_lb {lam : ℝ} (hlam : 0 < lam) :
    589547 / 1000000 < Real.exp (-etaPoisson lam) :=
  lt_of_lt_of_le (by norm_num) ((exp_neg_ge_taylor7 (by norm_num)).trans
    (Real.exp_le_exp.mpr (neg_le_neg (etaPoisson_lt_ub hlam).le)))
private lemma hasDerivAt_eta_quad (a b c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt
      (fun t ↦ a * (t * etaPoisson t * Real.exp (-etaPoisson t)) +
        b * etaPoisson t ^ 2 + c * etaPoisson t)
      (etaPoisson lam *
        (a * lam ^ 2 * Real.exp (-etaPoisson lam) *
            (Real.exp (-etaPoisson lam) - 1 + etaPoisson lam) +
          2 * a * lam * Real.exp (-etaPoisson lam) +
          (2 * b * etaPoisson lam + c) * (1 + lam * Real.exp (-etaPoisson lam) - lam)) /
        (lam * (1 + lam * etaPoisson lam * Real.exp (-etaPoisson lam) + etaPoisson lam)))
      lam := by
  set η := etaPoisson lam; set E := Real.exp (-etaPoisson lam)
  set D := 1 + lam * η * E + η; set η' := cPoisson 2 lam * (1 + lam * E - lam) / D
  have hd_eta : HasDerivAt etaPoisson η' lam := hasDerivAt_etaPoisson hlam
  have hd_E : HasDerivAt (fun t ↦ Real.exp (-etaPoisson t)) (E * -η') lam :=
    hasDerivAt_neg_eta_exp hlam
  have hd_sq : HasDerivAt (fun t ↦ etaPoisson t ^ 2) (2 * η * η') lam :=
    (hd_eta.pow 2).congr_deriv (by simp [η])
  refine ((((((hasDerivAt_id' lam).mul hd_eta).mul hd_E).const_mul a).add
    (hd_sq.const_mul b)).add (hd_eta.const_mul c)).congr_deriv ?_
  have hden : 0 < D := etaPoisson_denom_pos hlam
  have hmul : lam * cPoisson 2 lam = η := rfl
  simp only [Pi.mul_apply, η']; field_simp [hlam.ne', hden.ne']
  simp only [η]
  linear_combination (a * lam * E - a * lam * η * E + 2 * b * η + c) *
    (1 + lam * E - lam) * hmul
private lemma continuousOn_eta_quad (a b c : ℝ) :
    ContinuousOn (fun t ↦ a * (t * etaPoisson t * Real.exp (-etaPoisson t)) +
      b * etaPoisson t ^ 2 + c * etaPoisson t) (Ioi 0) :=
  ((continuousOn_const.mul ((continuousOn_id.mul continuousOn_etaPoisson).mul
    (Real.continuous_exp.comp_continuousOn continuousOn_etaPoisson.neg))).add
    (continuousOn_const.mul (continuousOn_etaPoisson.pow 2))).add
    (continuousOn_const.mul continuousOn_etaPoisson)
private lemma strictMonoOn_eta_quad_Ici_two (a b c : ℝ)
    (hnum : ∀ t : ℝ, 2 < t →
      0 < a * t ^ 2 * Real.exp (-etaPoisson t) * (Real.exp (-etaPoisson t) - 1 + etaPoisson t) +
        2 * a * t * Real.exp (-etaPoisson t) +
        (2 * b * etaPoisson t + c) * (1 + t * Real.exp (-etaPoisson t) - t)) :
    StrictMonoOn (fun t ↦ a * (t * etaPoisson t * Real.exp (-etaPoisson t)) +
      b * etaPoisson t ^ 2 + c * etaPoisson t) (Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2)
    ((continuousOn_eta_quad a b c).mono fun x hx ↦ lt_of_lt_of_le (by norm_num) hx) fun t ht ↦ ?_
  rw [interior_Ici, mem_Ioi] at ht; have ht0 : 0 < t := by linarith
  rw [(hasDerivAt_eta_quad a b c ht0).deriv]
  exact div_pos (mul_pos (etaPoisson_pos ht0) (hnum t ht)) (mul_pos ht0 (etaPoisson_denom_pos ht0))
private lemma strictMonoOn_mul_eta_exp_neg :
    StrictMonoOn (fun lam ↦ lam * etaPoisson lam * Real.exp (-etaPoisson lam)) (Ioi 0) := by
  have hmono : StrictMonoOn (fun t ↦ 1 * (t * etaPoisson t * Real.exp (-etaPoisson t)) +
      0 * etaPoisson t ^ 2 + 0 * etaPoisson t) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_eta_quad 1 0 0) fun t ht ↦ ?_
    rw [interior_Ioi, mem_Ioi] at ht; rw [(hasDerivAt_eta_quad 1 0 0 ht).deriv]
    have heta := etaPoisson_pos ht; have hden := etaPoisson_denom_pos ht
    have ht1 : 0 ≤ 1 * t ^ 2 * Real.exp (-etaPoisson t) *
        (Real.exp (-etaPoisson t) - 1 + etaPoisson t) :=
      mul_nonneg (by positivity) (by linarith [exp_neg_ge_taylor1 (etaPoisson t)])
    have ht2 : 0 < 2 * 1 * t * Real.exp (-etaPoisson t) := by positivity
    exact div_pos (mul_pos heta (by linarith)) (mul_pos ht hden)
  intro x hx y hy hxy; simpa using hmono hx hy hxy
/-- Global inequality $2 < \lambda \eta_\lambda e^{-\eta_\lambda} + 4 \eta_\lambda$ for all
$\lambda \ge 2$. -/
theorem mul_etaPoisson_exp_neg_add_four_eta_gt_two {lam : ℝ} (h2 : 2 ≤ lam) :
    2 < lam * etaPoisson lam * Real.exp (-etaPoisson lam) + 4 * etaPoisson lam := by
  rcases le_or_gt lam (8644 / 1000) with hle | hgt
  · let g : ℝ → ℝ := fun t ↦ 1 * (t * etaPoisson t * Real.exp (-etaPoisson t)) +
      0 * etaPoisson t ^ 2 + 4 * etaPoisson t
    have hmono : MonotoneOn g (Icc 2 (8644 / 1000)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 2 (8644 / 1000))
        ((continuousOn_eta_quad 1 0 4).mono fun x hx ↦
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx.1)
        (fun t ht ↦ ?_) fun t ht ↦ ?_
      · rw [interior_Icc, mem_Ioo] at ht
        exact (hasDerivAt_eta_quad 1 0 4 (by linarith [ht.1])).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc, mem_Ioo] at ht; have ht0 : 0 < t := by linarith [ht.1]
        rw [(hasDerivAt_eta_quad 1 0 4 ht0).deriv]
        have heta := etaPoisson_pos ht0; have hden := etaPoisson_denom_pos ht0
        have ht_quad : 0 ≤ t ^ 2 * Real.exp (-etaPoisson t) *
            (Real.exp (-etaPoisson t) - 1 + etaPoisson t) :=
          mul_nonneg (by positivity) (by linarith [exp_neg_ge_taylor1 (etaPoisson t)])
        have ht_lin : 0 < 6 * t * Real.exp (-etaPoisson t) + 4 - 4 * t := by
          nlinarith [ht.2, exp_neg_eta_gt_lb ht0]
        exact div_nonneg (mul_nonneg heta.le (by linarith)) (mul_nonneg ht0.le hden.le)
    have hη2 := etaPoisson_two_mem_Ioo.1
    have hg2 : 2 < g 2 := by
      dsimp only [g]
      have hnn : 0 ≤ 2 * etaPoisson 2 * Real.exp (-etaPoisson 2) := by positivity
      linarith
    have hgle := hmono ⟨le_rfl, by norm_num⟩ ⟨h2, hle⟩ h2
    dsimp only [g] at hg2 hgle; linarith
  · have hc8 : (43 / 1000 : ℝ) < cPoisson 2 (8644 / 1000) := cPoisson_two_gt_of_cert (382 / 125)
    have hη8_lo : (8644 / 1000 : ℝ) * (43 / 1000) < etaPoisson (8644 / 1000) := by
      rw [etaPoisson_apply]; nlinarith
    have hxe_mono : StrictMonoOn (fun x : ℝ ↦ x * Real.exp (-x)) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (continuousOn_id.mul (Real.continuous_exp.comp_continuousOn continuousOn_id.neg))
        fun x hx ↦ ?_
      rw [interior_Icc, mem_Ioo] at hx
      have hd : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u)) ((1 - x) * Real.exp (-x)) x :=
        ((hasDerivAt_id' x).mul (hasDerivAt_neg' x).exp).congr_deriv (by ring)
      rw [hd.deriv]; exact mul_pos (by linarith [hx.2]) (Real.exp_pos _)
    have hxe := hxe_mono ⟨by norm_num, by norm_num⟩
      ⟨(etaPoisson_pos (by norm_num)).le, (etaPoisson_lt_one (by norm_num)).le⟩ hη8_lo
    have ht5 := exp_neg_ge_taylor5 (by norm_num : (0 : ℝ) ≤ 8644 / 1000 * (43 / 1000))
    have hval8 : 2 < (8644 / 1000 : ℝ) * etaPoisson (8644 / 1000) *
        Real.exp (-etaPoisson (8644 / 1000)) := by nlinarith
    have hlam0 : (0 : ℝ) < lam := by linarith
    linarith [strictMonoOn_mul_eta_exp_neg (by norm_num : (0 : ℝ) < 8644 / 1000) hlam0 hgt,
      etaPoisson_pos hlam0]
private lemma strictMonoOn_eta_endpoint_lem1 :
    StrictMonoOn (fun lam ↦ lam * etaPoisson lam * Real.exp (-etaPoisson lam) -
      etaPoisson lam ^ 2 + etaPoisson lam) (Ici 2) := by
  have hmono := strictMonoOn_eta_quad_Ici_two 1 (-1) 1 fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have heta := etaPoisson_pos ht0; have hexp_lb := exp_neg_eta_gt_lb ht0
    have hη_ub := etaPoisson_lt_ub ht0
    have hexp_lt1 : Real.exp (-etaPoisson t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have ht1 : 0 ≤ t ^ 2 * Real.exp (-etaPoisson t) *
        (Real.exp (-etaPoisson t) - 1 + etaPoisson t) :=
      mul_nonneg (by positivity) (by linarith [exp_neg_ge_taylor1 (etaPoisson t)])
    have ht2 : 0 ≤ 2 * t * etaPoisson t * (1 - Real.exp (-etaPoisson t)) :=
      mul_nonneg (by positivity) (by linarith)
    have ht3 : 0 < 3 * t * Real.exp (-etaPoisson t) - 2 * etaPoisson t + 1 - t := by nlinarith
    linarith
  intro x hx y hy hxy; have h := hmono hx hy hxy; dsimp only at h ⊢; linarith
/-- Endpoint lower bound $1 < \lambda \eta_\lambda e^{-\eta_\lambda} - \eta_\lambda^2 +
\eta_\lambda$ for all $\lambda \ge 5/2$. -/
theorem eta_endpoint_lem1_gt_one {lam : ℝ} (hlam : 5 / 2 ≤ lam) :
    1 < lam * etaPoisson lam * Real.exp (-etaPoisson lam) - etaPoisson lam ^ 2 +
      etaPoisson lam := by
  have hmono := strictMonoOn_eta_endpoint_lem1.monotoneOn (by norm_num : (2 : ℝ) ≤ 5 / 2)
    (by linarith : (2 : ℝ) ≤ lam) hlam
  obtain ⟨hη_lo, hη_hi⟩ := etaPoisson_five_halves_mem_Ioo
  have hexp := (exp_neg_ge_taylor5 (by norm_num : (0 : ℝ) ≤ 52833 / 100000)).trans
    (Real.exp_le_exp.mpr (neg_le_neg hη_hi.le))
  exact (by nlinarith : 1 < (5 / 2 : ℝ) * etaPoisson (5 / 2) * Real.exp (-etaPoisson (5 / 2)) -
    etaPoisson (5 / 2) ^ 2 + etaPoisson (5 / 2)).trans_le hmono
/-- Endpoint lower bound $0.8699 < \lambda \eta_\lambda e^{-\eta_\lambda} - \eta_\lambda^2 +
\eta_\lambda$ for all $\lambda \ge 2$. -/
theorem eta_endpoint_lem1_gt_at_two {lam : ℝ} (hlam : 2 ≤ lam) :
    8699 / 10000 < lam * etaPoisson lam * Real.exp (-etaPoisson lam) - etaPoisson lam ^ 2 +
      etaPoisson lam := by
  have hmono := strictMonoOn_eta_endpoint_lem1.monotoneOn (le_rfl : (2 : ℝ) ∈ Ici 2) hlam hlam
  obtain ⟨hη_lo, hη_hi⟩ := etaPoisson_two_mem_Ioo
  exact (by nlinarith [exp_neg_eta_two_gt] : (8699 / 10000 : ℝ) <
    2 * etaPoisson 2 * Real.exp (-etaPoisson 2) - etaPoisson 2 ^ 2 + etaPoisson 2).trans_le hmono
/-- Endpoint lower bound $1.1444 < \eta_\lambda (\lambda e^{-\eta_\lambda} + 1)$ for all
$\lambda \ge 2$. -/
theorem eta_endpoint_lem2_gt {lam : ℝ} (hlam : 2 ≤ lam) :
    11444 / 10000 < etaPoisson lam * (lam * Real.exp (-etaPoisson lam) + 1) := by
  have hmono := strictMonoOn_eta_quad_Ici_two 1 0 1 fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have hexp_lb := exp_neg_eta_gt_lb ht0
    have ht1 : 0 < 3 * t * Real.exp (-etaPoisson t) + 1 - t := by nlinarith
    have ht2 : 0 ≤ t ^ 2 * Real.exp (-etaPoisson t) *
        (Real.exp (-etaPoisson t) - 1 + etaPoisson t) :=
      mul_nonneg (by positivity) (by linarith [exp_neg_ge_taylor1 (etaPoisson t)])
    linarith
  have hge := hmono.monotoneOn (le_rfl : (2 : ℝ) ∈ Ici 2) hlam hlam
  nlinarith [etaPoisson_two_mem_Ioo.1, exp_neg_eta_two_gt]
/-- Endpoint lower bound $1.3938 < \lambda \eta_\lambda e^{-\eta_\lambda} - \eta_\lambda^2 +
2 \eta_\lambda$ for all $\lambda \ge 2$. -/
theorem eta_endpoint_lem3_gt {lam : ℝ} (hlam : 2 ≤ lam) :
    13938 / 10000 < lam * etaPoisson lam * Real.exp (-etaPoisson lam) - etaPoisson lam ^ 2 +
      2 * etaPoisson lam := by
  have hmono := strictMonoOn_eta_quad_Ici_two 1 (-1) 2 fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have heta := etaPoisson_pos ht0; have hexp_lb := exp_neg_eta_gt_lb ht0
    have hη_lt1 := etaPoisson_lt_one ht0
    have hexp_lt1 : Real.exp (-etaPoisson t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have ht1 : 0 < 2 * t * (2 * Real.exp (-etaPoisson t) - 1) := by nlinarith
    have ht3 : 0 ≤ 2 * t * etaPoisson t * (1 - Real.exp (-etaPoisson t)) :=
      mul_nonneg (by positivity) (by linarith)
    have ht5 : 0 ≤ t ^ 2 * Real.exp (-etaPoisson t) *
        (Real.exp (-etaPoisson t) - 1 + etaPoisson t) :=
      mul_nonneg (by positivity) (by linarith [exp_neg_ge_taylor1 (etaPoisson t)])
    linarith
  have hge := hmono.monotoneOn (le_rfl : (2 : ℝ) ∈ Ici 2) hlam hlam
  nlinarith [etaPoisson_two_mem_Ioo.1, etaPoisson_two_mem_Ioo.2, exp_neg_eta_two_gt]

end NumericalEnclosures

/-! ### 4. Slope $H'_{2,\lambda}(c_{2,\lambda})$ and critical threshold $\lambda_c$ -/
section CriticalSlopeThreshold

private lemma jumpNormalMap_two_poisson_eq_exp {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    jumpNormalMap (poissonMeasure lam.toNNReal) 2 x =
      Real.exp (lam * (Real.exp (-lam * extPoissonF lam 2 x) -
        Real.exp (lam * extPoissonF lam 1 x - lam * extPoissonF lam 2 x - lam) - 1)) := by
  have hpgf : ∀ t : ℝ, TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal) t =
      Real.exp (lam * (t - 1)) := fun t ↦ by
    rw [TauCeti.Probability.pgf_poissonMeasure, Real.coe_toNNReal lam hlam]
  rw [jumpNormalMap_eq_jumpFVec, jumpNormalComb_jumpFVec_succ _ le_rfl (by omega) 0 x,
    jumpNormalComb_one, jumpNormalComb_one, jumpFVec_zero, jumpFVec_zero,
    jumpFVec_one_apply _ (by omega), jumpFVec_one_apply _ (by omega), jumpF_zero,
    ← extPoissonF_eq_jumpF hlam 1 x, ← extPoissonF_eq_jumpF hlam 2 x, hpgf, hpgf, hpgf]
  congr 2
  have h1 : lam * (1 - extPoissonF lam 2 x - 1) = -lam * extPoissonF lam 2 x := by ring
  have h2 : lam * (extPoissonF lam 1 x - extPoissonF lam 2 x - 1) =
      lam * extPoissonF lam 1 x - lam * extPoissonF lam 2 x - lam := by ring
  rw [h1, h2]
/-- Closed-form identity for the fixed-point slope $H'_{2,\lambda}(c_{2,\lambda})$ in terms of
$\lambda$ and $\eta_\lambda = \lambda c_{2,\lambda}$ for $\lambda > 0$. -/
theorem deriv_jumpNormalMap_two_cPoisson_eq {lam : ℝ} (hlam : 0 < lam) :
    deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) (cPoisson 2 lam) =
      lam ^ 2 * etaPoisson lam ^ 2 * Real.exp (-2 * etaPoisson lam) +
        2 * lam * etaPoisson lam ^ 2 * Real.exp (-etaPoisson lam) -
        lam * etaPoisson lam ^ 3 * Real.exp (-etaPoisson lam) - etaPoisson lam ^ 3 := by
  set c₂ := cPoisson 2 lam
  have hdF1 : HasDerivAt (extPoissonF lam 1) (-lam * extPoissonF lam 1 c₂) c₂ := by
    simpa [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one] using
      hasDerivAt_extPoissonF_eq lam (i := 1) le_rfl c₂
  have hdF2 : HasDerivAt (extPoissonF lam 2)
      (-lam * (lam * extPoissonF lam 1 c₂ + 1) * extPoissonF lam 2 c₂) c₂ := by
    have h := hasDerivAt_extPoissonF_eq lam (i := 2) (by omega) c₂
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton,
      show 2 - 1 = 1 from rfl, pow_one] at h; exact h
  have hdA := (hdF2.const_mul (-lam)).exp
  have hdB := (((hdF1.const_mul lam).sub (hdF2.const_mul lam)).sub_const lam).exp
  have hdH : HasDerivAt (fun x ↦ Real.exp (lam * (Real.exp (-lam * extPoissonF lam 2 x) -
      Real.exp (lam * extPoissonF lam 1 x - lam * extPoissonF lam 2 x - lam) - 1))) _ c₂ :=
    (((hdA.sub hdB).sub_const 1).const_mul lam).exp
  rw [funext (jumpNormalMap_two_poisson_eq_exp hlam.le), hdH.deriv]
  simp only [Pi.sub_apply]
  rw [← jumpNormalMap_two_poisson_eq_exp hlam.le c₂]
  have hHfix : jumpNormalMap (poissonMeasure lam.toNNReal) 2 c₂ = c₂ :=
    jumpNormalMap_jumpFixedPt_eq (poissonMeasure lam.toNNReal)
      (poissonMeasure_real_singleton_zero_pos lam)
      (poissonMeasure_real_singleton_zero_lt_one hlam) (by omega)
  have hF2fix : extPoissonF lam 2 c₂ = c₂ := extPoissonF_cPoisson_eq hlam 2
  have hF1 : extPoissonF lam 1 c₂ = Real.exp (-etaPoisson lam) := by
    rw [extPoissonF_one, etaPoisson_apply]
  have hBfix : Real.exp (lam * extPoissonF lam 1 c₂ - lam * extPoissonF lam 2 c₂ - lam) = c₂ := by
    rw [hF2fix]; conv_rhs => rw [← hF2fix, extPoissonF_succ lam 1 c₂]
    congr 1; ring
  have hAfix : Real.exp (-lam * extPoissonF lam 2 c₂) = Real.exp (-etaPoisson lam) := by
    rw [hF2fix, etaPoisson_apply]; congr 1; simp only [c₂]; ring
  have hexp2 : Real.exp (-2 * etaPoisson lam) = Real.exp (-etaPoisson lam) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hHfix, hBfix, hAfix, hF2fix, hF1, hexp2]; simp only [c₂, etaPoisson_apply]; ring
private def slopePoissonTwo (lam : ℝ) : ℝ :=
  lam ^ 2 * etaPoisson lam ^ 2 * Real.exp (-etaPoisson lam) ^ 2 +
    2 * lam * etaPoisson lam ^ 2 * Real.exp (-etaPoisson lam) -
    lam * etaPoisson lam ^ 3 * Real.exp (-etaPoisson lam) - etaPoisson lam ^ 3
private lemma slopePoissonTwo_eq_deriv {lam : ℝ} (hlam : 0 < lam) :
    slopePoissonTwo lam =
      deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) (cPoisson 2 lam) := by
  rw [deriv_jumpNormalMap_two_cPoisson_eq hlam, slopePoissonTwo,
    show Real.exp (-2 * etaPoisson lam) = Real.exp (-etaPoisson lam) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring]
private lemma continuousOn_slopePoissonTwo : ContinuousOn slopePoissonTwo (Ioi 0) := by
  unfold slopePoissonTwo
  have hc_exp := Real.continuous_exp.comp_continuousOn continuousOn_etaPoisson.neg
  exact (((((continuousOn_id.pow 2).mul (continuousOn_etaPoisson.pow 2)).mul (hc_exp.pow 2)).add
    (((continuousOn_const.mul continuousOn_id).mul (continuousOn_etaPoisson.pow 2)).mul
      hc_exp)).sub ((continuousOn_id.mul (continuousOn_etaPoisson.pow 3)).mul hc_exp)).sub
    (continuousOn_etaPoisson.pow 3)
/-- Strict increase of $\lambda \mapsto H'_{2,\lambda}(c_{2,\lambda})$ on $[1, \infty)$. -/
theorem strictMonoOn_deriv_jumpNormalMap_two_cPoisson :
    StrictMonoOn (fun lam ↦ deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) (cPoisson 2 lam))
      (Ici 1) := by
  have hsmono : StrictMonoOn slopePoissonTwo (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (continuousOn_slopePoissonTwo.mono fun x hx ↦ lt_of_lt_of_le one_pos hx) fun lam hlam ↦ ?_
    rw [interior_Ici, mem_Ioi] at hlam; have hlam0 : 0 < lam := one_pos.trans hlam
    set η := etaPoisson lam; set E := Real.exp (-etaPoisson lam)
    set η' := cPoisson 2 lam * (1 + lam * E - lam) / (1 + lam * η * E + η)
    have hd_eta : HasDerivAt etaPoisson η' lam := hasDerivAt_etaPoisson hlam0
    have hd_E : HasDerivAt (fun t ↦ Real.exp (-etaPoisson t)) (E * -η') lam :=
      hasDerivAt_neg_eta_exp hlam0
    have hd_eta2 := (hd_eta.pow 2).congr_deriv (show _ = 2 * η * η' by simp [η])
    have hd_eta3 := (hd_eta.pow 3).congr_deriv (show _ = 3 * η ^ 2 * η' by simp [η])
    have hd_E2 := (hd_E.pow 2).congr_deriv (show _ = 2 * E * (E * -η') by simp [E])
    have hd_sq := (hasDerivAt_pow 2 lam).congr_deriv (show _ = 2 * lam by ring)
    have hden : 0 < 1 + lam * η * E + η := etaPoisson_denom_pos hlam0
    have hmul : lam * cPoisson 2 lam = η := rfl
    have hd_all : HasDerivAt slopePoissonTwo
        (η ^ 2 * (2 * lam ^ 3 * E ^ 2 * (E - 1 + η) + lam ^ 2 * E * (8 * E - 4) +
            lam ^ 2 * E * (5 * η - 3 * η * E - η ^ 2) + lam * E * (6 - 7 * η) +
            3 * η * (lam - 1)) / (lam * (1 + lam * η * E + η))) lam := by
      refine (((((hd_sq.mul hd_eta2).mul hd_E2).add
        ((((hasDerivAt_id' lam).const_mul 2).mul hd_eta2).mul hd_E)).sub
        (((hasDerivAt_id' lam).mul hd_eta3).mul hd_E)).sub hd_eta3).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply, η']; field_simp [hlam0.ne', hden.ne']
      simp only [η, E]
      linear_combination (2 * lam ^ 2 * η * E ^ 2 - 2 * lam ^ 2 * η ^ 2 * E ^ 2 +
        4 * lam * η * E - 2 * lam * η ^ 2 * E - 3 * lam * η ^ 2 * E + lam * η ^ 3 * E -
        3 * η ^ 2) * (1 + lam * E - lam) * hmul
    rw [hd_all.deriv]
    have hη_pos : 0 < η := etaPoisson_pos hlam0
    have hη_ub : η < 5284 / 10000 := etaPoisson_lt_ub hlam0
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_lt1 : E < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hE_lb : 589547 / 1000000 < E := exp_neg_eta_gt_lb hlam0
    have ht1 : 0 ≤ 2 * lam ^ 3 * E ^ 2 * (E - 1 + η) :=
      mul_nonneg (by positivity) (by linarith [exp_neg_ge_taylor1 η])
    have ht2 : 0 < lam ^ 2 * E * (8 * E - 4) := mul_pos (by positivity) (by linarith)
    have ht3 : 0 < lam ^ 2 * E * (5 * η - 3 * η * E - η ^ 2) := by
      have : 0 < 3 * η * (1 - E) + η * (1 - η) + η := by nlinarith
      exact mul_pos (by positivity) (by linarith)
    have ht4 : 0 < lam * E * (6 - 7 * η) := mul_pos (by positivity) (by linarith)
    have ht5 : 0 < 3 * η * (lam - 1) := mul_pos (by positivity) (by linarith)
    exact div_pos (mul_pos (pow_pos hη_pos 2) (by linarith)) (mul_pos hlam0 hden)
  intro a ha b hb hab; dsimp only
  rw [← slopePoissonTwo_eq_deriv (lt_of_lt_of_le one_pos ha),
    ← slopePoissonTwo_eq_deriv (lt_of_lt_of_le one_pos hb)]
  exact hsmono ha hb hab
private lemma slopePoissonTwo_lt_of_eta_mem {lam η_lo η_hi B : ℝ}
    (hmem : etaPoisson lam ∈ Ioo η_lo η_hi) (hlam : 0 ≤ lam := by norm_num)
    (hη_lo0 : 0 ≤ η_lo := by norm_num) (hη_hi2 : η_hi ≤ 2 := by norm_num)
    (hB : lam ^ 2 * η_hi ^ 2 * taylor8Poly η_lo ^ 2 +
      (2 - η_lo) * lam * η_hi ^ 2 * taylor8Poly η_lo - η_lo ^ 3 < B := by
        unfold taylor8Poly; norm_num) :
    slopePoissonTwo lam < B := by
  set η := etaPoisson lam; set E := Real.exp (-η)
  have hη_pos : 0 ≤ η := le_trans hη_lo0 hmem.1.le
  have hE_ub : E ≤ taylor8Poly η_lo :=
    (Real.exp_le_exp.mpr (neg_le_neg hmem.1.le)).trans (exp_neg_le_taylor8 hη_lo0)
  have hE_pos : 0 ≤ E := (Real.exp_pos _).le
  have h1 : lam ^ 2 * η ^ 2 * E ^ 2 ≤ lam ^ 2 * η_hi ^ 2 * taylor8Poly η_lo ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη_pos hmem.2.le 2) (sq_nonneg lam))
      (pow_le_pow_left₀ hE_pos hE_ub 2) (sq_nonneg E) (by positivity)
  have h2 : (2 - η) * lam * η ^ 2 * E ≤ (2 - η_lo) * lam * η_hi ^ 2 * taylor8Poly η_lo :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hmem.1]) hlam)
      (pow_le_pow_left₀ hη_pos hmem.2.le 2) (sq_nonneg η)
      (mul_nonneg (by linarith [hmem.1, hmem.2, hη_hi2]) hlam)) hE_ub hE_pos
      (mul_nonneg (mul_nonneg (by linarith [hmem.1, hmem.2, hη_hi2]) hlam) (sq_nonneg η_hi))
  have h3 : η_lo ^ 3 ≤ η ^ 3 := pow_le_pow_left₀ hη_lo0 hmem.1.le 3
  have heq : slopePoissonTwo lam =
      lam ^ 2 * η ^ 2 * E ^ 2 + (2 - η) * lam * η ^ 2 * E - η ^ 3 := by
    unfold slopePoissonTwo; ring
  linarith
private lemma slopePoissonTwo_gt_of_eta_mem {lam η_lo η_hi B : ℝ}
    (hmem : etaPoisson lam ∈ Ioo η_lo η_hi) (hlam : 0 ≤ lam := by norm_num)
    (hη_lo0 : 0 ≤ η_lo := by norm_num) (hη_hi2 : η_hi ≤ 2 := by norm_num)
    (ht7_nn : 0 ≤ taylor7Poly η_hi := by unfold taylor7Poly; norm_num)
    (hB : B < lam ^ 2 * η_lo ^ 2 * taylor7Poly η_hi ^ 2 +
      (2 - η_hi) * lam * η_lo ^ 2 * taylor7Poly η_hi - η_hi ^ 3 := by
        unfold taylor7Poly; norm_num) :
    B < slopePoissonTwo lam := by
  set η := etaPoisson lam; set E := Real.exp (-η)
  have hη_hi_nn : 0 ≤ η_hi := le_trans hη_lo0 (hmem.1.trans hmem.2).le
  have hE_lb : taylor7Poly η_hi ≤ E :=
    (exp_neg_ge_taylor7 hη_hi_nn).trans (Real.exp_le_exp.mpr (neg_le_neg hmem.2.le))
  have h1 : lam ^ 2 * η_lo ^ 2 * taylor7Poly η_hi ^ 2 ≤ lam ^ 2 * η ^ 2 * E ^ 2 := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη_lo0 hmem.1.le 2)
      (sq_nonneg lam)) (pow_le_pow_left₀ ht7_nn hE_lb 2) (sq_nonneg _) ?_
    have : 0 ≤ η := le_trans hη_lo0 hmem.1.le; positivity
  have h2 : (2 - η_hi) * lam * η_lo ^ 2 * taylor7Poly η_hi ≤ (2 - η) * lam * η ^ 2 * E :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hmem.2]) hlam)
      (pow_le_pow_left₀ hη_lo0 hmem.1.le 2) (sq_nonneg η_lo)
      (mul_nonneg (by linarith [hmem.2, hη_hi2]) hlam)) hE_lb ht7_nn
      (mul_nonneg (mul_nonneg (by linarith [hmem.2, hη_hi2]) hlam) (sq_nonneg η))
  have h3 : η ^ 3 ≤ η_hi ^ 3 := pow_le_pow_left₀ (le_trans hη_lo0 hmem.1.le) hmem.2.le 3
  have heq : slopePoissonTwo lam =
      lam ^ 2 * η ^ 2 * E ^ 2 + (2 - η) * lam * η ^ 2 * E - η ^ 3 := by
    unfold slopePoissonTwo; ring
  linarith
/-- Certified subcritical slope bound $H'_{2,2}(c_{2,2}) < 0.73 < 1$ at $\lambda = 2$. -/
theorem deriv_jumpNormalMap_two_cPoisson_two_lt :
    deriv (jumpNormalMap (poissonMeasure (2 : ℝ).toNNReal) 2) (cPoisson 2 2) < 73 / 100 := by
  rw [← slopePoissonTwo_eq_deriv (by norm_num)]
  exact slopePoissonTwo_lt_of_eta_mem etaPoisson_two_mem_Ioo
/-- Certified supercritical slope bound $1 < 1.06 < H'_{2,5/2}(c_{2,5/2})$ at $\lambda = 5/2$. -/
theorem deriv_jumpNormalMap_two_cPoisson_five_halves_gt :
    106 / 100 < deriv (jumpNormalMap (poissonMeasure (5 / 2 : ℝ).toNNReal) 2)
      (cPoisson 2 (5 / 2)) := by
  rw [← slopePoissonTwo_eq_deriv (by norm_num)]
  exact slopePoissonTwo_gt_of_eta_mem etaPoisson_five_halves_mem_Ioo
private lemma slopePoissonTwo_lt_one_at_240 : slopePoissonTwo (240 / 100) < 1 := by
  have hc_lo : (22015 / 100000 : ℝ) < cPoisson 2 (240 / 100) :=
    cPoisson_two_gt_of_cert (151339 / 100000)
  have hc_hi : cPoisson 2 (240 / 100) < 22016 / 100000 := cPoisson_two_lt_of_cert (9459 / 6250)
  exact slopePoissonTwo_lt_of_eta_mem (η_lo := 240 / 100 * (22015 / 100000))
    (η_hi := 240 / 100 * (22016 / 100000)) ⟨by rw [etaPoisson_apply]; linarith,
      by rw [etaPoisson_apply]; linarith⟩
private lemma one_lt_slopePoissonTwo_at_242 : 1 < slopePoissonTwo (242 / 100) := by
  have hc_lo : (21834 / 100000 : ℝ) < cPoisson 2 (242 / 100) :=
    cPoisson_two_gt_of_cert (76083 / 50000)
  have hc_hi : cPoisson 2 (242 / 100) < 21835 / 100000 := cPoisson_two_lt_of_cert (152171 / 100000)
  exact slopePoissonTwo_gt_of_eta_mem (η_lo := 242 / 100 * (21834 / 100000))
    (η_hi := 242 / 100 * (21835 / 100000)) ⟨by rw [etaPoisson_apply]; linarith,
      by rw [etaPoisson_apply]; linarith⟩
private lemma exists_lambdaCrit_in_Ioo :
    ∃ lam ∈ Ioo (240 / 100 : ℝ) (242 / 100),
      deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) (cPoisson 2 lam) = 1 := by
  obtain ⟨lam, hmem, hroot⟩ := intermediate_value_Icc (by norm_num)
    (continuousOn_slopePoissonTwo.mono fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1)
    ⟨slopePoissonTwo_lt_one_at_240.le, one_lt_slopePoissonTwo_at_242.le⟩
  have hne_lo : lam ≠ 240 / 100 := by rintro rfl; linarith [slopePoissonTwo_lt_one_at_240]
  have hne_hi : lam ≠ 242 / 100 := by rintro rfl; linarith [one_lt_slopePoissonTwo_at_242]
  refine ⟨lam, ⟨lt_of_le_of_ne hmem.1 hne_lo.symm, lt_of_le_of_ne hmem.2 hne_hi⟩, ?_⟩
  rwa [← slopePoissonTwo_eq_deriv (lt_of_lt_of_le (by norm_num) hmem.1)]
/-- Existence and uniqueness of the critical Poisson parameter $\lambda_c \in [1, \infty)$ at
which $H'_{2,\lambda_c}(c_{2,\lambda_c}) = 1$. -/
theorem existsUnique_lambdaCrit :
    ∃! lam ∈ Ici (1 : ℝ),
      deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) (cPoisson 2 lam) = 1 := by
  obtain ⟨lam, hmem, hroot⟩ := exists_lambdaCrit_in_Ioo
  have h1 : (1 : ℝ) ≤ lam := le_trans (by norm_num) hmem.1.le
  exact ⟨lam, ⟨h1, hroot⟩, fun _ ⟨hy1, hy_root⟩ ↦
    strictMonoOn_deriv_jumpNormalMap_two_cPoisson.injOn hy1 h1 (hy_root.trans hroot.symm)⟩
/-- Critical threshold $\lambda_c \ge 1$ where $H'_{2,\lambda_c}(c_{2,\lambda_c}) = 1$. -/
def lambdaCrit : ℝ := Classical.choose existsUnique_lambdaCrit.exists
/-- Definitional unfolding of `lambdaCrit`. -/
theorem lambdaCrit_def : lambdaCrit = Classical.choose existsUnique_lambdaCrit.exists := rfl
/-- Lower bound $1 \le \lambda_c$. -/
theorem lambdaCrit_ge_one : 1 ≤ lambdaCrit :=
  (Classical.choose_spec existsUnique_lambdaCrit.exists).1
/-- Critical-slope equation $H'_{2,\lambda_c}(c_{2,\lambda_c}) = 1$. -/
theorem deriv_jumpNormalMap_two_cPoisson_lambdaCrit :
    deriv (jumpNormalMap (poissonMeasure lambdaCrit.toNNReal) 2) (cPoisson 2 lambdaCrit) = 1 :=
  (Classical.choose_spec existsUnique_lambdaCrit.exists).2
/-- Certified tight enclosure $\lambda_c \in (2.40, 2.42)$. -/
theorem lambdaCrit_mem_Ioo : lambdaCrit ∈ Ioo (240 / 100 : ℝ) (242 / 100) := by
  obtain ⟨lam, hmem, hroot⟩ := exists_lambdaCrit_in_Ioo
  have h1 : (1 : ℝ) ≤ lam := le_trans (by norm_num) hmem.1.le
  rwa [existsUnique_lambdaCrit.unique
    ⟨lambdaCrit_ge_one, deriv_jumpNormalMap_two_cPoisson_lambdaCrit⟩ ⟨h1, hroot⟩]
/-- Strict lower bound $2 < \lambda_c$. -/
theorem two_lt_lambdaCrit : 2 < lambdaCrit := by linarith [lambdaCrit_mem_Ioo.1]
/-- Strict upper bound $\lambda_c < 5/2$. -/
theorem lambdaCrit_lt_five_halves : lambdaCrit < 5 / 2 := by linarith [lambdaCrit_mem_Ioo.2]
/-- Subcritical slope bound $H'_{2,\lambda}(c_{2,\lambda}) < 1$ for $1 \le \lambda < \lambda_c$. -/
theorem deriv_jumpNormalMap_two_cPoisson_lt_one {lam : ℝ} (h1 : 1 ≤ lam)
    (hlt : lam < lambdaCrit) :
    deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) (cPoisson 2 lam) < 1 := by
  rw [← deriv_jumpNormalMap_two_cPoisson_lambdaCrit]
  exact strictMonoOn_deriv_jumpNormalMap_two_cPoisson h1 lambdaCrit_ge_one hlt
/-- Supercritical slope bound $1 < H'_{2,\lambda}(c_{2,\lambda})$ for $\lambda > \lambda_c$. -/
theorem one_lt_deriv_jumpNormalMap_two_cPoisson {lam : ℝ} (hgt : lambdaCrit < lam) :
    1 < deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) (cPoisson 2 lam) := by
  rw [← deriv_jumpNormalMap_two_cPoisson_lambdaCrit]
  exact strictMonoOn_deriv_jumpNormalMap_two_cPoisson lambdaCrit_ge_one
    (lambdaCrit_ge_one.trans hgt.le) hgt
end CriticalSlopeThreshold
end Papers.arxiv_2205_02124
