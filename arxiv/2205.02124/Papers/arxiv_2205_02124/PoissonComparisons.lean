module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v1), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02124.PoissonAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Comparisons for $k$-Jump Normal and Mis\`{e}re Galton–Watson Games

Asymptotic decay and outcome-probability comparisons for $1$-jump and $2$-jump normal and
mis\`{e}re games on rooted Galton–Watson trees with $\mathrm{Poisson}(\lambda)$ offspring
distribution as $\lambda \to \infty$:

1. **Closed-form Poisson maps and $H_{1,\lambda}$ convexity**:
   `jumpNormalMap_one_poisson_eq`, `jumpNormalComb_two_poisson_eq`,
   `jumpNormalMap_two_poisson_formula`, `jumpMisereComb_two_poisson_eq`,
   `jumpMisereMap_two_poisson_formula`, `cPoisson_one_lt_log_div`,
   `one_lt_mul_exp_neg_of_mem_Icc_cPoisson_one`, `strictConvexOn_jumpNormalMap_one_poisson`,
   `nl_lt_of_jumpNormalMap_lt`, `nl_one_poisson_lt_of_jumpNormalMap_lt`.
2. **Super-polynomial decay of $\nl_{2,\lambda}$**:
   `jumpNormalMap_two_poisson_div_pow_lt` and `tendsto_pow_mul_nl_two_poisson_zero`.
3. **First normal comparison $\nl_{2,\lambda} \le \nl_{1,\lambda}$**:
   `nlIn_two_le_nlIn_one_poisson` and `nl_two_le_nl_one_poisson`.
4. **Mis\`{e}re vs normal $2$-jump comparisons and $\ml_{2,\lambda}$ decay**:
   `pgf_gamma_nl_two_poisson_lt`, `mlIn_two_le_nlIn_two_poisson`, `mlIn_two_lt_nlIn_two_poisson`,
   `ml_two_le_nl_two_poisson`, `nd_two_lt_md_two_poisson`, `nl_two_lt_nw_two_poisson`,
   `misere_normal_comparison_two_poisson`, and `tendsto_pow_mul_ml_two_poisson_zero`.
5. **1-jump vs 2-jump normal comparisons and joint non-vacuity**:
   `nl_one_lt_mul_nl_two_poisson`, `nd_two_lt_nd_one_poisson`, `nw_one_lt_nw_two_poisson`,
   `compare_one_vs_two_poisson`, and `poissonComparisons_nonvacuous`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v1`):
  Theorem `\label{lem:decay_rate_nl_{2,lambda}}` (L295–297),
  Theorem `\label{main:misere_normal_comparison}` (L300–301),
  Remark `\label{rem:ml_{2}_decay_rate}` (L302–304),
  Theorem `\label{main:compare_1_vs_2}` (L305–307),
  \S8 (`\label{sec:misere_normal_comparison}`, L943–1089),
  \S9 (`\label{sec:compare_1_vs_2}`, L1091–1134),
  Appendix D (`\label{appsec:misere_normal_comparison}`, L1710–1737).

## Formalization Notes

- None affecting statement truth. In the source proof of `\label{main:misere_normal_comparison}`
  (L1044–1045), the inequality `exp(... + \lambda e^{\lambda e^{-\lambda}} - \lambda) < exp(...)`
  drops a nonnegative term in the wrong direction; the exact expression at L1044 already equals
  the mis\`{e}re PGF bound established at L984–989 (`pgf_gamma_nl_two_poisson_lt`), so both
  arguments share that single reusable lemma without the intermediate sign slip.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 1. Elementary Poisson & exponential helpers -/
section Helpers

private lemma poissonMeasure_real_zero_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    (poissonMeasure lam.toNNReal).real {0} = Real.exp (-lam) := by
  rw [TauCeti.Probability.poissonMeasure_real_singleton_zero, Real.coe_toNNReal lam hlam]

private lemma poissonMeasure_real_zero_pos (lam : ℝ) :
    0 < (poissonMeasure lam.toNNReal).real {0} := by
  rw [TauCeti.Probability.poissonMeasure_real_singleton_zero]; exact Real.exp_pos _

private lemma poissonMeasure_real_zero_lt_one {lam : ℝ} (hlam : 0 < lam) :
    (poissonMeasure lam.toNNReal).real {0} < 1 := by
  rw [poissonMeasure_real_zero_eq hlam.le, Real.exp_lt_one_iff]; linarith

private lemma pgf_poissonMeasure_eq {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    TauCeti.Probability.pgf id (poissonMeasure lam.toNNReal) t = Real.exp (lam * (t - 1)) := by
  rw [TauCeti.Probability.pgf_poissonMeasure, Real.coe_toNNReal lam hlam]

private lemma exp_neg_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have hd := (((hasDerivAt_id t).const_sub (1 : ℝ)).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_id t).neg.exp)
    exact hd.congr_deriv (by norm_num)
  have hf_mono : Monotone f := monotone_of_deriv_nonneg (fun t ↦ (hf_deriv t).differentiableAt)
    fun t ↦ by rw [(hf_deriv t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f x := hf_mono hx
  dsimp only [f] at h0; norm_num at h0; linarith

private lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith

private lemma mul_exp_neg_le_exp_neg_one (lam : ℝ) : lam * Real.exp (-lam) ≤ Real.exp (-1) := by
  have h1 : lam ≤ Real.exp (lam - 1) := by linarith [Real.add_one_le_exp (lam - 1)]
  calc lam * Real.exp (-lam)
      ≤ Real.exp (lam - 1) * Real.exp (-lam) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-lam)).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

private lemma tendsto_pow_mul_exp_neg_mul_zero (t : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ lam ^ t * Real.exp (-c * lam)) atTop (𝓝 0) := by
  have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero t).comp
    (tendsto_id.const_mul_atTop hc)
  have hscale : (fun lam : ℝ ↦ lam ^ t * Real.exp (-c * lam)) =
      fun lam : ℝ ↦ c⁻¹ ^ t * ((c * lam) ^ t * Real.exp (-(c * lam))) := by
    ext lam
    calc lam ^ t * Real.exp (-c * lam)
        = (c⁻¹ * c) ^ t * lam ^ t * Real.exp (-c * lam) := by
          rw [inv_mul_cancel₀ hc.ne', one_pow, one_mul]
      _ = c⁻¹ ^ t * ((c * lam) ^ t * Real.exp (-(c * lam))) := by
          rw [mul_pow, mul_pow, show -(c * lam) = -c * lam by ring]; ring
  rw [hscale]; simpa using hbase.const_mul (c⁻¹ ^ t)

end Helpers

/-! ### 2. Closed-form Poisson maps and strict convexity of $H_{1,\lambda}$ -/
section PoissonFormulasAndConvexity

/-- Closed-form expression for the $1$-jump normal map under $\mathrm{Poisson}(\lambda)$:
$H_{1,\lambda}(x) = \exp(-\lambda e^{-\lambda x})$ for $\lambda \ge 0$. -/
theorem jumpNormalMap_one_poisson_eq {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    jumpNormalMap (poissonMeasure lam.toNNReal) 1 x = Real.exp (-lam * Real.exp (-lam * x)) := by
  rw [jumpNormalMap_one_eq, pgf_poissonMeasure_eq hlam, pgf_poissonMeasure_eq hlam]
  ring_nf

/-- Closed-form expression for the $2$-jump normal combinator evaluated along `jumpFVec` under
$\mathrm{Poisson}(\lambda)$ for $\lambda \ge 0$. -/
theorem jumpNormalComb_two_poisson_eq {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    jumpNormalComb (poissonMeasure lam.toNNReal) 2
        (jumpFVec (poissonMeasure lam.toNNReal) 2 2 0 x) =
      Real.exp (-lam * extPoissonF lam 2 x) * (1 - Real.exp (lam * extPoissonF lam 1 x - lam)) := by
  rw [jumpNormalComb_jumpFVec_succ _ le_rfl (by omega) 0 x,
    jumpNormalComb_one, jumpNormalComb_one, jumpFVec_zero, jumpFVec_zero,
    jumpFVec_one_apply _ (by omega), jumpFVec_one_apply _ (by omega),
    jumpF_zero, ← extPoissonF_eq_jumpF hlam 1 x, ← extPoissonF_eq_jumpF hlam 2 x,
    pgf_poissonMeasure_eq hlam, pgf_poissonMeasure_eq hlam]
  have h1 : lam * (1 - extPoissonF lam 2 x - 1) = -lam * extPoissonF lam 2 x := by ring
  have h2 : lam * (extPoissonF lam 1 x - extPoissonF lam 2 x - 1) =
      -lam * extPoissonF lam 2 x + (lam * extPoissonF lam 1 x - lam) := by ring
  rw [h1, h2, Real.exp_add]; ring

/-- Closed-form formula for the $2$-jump normal map $H_{2,\lambda}(x)$ under
$\mathrm{Poisson}(\lambda)$ for $\lambda \ge 0$. -/
theorem jumpNormalMap_two_poisson_formula {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    jumpNormalMap (poissonMeasure lam.toNNReal) 2 x =
      Real.exp (lam * (Real.exp (-lam * extPoissonF lam 2 x) *
        (1 - Real.exp (lam * extPoissonF lam 1 x - lam)) - 1)) := by
  rw [jumpNormalMap_eq_jumpFVec, jumpNormalComb_two_poisson_eq hlam, pgf_poissonMeasure_eq hlam]

/-- Scaling relation between the $2$-jump mis\`{e}re and normal combinators under
$\mathrm{Poisson}(\lambda)$: $\gamma_2 = \exp(\lambda e^{-\lambda}) g_2$ for $\lambda \ge 0$. -/
theorem jumpMisereComb_two_poisson_eq {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    jumpMisereComb (poissonMeasure lam.toNNReal) 2
        (jumpFVec (poissonMeasure lam.toNNReal) 2 2 0 x) =
      Real.exp (lam * Real.exp (-lam)) *
        jumpNormalComb (poissonMeasure lam.toNNReal) 2
          (jumpFVec (poissonMeasure lam.toNNReal) 2 2 0 x) := by
  let μ := poissonMeasure lam.toNNReal
  rw [jumpMisereComb_jumpFVec_succ _ le_rfl (by omega) 0 x,
    jumpNormalComb_jumpFVec_succ _ le_rfl (by omega) 0 x,
    jumpMisereComb_one, jumpMisereComb_one, jumpNormalComb_one, jumpNormalComb_one,
    poissonMeasure_real_zero_eq hlam, pgf_poissonMeasure_eq hlam, pgf_poissonMeasure_eq hlam,
    pgf_poissonMeasure_eq hlam, pgf_poissonMeasure_eq hlam]
  have hshift : ∀ y : ℝ, Real.exp (lam * (Real.exp (-lam) + y - 1)) =
      Real.exp (lam * Real.exp (-lam)) * Real.exp (lam * (y - 1)) := fun y ↦ by
    rw [← Real.exp_add]; congr 1; ring
  rw [hshift, hshift]; ring

/-- Closed-form formula for the $2$-jump mis\`{e}re map $J_{2,\lambda}(x)$ under
$\mathrm{Poisson}(\lambda)$ for $\lambda \ge 0$. -/
theorem jumpMisereMap_two_poisson_formula {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    jumpMisereMap (poissonMeasure lam.toNNReal) 2 x =
      Real.exp (lam * (Real.exp (lam * Real.exp (-lam)) *
          jumpNormalComb (poissonMeasure lam.toNNReal) 2
            (jumpFVec (poissonMeasure lam.toNNReal) 2 2 0 x) +
          Real.exp (-lam) - 1)) - Real.exp (-lam) := by
  rw [jumpMisereMap_eq_jumpFVec, jumpMisereComb_two_poisson_eq hlam,
    poissonMeasure_real_zero_eq hlam, pgf_poissonMeasure_eq hlam]
  congr 2; ring

/-- For $\lambda > e$, the $1$-jump fixed point satisfies $c_{1,\lambda} < (\log \lambda)/\lambda$.
-/
theorem cPoisson_one_lt_log_div {lam : ℝ} (hlam : Real.exp 1 < lam) :
    cPoisson 1 lam < Real.log lam / lam := by
  have hlam_pos : 0 < lam := (Real.exp_pos 1).trans hlam
  have hlog_gt : 1 < Real.log lam := (Real.lt_log_iff_exp_lt hlam_pos).mpr hlam
  have hF_eval : extPoissonF lam 1 (Real.log lam / lam) = 1 / lam := by
    have harg : -(lam * (Real.log lam / lam)) = -Real.log lam := by field_simp [hlam_pos.ne']
    rw [extPoissonF_one, harg, Real.exp_neg, Real.exp_log hlam_pos, one_div]
  have hF_lt : extPoissonF lam 1 (Real.log lam / lam) < Real.log lam / lam := by
    rw [hF_eval]; exact div_lt_div_of_pos_right hlog_gt hlam_pos
  by_contra hle; push Not at hle
  have hanti := extPoissonF_antitone hlam_pos.le 1 hle
  rw [extPoissonF_cPoisson_eq hlam_pos 1] at hanti
  linarith

/-- For $\lambda > e$ and $x \in [0, c_{1,\lambda}]$, $\lambda e^{-\lambda x} > 1$. -/
theorem one_lt_mul_exp_neg_of_mem_Icc_cPoisson_one {lam : ℝ} (hlam : Real.exp 1 < lam)
    {x : ℝ} (hx : x ∈ Icc 0 (cPoisson 1 lam)) : 1 < lam * Real.exp (-lam * x) := by
  have hlam_pos : 0 < lam := (Real.exp_pos 1).trans hlam
  have hx_lt : x < Real.log lam / lam := hx.2.trans_lt (cPoisson_one_lt_log_div hlam)
  have hmul_lt : lam * x < Real.log lam := by
    rw [mul_comm]; exact (lt_div_iff₀ hlam_pos).mp hx_lt
  have hexp_lt : lam⁻¹ < Real.exp (-lam * x) := by
    nth_rw 1 [← Real.exp_log hlam_pos]
    rw [← Real.exp_neg, neg_mul]
    exact Real.exp_lt_exp.mpr (by linarith)
  calc (1 : ℝ) = lam * lam⁻¹ := (mul_inv_cancel₀ hlam_pos.ne').symm
    _ < lam * Real.exp (-lam * x) := mul_lt_mul_of_pos_left hexp_lt hlam_pos

/-- Explicit first derivative of $H_{1,\lambda}$ for $\lambda \ge 0$. -/
theorem deriv_jumpNormalMap_one_poisson_eq {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 1) x =
      lam ^ 2 * Real.exp (-lam * x - lam * Real.exp (-lam * x)) := by
  have hfun : jumpNormalMap (poissonMeasure lam.toNNReal) 1 =
      fun t ↦ Real.exp (-lam * Real.exp (-lam * t)) :=
    funext (jumpNormalMap_one_poisson_eq hlam)
  rw [hfun]
  have harg : HasDerivAt (fun t ↦ -lam * Real.exp (-lam * t))
      (lam ^ 2 * Real.exp (-lam * x)) x := by
    have hd1 : HasDerivAt (fun t ↦ -lam * t) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    exact ((hd1.exp).const_mul (-lam)).congr_deriv (by ring)
  have hexp := harg.exp
  rw [hexp.deriv, mul_comm, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Strict convexity of $H_{1,\lambda}$ on $[0, c_{1,\lambda}]$ for all $\lambda > e$. -/
theorem strictConvexOn_jumpNormalMap_one_poisson {lam : ℝ} (hlam : Real.exp 1 < lam) :
    StrictConvexOn ℝ (Icc 0 (cPoisson 1 lam)) (jumpNormalMap (poissonMeasure lam.toNNReal) 1) := by
  have hlam_pos : 0 < lam := (Real.exp_pos 1).trans hlam
  have hfun : jumpNormalMap (poissonMeasure lam.toNNReal) 1 =
      fun t ↦ Real.exp (-lam * Real.exp (-lam * t)) :=
    funext (jumpNormalMap_one_poisson_eq hlam_pos.le)
  have hcont : ContinuousOn (jumpNormalMap (poissonMeasure lam.toNNReal) 1)
      (Icc 0 (cPoisson 1 lam)) := by
    rw [hfun]; fun_prop
  have hderiv1 : deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 1) =
      fun t ↦ lam ^ 2 * Real.exp (-lam * t - lam * Real.exp (-lam * t)) :=
    funext (deriv_jumpNormalMap_one_poisson_eq hlam_pos.le)
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (cPoisson 1 lam)) hcont fun x hx ↦ ?_
  have hx_mem : x ∈ Icc 0 (cPoisson 1 lam) := interior_subset hx
  have hd_arg : HasDerivAt (fun t ↦ -lam * t - lam * Real.exp (-lam * t))
      (lam * (lam * Real.exp (-lam * x) - 1)) x := by
    have h1 : HasDerivAt (fun t ↦ -lam * t) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    have h2 : HasDerivAt (fun t ↦ lam * Real.exp (-lam * t))
        (lam * (Real.exp (-lam * x) * (-lam))) x :=
      (h1.exp).const_mul lam
    exact (h1.sub h2).congr_deriv (by ring)
  have hd2 : HasDerivAt (deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 1))
      (lam ^ 3 * (lam * Real.exp (-lam * x) - 1) *
        Real.exp (-lam * x - lam * Real.exp (-lam * x))) x := by
    rw [hderiv1]
    exact (hd_arg.exp.const_mul (lam ^ 2)).congr_deriv (by ring)
  rw [show (deriv^[2] (jumpNormalMap (poissonMeasure lam.toNNReal) 1)) x =
      deriv (deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 1)) x by rfl, hd2.deriv]
  have hgt : 0 < lam * Real.exp (-lam * x) - 1 :=
    sub_pos.mpr (one_lt_mul_exp_neg_of_mem_Icc_cPoisson_one hlam hx_mem)
  positivity

/-- General least-fixed-point upper bound: if $0 < y \le c_{k-1}$ and $H_k(y) < y$, then
$\nl_k < y$. -/
theorem nl_lt_of_jumpNormalMap_lt (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hy0 : 0 < y) (hyc : y ≤ jumpFixedPt μ (k - 1)) (hyH : jumpNormalMap μ k y < y) :
    nl μ k < y := by
  have hcont : ContinuousOn (jumpNormalMap μ k) (Icc 0 y) :=
    (continuousOn_jumpNormalMap μ hμ0 hμ0_lt hk).mono (Icc_subset_Icc_right hyc)
  have h0 : 0 < jumpNormalMap μ k 0 := by rw [jumpNormalMap_zero_arg]; exact hμ0
  refine lt_of_isMin_fixedPt_of_lt hcont hy0 h0 hyH fun z hz hz_fix ↦ ?_
  exact (nl_isLeast_fixedPt μ hμ0 hμ0_lt hk).2 ⟨⟨hz.1, hz.2.le.trans hyc⟩, hz_fix⟩

/-- Poisson $1$-jump fixed-point upper bound: if $\lambda > 0$, $0 < y \le 1$, and
$H_{1,\lambda}(y) < y$, then $\nl_{1,\lambda} < y$. -/
theorem nl_one_poisson_lt_of_jumpNormalMap_lt {lam y : ℝ} (hlam : 0 < lam) (hy0 : 0 < y)
    (hy1 : y ≤ 1) (hyH : jumpNormalMap (poissonMeasure lam.toNNReal) 1 y < y) :
    nl (poissonMeasure lam.toNNReal) 1 < y :=
  nl_lt_of_jumpNormalMap_lt (poissonMeasure lam.toNNReal) (poissonMeasure_real_zero_pos lam)
    (poissonMeasure_real_zero_lt_one hlam) le_rfl hy0 (by simpa [jumpFixedPt_zero] using hy1) hyH

end PoissonFormulasAndConvexity

/-! ### 3. Super-polynomial decay of $\nl_{2,\lambda}$ -/
section DecayRateNlTwo

/-- For any $c > 0$ and $i \ge 2$, $H_{2,\lambda}(c / \lambda^i) < c / \lambda^i$ for all
sufficiently large $\lambda$. -/
theorem jumpNormalMap_two_poisson_div_pow_lt (c : ℝ) (hc : 0 < c) {i : ℕ} (hi : 2 ≤ i) :
    ∀ᶠ lam : ℝ in atTop,
      jumpNormalMap (poissonMeasure lam.toNNReal) 2 (c / lam ^ i) < c / lam ^ i := by
  let M : ℝ := Real.exp (-2 * c)
  have hM : 0 < M := Real.exp_pos (-2 * c)
  have ht1 : Tendsto (fun lam : ℝ ↦ c * (lam * Real.exp (-lam * M))) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_mul_zero 1 hM).const_mul c
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have ht2 : Tendsto (fun lam : ℝ ↦ lam ^ i * Real.exp (-(1 / 2 : ℝ) * lam)) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_mul_zero i (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    ht1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ht2.eventually (gt_mem_nhds hc)] with lam hlam ht1_lt ht2_lt
  have hlam_pos : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hx_nn : 0 ≤ c / lam ^ i := by positivity
  have hF1 : extPoissonF lam 1 (c / lam ^ i) = Real.exp (-(c / lam ^ (i - 1))) := by
    rw [extPoissonF_one, show lam * (c / lam ^ i) = c / lam ^ (i - 1) by
      rw [show lam ^ i = lam * lam ^ (i - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      field_simp [hlam_pos.ne']]
  have hF1_lb : 1 - c / lam ^ (i - 1) ≤ extPoissonF lam 1 (c / lam ^ i) := by
    rw [hF1]; linarith [Real.add_one_le_exp (-(c / lam ^ (i - 1)))]
  have hF2_lb : M ≤ extPoissonF lam 2 (c / lam ^ i) := by
    rw [extPoissonF_succ]; dsimp only [M]; rw [Real.exp_le_exp]
    have hpow1 : lam * (c / lam ^ (i - 1)) = c / lam ^ (i - 2) := by
      rw [show lam ^ (i - 1) = lam * lam ^ (i - 2) by
        rw [show i - 1 = (i - 2) + 1 from by omega, pow_succ']]
      field_simp [hlam_pos.ne']
    have hpow2 : lam * (c / lam ^ i) = c / lam ^ (i - 1) := by
      rw [show lam ^ i = lam * lam ^ (i - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      field_simp [hlam_pos.ne']
    have hc1 : c / lam ^ (i - 2) ≤ c := div_le_self hc.le (one_le_pow₀ hlam1)
    have hc2 : c / lam ^ (i - 1) ≤ c := div_le_self hc.le (one_le_pow₀ hlam1)
    calc -2 * c = -(c + c) := by ring
      _ ≤ -(c / lam ^ (i - 2) + c / lam ^ (i - 1)) := by linarith
      _ = lam * ((1 - c / lam ^ (i - 1)) - c / lam ^ i - 1) := by
        rw [mul_sub, mul_sub, mul_sub, mul_one, hpow1, hpow2]; ring
      _ ≤ lam * (extPoissonF lam 1 (c / lam ^ i) - c / lam ^ i - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
  have h1m_nn : 0 ≤ 1 - Real.exp (lam * extPoissonF lam 1 (c / lam ^ i) - lam) := by
    have hF1_le : extPoissonF lam 1 (c / lam ^ i) ≤ 1 := extPoissonF_le_one hlam_pos.le 1 hx_nn
    rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith
  have h1m_ub : 1 - Real.exp (lam * extPoissonF lam 1 (c / lam ^ i) - lam) ≤ c / lam ^ (i - 2) := by
    have hstep1 : 1 - Real.exp (lam * extPoissonF lam 1 (c / lam ^ i) - lam) ≤
        lam * (1 - extPoissonF lam 1 (c / lam ^ i)) := by
      have h := Real.add_one_le_exp (lam * extPoissonF lam 1 (c / lam ^ i) - lam)
      linarith
    have hstep2 : 1 - extPoissonF lam 1 (c / lam ^ i) ≤ c / lam ^ (i - 1) := by linarith
    have hpow1 : lam * (c / lam ^ (i - 1)) = c / lam ^ (i - 2) := by
      rw [show lam ^ (i - 1) = lam * lam ^ (i - 2) by
        rw [show i - 1 = (i - 2) + 1 from by omega, pow_succ']]
      field_simp [hlam_pos.ne']
    calc 1 - Real.exp (lam * extPoissonF lam 1 (c / lam ^ i) - lam)
        ≤ lam * (1 - extPoissonF lam 1 (c / lam ^ i)) := hstep1
      _ ≤ lam * (c / lam ^ (i - 1)) := mul_le_mul_of_nonneg_left hstep2 hlam_pos.le
      _ = c / lam ^ (i - 2) := hpow1
  have hexp_F2 : Real.exp (-lam * extPoissonF lam 2 (c / lam ^ i)) ≤ Real.exp (-lam * M) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod_ub : Real.exp (-lam * extPoissonF lam 2 (c / lam ^ i)) *
        (1 - Real.exp (lam * extPoissonF lam 1 (c / lam ^ i) - lam)) ≤
      Real.exp (-lam * M) * (c / lam ^ (i - 2)) :=
    mul_le_mul hexp_F2 h1m_ub h1m_nn (Real.exp_pos _).le
  have harg_ub : lam * (Real.exp (-lam * extPoissonF lam 2 (c / lam ^ i)) *
        (1 - Real.exp (lam * extPoissonF lam 1 (c / lam ^ i) - lam)) - 1) ≤
      -(1 / 2 : ℝ) * lam := by
    have hpow_ge : (1 : ℝ) ≤ lam ^ (i - 2) := one_le_pow₀ hlam1
    have hdiv_le : c / lam ^ (i - 2) ≤ c := div_le_self hc.le hpow_ge
    have hc_prod : lam * (Real.exp (-lam * M) * (c / lam ^ (i - 2))) ≤
        c * (lam * Real.exp (-lam * M)) := by
      calc lam * (Real.exp (-lam * M) * (c / lam ^ (i - 2)))
          = (c / lam ^ (i - 2)) * (lam * Real.exp (-lam * M)) := by ring
        _ ≤ c * (lam * Real.exp (-lam * M)) := by
          exact mul_le_mul_of_nonneg_right hdiv_le (mul_nonneg hlam_pos.le (Real.exp_pos _).le)
    calc lam * (Real.exp (-lam * extPoissonF lam 2 (c / lam ^ i)) *
            (1 - Real.exp (lam * extPoissonF lam 1 (c / lam ^ i) - lam)) - 1)
        ≤ lam * (Real.exp (-lam * M) * (c / lam ^ (i - 2)) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
      _ = lam * (Real.exp (-lam * M) * (c / lam ^ (i - 2))) - lam := by ring
      _ ≤ c * (lam * Real.exp (-lam * M)) - lam := by linarith
      _ ≤ 1 - lam := by linarith
      _ ≤ -(1 / 2 : ℝ) * lam := by linarith
  have hH_le : jumpNormalMap (poissonMeasure lam.toNNReal) 2 (c / lam ^ i) ≤
      Real.exp (-(1 / 2 : ℝ) * lam) := by
    rw [jumpNormalMap_two_poisson_formula hlam_pos.le]; exact Real.exp_le_exp.mpr harg_ub
  have hexp_lt : Real.exp (-(1 / 2 : ℝ) * lam) < c / lam ^ i :=
    (lt_div_iff₀ (pow_pos hlam_pos i)).mpr (by linarith)
  exact hH_le.trans_lt hexp_lt

/-- Super-polynomial decay of $\nl_{2,\lambda}$:
$\lim_{\lambda \to \infty} \lambda^i \nl_{2,\lambda} = 0$ for all $i \in \mathbb{N}$. -/
theorem tendsto_pow_mul_nl_two_poisson_zero (i : ℕ) :
    Tendsto (fun lam : ℝ ↦ lam ^ i * nl (poissonMeasure lam.toNNReal) 2) atTop (𝓝 0) := by
  rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
  · obtain rfl : i = 0 := by omega
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_cPoisson_zero (by omega : 1 ≤ 2)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      rw [pow_zero, one_mul, nl_def]; exact measureReal_nonneg
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [pow_zero, one_mul]
      exact nl_le_jumpFixedPt _ (poissonMeasure_real_zero_pos lam)
        (poissonMeasure_real_zero_lt_one hlam) (by omega)
  · simpa using tendsto_pow_mul_nl_poisson_zero 2 (by omega)
  · rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hnn : 0 ≤ lam ^ i * nl (poissonMeasure lam.toNNReal) 2 :=
        mul_nonneg (pow_nonneg hlam.le i) (by rw [nl_def]; exact measureReal_nonneg)
      exact ha.trans_le hnn
    · have hc_atTop := (tendsto_pow_mul_cPoisson_atTop (k := 1) le_rfl).eventually
        (eventually_gt_atTop c)
      filter_upwards [eventually_ge_atTop (1 : ℝ), hc_atTop,
        jumpNormalMap_two_poisson_div_pow_lt c hc hi2] with lam hlam hc1 hH_lt
      have hlam_pos : 0 < lam := by linarith
      have hy_pos : 0 < c / lam ^ i := by positivity
      have hy_le : c / lam ^ i ≤ jumpFixedPt (poissonMeasure lam.toNNReal) (2 - 1) := by
        have hpow_le : lam ^ 1 ≤ lam ^ i := pow_le_pow_right₀ hlam (by omega)
        have h1 : c / lam ^ i ≤ c / lam :=
          div_le_div_of_nonneg_left hc.le hlam_pos (by simpa using hpow_le)
        have h2 : c / lam < cPoisson 1 lam := (div_lt_iff₀ hlam_pos).mpr (by linarith)
        exact h1.trans h2.le
      have hnl_lt := nl_lt_of_jumpNormalMap_lt (poissonMeasure lam.toNNReal)
        (poissonMeasure_real_zero_pos lam) (poissonMeasure_real_zero_lt_one hlam_pos)
        (by omega : 1 ≤ 2) hy_pos hy_le hH_lt
      rw [mul_comm]
      exact (lt_div_iff₀ (pow_pos hlam_pos i)).mp hnl_lt

end DecayRateNlTwo

/-! ### 4. First 1-vs-2 normal comparison: $\nl_{2,\lambda} \le \nl_{1,\lambda}$ -/
section NormalOneVsTwoFirst

/-- Uniform-in-$n$ finite-horizon bound $\nl_{2,\lambda}^{(n)} \le \nl_{1,\lambda}^{(n)}$ for all
$n \in \mathbb{N}$ when $\lambda$ is sufficiently large. -/
theorem nlIn_two_le_nlIn_one_poisson :
    ∀ᶠ lam : ℝ in atTop, ∀ n : ℕ,
      nlIn (poissonMeasure lam.toNNReal) 2 n ≤ nlIn (poissonMeasure lam.toNNReal) 1 n := by
  have h12 : Tendsto (fun lam : ℝ ↦
      Real.exp (-lam ^ 2 * nl (poissonMeasure lam.toNNReal) 2 -
        lam * nl (poissonMeasure lam.toNNReal) 2)) atTop (𝓝 1) := by
    have harg : Tendsto (fun lam : ℝ ↦
        -lam ^ 2 * nl (poissonMeasure lam.toNNReal) 2 -
          lam * nl (poissonMeasure lam.toNNReal) 2) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_nl_two_poisson_zero 2).neg.sub
        (tendsto_pow_mul_nl_two_poisson_zero 1))
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp harg
  have hprod : Tendsto (fun lam : ℝ ↦ lam * Real.exp (-(1 / 2 : ℝ) * lam)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_mul_zero 1 (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    h12.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hprod.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with lam hlam hhalf hprod_lt
  let μ := poissonMeasure lam.toNNReal
  have hμ0 := poissonMeasure_real_zero_pos lam
  have hμ0_lt := poissonMeasure_real_zero_lt_one hlam
  have hF2_nl : (1 / 2 : ℝ) ≤ extPoissonF lam 2 (nl μ 2) := by
    rw [extPoissonF_succ, extPoissonF_one]
    have hlin : -lam ^ 2 * nl μ 2 - lam * nl μ 2 ≤
        lam * (Real.exp (-(lam * nl μ 2)) - nl μ 2 - 1) := by
      have h := Real.add_one_le_exp (-(lam * nl μ 2))
      nlinarith
    exact hhalf.le.trans (Real.exp_le_exp.mpr hlin)
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
    match n with
    | 0 => simp
    | 1 => rw [nlIn_one μ (by omega), nlIn_one μ le_rfl]
    | m + 2 =>
      rw [nlIn_add_two μ (by omega), nlIn_add_two μ le_rfl]
      have hm_le : nlIn μ 2 m ≤ nlIn μ 1 m := ih m (by omega)
      have hm2_nn : 0 ≤ nlIn μ 2 m := by rw [nlIn_def]; exact measureReal_nonneg
      have hm1_nn : 0 ≤ nlIn μ 1 m := by rw [nlIn_def]; exact measureReal_nonneg
      have hm2_le1 : nlIn μ 2 m ≤ 1 :=
        (nlIn_le_jumpFixedPt μ hμ0 hμ0_lt (by omega) m).trans (cPoisson_lt_one hlam (by omega)).le
      have hm1_le1 : nlIn μ 1 m ≤ 1 :=
        (nlIn_le_jumpFixedPt μ hμ0 hμ0_lt le_rfl m).trans (cPoisson_lt_one hlam le_rfl).le
      have hmono1 : jumpNormalMap μ 1 (nlIn μ 2 m) ≤ jumpNormalMap μ 1 (nlIn μ 1 m) :=
        jumpNormalMap_monotoneOn μ hμ0 hμ0_lt le_rfl
          ⟨hm2_nn, by simpa [jumpFixedPt_zero] using hm2_le1⟩
          ⟨hm1_nn, by simpa [jumpFixedPt_zero] using hm1_le1⟩ hm_le
      refine le_trans ?_ hmono1
      rw [jumpNormalMap_two_poisson_formula hlam.le, jumpNormalMap_one_poisson_eq hlam.le,
        Real.exp_le_exp]
      have hF1_le : extPoissonF lam 1 (nlIn μ 2 m) ≤ 1 := extPoissonF_le_one hlam.le 1 hm2_nn
      have h1m_nn : 0 ≤ 1 - Real.exp (lam * extPoissonF lam 1 (nlIn μ 2 m) - lam) := by
        rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith
      have h1m_ub : 1 - Real.exp (lam * extPoissonF lam 1 (nlIn μ 2 m) - lam) ≤
          lam * (1 - extPoissonF lam 1 (nlIn μ 2 m)) := by
        have h := Real.add_one_le_exp (lam * extPoissonF lam 1 (nlIn μ 2 m) - lam)
        linarith
      have hF2_ge : (1 / 2 : ℝ) ≤ extPoissonF lam 2 (nlIn μ 2 m) :=
        hF2_nl.trans (extPoissonF_antitone hlam.le 2 (nlIn_le_nl μ 2 m))
      have hexp_le : Real.exp (-lam * extPoissonF lam 2 (nlIn μ 2 m)) ≤
          Real.exp (-(1 / 2 : ℝ) * lam) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hprod_le : Real.exp (-lam * extPoissonF lam 2 (nlIn μ 2 m)) *
            (1 - Real.exp (lam * extPoissonF lam 1 (nlIn μ 2 m) - lam)) ≤
          (lam * Real.exp (-(1 / 2 : ℝ) * lam)) * (1 - extPoissonF lam 1 (nlIn μ 2 m)) := by
        calc Real.exp (-lam * extPoissonF lam 2 (nlIn μ 2 m)) *
              (1 - Real.exp (lam * extPoissonF lam 1 (nlIn μ 2 m) - lam))
            ≤ Real.exp (-(1 / 2 : ℝ) * lam) *
                (lam * (1 - extPoissonF lam 1 (nlIn μ 2 m))) :=
              mul_le_mul hexp_le h1m_ub h1m_nn (Real.exp_pos _).le
          _ = (lam * Real.exp (-(1 / 2 : ℝ) * lam)) * (1 - extPoissonF lam 1 (nlIn μ 2 m)) := by
              ring
      have hcmp : (lam * Real.exp (-(1 / 2 : ℝ) * lam)) * (1 - extPoissonF lam 1 (nlIn μ 2 m)) ≤
          1 - extPoissonF lam 1 (nlIn μ 2 m) :=
        mul_le_of_le_one_left (sub_nonneg.mpr hF1_le) hprod_lt.le
      have harg_le : Real.exp (-lam * extPoissonF lam 2 (nlIn μ 2 m)) *
            (1 - Real.exp (lam * extPoissonF lam 1 (nlIn μ 2 m) - lam)) - 1 ≤
          -extPoissonF lam 1 (nlIn μ 2 m) := by linarith
      have hmul_le := mul_le_mul_of_nonneg_left harg_le hlam.le
      rw [extPoissonF_one] at hmul_le ⊢
      rw [show -lam * nlIn μ 2 m = -(lam * nlIn μ 2 m) by ring]
      exact hmul_le.trans_eq (by ring)

/-- First comparison in $1$-vs-$2$ normal games: $\nl_{2,\lambda} \le \nl_{1,\lambda}$ for all
sufficiently large $\lambda$. -/
theorem nl_two_le_nl_one_poisson :
    ∀ᶠ lam : ℝ in atTop,
      nl (poissonMeasure lam.toNNReal) 2 ≤ nl (poissonMeasure lam.toNNReal) 1 := by
  filter_upwards [nlIn_two_le_nlIn_one_poisson] with lam hle
  exact le_of_tendsto_of_tendsto' (tendsto_nlIn _ 2) (tendsto_nlIn _ 1) hle

end NormalOneVsTwoFirst

/-! ### 5. Comparison of $2$-jump normal and mis\`{e}re games -/
section MisereNormalComparison

/-- Key PGF bound for $J_{2,\lambda}(\nl_{2,\lambda}) + e^{-\lambda}$: for every $\varepsilon > 0$,
$J_{2,\lambda}(\nl_{2,\lambda}) + e^{-\lambda} < (1 + \varepsilon) \nl_{2,\lambda}$ for all
sufficiently large $\lambda$. -/
theorem pgf_gamma_nl_two_poisson_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam : ℝ in atTop,
      jumpMisereMap (poissonMeasure lam.toNNReal) 2 (nl (poissonMeasure lam.toNNReal) 2) +
          Real.exp (-lam) <
        (1 + ε) * nl (poissonMeasure lam.toNNReal) 2 := by
  have ht_exp : Tendsto (fun lam : ℝ ↦
      Real.exp (lam ^ 2 * Real.exp (-lam) * Real.exp (Real.exp (-1)) + lam * Real.exp (-lam)))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun lam : ℝ ↦
        lam ^ 2 * Real.exp (-lam) * Real.exp (Real.exp (-1)) + lam * Real.exp (-lam))
        atTop (𝓝 0) := by
      have h2_base : Tendsto (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-lam)) atTop (𝓝 0) := by
        simpa using tendsto_pow_mul_exp_neg_mul_zero 2 one_pos
      have h2 := h2_base.mul_const (Real.exp (Real.exp (-1)))
      have h1 : Tendsto (fun lam : ℝ ↦ lam * Real.exp (-lam)) atTop (𝓝 0) := by
        simpa using tendsto_pow_mul_exp_neg_mul_zero 1 one_pos
      simpa using h2.add h1
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp harg
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht_exp.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with lam hlam hlt
  let μ := poissonMeasure lam.toNNReal
  have hμ0 := poissonMeasure_real_zero_pos lam
  have hμ0_lt := poissonMeasure_real_zero_lt_one hlam
  let g2 : ℝ := jumpNormalComb μ 2 (jumpFVec μ 2 2 0 (nl μ 2))
  let alpha : ℝ := Real.exp (lam * Real.exp (-lam))
  have hnl_pos : 0 < nl μ 2 := hμ0.trans (measureReal_zero_lt_nl μ hμ0 hμ0_lt (by omega))
  have hnl_le1 : nl μ 2 ≤ 1 :=
    (nl_le_jumpFixedPt μ hμ0 hμ0_lt (by omega)).trans (cPoisson_lt_one hlam (by omega)).le
  have hnl_eq : Real.exp (lam * (g2 - 1)) = nl μ 2 := by
    have hfix := nl_eq_jumpNormalMap μ hμ0 hμ0_lt (by omega : 1 ≤ 2)
    rw [jumpNormalMap_eq_jumpFVec, pgf_poissonMeasure_eq hlam.le] at hfix
    exact hfix
  have hJ_eq : jumpMisereMap μ 2 (nl μ 2) + Real.exp (-lam) =
      (nl μ 2) ^ alpha * Real.exp (lam * (alpha - 1) + lam * Real.exp (-lam)) := by
    rw [jumpMisereMap_two_poisson_formula hlam.le, sub_add_cancel]
    have hexp_split : lam * (alpha * g2 + Real.exp (-lam) - 1) =
        alpha * (lam * (g2 - 1)) + (lam * (alpha - 1) + lam * Real.exp (-lam)) := by ring
    rw [hexp_split, Real.exp_add]
    congr 1
    rw [Real.rpow_def_of_pos hnl_pos, ← hnl_eq, Real.log_exp, mul_comm]
  have halpha_ge1 : 1 ≤ alpha := by
    dsimp only [alpha]; rw [Real.one_le_exp_iff]
    exact mul_nonneg hlam.le (Real.exp_pos _).le
  have hrpow_le : (nl μ 2) ^ alpha ≤ nl μ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hnl_pos hnl_le1 halpha_ge1
  have halpha_sub : alpha - 1 ≤ lam * Real.exp (-lam) * Real.exp (Real.exp (-1)) := by
    dsimp only [alpha]
    have h1 := exp_sub_one_le_mul_exp (lam * Real.exp (-lam))
    have h2 : Real.exp (lam * Real.exp (-lam)) ≤ Real.exp (Real.exp (-1)) :=
      Real.exp_le_exp.mpr (mul_exp_neg_le_exp_neg_one lam)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hlam.le (Real.exp_pos _).le))
  have hexp_ub : Real.exp (lam * (alpha - 1) + lam * Real.exp (-lam)) ≤
      Real.exp (lam ^ 2 * Real.exp (-lam) * Real.exp (Real.exp (-1)) + lam * Real.exp (-lam)) := by
    rw [Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left halpha_sub hlam.le
    linarith [show lam * (lam * Real.exp (-lam) * Real.exp (Real.exp (-1))) =
      lam ^ 2 * Real.exp (-lam) * Real.exp (Real.exp (-1)) by ring]
  calc jumpMisereMap μ 2 (nl μ 2) + Real.exp (-lam)
      = (nl μ 2) ^ alpha * Real.exp (lam * (alpha - 1) + lam * Real.exp (-lam)) := hJ_eq
    _ ≤ nl μ 2 *
          Real.exp (lam ^ 2 * Real.exp (-lam) * Real.exp (Real.exp (-1)) + lam * Real.exp (-lam)) :=
        mul_le_mul hrpow_le hexp_ub (Real.exp_pos _).le hnl_pos.le
    _ < nl μ 2 * (1 + ε) := mul_lt_mul_of_pos_left hlt hnl_pos
    _ = (1 + ε) * nl μ 2 := mul_comm _ _

/-- Finite-horizon strict inequality $\ml_{2,\lambda}^{(n)} < \nl_{2,\lambda}^{(n)}$ for all
$n \ge 1$ when $\lambda$ is sufficiently large. -/
theorem mlIn_two_lt_nlIn_two_poisson :
    ∀ᶠ lam : ℝ in atTop, ∀ n : ℕ, 1 ≤ n →
      mlIn (poissonMeasure lam.toNNReal) 2 n < nlIn (poissonMeasure lam.toNNReal) 2 n := by
  have ht_small : Tendsto (fun lam : ℝ ↦
      2 * Real.exp (Real.exp (-1)) * (lam ^ 2 * nl (poissonMeasure lam.toNNReal) 2) +
        2 * (lam * nl (poissonMeasure lam.toNNReal) 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_mul_nl_two_poisson_zero 2).const_mul
      (2 * Real.exp (Real.exp (-1)))).add ((tendsto_pow_mul_nl_two_poisson_zero 1).const_mul 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ), pgf_gamma_nl_two_poisson_lt one_pos,
    ht_small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with lam hlam hJ_lt hsmall
  let μ := poissonMeasure lam.toNNReal
  have hμ0 := poissonMeasure_real_zero_pos lam
  have hμ0_lt := poissonMeasure_real_zero_lt_one hlam
  have hbundle : ∀ n : ℕ, mlIn μ 2 n ≤ nlIn μ 2 n ∧ (1 ≤ n → mlIn μ 2 n < nlIn μ 2 n) := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih =>
      match n with
      | 0 => exact ⟨by simp, fun h ↦ absurd h (by omega)⟩
      | 1 => rw [mlIn_one, nlIn_one μ (by omega)]; exact ⟨hμ0.le, fun _ ↦ hμ0⟩
      | m + 2 =>
        rw [mlIn_add_two μ (by omega), nlIn_add_two μ (by omega)]
        have hm_le : mlIn μ 2 m ≤ nlIn μ 2 m := (ih m (by omega)).1
        have hm_m_nn : 0 ≤ mlIn μ 2 m := by rw [mlIn_def]; exact measureReal_nonneg
        have hm_n_nn : 0 ≤ nlIn μ 2 m := by rw [nlIn_def]; exact measureReal_nonneg
        have hm_m_le : mlIn μ 2 m ≤ jumpFixedPt μ (2 - 1) :=
          (mlIn_le_jumpMisereFixedPt μ hμ0 hμ0_lt (by omega) m).trans
            (jumpMisereFixedPt_lt μ hμ0 hμ0_lt (by omega)).le
        have hm_n_le : nlIn μ 2 m ≤ jumpFixedPt μ (2 - 1) :=
          (nlIn_le_jumpFixedPt μ hμ0 hμ0_lt (by omega) m).trans
            (jumpFixedPt_lt_pred μ hμ0 hμ0_lt 1).le
        have hnl_le_c1 : nl μ 2 ≤ jumpFixedPt μ (2 - 1) :=
          (nl_le_jumpFixedPt μ hμ0 hμ0_lt (by omega)).trans
            (jumpFixedPt_lt_pred μ hμ0 hμ0_lt 1).le
        have hJ_mono1 : jumpMisereMap μ 2 (mlIn μ 2 m) ≤ jumpMisereMap μ 2 (nlIn μ 2 m) :=
          jumpMisereMap_monotoneOn μ hμ0 hμ0_lt (by omega) ⟨hm_m_nn, hm_m_le⟩
            ⟨hm_n_nn, hm_n_le⟩ hm_le
        have hJ_mono2 : jumpMisereMap μ 2 (nlIn μ 2 m) ≤ jumpMisereMap μ 2 (nl μ 2) :=
          jumpMisereMap_monotoneOn μ hμ0 hμ0_lt (by omega) ⟨hm_n_nn, hm_n_le⟩
            ⟨by rw [nl_def]; exact measureReal_nonneg, hnl_le_c1⟩ (nlIn_le_nl μ 2 m)
        let gn : ℝ := jumpNormalComb μ 2 (jumpFVec μ 2 2 0 (nlIn μ 2 m))
        let alpha : ℝ := Real.exp (lam * Real.exp (-lam))
        let y : ℝ := alpha * gn + Real.exp (-lam)
        have hgn_mem : gn ∈ Icc (0 : ℝ) 1 :=
          jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt (by omega) (by omega) le_rfl (Nat.zero_le _)
            ⟨hm_n_nn, hm_n_le⟩
        have hH_eq : jumpNormalMap μ 2 (nlIn μ 2 m) = Real.exp (lam * (gn - 1)) := by
          rw [jumpNormalMap_eq_jumpFVec, pgf_poissonMeasure_eq hlam.le]
        have hJ_eq : jumpMisereMap μ 2 (nlIn μ 2 m) =
            Real.exp (lam * (y - 1)) - Real.exp (-lam) := by
          rw [jumpMisereMap_two_poisson_formula hlam.le]
        have hGy_le : Real.exp (lam * (y - 1)) ≤ 2 * nl μ 2 := by
          have h1 : Real.exp (lam * (y - 1)) = jumpMisereMap μ 2 (nlIn μ 2 m) + Real.exp (-lam) :=
            by linarith
          rw [h1]; linarith [hJ_mono2, hJ_lt]
        have hconv : Real.exp (lam * (gn - 1)) - Real.exp (lam * (y - 1)) ≥
            lam * Real.exp (lam * (y - 1)) * (gn - y) := by
          have hexp_ge : 1 + lam * (gn - y) ≤ Real.exp (lam * (gn - y)) := by
            linarith [Real.add_one_le_exp (lam * (gn - y))]
          have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (lam * (y - 1))).le
          rw [← Real.exp_add, show lam * (gn - y) + lam * (y - 1) = lam * (gn - 1) by ring] at hmul
          linarith
        have halpha_sub : alpha - 1 ≤ lam * Real.exp (-lam) * Real.exp (Real.exp (-1)) := by
          dsimp only [alpha]
          exact (exp_sub_one_le_mul_exp (lam * Real.exp (-lam))).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_exp_neg_le_exp_neg_one lam))
              (mul_nonneg hlam.le (Real.exp_pos _).le))
        have hy_sub_gn : y - gn ≤ Real.exp (-lam) * (lam * Real.exp (Real.exp (-1)) + 1) := by
          have halpha_ge1 : 1 ≤ alpha := by
            dsimp only [alpha]; rw [Real.one_le_exp_iff]
            exact mul_nonneg hlam.le (Real.exp_pos _).le
          calc y - gn = gn * (alpha - 1) + Real.exp (-lam) := by dsimp only [y]; ring
            _ ≤ 1 * (alpha - 1) + Real.exp (-lam) := by
              nlinarith [hgn_mem.2, sub_nonneg.mpr halpha_ge1]
            _ ≤ Real.exp (-lam) * (lam * Real.exp (Real.exp (-1)) + 1) := by linarith
        have hy_sub_gn_nn : 0 ≤ y - gn := by
          have halpha_ge1 : 1 ≤ alpha := by
            dsimp only [alpha]; rw [Real.one_le_exp_iff]
            exact mul_nonneg hlam.le (Real.exp_pos _).le
          dsimp only [y]; nlinarith [hgn_mem.1, (Real.exp_pos (-lam)).le]
        have hnl_nn : 0 ≤ nl μ 2 := by rw [nl_def]; exact measureReal_nonneg
        have hprod_bound : lam * Real.exp (lam * (y - 1)) * (y - gn) ≤
            Real.exp (-lam) * (2 * Real.exp (Real.exp (-1)) * (lam ^ 2 * nl μ 2) +
              2 * (lam * nl μ 2)) := by
          calc lam * Real.exp (lam * (y - 1)) * (y - gn)
              ≤ lam * (2 * nl μ 2) * (Real.exp (-lam) * (lam * Real.exp (Real.exp (-1)) + 1)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hGy_le hlam.le) hy_sub_gn hy_sub_gn_nn
                  (mul_nonneg hlam.le (by linarith))
            _ = Real.exp (-lam) * (2 * Real.exp (Real.exp (-1)) * (lam ^ 2 * nl μ 2) +
                  2 * (lam * nl μ 2)) := by ring
        have hdiff_pos : 0 < jumpNormalMap μ 2 (nlIn μ 2 m) - jumpMisereMap μ 2 (nlIn μ 2 m) := by
          rw [hH_eq, hJ_eq]
          have h1 : Real.exp (-lam) * (1 - (2 * Real.exp (Real.exp (-1)) * (lam ^ 2 * nl μ 2) +
              2 * (lam * nl μ 2))) ≤
              Real.exp (lam * (gn - 1)) - (Real.exp (lam * (y - 1)) - Real.exp (-lam)) := by
            linarith [hconv, hprod_bound]
          exact lt_of_lt_of_le (mul_pos (Real.exp_pos (-lam)) (by linarith)) h1
        have hlt : jumpMisereMap μ 2 (mlIn μ 2 m) < jumpNormalMap μ 2 (nlIn μ 2 m) := by
          linarith [hJ_mono1]
        exact ⟨hlt.le, fun _ ↦ hlt⟩
  exact fun n hn ↦ (hbundle n).2 hn

/-- Finite-horizon non-strict inequality $\ml_{2,\lambda}^{(n)} \le \nl_{2,\lambda}^{(n)}$ for all
$n \in \mathbb{N}$ when $\lambda$ is sufficiently large. -/
theorem mlIn_two_le_nlIn_two_poisson :
    ∀ᶠ lam : ℝ in atTop, ∀ n : ℕ,
      mlIn (poissonMeasure lam.toNNReal) 2 n ≤ nlIn (poissonMeasure lam.toNNReal) 2 n := by
  filter_upwards [mlIn_two_lt_nlIn_two_poisson] with lam hlt n
  cases n with
  | zero => simp
  | succ m => exact (hlt (m + 1) (Nat.succ_pos m)).le

/-- First comparison in $2$-jump mis\`{e}re vs normal games: $\ml_{2,\lambda} \le \nl_{2,\lambda}$
for all sufficiently large $\lambda$. -/
theorem ml_two_le_nl_two_poisson :
    ∀ᶠ lam : ℝ in atTop,
      ml (poissonMeasure lam.toNNReal) 2 ≤ nl (poissonMeasure lam.toNNReal) 2 := by
  filter_upwards [mlIn_two_le_nlIn_two_poisson] with lam hle
  exact le_of_tendsto_of_tendsto' (tendsto_mlIn _ 2) (tendsto_nlIn _ 2) hle

private lemma extPoissonF_two_nl_two_poisson_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam : ℝ in atTop,
      extPoissonF lam 2 (nl (poissonMeasure lam.toNNReal) 2) ≤
        1 - lam ^ 2 * nl (poissonMeasure lam.toNNReal) 2 -
          lam * nl (poissonMeasure lam.toNNReal) 2 + ε * nl (poissonMeasure lam.toNNReal) 2 := by
  have herr_tend : Tendsto (fun lam : ℝ ↦
      lam ^ 3 * nl (poissonMeasure lam.toNNReal) 2 / 2 +
        2 * (lam ^ 4 * nl (poissonMeasure lam.toNNReal) 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_mul_nl_two_poisson_zero 3).div_const 2).add
      ((tendsto_pow_mul_nl_two_poisson_zero 4).const_mul 2)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_mul_nl_two_poisson_zero 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
    herr_tend.eventually (gt_mem_nhds hε)] with lam hlam hlam_nl2 herr
  have hlam_pos : 0 < lam := by linarith
  let μ := poissonMeasure lam.toNNReal
  have hμ0 := poissonMeasure_real_zero_pos lam
  have hμ0_lt := poissonMeasure_real_zero_lt_one hlam_pos
  set x := nl μ 2
  have hx_pos : 0 < x := hμ0.trans (measureReal_zero_lt_nl μ hμ0 hμ0_lt (by omega))
  have hx_nn : 0 ≤ x := hx_pos.le
  have hexp1 : Real.exp (-lam * x) - 1 ≤ -lam * x + (lam * x) ^ 2 / 2 := by
    have h := exp_neg_le_one_sub_add_sq (mul_nonneg hlam_pos.le hx_nn)
    rw [← neg_mul] at h; linarith
  have hexp_arg : lam * (extPoissonF lam 1 x - x - 1) ≤
      -(lam ^ 2 * x - lam ^ 3 * x ^ 2 / 2 + lam * x) := by
    rw [extPoissonF_one, show -(lam * x) = -lam * x by ring]
    have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-lam * x) - x - 1 ≤
      -lam * x + (lam * x) ^ 2 / 2 - x by linarith) hlam_pos.le
    exact hmul.trans_eq (by ring)
  set u : ℝ := lam ^ 2 * x - lam ^ 3 * x ^ 2 / 2 + lam * x
  have hu_nn : 0 ≤ u := by
    have h1 : lam ^ 3 * x ^ 2 / 2 = lam ^ 2 * x * (lam * x / 2) := by ring
    have h2 : lam * x / 2 ≤ 1 := by linarith
    have h3 : lam ^ 3 * x ^ 2 / 2 ≤ lam ^ 2 * x := by
      rw [h1]; exact mul_le_of_le_one_right (by positivity) h2
    dsimp only [u]; linarith [mul_nonneg hlam_pos.le hx_nn]
  have hu_ub : u ≤ 2 * (lam ^ 2 * x) := by
    have hsq_nn : 0 ≤ lam ^ 3 * x ^ 2 / 2 := by positivity
    have h1 : lam * x ≤ lam ^ 2 * x := by
      nlinarith [mul_nonneg hlam_pos.le hx_nn]
    dsimp only [u]; linarith
  have hexp2 : extPoissonF lam 2 x ≤ 1 - u + u ^ 2 / 2 := by
    rw [extPoissonF_succ]
    exact (Real.exp_le_exp.mpr hexp_arg).trans (exp_neg_le_one_sub_add_sq hu_nn)
  have hu_sq_ub : u ^ 2 / 2 ≤ x * (2 * (lam ^ 4 * x)) := by
    calc u ^ 2 / 2 ≤ (2 * (lam ^ 2 * x)) ^ 2 / 2 := by
          gcongr
      _ = x * (2 * (lam ^ 4 * x)) := by ring
  have herr_mul : lam ^ 3 * x ^ 2 / 2 + u ^ 2 / 2 ≤ ε * x := by
    calc lam ^ 3 * x ^ 2 / 2 + u ^ 2 / 2
        ≤ x * (lam ^ 3 * x / 2) + x * (2 * (lam ^ 4 * x)) := by
          have h1 : lam ^ 3 * x ^ 2 / 2 = x * (lam ^ 3 * x / 2) := by ring
          linarith [hu_sq_ub]
      _ = x * (lam ^ 3 * x / 2 + 2 * (lam ^ 4 * x)) := by ring
      _ ≤ x * ε := mul_le_mul_of_nonneg_left herr.le hx_nn
      _ = ε * x := mul_comm _ _
  calc extPoissonF lam 2 x
      ≤ 1 - u + u ^ 2 / 2 := hexp2
    _ = 1 - lam ^ 2 * x - lam * x + (lam ^ 3 * x ^ 2 / 2 + u ^ 2 / 2) := by
        dsimp only [u]; ring
    _ ≤ 1 - lam ^ 2 * x - lam * x + ε * x := by linarith

/-- Second comparison in $2$-jump mis\`{e}re vs normal games: $\nd_{2,\lambda} < \md_{2,\lambda}$
for all sufficiently large $\lambda$. -/
theorem nd_two_lt_md_two_poisson :
    ∀ᶠ lam : ℝ in atTop,
      nd (poissonMeasure lam.toNNReal) 2 < md (poissonMeasure lam.toNNReal) 2 := by
  have ht_nl1 : Tendsto (fun lam : ℝ ↦
      Real.exp ((4 / 3 : ℝ) * (lam ^ 2 * Real.exp (-lam)))) atTop (𝓝 1) := by
    have h2_base : Tendsto (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-lam)) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_exp_neg_mul_zero 2 one_pos
    have h2 := h2_base.const_mul (4 / 3 : ℝ)
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h2
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    extPoissonF_two_nl_two_poisson_le (by norm_num : (0 : ℝ) < 1 / 2),
    pgf_gamma_nl_two_poisson_lt (by norm_num : (0 : ℝ) < 1 / 2),
    ml_two_le_nl_two_poisson, nl_two_le_nl_one_poisson,
    ht_nl1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 4 / 3))] with
      lam hlam hF2_nl hpgf_lt hml_le_nl hnl2_le_nl1 hnl1_exp
  have hlam_pos : 0 < lam := by linarith
  let μ := poissonMeasure lam.toNNReal
  have hμ0 := poissonMeasure_real_zero_pos lam
  have hμ0_lt := poissonMeasure_real_zero_lt_one hlam_pos
  have hnd_eq : nd μ 2 = extPoissonF lam 2 (nl μ 2) - nl μ 2 := by
    have hpart := nl_add_nw_add_nd μ 2
    have hnw := nw_eq_one_sub_jumpF μ hμ0 hμ0_lt (by omega : 1 ≤ 2)
    rw [← extPoissonF_eq_jumpF hlam_pos.le] at hnw; linarith
  have hmd_eq : md μ 2 = extPoissonF lam 2 (ml μ 2) - ml μ 2 - Real.exp (-lam) := by
    have hpart := ml_add_mw_add_md μ 2
    have hmw := mw_eq_one_sub_jumpF_add μ hμ0 hμ0_lt (by omega : 1 ≤ 2)
    rw [← extPoissonF_eq_jumpF hlam_pos.le, poissonMeasure_real_zero_eq hlam_pos.le] at hmw
    linarith
  have hnd_ub : nd μ 2 ≤
      1 - lam ^ 2 * nl μ 2 - lam * nl μ 2 - (1 - (1 / 2 : ℝ)) * nl μ 2 := by
    rw [hnd_eq]; linarith
  have hmd_lb1 : 1 - (lam ^ 2 + lam + 1) * ml μ 2 - Real.exp (-lam) ≤ md μ 2 := by
    rw [hmd_eq, extPoissonF_succ, extPoissonF_one]
    have h1 : 1 - lam * ml μ 2 ≤ Real.exp (-(lam * ml μ 2)) := by
      linarith [Real.add_one_le_exp (-(lam * ml μ 2))]
    have h2 : -lam ^ 2 * ml μ 2 - lam * ml μ 2 ≤
        lam * (Real.exp (-(lam * ml μ 2)) - ml μ 2 - 1) := by nlinarith
    have h3 : 1 - lam ^ 2 * ml μ 2 - lam * ml μ 2 ≤
        Real.exp (-lam ^ 2 * ml μ 2 - lam * ml μ 2) := by
      linarith [Real.add_one_le_exp (-lam ^ 2 * ml μ 2 - lam * ml μ 2)]
    have h4 := h3.trans (Real.exp_le_exp.mpr h2)
    linarith
  have hml_le_J : ml μ 2 ≤ jumpMisereMap μ 2 (nl μ 2) := by
    rw [← ml_eq_jumpMisereMap μ hμ0 hμ0_lt (by omega : 1 ≤ 2)]
    have hnl_le_c1 : nl μ 2 ≤ jumpFixedPt μ (2 - 1) :=
      (nl_le_jumpFixedPt μ hμ0 hμ0_lt (by omega)).trans (jumpFixedPt_lt_pred μ hμ0 hμ0_lt 1).le
    have hml_le_c1 : ml μ 2 ≤ jumpFixedPt μ (2 - 1) :=
      (ml_le_jumpMisereFixedPt μ hμ0 hμ0_lt (by omega)).trans
        (jumpMisereFixedPt_lt μ hμ0 hμ0_lt (by omega)).le
    exact jumpMisereMap_monotoneOn μ hμ0 hμ0_lt (by omega)
      ⟨by rw [ml_def]; exact measureReal_nonneg, hml_le_c1⟩
      ⟨by rw [nl_def]; exact measureReal_nonneg, hnl_le_c1⟩ hml_le_nl
  have hquad_pos : (0 : ℝ) < lam ^ 2 + lam + 1 := by positivity
  have hml_comb_ub : (lam ^ 2 + lam + 1) * ml μ 2 + Real.exp (-lam) <
      (lam ^ 2 + lam + 1) * ((3 / 2 : ℝ) * nl μ 2) - (lam ^ 2 + lam) * Real.exp (-lam) := by
    have hstep1 : (lam ^ 2 + lam + 1) * ml μ 2 + Real.exp (-lam) ≤
        (lam ^ 2 + lam + 1) * (jumpMisereMap μ 2 (nl μ 2) + Real.exp (-lam)) -
          (lam ^ 2 + lam) * Real.exp (-lam) := by
      have hmul := mul_le_mul_of_nonneg_left hml_le_J hquad_pos.le
      linarith
    have hstep2 : (lam ^ 2 + lam + 1) * (jumpMisereMap μ 2 (nl μ 2) + Real.exp (-lam)) <
        (lam ^ 2 + lam + 1) * ((3 / 2 : ℝ) * nl μ 2) :=
      mul_lt_mul_of_pos_left (by linarith [hpgf_lt]) hquad_pos
    linarith
  have hmd_lb2 : 1 - (lam ^ 2 + lam + 1) * ((3 / 2 : ℝ) * nl μ 2) +
      (lam ^ 2 + lam) * Real.exp (-lam) < md μ 2 := by linarith
  have hdiff_lb : -(lam ^ 2 + lam + 2) * (1 / 2 : ℝ) * nl μ 2 +
      (lam ^ 2 + lam) * Real.exp (-lam) < md μ 2 - nd μ 2 := by
    linarith [hnd_ub, hmd_lb2]
  have hy_pos : 0 < (4 / 3 : ℝ) * Real.exp (-lam) := mul_pos (by norm_num) (Real.exp_pos _)
  have hy_le1 : (4 / 3 : ℝ) * Real.exp (-lam) ≤ 1 := by
    have hexp_le : Real.exp (-lam) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_neg_one_lt_half]
  have hH1_lt : jumpNormalMap μ 1 ((4 / 3 : ℝ) * Real.exp (-lam)) <
      (4 / 3 : ℝ) * Real.exp (-lam) := by
    rw [jumpNormalMap_one_poisson_eq hlam_pos.le]
    have harg : -lam * Real.exp (-lam * ((4 / 3 : ℝ) * Real.exp (-lam))) ≤
        (4 / 3 : ℝ) * (lam ^ 2 * Real.exp (-lam)) - lam := by
      have hexp := Real.add_one_le_exp (-lam * ((4 / 3 : ℝ) * Real.exp (-lam)))
      nlinarith
    have h1 : Real.exp (-lam * Real.exp (-lam * ((4 / 3 : ℝ) * Real.exp (-lam)))) ≤
        Real.exp ((4 / 3 : ℝ) * (lam ^ 2 * Real.exp (-lam))) * Real.exp (-lam) := by
      calc Real.exp (-lam * Real.exp (-lam * ((4 / 3 : ℝ) * Real.exp (-lam))))
          ≤ Real.exp ((4 / 3 : ℝ) * (lam ^ 2 * Real.exp (-lam)) - lam) :=
            Real.exp_le_exp.mpr harg
        _ = Real.exp ((4 / 3 : ℝ) * (lam ^ 2 * Real.exp (-lam))) * Real.exp (-lam) := by
            rw [sub_eq_add_neg, Real.exp_add]
    exact h1.trans_lt (mul_lt_mul_of_pos_right hnl1_exp (Real.exp_pos _))
  have hnl1_lt : nl μ 1 < (4 / 3 : ℝ) * Real.exp (-lam) :=
    nl_one_poisson_lt_of_jumpNormalMap_lt hlam_pos hy_pos hy_le1 hH1_lt
  have hnl2_lt : nl μ 2 < (4 / 3 : ℝ) * Real.exp (-lam) := hnl2_le_nl1.trans_lt hnl1_lt
  have hnl2_nn : 0 ≤ nl μ 2 := by rw [nl_def]; exact measureReal_nonneg
  have hlam2_lt : lam ^ 2 + lam + 2 < (3 / 2 : ℝ) * (lam ^ 2 + lam) := by nlinarith
  have hfinal_lt : (lam ^ 2 + lam + 2) * (1 / 2 : ℝ) * nl μ 2 <
      (lam ^ 2 + lam) * Real.exp (-lam) := by
    calc (lam ^ 2 + lam + 2) * (1 / 2 : ℝ) * nl μ 2
        ≤ ((3 / 2 : ℝ) * (lam ^ 2 + lam)) * (1 / 2 : ℝ) * nl μ 2 := by
          gcongr
      _ = (3 / 4 : ℝ) * (lam ^ 2 + lam) * nl μ 2 := by ring
      _ < (3 / 4 : ℝ) * (lam ^ 2 + lam) * ((4 / 3 : ℝ) * Real.exp (-lam)) :=
          mul_lt_mul_of_pos_left hnl2_lt (by positivity)
      _ = (lam ^ 2 + lam) * Real.exp (-lam) := by ring
  linarith

/-- Third comparison in $2$-jump mis\`{e}re vs normal games: $\nl_{2,\lambda} < \nw_{2,\lambda}$
for all sufficiently large $\lambda$. -/
theorem nl_two_lt_nw_two_poisson :
    ∀ᶠ lam : ℝ in atTop,
      nl (poissonMeasure lam.toNNReal) 2 < nw (poissonMeasure lam.toNNReal) 2 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    extPoissonF_two_nl_two_poisson_le (one_pos)] with lam hlam hF2_nl
  have hlam_pos : 0 < lam := by linarith
  let μ := poissonMeasure lam.toNNReal
  have hμ0 := poissonMeasure_real_zero_pos lam
  have hμ0_lt := poissonMeasure_real_zero_lt_one hlam_pos
  have hnl_pos : 0 < nl μ 2 := hμ0.trans (measureReal_zero_lt_nl μ hμ0 hμ0_lt (by omega))
  have hnw_eq : nw μ 2 = 1 - extPoissonF lam 2 (nl μ 2) := by
    have h := nw_eq_one_sub_jumpF μ hμ0 hμ0_lt (by omega : 1 ≤ 2)
    rwa [← extPoissonF_eq_jumpF hlam_pos.le] at h
  have hnw_lb : (lam ^ 2 + lam - 1) * nl μ 2 ≤ nw μ 2 := by rw [hnw_eq]; linarith
  have hcoeff : (1 : ℝ) < lam ^ 2 + lam - 1 := by nlinarith
  nlinarith

/-- Combined comparison between $2$-jump normal and mis\`{e}re games on $\mathrm{Poisson}(\lambda)$:
eventually $\ml_{2,\lambda} \le \nl_{2,\lambda}$, $\nd_{2,\lambda} < \md_{2,\lambda}$, and
$\ml_{2,\lambda} \le \nl_{2,\lambda} < \nw_{2,\lambda}$. -/
theorem misere_normal_comparison_two_poisson :
    ∀ᶠ lam : ℝ in atTop,
      ml (poissonMeasure lam.toNNReal) 2 ≤ nl (poissonMeasure lam.toNNReal) 2 ∧
      nd (poissonMeasure lam.toNNReal) 2 < md (poissonMeasure lam.toNNReal) 2 ∧
      ml (poissonMeasure lam.toNNReal) 2 ≤ nl (poissonMeasure lam.toNNReal) 2 ∧
      nl (poissonMeasure lam.toNNReal) 2 < nw (poissonMeasure lam.toNNReal) 2 := by
  filter_upwards [ml_two_le_nl_two_poisson, nd_two_lt_md_two_poisson, nl_two_lt_nw_two_poisson]
    with lam h1 h2 h3
  exact ⟨h1, h2, h1, h3⟩

/-- Super-polynomial decay of $\ml_{2,\lambda}$:
$\lim_{\lambda \to \infty} \lambda^i \ml_{2,\lambda} = 0$ for all $i \in \mathbb{N}$. -/
theorem tendsto_pow_mul_ml_two_poisson_zero (i : ℕ) :
    Tendsto (fun lam : ℝ ↦ lam ^ i * ml (poissonMeasure lam.toNNReal) 2) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_nl_two_poisson_zero i) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_nonneg (pow_nonneg hlam.le i) (by rw [ml_def]; exact measureReal_nonneg)
  · filter_upwards [eventually_gt_atTop (0 : ℝ), ml_two_le_nl_two_poisson] with lam hlam hle
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg hlam.le i)

end MisereNormalComparison

/-! ### 6. Full $1$-jump vs $2$-jump normal comparison & joint non-vacuity -/
section NormalOneVsTwoRest

/-- Eventually $\nl_{1,\lambda} < \lambda \nl_{2,\lambda}$ as $\lambda \to \infty$. -/
theorem nl_one_lt_mul_nl_two_poisson :
    ∀ᶠ lam : ℝ in atTop,
      nl (poissonMeasure lam.toNNReal) 1 < lam * nl (poissonMeasure lam.toNNReal) 2 := by
  have ht_exp : Tendsto (fun lam : ℝ ↦
      Real.exp (lam ^ 3 * nl (poissonMeasure lam.toNNReal) 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_pow_mul_nl_two_poisson_zero 3)
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    (tendsto_pow_mul_nl_two_poisson_zero 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ht_exp.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with
      lam hlam hlam_nl2 hexp_lt
  have hlam_pos : 0 < lam := by linarith
  let μ := poissonMeasure lam.toNNReal
  have hμ0 := poissonMeasure_real_zero_pos lam
  have hμ0_lt := poissonMeasure_real_zero_lt_one hlam_pos
  have hnl2_lb : Real.exp (-lam) < nl μ 2 := by
    rw [← poissonMeasure_real_zero_eq hlam_pos.le]
    exact measureReal_zero_lt_nl μ hμ0 hμ0_lt (by omega)
  have hy_pos : 0 < lam * nl μ 2 := mul_pos hlam_pos ((Real.exp_pos _).trans hnl2_lb)
  have hH_lt : jumpNormalMap μ 1 (lam * nl μ 2) < lam * nl μ 2 := by
    rw [jumpNormalMap_one_poisson_eq hlam_pos.le]
    have hexp_ge : 1 - lam ^ 2 * nl μ 2 ≤ Real.exp (-lam * (lam * nl μ 2)) := by
      have h := Real.add_one_le_exp (-lam * (lam * nl μ 2))
      linarith
    have harg : -lam * Real.exp (-lam * (lam * nl μ 2)) ≤ -lam + lam ^ 3 * nl μ 2 := by
      nlinarith
    calc Real.exp (-lam * Real.exp (-lam * (lam * nl μ 2)))
        ≤ Real.exp (-lam + lam ^ 3 * nl μ 2) := Real.exp_le_exp.mpr harg
      _ = Real.exp (lam ^ 3 * nl μ 2) * Real.exp (-lam) := by rw [add_comm, Real.exp_add]
      _ < 2 * Real.exp (-lam) := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
      _ < lam * Real.exp (-lam) := mul_lt_mul_of_pos_right hlam (Real.exp_pos _)
      _ < lam * nl μ 2 := mul_lt_mul_of_pos_left hnl2_lb hlam_pos
  exact nl_one_poisson_lt_of_jumpNormalMap_lt hlam_pos hy_pos
    (by simpa using hlam_nl2.le) hH_lt

/-- Second comparison in $1$-vs-$2$ normal games: $\nd_{2,\lambda} < \nd_{1,\lambda}$ for all
sufficiently large $\lambda$. -/
theorem nd_two_lt_nd_one_poisson :
    ∀ᶠ lam : ℝ in atTop,
      nd (poissonMeasure lam.toNNReal) 2 < nd (poissonMeasure lam.toNNReal) 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    extPoissonF_two_nl_two_poisson_le (by norm_num : (0 : ℝ) < 1 / 2),
    nl_one_lt_mul_nl_two_poisson] with lam hlam hF2_nl hnl1_lt
  let μ := poissonMeasure lam.toNNReal
  have hμ0 := poissonMeasure_real_zero_pos lam
  have hμ0_lt := poissonMeasure_real_zero_lt_one hlam
  have hnl2_pos : 0 < nl μ 2 := hμ0.trans (measureReal_zero_lt_nl μ hμ0 hμ0_lt (by omega))
  have hnd1_lb : 1 - lam * nl μ 1 - nl μ 1 ≤ nd μ 1 := by
    have hpart := nl_add_nw_add_nd μ 1
    have hnw := nw_eq_one_sub_jumpF μ hμ0 hμ0_lt le_rfl
    rw [← extPoissonF_eq_jumpF hlam.le, extPoissonF_one] at hnw
    have hexp := Real.add_one_le_exp (-(lam * nl μ 1))
    linarith
  have hnd2_ub : nd μ 2 ≤ 1 - lam ^ 2 * nl μ 2 - lam * nl μ 2 - (1 / 2 : ℝ) * nl μ 2 := by
    have hpart := nl_add_nw_add_nd μ 2
    have hnw := nw_eq_one_sub_jumpF μ hμ0 hμ0_lt (by omega : 1 ≤ 2)
    rw [← extPoissonF_eq_jumpF hlam.le] at hnw
    linarith
  have hprod_lt : (lam + 1) * nl μ 1 < (lam ^ 2 + lam) * nl μ 2 := by
    have h := mul_lt_mul_of_pos_left hnl1_lt (by linarith : 0 < lam + 1)
    linarith [show (lam + 1) * (lam * nl μ 2) = (lam ^ 2 + lam) * nl μ 2 by ring]
  linarith

/-- Third comparison in $1$-vs-$2$ normal games: $\nw_{1,\lambda} < \nw_{2,\lambda}$ for all
sufficiently large $\lambda$. -/
theorem nw_one_lt_nw_two_poisson :
    ∀ᶠ lam : ℝ in atTop,
      nw (poissonMeasure lam.toNNReal) 1 < nw (poissonMeasure lam.toNNReal) 2 := by
  filter_upwards [nl_two_le_nl_one_poisson, nd_two_lt_nd_one_poisson] with lam hnl hnd
  linarith [nl_add_nw_add_nd (poissonMeasure lam.toNNReal) 1,
    nl_add_nw_add_nd (poissonMeasure lam.toNNReal) 2]

/-- Combined comparison between $1$-jump and $2$-jump normal games on $\mathrm{Poisson}(\lambda)$:
eventually $\nl_{2,\lambda} \le \nl_{1,\lambda}$, $\nd_{2,\lambda} < \nd_{1,\lambda}$, and
$\nw_{1,\lambda} < \nw_{2,\lambda}$. -/
theorem compare_one_vs_two_poisson :
    ∀ᶠ lam : ℝ in atTop,
      nl (poissonMeasure lam.toNNReal) 2 ≤ nl (poissonMeasure lam.toNNReal) 1 ∧
      nd (poissonMeasure lam.toNNReal) 2 < nd (poissonMeasure lam.toNNReal) 1 ∧
      nw (poissonMeasure lam.toNNReal) 1 < nw (poissonMeasure lam.toNNReal) 2 := by
  filter_upwards [nl_two_le_nl_one_poisson, nd_two_lt_nd_one_poisson, nw_one_lt_nw_two_poisson]
    with lam h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Joint intended-domain non-vacuity sanity witness: there exists $\lambda > e$ for which all
mis\`{e}re-vs-normal ($k = 2$) and $1$-vs-$2$ normal comparisons hold simultaneously alongside
positivity of $\nd_{2,\lambda}$ and strict convexity of $H_{1,\lambda}$ on $[0, c_{1,\lambda}]$. -/
theorem poissonComparisons_nonvacuous :
    ∃ lam : ℝ, Real.exp 1 < lam ∧
      ml (poissonMeasure lam.toNNReal) 2 ≤ nl (poissonMeasure lam.toNNReal) 2 ∧
      nd (poissonMeasure lam.toNNReal) 2 < md (poissonMeasure lam.toNNReal) 2 ∧
      nl (poissonMeasure lam.toNNReal) 2 < nw (poissonMeasure lam.toNNReal) 2 ∧
      nl (poissonMeasure lam.toNNReal) 2 ≤ nl (poissonMeasure lam.toNNReal) 1 ∧
      nd (poissonMeasure lam.toNNReal) 2 < nd (poissonMeasure lam.toNNReal) 1 ∧
      nw (poissonMeasure lam.toNNReal) 1 < nw (poissonMeasure lam.toNNReal) 2 ∧
      0 < nd (poissonMeasure lam.toNNReal) 2 ∧
      StrictConvexOn ℝ (Icc 0 (cPoisson 1 lam))
        (jumpNormalMap (poissonMeasure lam.toNNReal) 1) := by
  obtain ⟨lam, hlam, ⟨h1, h2, _, h3⟩, ⟨h4, h5, h6⟩, hnd⟩ :=
    ((eventually_gt_atTop (Real.exp 1)).and
      (misere_normal_comparison_two_poisson.and
        (compare_one_vs_two_poisson.and (nd_poisson_eventually_pos 2 (by omega))))).exists
  exact ⟨lam, hlam, h1, h2, h3, h4, h5, h6, hnd, strictConvexOn_jumpNormalMap_one_poisson hlam⟩

end NormalOneVsTwoRest

end Papers.arxiv_2205_02124
