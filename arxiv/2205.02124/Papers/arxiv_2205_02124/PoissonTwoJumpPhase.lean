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

public import Papers.arxiv_2205_02124.PoissonAsymptotics
public import Papers.arxiv_2205_02124.PoissonTwoJumpEta
public import Papers.arxiv_2205_02124.PoissonTwoJumpSubintervals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Strict Convexity and Exact Phase Transition for the Two-Jump Normal Poisson Game

Completes the upper sub-interval positivity estimates on $(\gamma_\lambda, c_{2,\lambda}]$, proves
strict convexity of the two-jump normal fixed-point operator $H_{2,\lambda}$ on
$[0, c_{2,\lambda}]$ for all $\lambda \ge 2$, and establishes the sharp phase-transition theorem
for the two-jump normal game on $\mathrm{Poisson}(\lambda)$ Galton–Watson trees across the unique
critical threshold $\lambda_c \approx 2.41$ under standard Lean axioms.

## Main declarations

- **Threshold ordering**: `gammaPoisson_lt_cPoisson_two`, `delta_lt_gamma_lt_cPoisson_two`,
  `mul_extPoissonF_two_lt_one_of_gamma_lt`, `mul_betaPoisson_lt_one_of_mem_Ioc_gamma_cPoisson`.
- **Upper sub-interval convexity lemmas**: `convexity_lem_1`, `term1_add_term4_sub_term6_gt`,
  `mul_betaPoisson_mul_gt_on_Icc`, `term3_sub_term5_gt`, `convexity_lem_2`,
  `term3_add_two_term7_sub_term8_gt`, `convexity_lem_3`, `convexity_lem_4`,
  `upper_subinterval_pos`, `poissonH2Bracket_pos_of_mem_Ioc_gamma_cPoisson`.
- **Global strict convexity on $[0, c_{2,\lambda}]$**: `poissonH2Bracket_pos`,
  `deriv2_jumpNormalMap_two_poisson_pos`, `strictMonoOn_deriv_jumpNormalMap_two_poisson`,
  `strictConvexOn_jumpNormalMap_two_poisson`.
- **Exact two-jump phase transition**: `nl_two_poisson_eq_cPoisson_of_le_lambdaCrit`,
  `nd_two_poisson_eq_zero_of_le_lambdaCrit`, `nd_two_poisson_eq_zero_of_lt_lambdaCrit`,
  `nl_two_poisson_lt_cPoisson_of_lambdaCrit_lt`, `nd_two_poisson_pos_of_lambdaCrit_lt`,
  `fixedPt_jumpNormalMap_two_poisson_mem_pair`, `existsUnique_two_jump_poisson_phase_threshold`,
  `poisson_two_jump_normal_phase_transition`, `poissonTwoJumpPhase_nonvacuous`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v3`):
  Theorem `\ref{main:Poisson_k=2_normal_phase_transition}` (L290–292), `\S 7.1` (L820–881,
  Lemmas `\ref{convexity_lem_1}`–`\ref{convexity_lem_4}`, `\eqref{gamma_delta_c_ineq}`,
  `\eqref{convexity_case_1}`, `\eqref{convexity_case_4}`), `\S 7.3` (L923–931), and Appendix C
  proofs of `convexity_lem_1` (L1394–1440), `convexity_lem_2` (L1442–1540), `convexity_lem_3`
  (L1542–1566), and `convexity_lem_4` (L1568–1669).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

/-! ### 1. Threshold ordering $0 < \delta_\lambda < \gamma_\lambda < c_{2,\lambda}$ -/
section ThresholdOrdering

/-- Strict ordering $\gamma_\lambda < c_{2,\lambda}$ for all $\lambda > 1$. -/
theorem gammaPoisson_lt_cPoisson_two {lam : ℝ} (hlam : 1 < lam) :
    gammaPoisson lam < cPoisson 2 lam :=
  gammaPoisson_lt_of_cPoisson_lt_inv hlam (cPoisson_two_lt_inv (by linarith))

/-- Joint strict ordering $0 < \delta_\lambda < \gamma_\lambda < c_{2,\lambda}$ of the
sub-interval threshold points for all $\lambda > 5 / 4$. -/
theorem delta_lt_gamma_lt_cPoisson_two {lam : ℝ} (hlam : 5 / 4 < lam) :
    0 < deltaPoisson lam ∧ deltaPoisson lam < gammaPoisson lam ∧
      gammaPoisson lam < cPoisson 2 lam :=
  ⟨deltaPoisson_pos hlam, deltaPoisson_lt_gammaPoisson hlam,
    gammaPoisson_lt_cPoisson_two (by linarith)⟩

/-- Strict bound $\lambda F_{2,\lambda}(x) < 1$ whenever $\lambda > 1$ and
$x > \gamma_\lambda$. -/
theorem mul_extPoissonF_two_lt_one_of_gamma_lt {lam x : ℝ} (hlam : 1 < lam)
    (hx : gammaPoisson lam < x) : lam * extPoissonF lam 2 x < 1 := by
  have hpos : 0 < lam := by linarith
  have hf2 : extPoissonF lam 2 x < 1 / lam := (gammaPoisson_lt_iff hlam).mp hx
  simpa [mul_inv_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_left hf2 hpos

/-- Strict bound $\lambda \beta_\lambda(x) < 1$ for $\lambda > 1$ and
$x \in (\gamma_\lambda, c_{2,\lambda}]$. -/
theorem mul_betaPoisson_lt_one_of_mem_Ioc_gamma_cPoisson {lam x : ℝ} (hlam : 1 < lam)
    (hx : x ∈ Ioc (gammaPoisson lam) (cPoisson 2 lam)) : lam * betaPoisson lam x < 1 := by
  have hpos : 0 < lam := by linarith
  exact (mul_le_mul_of_nonneg_left (betaPoisson_le_extPoissonF_two hpos hx.2) hpos.le).trans_lt
    (mul_extPoissonF_two_lt_one_of_gamma_lt hlam hx.1)

end ThresholdOrdering

/-! ### 2. Upper sub-interval estimates on $(\gamma_\lambda, c_{2,\lambda}]$ -/
section UpperSubintervalLemmas

private lemma hasDerivAt_lem13Aux (m lam x : ℝ) :
    HasDerivAt
      (fun t ↦ lam ^ 2 * extPoissonF lam 2 t * (alphaPoisson lam t - betaPoisson lam t) +
        m * lam * extPoissonF lam 2 t)
      (lam ^ 3 * (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x *
          (alphaPoisson lam x - betaPoisson lam x) * (lam * extPoissonF lam 2 x - 1) +
        lam ^ 3 * extPoissonF lam 1 x * extPoissonF lam 2 x * (lam * betaPoisson lam x - m) -
        m * lam ^ 2 * extPoissonF lam 2 x) x := by
  have hf2 := hasDerivAt_extPoissonF_two lam x
  have hαβ := (hasDerivAt_alphaPoisson lam x).sub (hasDerivAt_betaPoisson lam x)
  exact (((hf2.const_mul (lam ^ 2)).mul hαβ).add
    (hf2.const_mul (m * lam))).congr_deriv (by simp only [Pi.sub_apply]; ring)

private lemma strictAntiOn_lem13Aux {m lam : ℝ} (hm : 1 ≤ m) (hlam : 1 < lam) :
    StrictAntiOn
      (fun x ↦ lam ^ 2 * extPoissonF lam 2 x * (alphaPoisson lam x - betaPoisson lam x) +
        m * lam * extPoissonF lam 2 x)
      (Icc (gammaPoisson lam) (cPoisson 2 lam)) := by
  have hpos : 0 < lam := by linarith
  have hcont_f2 : Continuous (extPoissonF lam 2) := (contDiff_extPoissonF_arg lam 2).continuous
  have hcont_α : Continuous (alphaPoisson lam) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_alphaPoisson lam x).continuousAt
  have hcont_β : Continuous (betaPoisson lam) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_betaPoisson lam x).continuousAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (((continuous_const.mul hcont_f2).mul (hcont_α.sub hcont_β)).add
      (continuous_const.mul hcont_f2)).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_lem13Aux m lam x).deriv]
  have hx0 : 0 < x := (gammaPoisson_pos hlam).trans hx.1
  have hsub_pos : 0 < alphaPoisson lam x - betaPoisson lam x :=
    sub_pos.mpr (betaPoisson_lt_alphaPoisson hpos hx0)
  have hf1_pos := extPoissonF_pos lam 1 x
  have hf2_pos := extPoissonF_pos lam 2 x
  have hf2_lt : lam * extPoissonF lam 2 x - 1 < 0 :=
    sub_neg.mpr (mul_extPoissonF_two_lt_one_of_gamma_lt hlam hx.1)
  have hβ_lt : lam * betaPoisson lam x - m < 0 := by
    linarith [mul_betaPoisson_lt_one_of_mem_Ioc_gamma_cPoisson hlam ⟨hx.1, hx.2.le⟩]
  have ht1 : lam ^ 3 * (lam * extPoissonF lam 1 x + 1) * extPoissonF lam 2 x *
      (alphaPoisson lam x - betaPoisson lam x) * (lam * extPoissonF lam 2 x - 1) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hf2_lt
  have ht2 : lam ^ 3 * extPoissonF lam 1 x * extPoissonF lam 2 x *
      (lam * betaPoisson lam x - m) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hβ_lt
  have ht3 : 0 < m * lam ^ 2 * extPoissonF lam 2 x := by positivity
  linarith

private lemma lem13Aux_cPoisson_eq {lam : ℝ} (hlam : 0 < lam) (m : ℝ) :
    lam ^ 2 * extPoissonF lam 2 (cPoisson 2 lam) *
        (alphaPoisson lam (cPoisson 2 lam) - betaPoisson lam (cPoisson 2 lam)) +
      m * lam * extPoissonF lam 2 (cPoisson 2 lam) =
    lam * etaPoisson lam * Real.exp (-etaPoisson lam) - etaPoisson lam ^ 2 +
      m * etaPoisson lam := by
  rw [extPoissonF_cPoisson_eq hlam 2, alphaPoisson_cPoisson_two hlam,
    betaPoisson_cPoisson_two hlam, extPoissonF_one]
  simp only [etaPoisson_apply]; ring

private lemma lem13Aux_ge_cPoisson {m lam x : ℝ} (hm : 1 ≤ m) (hlam : 1 < lam)
    (hx : x ∈ Icc (gammaPoisson lam) (cPoisson 2 lam)) :
    lam * etaPoisson lam * Real.exp (-etaPoisson lam) - etaPoisson lam ^ 2 +
        m * etaPoisson lam ≤
      lam ^ 2 * extPoissonF lam 2 x * (alphaPoisson lam x - betaPoisson lam x) +
        m * lam * extPoissonF lam 2 x := by
  rw [← lem13Aux_cPoisson_eq (by linarith) m]
  exact (strictAntiOn_lem13Aux hm hlam).antitoneOn hx
    ⟨(gammaPoisson_lt_cPoisson_two hlam).le, le_rfl⟩ hx.2

/-- Strict positivity $0 < A_1 + A_4 - A_6$ on $(\gamma_\lambda, c_{2,\lambda}]$ for all
$\lambda \ge 5 / 2$. -/
theorem convexity_lem_1 {lam x : ℝ} (hlam : 5 / 2 ≤ lam)
    (hx : x ∈ Ioc (gammaPoisson lam) (cPoisson 2 lam)) :
    0 < poissonH2Term1 lam x + poissonH2Term4 lam x - poissonH2Term6 lam x := by
  have h1 : 1 < lam := by linarith
  have hpos : 0 < lam := by linarith
  have hx0 : 0 < x := (gammaPoisson_pos h1).trans hx.1
  have hsub_pos : 0 < alphaPoisson lam x - betaPoisson lam x :=
    sub_pos.mpr (betaPoisson_lt_alphaPoisson hpos hx0)
  have hf2_pos := extPoissonF_pos lam 2 x
  have hlin_pos : 0 < (lam * extPoissonF lam 1 x + 1) ^ 2 := by
    have := extPoissonF_pos lam 1 x; positivity
  have hge := lem13Aux_ge_cPoisson le_rfl h1 ⟨hx.1.le, hx.2⟩
  have hgt : 0 < lam ^ 2 * extPoissonF lam 2 x * (alphaPoisson lam x - betaPoisson lam x) +
      1 * lam * extPoissonF lam 2 x - 1 := by
    linarith [eta_endpoint_lem1_gt_one hlam]
  rw [show poissonH2Term1 lam x + poissonH2Term4 lam x - poissonH2Term6 lam x =
      (alphaPoisson lam x - betaPoisson lam x) * (lam * extPoissonF lam 1 x + 1) ^ 2 *
        extPoissonF lam 2 x *
        (lam ^ 2 * extPoissonF lam 2 x * (alphaPoisson lam x - betaPoisson lam x) +
          1 * lam * extPoissonF lam 2 x - 1) by
    rw [poissonH2Term1_apply, poissonH2Term4_apply, poissonH2Term6_apply]; ring]
  positivity

/-- Quantitative lower bound on $A_1 + A_4 - A_6$ across $(\gamma_\lambda, c_{2,\lambda}]$ for all
$\lambda \ge 2$. -/
theorem term1_add_term4_sub_term6_gt {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Ioc (gammaPoisson lam) (cPoisson 2 lam)) :
    -(1301 / 10000) * (alphaPoisson lam x - betaPoisson lam x) *
        (lam * extPoissonF lam 1 x + 1) ^ 2 * extPoissonF lam 2 x <
      poissonH2Term1 lam x + poissonH2Term4 lam x - poissonH2Term6 lam x := by
  have h1 : 1 < lam := by linarith
  have hpos : 0 < lam := by linarith
  have hx0 : 0 < x := (gammaPoisson_pos h1).trans hx.1
  have hfac_pos : 0 < (alphaPoisson lam x - betaPoisson lam x) *
      (lam * extPoissonF lam 1 x + 1) ^ 2 * extPoissonF lam 2 x := by
    have hsub := sub_pos.mpr (betaPoisson_lt_alphaPoisson hpos hx0)
    have hf1 := extPoissonF_pos lam 1 x; have hf2 := extPoissonF_pos lam 2 x
    positivity
  have hge := lem13Aux_ge_cPoisson le_rfl h1 ⟨hx.1.le, hx.2⟩
  have hgt : -(1301 / 10000 : ℝ) <
      lam ^ 2 * extPoissonF lam 2 x * (alphaPoisson lam x - betaPoisson lam x) +
        1 * lam * extPoissonF lam 2 x - 1 := by
    linarith [eta_endpoint_lem1_gt_at_two hlam]
  have hmul := mul_lt_mul_of_pos_left hgt hfac_pos
  refine lt_of_le_of_lt (by linarith) (hmul.trans_eq ?_)
  rw [poissonH2Term1_apply, poissonH2Term4_apply, poissonH2Term6_apply]; ring

/-- Quantitative lower bound on $A_3 + 2 A_7 - A_8$ across $[\gamma_\lambda, c_{2,\lambda}]$ for
all $\lambda \ge 2$. -/
theorem term3_add_two_term7_sub_term8_gt {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Icc (gammaPoisson lam) (cPoisson 2 lam)) :
    (3938 / 10000) * betaPoisson lam x * extPoissonF lam 1 x * (lam * extPoissonF lam 1 x + 1) <
      poissonH2Term3 lam x + 2 * poissonH2Term7 lam x - poissonH2Term8 lam x := by
  have h1 : 1 < lam := by linarith
  have hpos : 0 < lam := by linarith
  have hfac_pos :
      0 < betaPoisson lam x * extPoissonF lam 1 x * (lam * extPoissonF lam 1 x + 1) := by
    have hb := betaPoisson_pos lam x; have hf1 := extPoissonF_pos lam 1 x; positivity
  have hge := lem13Aux_ge_cPoisson (by norm_num : (1 : ℝ) ≤ 2) h1 hx
  have hgt : (3938 / 10000 : ℝ) <
      lam ^ 2 * extPoissonF lam 2 x * (alphaPoisson lam x - betaPoisson lam x) +
        2 * lam * extPoissonF lam 2 x - 1 := by
    linarith [eta_endpoint_lem3_gt hlam]
  have hmul := mul_lt_mul_of_pos_left hgt hfac_pos
  refine lt_of_eq_of_lt (by ring) (hmul.trans_eq ?_)
  rw [poissonH2Term3_apply, poissonH2Term7_apply, poissonH2Term8_apply]; ring

/-- Strict positivity $0 < A_3 + 2 A_7 - A_8$ on $(\gamma_\lambda, c_{2,\lambda}]$ for all
$\lambda \ge 2$. -/
theorem convexity_lem_3 {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Ioc (gammaPoisson lam) (cPoisson 2 lam)) :
    0 < poissonH2Term3 lam x + 2 * poissonH2Term7 lam x - poissonH2Term8 lam x := by
  have hpos : 0 < lam := by linarith
  have hlb : 0 < (3938 / 10000) * betaPoisson lam x * extPoissonF lam 1 x *
      (lam * extPoissonF lam 1 x + 1) := by
    have hb := betaPoisson_pos lam x; have hf1 := extPoissonF_pos lam 1 x; positivity
  exact hlb.trans (term3_add_two_term7_sub_term8_gt hlam ⟨hx.1.le, hx.2⟩)

private def lem2Quad (lam x : ℝ) : ℝ :=
  extPoissonF lam 2 x * (lam * extPoissonF lam 1 x + 1) ^ 2 -
    extPoissonF lam 1 x * (lam * extPoissonF lam 1 x + 2)

private def lem2Prod (lam x : ℝ) : ℝ :=
  lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1)

private lemma continuous_lem2Quad (lam : ℝ) : Continuous (lem2Quad lam) := by
  unfold lem2Quad
  have hc1 := (contDiff_extPoissonF_arg lam 1).continuous
  have hc2 := (contDiff_extPoissonF_arg lam 2).continuous
  exact (hc2.mul ((continuous_const.mul hc1).add continuous_const |>.pow 2)).sub
    (hc1.mul ((continuous_const.mul hc1).add continuous_const))

private lemma continuous_lem2Prod (lam : ℝ) : Continuous (lem2Prod lam) := by
  unfold lem2Prod
  have hcβ : Continuous (betaPoisson lam) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_betaPoisson lam x).continuousAt
  have hc1 := (contDiff_extPoissonF_arg lam 1).continuous
  exact (continuous_const.mul hcβ).mul ((continuous_const.mul hc1).add continuous_const)

private lemma hasDerivAt_lem2Prod (lam x : ℝ) :
    HasDerivAt (lem2Prod lam) (lam ^ 3 * betaPoisson lam x * lem2Quad lam x) x := by
  unfold lem2Prod lem2Quad
  have hβ := (hasDerivAt_betaPoisson lam x).const_mul lam
  have hlin := ((hasDerivAt_extPoissonF_one lam x).const_mul lam).add_const 1
  exact (hβ.mul hlin).congr_deriv (by ring)

private lemma hasDerivAt_lem2Quad (lam x : ℝ) :
    HasDerivAt (lem2Quad lam)
      (lam * (lam * extPoissonF lam 1 x + 1) *
        (extPoissonF lam 1 x *
          (2 - lam ^ 2 * extPoissonF lam 1 x * extPoissonF lam 2 x -
            4 * lam * extPoissonF lam 2 x) - extPoissonF lam 2 x)) x := by
  unfold lem2Quad
  have hf1 := hasDerivAt_extPoissonF_one lam x
  have hf2 := hasDerivAt_extPoissonF_two lam x
  have hlin1 := (hf1.const_mul lam).add_const 1
  have hlin2 := (hf1.const_mul lam).add_const 2
  exact ((hf2.mul (hlin1.pow 2)).sub (hf1.mul hlin2)).congr_deriv
    (by simp only [Pi.pow_apply]; ring)

private lemma strictAntiOn_lem2Quad {lam : ℝ} (hlam : 2 ≤ lam) :
    StrictAntiOn (lem2Quad lam) (Iic (cPoisson 2 lam)) := by
  have hpos : 0 < lam := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (continuous_lem2Quad lam).continuousOn
    fun x hx ↦ ?_
  rw [interior_Iic, mem_Iio] at hx
  rw [(hasDerivAt_lem2Quad lam x).deriv]
  have hf1_ge : Real.exp (-etaPoisson lam) ≤ extPoissonF lam 1 x := by
    simpa [extPoissonF_one, etaPoisson_apply] using extPoissonF_antitone hpos.le 1 hx.le
  have hf2_ge : cPoisson 2 lam ≤ extPoissonF lam 2 x := by
    have h := extPoissonF_antitone hpos.le 2 hx.le
    rwa [extPoissonF_cPoisson_eq hpos 2] at h
  have hprod1 : lam * etaPoisson lam * Real.exp (-etaPoisson lam) ≤
      lam ^ 2 * extPoissonF lam 1 x * extPoissonF lam 2 x := by
    have hmul : Real.exp (-etaPoisson lam) * cPoisson 2 lam ≤
        extPoissonF lam 1 x * extPoissonF lam 2 x :=
      mul_le_mul hf1_ge hf2_ge (cPoisson_pos hpos 2).le (extPoissonF_pos lam 1 x).le
    calc lam * etaPoisson lam * Real.exp (-etaPoisson lam)
        = lam ^ 2 * (Real.exp (-etaPoisson lam) * cPoisson 2 lam) := by
            simp only [etaPoisson_apply]; ring
      _ ≤ lam ^ 2 * (extPoissonF lam 1 x * extPoissonF lam 2 x) :=
            mul_le_mul_of_nonneg_left hmul (sq_nonneg lam)
      _ = lam ^ 2 * extPoissonF lam 1 x * extPoissonF lam 2 x := by ring
  have hprod2 : 4 * etaPoisson lam ≤ 4 * lam * extPoissonF lam 2 x := by
    simp only [etaPoisson_apply]; nlinarith
  have hbr_neg : 2 - lam ^ 2 * extPoissonF lam 1 x * extPoissonF lam 2 x -
      4 * lam * extPoissonF lam 2 x < 0 := by
    linarith [mul_etaPoisson_exp_neg_add_four_eta_gt_two hlam]
  have hf1_pos := extPoissonF_pos lam 1 x
  have hf2_pos := extPoissonF_pos lam 2 x
  have hinner : extPoissonF lam 1 x *
      (2 - lam ^ 2 * extPoissonF lam 1 x * extPoissonF lam 2 x -
        4 * lam * extPoissonF lam 2 x) - extPoissonF lam 2 x < 0 := by
    nlinarith [mul_neg_of_pos_of_neg hf1_pos hbr_neg]
  exact mul_neg_of_pos_of_neg (by positivity) hinner

private lemma lem2Quad_gammaPoisson {lam : ℝ} (hlam : 1 < lam) :
    lem2Quad lam (gammaPoisson lam) = 1 / lam := by
  have hpos : 0 < lam := by linarith
  unfold lem2Quad
  rw [extPoissonF_gammaPoisson hlam]; field_simp [hpos.ne']; ring

private lemma lem2Quad_cPoisson_neg {lam : ℝ} (hlam : 2 ≤ lam) :
    lem2Quad lam (cPoisson 2 lam) < 0 := by
  have hpos : 0 < lam := by linarith
  set c₂ := cPoisson 2 lam
  set η := etaPoisson lam
  set F₁ := extPoissonF lam 1 c₂
  have hF1_eq : F₁ = Real.exp (-η) := by simp [F₁, c₂, η, etaPoisson_apply]
  have hF1_pos : 0 < F₁ := extPoissonF_pos lam 1 c₂
  have hη_ub : η < 5284 / 10000 := etaPoisson_lt_ub hpos
  have hF1_lb : 1 - 5284 / 10000 + (5284 / 10000 : ℝ) ^ 2 / 2 - (5284 / 10000) ^ 3 / 6 +
      (5284 / 10000) ^ 4 / 24 - (5284 / 10000) ^ 5 / 120 ≤ F₁ := by
    rw [hF1_eq]
    exact (exp_neg_ge_taylor5 (by norm_num)).trans (Real.exp_le_exp.mpr (neg_le_neg hη_ub.le))
  have hc2_le : c₂ ≤ cPoisson 2 2 :=
    (cPoisson_strictAntiOn (by omega)).antitoneOn (by norm_num : (0 : ℝ) < 2) hpos hlam
  have hc2_ub : c₂ < 26197 / 100000 := hc2_le.trans_lt cPoisson_two_two_mem_Ioo.2
  have hinner_neg : (η - 1) * F₁ + c₂ < 0 := by nlinarith
  have hid : lem2Quad lam c₂ = (lam * F₁ + 1) * ((η - 1) * F₁ + c₂) - F₁ := by
    unfold lem2Quad
    rw [extPoissonF_cPoisson_eq hpos 2]
    simp only [c₂, η, F₁, etaPoisson_apply]; ring
  rw [hid]
  have hprod_neg : (lam * F₁ + 1) * ((η - 1) * F₁ + c₂) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hinner_neg
  linarith

private lemma lem2Prod_ge_min {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Icc (gammaPoisson lam) (cPoisson 2 lam)) :
    min (lem2Prod lam (gammaPoisson lam)) (lem2Prod lam (cPoisson 2 lam)) ≤ lem2Prod lam x := by
  have h1 : 1 < lam := by linarith
  have hpos : 0 < lam := by linarith
  have hgc : gammaPoisson lam < cPoisson 2 lam := gammaPoisson_lt_cPoisson_two h1
  have hq_pos : 0 < lem2Quad lam (gammaPoisson lam) := by
    rw [lem2Quad_gammaPoisson h1]; positivity
  have hq_neg := lem2Quad_cPoisson_neg hlam
  obtain ⟨z, hz_mem, hz_zero⟩ := intermediate_value_Icc' hgc.le
    (continuous_lem2Quad lam).continuousOn ⟨hq_neg.le, hq_pos.le⟩
  rcases le_or_gt x z with hxz | hzx
  · have hmono : StrictMonoOn (lem2Prod lam) (Icc (gammaPoisson lam) z) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_lem2Prod lam).continuousOn
        fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hasDerivAt_lem2Prod lam y).deriv]
      have hqy : 0 < lem2Quad lam y := by
        rw [← hz_zero]
        exact strictAntiOn_lem2Quad hlam (hy.2.le.trans hz_mem.2) hz_mem.2 hy.2
      have hb := betaPoisson_pos lam y; positivity
    exact (min_le_left _ _).trans
      (hmono.monotoneOn ⟨le_rfl, hx.1.trans hxz⟩ ⟨hx.1, hxz⟩ hx.1)
  · have hanti : StrictAntiOn (lem2Prod lam) (Icc z (cPoisson 2 lam)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_lem2Prod lam).continuousOn
        fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hasDerivAt_lem2Prod lam y).deriv]
      have hqy : lem2Quad lam y < 0 := by
        rw [← hz_zero]
        exact strictAntiOn_lem2Quad hlam hz_mem.2 hy.2.le hy.1
      have hb := betaPoisson_pos lam y
      exact mul_neg_of_pos_of_neg (by positivity) hqy
    exact (min_le_right _ _).trans
      (hanti.antitoneOn ⟨hzx.le, hx.2⟩ ⟨hz_mem.2, le_rfl⟩ hx.2)

private lemma lem2Prod_gammaPoisson_eq {lam : ℝ} (hlam : 1 < lam) :
    lem2Prod lam (gammaPoisson lam) =
      Real.exp (lam * gammaPoisson lam - 1) *
        (lam * Real.exp (-(lam * gammaPoisson lam)) + 1) := by
  unfold lem2Prod
  rw [mul_betaPoisson_gammaPoisson_eq hlam, extPoissonF_one]

private lemma strictMonoOn_lem2Prod_gammaPoisson :
    StrictMonoOn (fun lam ↦ lem2Prod lam (gammaPoisson lam)) (Ici 2) := by
  let φ : ℝ → ℝ := fun t ↦
    Real.exp (t * gammaPoisson t - 1) * (t * Real.exp (-(t * gammaPoisson t)) + 1)
  have hcont_θ : ContinuousOn (fun t ↦ t * gammaPoisson t) (Ici 2) :=
    continuousOn_id.mul fun t ht ↦
      (continuousAt_gammaPoisson (by linarith [mem_Ici.mp ht])).continuousWithinAt
  have hcont_φ : ContinuousOn φ (Ici 2) :=
    (Real.continuous_exp.comp_continuousOn (hcont_θ.sub continuousOn_const)).mul
      ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn hcont_θ.neg)).add
        continuousOn_const)
  have hsmono_φ : StrictMonoOn φ (Ici 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 2) hcont_φ fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := by linarith
    set θ := t * gammaPoisson t
    set E := Real.exp (-θ)
    set θ' := (E - 1 + 1 / t) / (t * E + 1)
    have hd_θ : HasDerivAt (fun s ↦ s * gammaPoisson s) θ' t := hasDerivAt_mul_gammaPoisson ht1
    have hd1 : HasDerivAt (fun s ↦ Real.exp (s * gammaPoisson s - 1))
        (Real.exp (θ - 1) * θ') t := (hd_θ.sub_const 1).exp
    have hd2 : HasDerivAt (fun s ↦ s * Real.exp (-(s * gammaPoisson s)) + 1)
        (1 * E + t * (E * -θ')) t := (((hasDerivAt_id t).mul hd_θ.neg.exp).add_const 1)
    have hd_φ : HasDerivAt φ (Real.exp (θ - 1) * (θ' + E)) t :=
      (hd1.mul hd2).congr_deriv (by ring)
    rw [hd_φ.deriv]
    have hθ_ub : θ < 5284 / 10000 := by
      calc θ = t * gammaPoisson t := rfl
        _ < t * cPoisson 2 t := mul_lt_mul_of_pos_left (gammaPoisson_lt_cPoisson_two ht1) ht0
        _ = etaPoisson t := rfl
        _ < 5284 / 10000 := etaPoisson_lt_ub ht0
    have hE_gt : 1 / 2 < E := by
      have hlog : -Real.log 2 < -θ := by linarith [Real.log_two_gt_d9]
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
        _ < Real.exp (-θ) := Real.exp_lt_exp.mpr hlog
    have hE_pos : 0 < E := Real.exp_pos _
    have hden_pos : 0 < t * E + 1 := by positivity
    have hsum_pos : 0 < θ' + E := by
      have hmul_eq : (t * E + 1) * (θ' + E) = t * E ^ 2 + (2 * E - 1) + 1 / t := by
        dsimp only [θ']; field_simp [hden_pos.ne']; ring
      have hrhs_pos : 0 < t * E ^ 2 + (2 * E - 1) + 1 / t := by
        have : 0 < 2 * E - 1 := by linarith
        have : 0 < t * E ^ 2 := by positivity
        have : 0 < 1 / t := by positivity
        linarith
      exact pos_of_mul_pos_right (hmul_eq.symm ▸ hrhs_pos) hden_pos.le
    exact mul_pos (Real.exp_pos _) hsum_pos
  intro a ha b hb hab; dsimp only
  rw [lem2Prod_gammaPoisson_eq (by linarith [mem_Ici.mp ha]),
    lem2Prod_gammaPoisson_eq (by linarith [mem_Ici.mp hb])]
  exact hsmono_φ ha hb hab

private lemma one_eighth_lt_gammaPoisson_two : 1 / 8 < gammaPoisson 2 := by
  rw [← (extPoissonF_strictAnti two_pos (by omega : 1 ≤ 2)).lt_iff_gt,
    extPoissonF_gammaPoisson one_lt_two]
  have hf1 : extPoissonF 2 1 (1 / 8) = Real.exp (-(1 / 4 : ℝ)) := by
    rw [extPoissonF_one]; norm_num
  have ht5 := exp_neg_ge_taylor5 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have harg : -Real.log 2 < 2 * (extPoissonF 2 1 (1 / 8) - 1 / 8 - 1) := by
    rw [hf1]; linarith [Real.log_two_gt_d9]
  calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
    _ < Real.exp (2 * (extPoissonF 2 1 (1 / 8) - 1 / 8 - 1)) := Real.exp_lt_exp.mpr harg
    _ = extPoissonF 2 2 (1 / 8) := rfl

private lemma lem2Prod_gammaPoisson_two_gt : 1207 / 1000 < lem2Prod 2 (gammaPoisson 2) := by
  have hg : 1 / 4 < 2 * gammaPoisson 2 := by linarith [one_eighth_lt_gammaPoisson_two]
  have heq : lem2Prod 2 (gammaPoisson 2) =
      Real.exp (2 * gammaPoisson 2 - 1) * (2 * gammaPoisson 2 + 3 - Real.log 2) := by
    unfold lem2Prod
    rw [mul_betaPoisson_gammaPoisson_eq one_lt_two,
      mul_extPoissonF_one_gammaPoisson_eq one_lt_two]
    ring
  have hexp : 1 - 3 / 4 + (3 / 4 : ℝ) ^ 2 / 2 - (3 / 4) ^ 3 / 6 + (3 / 4) ^ 4 / 24 -
      (3 / 4) ^ 5 / 120 < Real.exp (2 * gammaPoisson 2 - 1) :=
    (exp_neg_ge_taylor5 (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans_lt
      (Real.exp_lt_exp.mpr (by linarith))
  have hlin : 13 / 4 - 0.6931471808 < 2 * gammaPoisson 2 + 3 - Real.log 2 := by
    linarith [Real.log_two_lt_d9]
  rw [heq]; nlinarith [Real.exp_pos (2 * gammaPoisson 2 - 1)]

/-- Uniform lower bound $1.1444 < \lambda \beta_\lambda(x) (\lambda F_{1,\lambda}(x) + 1)$ across
$[\gamma_\lambda, c_{2,\lambda}]$ for all $\lambda \ge 2$. -/
theorem mul_betaPoisson_mul_gt_on_Icc {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Icc (gammaPoisson lam) (cPoisson 2 lam)) :
    11444 / 10000 < lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1) := by
  have hpos : 0 < lam := by linarith
  have hge := lem2Prod_ge_min hlam hx
  have hc_eq : lem2Prod lam (cPoisson 2 lam) =
      etaPoisson lam * (lam * Real.exp (-etaPoisson lam) + 1) := by
    unfold lem2Prod
    rw [betaPoisson_cPoisson_two hpos, extPoissonF_one, etaPoisson_apply]
  have hc_gt : 11444 / 10000 < lem2Prod lam (cPoisson 2 lam) := by
    rw [hc_eq]; exact eta_endpoint_lem2_gt hlam
  have hg_ge := strictMonoOn_lem2Prod_gammaPoisson.monotoneOn (le_rfl : (2 : ℝ) ∈ Ici 2) hlam hlam
  have hg_gt : 11444 / 10000 < lem2Prod lam (gammaPoisson lam) := by
    linarith [lem2Prod_gammaPoisson_two_gt]
  exact (lt_min hg_gt hc_gt).trans_le hge

/-- Quantitative lower bound on $A_3 - A_5$ across $(\gamma_\lambda, c_{2,\lambda}]$ for all
$\lambda \ge 2$. -/
theorem term3_sub_term5_gt {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Ioc (gammaPoisson lam) (cPoisson 2 lam)) :
    (1444 / 10000) * lam * (alphaPoisson lam x - betaPoisson lam x) * extPoissonF lam 1 x *
        extPoissonF lam 2 x <
      poissonH2Term3 lam x - poissonH2Term5 lam x := by
  have h1 : 1 < lam := by linarith
  have hpos : 0 < lam := by linarith
  have hx0 : 0 < x := (gammaPoisson_pos h1).trans hx.1
  have hfac_pos : 0 < lam * (alphaPoisson lam x - betaPoisson lam x) * extPoissonF lam 1 x *
      extPoissonF lam 2 x := by
    have hsub := sub_pos.mpr (betaPoisson_lt_alphaPoisson hpos hx0)
    have hf1 := extPoissonF_pos lam 1 x; have hf2 := extPoissonF_pos lam 2 x
    positivity
  have hgt : (1444 / 10000 : ℝ) <
      lam * betaPoisson lam x * (lam * extPoissonF lam 1 x + 1) - 1 := by
    linarith [mul_betaPoisson_mul_gt_on_Icc hlam ⟨hx.1.le, hx.2⟩]
  have hmul := mul_lt_mul_of_pos_left hgt hfac_pos
  refine lt_of_eq_of_lt (by ring) (hmul.trans_eq ?_)
  rw [poissonH2Term3_apply, poissonH2Term5_apply]; ring

/-- Strict positivity $0 < A_3 - A_5$ on $(\gamma_\lambda, c_{2,\lambda}]$ for all
$\lambda \ge 2$. -/
theorem convexity_lem_2 {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Ioc (gammaPoisson lam) (cPoisson 2 lam)) :
    0 < poissonH2Term3 lam x - poissonH2Term5 lam x := by
  have h1 : 1 < lam := by linarith
  have hpos : 0 < lam := by linarith
  have hx0 : 0 < x := (gammaPoisson_pos h1).trans hx.1
  have hlb : 0 < (1444 / 10000) * lam * (alphaPoisson lam x - betaPoisson lam x) *
      extPoissonF lam 1 x * extPoissonF lam 2 x := by
    have hsub := sub_pos.mpr (betaPoisson_lt_alphaPoisson hpos hx0)
    have hf1 := extPoissonF_pos lam 1 x; have hf2 := extPoissonF_pos lam 2 x
    positivity
  exact hlb.trans (term3_sub_term5_gt hlam hx)

private lemma extPoissonF_two_le_one_arg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    extPoissonF lam 2 x ≤ extPoissonF lam 1 x := by
  have hle : extPoissonF lam 1 x ≤ 1 := extPoissonF_le_one hlam 1 hx
  rw [show (2 : ℕ) = 1 + 1 from rfl, extPoissonF_succ]; nth_rw 2 [extPoissonF_one]
  rw [Real.exp_le_exp]; nlinarith

/-- Combined positivity $0 < A_1 + A_4 - A_6 + 2 A_3 - A_5 + 2 A_7 - A_8$ on
$(\gamma_\lambda, c_{2,\lambda}]$ in the intermediate regime $2 \le \lambda < 5 / 2$. -/
theorem convexity_lem_4 {lam x : ℝ} (h2 : 2 ≤ lam) (h25 : lam < 5 / 2)
    (hx : x ∈ Ioc (gammaPoisson lam) (cPoisson 2 lam)) :
    0 < poissonH2Term1 lam x + poissonH2Term4 lam x - poissonH2Term6 lam x +
      2 * poissonH2Term3 lam x - poissonH2Term5 lam x + 2 * poissonH2Term7 lam x -
      poissonH2Term8 lam x := by
  have h1 : 1 < lam := by linarith
  have hpos : 0 < lam := by linarith
  have hx0 : 0 < x := (gammaPoisson_pos h1).trans hx.1
  have hbd1 := term1_add_term4_sub_term6_gt h2 hx
  have hbd2 := term3_sub_term5_gt h2 hx
  have hbd3 := term3_add_two_term7_sub_term8_gt h2 ⟨hx.1.le, hx.2⟩
  set α := alphaPoisson lam x
  set β := betaPoisson lam x
  set F₁ := extPoissonF lam 1 x
  set F₂ := extPoissonF lam 2 x
  set E := Real.exp (lam * F₁ - lam)
  have hα_pos : 0 < α := alphaPoisson_pos lam x
  have hβ_pos : 0 < β := betaPoisson_pos lam x
  have hF1_pos : 0 < F₁ := extPoissonF_pos lam 1 x
  have hF2_pos : 0 < F₂ := extPoissonF_pos lam 2 x
  have hβ_eq : β = α * E := betaPoisson_eq_alphaPoisson_mul lam x
  have hf1_ge_eta : Real.exp (-etaPoisson lam) ≤ F₁ := by
    simpa [F₁, extPoissonF_one, etaPoisson_apply] using extPoissonF_antitone hpos.le 1 hx.2
  have hE_gt : 3584 / 10000 < E :=
    (exp_mul_exp_neg_eta_sub_gt h2 h25.le).trans_le
      (Real.exp_le_exp.mpr (by nlinarith))
  have hlamF1_gt : 11843 / 10000 < lam * F₁ :=
    (mul_exp_neg_eta_gt h2).trans_le (mul_le_mul_of_nonneg_left hf1_ge_eta hpos.le)
  have hη_gt : 5239 / 10000 < etaPoisson lam := etaPoisson_ge_at_two_on_Ico h2 h25.le
  have hlamF2_ge : etaPoisson lam ≤ lam * F₂ := by
    have hf2_ge : cPoisson 2 lam ≤ F₂ := by
      have h := extPoissonF_antitone hpos.le 2 hx.2
      rwa [extPoissonF_cPoisson_eq hpos 2] at h
    simpa [etaPoisson_apply] using mul_le_mul_of_nonneg_left hf2_ge hpos.le
  have hlamF2_lt : lam * F₂ < 1 := mul_extPoissonF_two_lt_one_of_gamma_lt h1 hx.1
  have hF2_le_F1 : F₂ ≤ F₁ := extPoissonF_two_le_one_arg hpos.le hx0.le
  have hg1 : (354 / 10000) * lam * F₁ ^ 2 * α <
      β * ((3938 / 10000) * lam * F₁ ^ 2 + (1301 / 10000) * lam ^ 2 * F₁ ^ 2 * F₂) -
        (1301 / 10000) * lam ^ 2 * α * F₁ ^ 2 * F₂ := by
    have hin : (354 / 10000) * α <
        β * (3938 / 10000 + (1301 / 10000) * (lam * F₂)) -
          (1301 / 10000) * α * (lam * F₂) := by
      have hstep1 : β * (3938 / 10000 + (1301 / 10000) * (5239 / 10000)) - (1301 / 10000) * α <
          β * (3938 / 10000 + (1301 / 10000) * (lam * F₂)) -
            (1301 / 10000) * α * (lam * F₂) := by nlinarith
      rw [hβ_eq] at hstep1; nlinarith
    have hmul := mul_lt_mul_of_pos_left hin (by positivity : 0 < lam * F₁ ^ 2)
    linarith
  have hg2 : (470 / 10000) * F₁ * α <
      β * ((3938 / 10000) * F₁ + (1158 / 10000) * lam * F₁ * F₂) -
        (1158 / 10000) * lam * α * F₁ * F₂ := by
    have hin : (470 / 10000) * α <
        β * (3938 / 10000 + (1158 / 10000) * (lam * F₂)) -
          (1158 / 10000) * α * (lam * F₂) := by
      have hstep2 : β * (3938 / 10000 + (1158 / 10000) * (5239 / 10000)) - (1158 / 10000) * α <
          β * (3938 / 10000 + (1158 / 10000) * (lam * F₂)) -
            (1158 / 10000) * α * (lam * F₂) := by nlinarith
      rw [hβ_eq] at hstep2; nlinarith
    have hmul := mul_lt_mul_of_pos_left hin hF1_pos
    linarith
  have hg3 : -(835 / 10000) * F₁ * α < (1301 / 10000) * F₂ * (β - α) := by
    have hsub_gt : -(835 / 10000 : ℝ) < (1301 / 10000) * (E - 1) := by linarith
    have h1_sub : -(835 / 10000) * F₂ * α < (1301 / 10000) * F₂ * (β - α) := by
      have hm := mul_lt_mul_of_pos_right hsub_gt (mul_pos hF2_pos hα_pos)
      rw [hβ_eq]; linarith [show -(835 / 10000 : ℝ) * (F₂ * α) = -(835 / 10000) * F₂ * α by ring,
        show (1301 / 10000 : ℝ) * (E - 1) * (F₂ * α) = (1301 / 10000) * F₂ * (α * E - α) by ring]
    nlinarith
  have hrem_pos : 0 < (354 / 10000) * lam * F₁ ^ 2 * α + (470 / 10000) * F₁ * α -
      (835 / 10000) * F₁ * α := by
    have hin : 0 < (354 / 10000) * (lam * F₁) - 365 / 10000 := by linarith
    have hmul := mul_pos (mul_pos hF1_pos hα_pos) hin
    linarith
  have hsum_eq :
      -(1301 / 10000) * (α - β) * (lam * F₁ + 1) ^ 2 * F₂ +
        (1444 / 10000) * lam * (α - β) * F₁ * F₂ +
        (3938 / 10000) * β * F₁ * (lam * F₁ + 1) =
      (β * ((3938 / 10000) * lam * F₁ ^ 2 + (1301 / 10000) * lam ^ 2 * F₁ ^ 2 * F₂) -
          (1301 / 10000) * lam ^ 2 * α * F₁ ^ 2 * F₂) +
        (β * ((3938 / 10000) * F₁ + (1158 / 10000) * lam * F₁ * F₂) -
          (1158 / 10000) * lam * α * F₁ * F₂) +
        (1301 / 10000) * F₂ * (β - α) := by ring
  linarith

/-- Consolidated upper sub-interval positivity
$0 < A_1 + 2 A_3 + A_4 - A_5 - A_6 + 2 A_7 - A_8$ on $(\gamma_\lambda, c_{2,\lambda}]$ for all
$\lambda \ge 2$. -/
theorem upper_subinterval_pos {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Ioc (gammaPoisson lam) (cPoisson 2 lam)) :
    0 < poissonH2Term1 lam x + 2 * poissonH2Term3 lam x + poissonH2Term4 lam x -
      poissonH2Term5 lam x - poissonH2Term6 lam x + 2 * poissonH2Term7 lam x -
      poissonH2Term8 lam x := by
  rcases lt_or_ge lam (5 / 2) with hlt | hge
  · linarith [convexity_lem_4 hlam hlt hx]
  · linarith [convexity_lem_1 hge hx, convexity_lem_2 hlam hx, convexity_lem_3 hlam hx]

/-- Strict positivity of `poissonH2Bracket` on $(\gamma_\lambda, c_{2,\lambda}]$ for all
$\lambda \ge 2$. -/
theorem poissonH2Bracket_pos_of_mem_Ioc_gamma_cPoisson {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Ioc (gammaPoisson lam) (cPoisson 2 lam)) :
    0 < poissonH2Bracket lam x := by
  rw [poissonH2Bracket_apply]
  linarith [poissonH2Term2_pos (by linarith : 0 < lam) x, upper_subinterval_pos hlam hx]

end UpperSubintervalLemmas

/-! ### 3. Strict convexity of $H_{2,\lambda}$ on $[0, c_{2,\lambda}]$ for $\lambda \ge 2$ -/
section StrictConvexity

/-- Global sub-interval positivity of `poissonH2Bracket` across $[0, c_{2,\lambda}]$ for all
$\lambda \ge 2$. -/
theorem poissonH2Bracket_pos {lam x : ℝ} (hlam : 2 ≤ lam) (hx : x ∈ Icc 0 (cPoisson 2 lam)) :
    0 < poissonH2Bracket lam x := by
  rcases le_or_gt x (gammaPoisson lam) with hxg | hgx
  · exact poissonH2Bracket_pos_of_mem_Icc_gammaPoisson hlam ⟨hx.1, hxg⟩
  · exact poissonH2Bracket_pos_of_mem_Ioc_gamma_cPoisson hlam ⟨hgx, hx.2⟩

/-- Strict positivity $0 < H''_{2,\lambda}(x)$ of the second derivative on $[0, c_{2,\lambda}]$
for all $\lambda \ge 2$. -/
theorem deriv2_jumpNormalMap_two_poisson_pos {lam x : ℝ} (hlam : 2 ≤ lam)
    (hx : x ∈ Icc 0 (cPoisson 2 lam)) :
    0 < deriv^[2] (jumpNormalMap (poissonMeasure lam.toNNReal) 2) x := by
  have hpos : 0 < lam := by linarith
  rw [deriv2_jumpNormalMap_two_poisson_eq hpos.le x]
  have hH := jumpNormalMap_two_poisson_pos hpos.le x
  have hB := poissonH2Bracket_pos hlam hx
  positivity

/-- Strict monotonicity of the first derivative $H'_{2,\lambda}$ across $[0, c_{2,\lambda}]$ for
all $\lambda \ge 2$. -/
theorem strictMonoOn_deriv_jumpNormalMap_two_poisson {lam : ℝ} (hlam : 2 ≤ lam) :
    StrictMonoOn (deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2))
      (Icc 0 (cPoisson 2 lam)) := by
  have hcont : Continuous (deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2)) :=
    (contDiff_jumpNormalMap_two_poisson (by linarith)).continuous_deriv (by simp)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun x hx ↦ ?_
  change 0 < deriv^[2] (jumpNormalMap (poissonMeasure lam.toNNReal) 2) x
  exact deriv2_jumpNormalMap_two_poisson_pos hlam (interior_subset hx)

/-- Strict convexity of $H_{2,\lambda}$ on $[0, c_{2,\lambda}]$ for all $\lambda \ge 2$. -/
theorem strictConvexOn_jumpNormalMap_two_poisson {lam : ℝ} (hlam : 2 ≤ lam) :
    StrictConvexOn ℝ (Icc 0 (cPoisson 2 lam))
      (jumpNormalMap (poissonMeasure lam.toNNReal) 2) :=
  strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    (contDiff_jumpNormalMap_two_poisson (by linarith)).continuous.continuousOn
    fun _ hx ↦ deriv2_jumpNormalMap_two_poisson_pos hlam hx

end StrictConvexity

/-! ### 4. Exact two-jump phase transition at $\lambda_c$ -/
section PhaseTransition

/-- For $2 \le \lambda \le \lambda_c$, the two-jump normal loss probability equals the fixed point
$c_{2,\lambda}$. -/
theorem nl_two_poisson_eq_cPoisson_of_le_lambdaCrit {lam : ℝ} (h2 : 2 ≤ lam)
    (hle : lam ≤ lambdaCrit) :
    nl (poissonMeasure lam.toNNReal) 2 = cPoisson 2 lam := by
  set μ := poissonMeasure lam.toNNReal
  have hpos : 0 < lam := by linarith
  have hμ0 := poissonMeasure_real_singleton_zero_pos lam
  have hμ0_lt := poissonMeasure_real_singleton_zero_lt_one hpos
  have hnl_le : nl μ 2 ≤ cPoisson 2 lam := nl_le_jumpFixedPt μ hμ0 hμ0_lt (by omega)
  by_contra hne
  have hnl_lt : nl μ 2 < cPoisson 2 lam := lt_of_le_of_ne hnl_le hne
  have hdiff : Differentiable ℝ (jumpNormalMap μ 2) :=
    (contDiff_jumpNormalMap_two_poisson hpos.le).differentiable (by simp)
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_eq_slope (jumpNormalMap μ 2) hnl_lt
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hfix_c : jumpNormalMap μ 2 (cPoisson 2 lam) = cPoisson 2 lam :=
    jumpNormalMap_jumpFixedPt_eq μ hμ0 hμ0_lt (by omega)
  have hfix_nl : jumpNormalMap μ 2 (nl μ 2) = nl μ 2 :=
    nl_eq_jumpNormalMap μ hμ0 hμ0_lt (by omega)
  have hξ_one : deriv (jumpNormalMap μ 2) ξ = 1 := by
    rw [hξ_deriv, hfix_c, hfix_nl, div_self (sub_ne_zero.mpr hnl_lt.ne')]
  have hnl_pos : 0 < nl μ 2 := hμ0.trans (measureReal_zero_lt_nl μ hμ0 hμ0_lt (by omega))
  have hslope_lt : deriv (jumpNormalMap μ 2) ξ < deriv (jumpNormalMap μ 2) (cPoisson 2 lam) :=
    strictMonoOn_deriv_jumpNormalMap_two_poisson h2 ⟨(hnl_pos.trans hξ_mem.1).le, hξ_mem.2.le⟩
      ⟨(cPoisson_pos hpos 2).le, le_rfl⟩ hξ_mem.2
  have hc_le_one : deriv (jumpNormalMap μ 2) (cPoisson 2 lam) ≤ 1 :=
    (strictMonoOn_deriv_jumpNormalMap_two_cPoisson.monotoneOn
      (by linarith : (1 : ℝ) ≤ lam) lambdaCrit_ge_one hle).trans_eq
      deriv_jumpNormalMap_two_cPoisson_lambdaCrit
  linarith

/-- Zero normal draw probability $\nd_{2,\lambda} = 0$ throughout $2 \le \lambda \le \lambda_c$
(including at the critical point $\lambda = \lambda_c$). -/
theorem nd_two_poisson_eq_zero_of_le_lambdaCrit {lam : ℝ} (h2 : 2 ≤ lam)
    (hle : lam ≤ lambdaCrit) :
    nd (poissonMeasure lam.toNNReal) 2 = 0 := by
  set μ := poissonMeasure lam.toNNReal
  have hpos : 0 < lam := by linarith
  have hμ0 := poissonMeasure_real_singleton_zero_pos lam
  have hμ0_lt := poissonMeasure_real_singleton_zero_lt_one hpos
  have hnd_nn : 0 ≤ nd μ 2 := by rw [nd_def]; exact measureReal_nonneg
  by_contra hne
  have hnd_pos : 0 < nd μ 2 := lt_of_le_of_ne hnd_nn (Ne.symm hne)
  have hlt := (nd_pos_iff_nl_lt_jumpFixedPt μ hμ0 hμ0_lt (by omega)).mp hnd_pos
  exact hlt.ne (nl_two_poisson_eq_cPoisson_of_le_lambdaCrit h2 hle)

/-- Zero normal draw probability $\nd_{2,\lambda} = 0$ for all $2 \le \lambda < \lambda_c$. -/
theorem nd_two_poisson_eq_zero_of_lt_lambdaCrit {lam : ℝ} (h2 : 2 ≤ lam)
    (hlt : lam < lambdaCrit) :
    nd (poissonMeasure lam.toNNReal) 2 = 0 :=
  nd_two_poisson_eq_zero_of_le_lambdaCrit h2 hlt.le

/-- Strict inequality $\nl_{2,\lambda} < c_{2,\lambda}$ in the supercritical regime
$\lambda > \lambda_c$. -/
theorem nl_two_poisson_lt_cPoisson_of_lambdaCrit_lt {lam : ℝ} (hgt : lambdaCrit < lam) :
    nl (poissonMeasure lam.toNNReal) 2 < cPoisson 2 lam := by
  set μ := poissonMeasure lam.toNNReal
  have hpos : 0 < lam := by linarith [two_lt_lambdaCrit]
  have hμ0 := poissonMeasure_real_singleton_zero_pos lam
  have hμ0_lt := poissonMeasure_real_singleton_zero_lt_one hpos
  have hdiff : Differentiable ℝ (jumpNormalMap μ 2) :=
    (contDiff_jumpNormalMap_two_poisson hpos.le).differentiable (by simp)
  obtain ⟨y, hy_mem, hy_fix⟩ := exists_fixedPt_Ioo_of_one_lt_deriv
    hdiff.continuous.continuousOn (cPoisson_pos hpos 2)
    (jumpNormalMap_two_poisson_pos hpos.le 0)
    (jumpNormalMap_jumpFixedPt_eq μ hμ0 hμ0_lt (by omega))
    (hdiff (cPoisson 2 lam))
    (one_lt_deriv_jumpNormalMap_two_cPoisson hgt)
  have hy_le : y ≤ jumpFixedPt μ (2 - 1) :=
    hy_mem.2.le.trans (cPoisson_lt_pred hpos 1).le
  exact ((nl_isLeast_fixedPt μ hμ0 hμ0_lt (by omega)).2 ⟨⟨hy_mem.1, hy_le⟩, hy_fix⟩).trans_lt
    hy_mem.2

/-- Strict positivity $0 < \nd_{2,\lambda}$ of the two-jump normal draw probability in the
supercritical regime $\lambda > \lambda_c$. -/
theorem nd_two_poisson_pos_of_lambdaCrit_lt {lam : ℝ} (hgt : lambdaCrit < lam) :
    0 < nd (poissonMeasure lam.toNNReal) 2 := by
  have hpos : 0 < lam := by linarith [two_lt_lambdaCrit]
  exact (nd_pos_iff_nl_lt_jumpFixedPt (poissonMeasure lam.toNNReal)
    (poissonMeasure_real_singleton_zero_pos lam)
    (poissonMeasure_real_singleton_zero_lt_one hpos) (by omega)).mpr
    (nl_two_poisson_lt_cPoisson_of_lambdaCrit_lt hgt)

/-- For $\lambda \ge 2$, the fixed points of $H_{2,\lambda}$ in $[0, c_{2,\lambda}]$ are precisely
$\nl_{2,\lambda}$ and $c_{2,\lambda}$ (which coincide iff $\lambda \le \lambda_c$). -/
theorem fixedPt_jumpNormalMap_two_poisson_mem_pair {lam x : ℝ} (hlam : 2 ≤ lam) :
    (x ∈ Icc 0 (cPoisson 2 lam) ∧
        jumpNormalMap (poissonMeasure lam.toNNReal) 2 x = x) ↔
      x = nl (poissonMeasure lam.toNNReal) 2 ∨ x = cPoisson 2 lam := by
  set μ := poissonMeasure lam.toNNReal
  have hpos : 0 < lam := by linarith
  have hμ0 := poissonMeasure_real_singleton_zero_pos lam
  have hμ0_lt := poissonMeasure_real_singleton_zero_lt_one hpos
  have hnl_pos : 0 < nl μ 2 := hμ0.trans (measureReal_zero_lt_nl μ hμ0 hμ0_lt (by omega))
  have hnl_le : nl μ 2 ≤ cPoisson 2 lam := nl_le_jumpFixedPt μ hμ0 hμ0_lt (by omega)
  have hfix_nl : jumpNormalMap μ 2 (nl μ 2) = nl μ 2 :=
    nl_eq_jumpNormalMap μ hμ0 hμ0_lt (by omega)
  have hfix_c : jumpNormalMap μ 2 (cPoisson 2 lam) = cPoisson 2 lam :=
    jumpNormalMap_jumpFixedPt_eq μ hμ0 hμ0_lt (by omega)
  refine ⟨fun ⟨hx_mem, hx_fix⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hx_pos : 0 < x := by
      rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos_x
      · linarith [jumpNormalMap_two_poisson_pos hpos.le 0]
      · exact hpos_x
    have hnl_le_x : nl μ 2 ≤ x :=
      (nl_isLeast_fixedPt μ hμ0 hμ0_lt (by omega)).2
        ⟨⟨hx_pos, hx_mem.2.trans (cPoisson_lt_pred hpos 1).le⟩, hx_fix⟩
    rcases eq_or_lt_of_le hnl_le_x with rfl | hlt1
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hx_mem.2 with rfl | hlt2
      · exact Or.inr rfl
      · exfalso
        have hdiff : Differentiable ℝ (jumpNormalMap μ 2) :=
          (contDiff_jumpNormalMap_two_poisson hpos.le).differentiable (by simp)
        obtain ⟨ξ₁, hξ₁, hd₁⟩ := exists_deriv_eq_slope (jumpNormalMap μ 2) hlt1
          hdiff.continuous.continuousOn hdiff.differentiableOn
        obtain ⟨ξ₂, hξ₂, hd₂⟩ := exists_deriv_eq_slope (jumpNormalMap μ 2) hlt2
          hdiff.continuous.continuousOn hdiff.differentiableOn
        have h1 : deriv (jumpNormalMap μ 2) ξ₁ = 1 := by
          rw [hd₁, hx_fix, hfix_nl, div_self (sub_ne_zero.mpr hlt1.ne')]
        have h2 : deriv (jumpNormalMap μ 2) ξ₂ = 1 := by
          rw [hd₂, hfix_c, hx_fix, div_self (sub_ne_zero.mpr hlt2.ne')]
        have hlt_deriv := strictMonoOn_deriv_jumpNormalMap_two_poisson hlam
          ⟨(hnl_pos.trans hξ₁.1).le, (hξ₁.2.trans hlt2).le⟩
          ⟨(hx_pos.trans hξ₂.1).le, hξ₂.2.le⟩ (hξ₁.2.trans hξ₂.1)
        linarith
  · rcases h with rfl | rfl
    · exact ⟨⟨hnl_pos.le, hnl_le⟩, hfix_nl⟩
    · exact ⟨⟨(cPoisson_pos hpos 2).le, le_rfl⟩, hfix_c⟩

/-- Existence and uniqueness of the phase-transition threshold in $[2, \infty)$ separating zero
from strictly positive two-jump normal draw probability on $\mathrm{Poisson}(\lambda)$ trees. -/
theorem existsUnique_two_jump_poisson_phase_threshold :
    ∃! lc ∈ Ici (2 : ℝ),
      (∀ lam : ℝ, 2 ≤ lam → lam < lc → nd (poissonMeasure lam.toNNReal) 2 = 0) ∧
      (∀ lam : ℝ, lc < lam → 0 < nd (poissonMeasure lam.toNNReal) 2) := by
  refine ⟨lambdaCrit, ⟨two_lt_lambdaCrit.le,
      fun _ h2 hlt ↦ nd_two_poisson_eq_zero_of_lt_lambdaCrit h2 hlt,
      fun _ hgt ↦ nd_two_poisson_pos_of_lambdaCrit_lt hgt⟩, fun lc ⟨hlc2, hsub, hsup⟩ ↦ ?_⟩
  rcases lt_trichotomy lc lambdaCrit with hlt | rfl | hgt
  · exfalso
    set m := (lc + lambdaCrit) / 2
    have hm2 : 2 ≤ m := by dsimp [m]; linarith [mem_Ici.mp hlc2, two_lt_lambdaCrit]
    have hlc_lt_m : lc < m := by dsimp [m]; linarith
    have hm_lt : m < lambdaCrit := by dsimp [m]; linarith
    linarith [hsup m hlc_lt_m, nd_two_poisson_eq_zero_of_lt_lambdaCrit hm2 hm_lt]
  · rfl
  · exfalso
    set m := (lambdaCrit + lc) / 2
    have hm2 : 2 ≤ m := by dsimp [m]; linarith [two_lt_lambdaCrit]
    have hm_lt_lc : m < lc := by dsimp [m]; linarith
    have hcrit_lt_m : lambdaCrit < m := by dsimp [m]; linarith
    linarith [hsub m hm2 hm_lt_lc, nd_two_poisson_pos_of_lambdaCrit_lt hcrit_lt_m]

/-- Complete two-jump normal Poisson phase-transition theorem:
1. $H_{2,\lambda}$ is strictly convex on $[0, c_{2,\lambda}]$ for all $\lambda \ge 2$;
2. $H'_{2,\lambda}(c_{2,\lambda})$ is strictly increasing on $[1, \infty)$;
3. $\lambda_c \in (2.40, 2.42)$ is the unique critical threshold in $[2, \infty)$ such that
   $\nd_{2,\lambda} = 0$ for all $2 \le \lambda < \lambda_c$ and $\nd_{2,\lambda} > 0$ for all
   $\lambda > \lambda_c$. -/
theorem poisson_two_jump_normal_phase_transition :
    (∀ lam : ℝ, 2 ≤ lam →
      StrictConvexOn ℝ (Icc 0 (cPoisson 2 lam))
        (jumpNormalMap (poissonMeasure lam.toNNReal) 2)) ∧
    StrictMonoOn
      (fun lam ↦ deriv (jumpNormalMap (poissonMeasure lam.toNNReal) 2) (cPoisson 2 lam))
      (Ici 1) ∧
    lambdaCrit ∈ Ioo (240 / 100 : ℝ) (242 / 100) ∧
    (∀ lam : ℝ, 2 ≤ lam → lam < lambdaCrit → nd (poissonMeasure lam.toNNReal) 2 = 0) ∧
    (∀ lam : ℝ, lambdaCrit < lam → 0 < nd (poissonMeasure lam.toNNReal) 2) ∧
    ∀ lc : ℝ, 2 ≤ lc →
      (∀ lam : ℝ, 2 ≤ lam → lam < lc → nd (poissonMeasure lam.toNNReal) 2 = 0) →
      (∀ lam : ℝ, lc < lam → 0 < nd (poissonMeasure lam.toNNReal) 2) →
      lc = lambdaCrit :=
  ⟨fun _ hlam ↦ strictConvexOn_jumpNormalMap_two_poisson hlam,
    strictMonoOn_deriv_jumpNormalMap_two_cPoisson,
    lambdaCrit_mem_Ioo,
    fun _ h2 hlt ↦ nd_two_poisson_eq_zero_of_lt_lambdaCrit h2 hlt,
    fun _ hgt ↦ nd_two_poisson_pos_of_lambdaCrit_lt hgt,
    fun _ hlc2 hsub hsup ↦
      existsUnique_two_jump_poisson_phase_threshold.unique ⟨hlc2, hsub, hsup⟩
        ⟨two_lt_lambdaCrit.le, fun _ h2 hlt ↦ nd_two_poisson_eq_zero_of_lt_lambdaCrit h2 hlt,
          fun _ hgt ↦ nd_two_poisson_pos_of_lambdaCrit_lt hgt⟩⟩

/-- Joint intended-domain non-vacuity witness across subcritical ($\lambda = 2$), critical
($\lambda = \lambda_c$), and supercritical ($\lambda = 5 / 2$) $\mathrm{Poisson}(\lambda)$
Galton–Watson trees. -/
theorem poissonTwoJumpPhase_nonvacuous :
    nd (poissonMeasure (2 : ℝ).toNNReal) 2 = 0 ∧
      nd (poissonMeasure lambdaCrit.toNNReal) 2 = 0 ∧
      0 < nd (poissonMeasure (5 / 2 : ℝ).toNNReal) 2 ∧
      StrictConvexOn ℝ (Icc 0 (cPoisson 2 2))
        (jumpNormalMap (poissonMeasure (2 : ℝ).toNNReal) 2) ∧
      StrictConvexOn ℝ (Icc 0 (cPoisson 2 (5 / 2)))
        (jumpNormalMap (poissonMeasure (5 / 2 : ℝ).toNNReal) 2) ∧
      lambdaCrit ∈ Ioo (240 / 100 : ℝ) (242 / 100) :=
  ⟨nd_two_poisson_eq_zero_of_lt_lambdaCrit le_rfl two_lt_lambdaCrit,
    nd_two_poisson_eq_zero_of_le_lambdaCrit two_lt_lambdaCrit.le le_rfl,
    nd_two_poisson_pos_of_lambdaCrit_lt lambdaCrit_lt_five_halves,
    strictConvexOn_jumpNormalMap_two_poisson le_rfl,
    strictConvexOn_jumpNormalMap_two_poisson (by norm_num),
    lambdaCrit_mem_Ioo⟩

end PhaseTransition

end Papers.arxiv_2205_02124
