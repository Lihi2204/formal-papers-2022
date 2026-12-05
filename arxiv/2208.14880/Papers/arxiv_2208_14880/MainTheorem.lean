module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Beiner, Nancy Mae Eagles, William
   Verreault, Runyue Wang, "A counterexample to symmetry of $L^p$ norms of eigenfunctions",
   arXiv:2208.14880 (v1), https://arxiv.org/abs/2208.14880. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14880.TorusIntegralReduction
public import Papers.arxiv_2208_14880.TrigQuadrature

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2208_14880.InnerMomentClosedForms

/-!
# Counterexample to Asymptotic $L^p$ Symmetry of Eigenfunctions on the Flat Torus

This module combines the 1D torus integral reduction (`TorusIntegralReduction`) with the verified
49-node trigonometric quadrature (`TrigQuadrature`) to prove the moment-ratio estimates, the
3-torus $L^p$ asymmetry proposition, the counterexample sequence on the flat $d$-torus
(`d ≥ 3`) for all `1 < p ≤ ∞`, the negative answer to the Jakobson–Nadirashvili question on
`(UnitAddTorus (Fin d), flatMetric d)`, and the affirmative `p = 1` endpoint.

## Main declarations

* `Papers.arxiv_2208_14880.quadP_eq_innerPolyP`,
  `Papers.arxiv_2208_14880.quadQ_eq_innerPolyQ`,
  `Papers.arxiv_2208_14880.quadFp_eq_innerPosMoment`,
  `Papers.arxiv_2208_14880.quadFm_eq_innerNegMoment`,
  `Papers.arxiv_2208_14880.quadFp_eq_zero_of_mem_zero_119`,
  `Papers.arxiv_2208_14880.quadFp_monoOn`, `Papers.arxiv_2208_14880.quadFm_antiOn`,
  `Papers.arxiv_2208_14880.intervalIntegrable_quadFp`,
  `Papers.arxiv_2208_14880.intervalIntegrable_quadFm`: exact bridge between the quadrature
  integrands and the reduced 3-torus moment functions.
* `Papers.arxiv_2208_14880.counterexampleF_one_lt`,
  `Papers.arxiv_2208_14880.counterexampleF_two_lt`,
  `Papers.arxiv_2208_14880.counterexampleF_three_lt`,
  `Papers.arxiv_2208_14880.counterexampleG_two_lt`,
  `Papers.arxiv_2208_14880.counterexampleG_three_lt`, `Papers.arxiv_2208_14880.lem_estimates`:
  certified numerical bounds for `f(1), f(2), f(3), g(2), g(3)` and
  `|g(q)| ≤ 3 / 2`.
* `Papers.arxiv_2208_14880.counterexampleF_add_counterexampleG_lt_two`,
  `Papers.arxiv_2208_14880.counterexampleMomentRatio_gt_one`,
  `Papers.arxiv_2208_14880.eLpNorm_pos_div_neg_gt_one`,
  `Papers.arxiv_2208_14880.eLpNorm_pos_ne_neg_counterexamplePsi`,
  `Papers.arxiv_2208_14880.prop_counterexample_threeTorus`: three-interval bound
  `f(p) + g(p) < 2`, strict asymmetry `‖ψ₊‖_p / ‖ψ₋‖_p > 1`, and the 3-torus counterexample
  proposition.
* `Papers.arxiv_2208_14880.counterexampleLift`,
  `Papers.arxiv_2208_14880.counterexampleLift_def`,
  `Papers.arxiv_2208_14880.counterexampleSeq`, `Papers.arxiv_2208_14880.counterexampleSeq_def`,
  `Papers.arxiv_2208_14880.isLaplaceEigenfunction_counterexampleSeq`,
  `Papers.arxiv_2208_14880.exists_ne_counterexampleSeq`,
  `Papers.arxiv_2208_14880.eLpNorm_counterexampleSeq_pos_div_neg_eq`,
  `Papers.arxiv_2208_14880.thm_counterexample_flatTorus`,
  `Papers.arxiv_2208_14880.not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus`,
  `Papers.arxiv_2208_14880.not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus_real`,
  `Papers.arxiv_2208_14880.integral_eq_zero_closedManifold`,
  `Papers.arxiv_2208_14880.eLpNorm_one_ratio_eq_one_closedManifold`,
  `Papers.arxiv_2208_14880.hasAsymptoticLpEigenfunctionSymmetry_closedManifold_one`,
  `Papers.arxiv_2208_14880.hasAsymptoticLpEigenfunctionSymmetry_flatTorus_one`,
  `Papers.arxiv_2208_14880.witness_flatTorus_asymmetry_finThree`: higher-dimensional lift,
  frequency-scaled eigenfunction sequence, failure of asymptotic $L^p$ symmetry for `1 < p ≤ ∞`,
  affirmative `p = 1` endpoint, and concrete `d = 3` witness.

## Source correspondence

* `main.tex`:
  * Section 3: `Papers.arxiv_2208_14880.counterexampleF_one_lt`,
    `Papers.arxiv_2208_14880.counterexampleF_two_lt`,
    `Papers.arxiv_2208_14880.counterexampleF_three_lt`,
    `Papers.arxiv_2208_14880.counterexampleG_two_lt`,
    `Papers.arxiv_2208_14880.counterexampleG_three_lt`, `Papers.arxiv_2208_14880.lem_estimates`
    (together with `Papers.arxiv_2208_14880.abs_counterexampleG_le` from
    `CounterexampleEigenfunction`).
  * Section 2 ( and three-interval estimate):
    `Papers.arxiv_2208_14880.counterexampleF_add_counterexampleG_lt_two`,
    `Papers.arxiv_2208_14880.counterexampleMomentRatio_gt_one`,
    `Papers.arxiv_2208_14880.eLpNorm_pos_div_neg_gt_one`,
    `Papers.arxiv_2208_14880.eLpNorm_pos_ne_neg_counterexamplePsi`,
    `Papers.arxiv_2208_14880.prop_counterexample_threeTorus`.
  * Section 1 (, , and $p = 1$ remark):
    `Papers.arxiv_2208_14880.counterexampleLift`, `Papers.arxiv_2208_14880.counterexampleSeq`,
    `Papers.arxiv_2208_14880.isLaplaceEigenfunction_counterexampleSeq`,
    `Papers.arxiv_2208_14880.exists_ne_counterexampleSeq`,
    `Papers.arxiv_2208_14880.eLpNorm_counterexampleSeq_pos_div_neg_eq`,
    `Papers.arxiv_2208_14880.thm_counterexample_flatTorus`,
    `Papers.arxiv_2208_14880.not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus`,
    `Papers.arxiv_2208_14880.not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus_real`,
    `Papers.arxiv_2208_14880.integral_eq_zero_closedManifold`,
    `Papers.arxiv_2208_14880.eLpNorm_one_ratio_eq_one_closedManifold`,
    `Papers.arxiv_2208_14880.hasAsymptoticLpEigenfunctionSymmetry_closedManifold_one`,
    `Papers.arxiv_2208_14880.hasAsymptoticLpEigenfunctionSymmetry_flatTorus_one`,
    `Papers.arxiv_2208_14880.witness_flatTorus_asymmetry_finThree`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_14880

open Bundle Filter MeasureTheory Set TauCeti TauCeti.Manifold UnitAddTorus
open scoped ENNReal ContDiff FlatTorus Manifold Real Topology

/-! ### Bridge Between `TorusIntegralReduction` and `TrigQuadrature` -/

section QuadratureBridge

/-- Identification of the quadrature polynomial `quadP` with `innerPolyP`. -/
theorem quadP_eq_innerPolyP (p : ℕ) (a b : ℝ) : quadP p a b = innerPolyP p a b := by
  rw [quadP_def, innerPolyP_def]
  rcases p with _ | _ | _ | _ | _ | p <;> rfl

/-- Identification of the quadrature polynomial `quadQ` with `innerPolyQ`. -/
theorem quadQ_eq_innerPolyQ (p : ℕ) (a b : ℝ) : quadQ p a b = innerPolyQ p a b := by
  rw [quadQ_def, innerPolyQ_def]
  rcases p with _ | _ | _ | _ | _ | p <;> rfl

/-- On `[0, 1 / 2]`, the quadrature integrand `quadFp p` agrees with `innerPosMoment p` for
`p ≤ 4`. -/
theorem quadFp_eq_innerPosMoment {p : ℕ} (hp : p ≤ 4) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 2)) : quadFp p v = innerPosMoment p v := by
  rw [quadFp_def]
  dsimp only
  by_cases hle : 2 * Real.sin (π * v) ≤ 1 - 2 * Real.sin (π * v) ^ 2
  · simp only [hle, ↓reduceIte]
    exact (innerPosMoment_eq_zero_of_le p hv hle).symm
  · have hlt : 1 - 2 * Real.sin (π * v) ^ 2 < 2 * Real.sin (π * v) := lt_of_not_ge hle
    simp only [hle, ↓reduceIte, quadP_eq_innerPolyP, quadQ_eq_innerPolyQ]
    exact (innerPosMoment_eq_closedForm hp hv hlt).symm

/-- On `[0, 1 / 2]`, the quadrature integrand `quadFm p` agrees with `innerNegMoment p` for
`2 ≤ p ≤ 4`. -/
theorem quadFm_eq_innerNegMoment {p : ℕ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 2)) : quadFm p v = innerNegMoment p v := by
  rw [quadFm_def]
  dsimp only
  rw [innerNegMoment_eq_sub (by omega : 1 ≤ p) v, innerTotalMoment_eq_innerPolyP hp4 v,
    quadFp_eq_innerPosMoment hp4 hv, quadP_eq_innerPolyP]

/-- For `v ∈ [0, 119 / 1000]`, the positive-part slice integrand `quadFp p v` vanishes. -/
theorem quadFp_eq_zero_of_mem_zero_119 (p : ℕ) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) (119 / 1000)) : quadFp p v = 0 := by
  have hpi_v_nn : 0 ≤ π * v := mul_nonneg Real.pi_pos.le hv.1
  have hpi_v_le : π * v ≤ 374 / 1000 := by
    have hpi : π < 3.141593 := Real.pi_lt_d6
    nlinarith [hv.1, hv.2]
  have hx_le_pi2 : (374 / 1000 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have hs_le_sin : Real.sin (π * v) ≤ Real.sin (374 / 1000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx_le_pi2 hpi_v_le
  have hsin_le_t9 : Real.sin (374 / 1000) ≤ sinT9 (374 / 1000) :=
    sin_le_sinT9 (by norm_num) (by norm_num)
  have ht9_le : sinT9 (374 / 1000) ≤ 366 / 1000 := by
    rw [sinT9_def]
    norm_num
  have hs_le : Real.sin (π * v) ≤ 366 / 1000 :=
    hs_le_sin.trans (hsin_le_t9.trans ht9_le)
  have hs_nn : 0 ≤ Real.sin (π * v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_v_nn (by linarith [Real.pi_gt_three])
  have hsq : Real.sin (π * v) ^ 2 ≤ (366 / 1000 : ℝ) ^ 2 := by nlinarith
  have hle : 2 * Real.sin (π * v) ≤ 1 - 2 * Real.sin (π * v) ^ 2 := by linarith
  rw [quadFp_def]
  dsimp only
  simp only [hle, ↓reduceIte]

/-- Monotonicity of `quadFp p` on `[0, 1 / 2]` for `p ≤ 4`. -/
theorem quadFp_monoOn {p : ℕ} (hp : p ≤ 4) : MonotoneOn (quadFp p) (Set.Icc 0 (1 / 2)) := by
  intro v₁ hv₁ v₂ hv₂ hv
  rw [quadFp_eq_innerPosMoment hp hv₁, quadFp_eq_innerPosMoment hp hv₂]
  exact innerPosMoment_monoOn p hv₁ hv₂ hv

/-- Antitonicity of `quadFm p` on `[1 / 6, 1 / 2]` for `2 ≤ p ≤ 4`. -/
theorem quadFm_antiOn {p : ℕ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) :
    AntitoneOn (quadFm p) (Set.Icc (1 / 6) (1 / 2)) := by
  intro v₁ hv₁ v₂ hv₂ hv
  have hv₁' : v₁ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hv₁.1], hv₁.2⟩
  have hv₂' : v₂ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hv₂.1], hv₂.2⟩
  rw [quadFm_eq_innerNegMoment hp2 hp4 hv₁', quadFm_eq_innerNegMoment hp2 hp4 hv₂']
  exact innerNegMoment_antiOn p hv₁ hv₂ hv

/-- Interval integrability of `quadFp p` on `[0, 1 / 2]` for `p ≤ 4`. -/
theorem intervalIntegrable_quadFp {p : ℕ} (hp : p ≤ 4) :
    IntervalIntegrable (quadFp p) volume 0 (1 / 2) :=
  ((Set.uIcc_of_le (by norm_num) : Set.uIcc (0 : ℝ) (1 / 2) = Set.Icc 0 (1 / 2)) ▸
    quadFp_monoOn hp).intervalIntegrable

/-- Interval integrability of `quadFm p` on `[1 / 6, 1 / 2]` for `2 ≤ p ≤ 4`. -/
theorem intervalIntegrable_quadFm {p : ℕ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) :
    IntervalIntegrable (quadFm p) volume (1 / 6) (1 / 2) :=
  ((Set.uIcc_of_le (by norm_num) : Set.uIcc (1 / 6 : ℝ) (1 / 2) = Set.Icc (1 / 6) (1 / 2)) ▸
    quadFm_antiOn hp2 hp4).intervalIntegrable

end QuadratureBridge

/-! ### Moment Estimates (Lemma `lem:estimates`) -/

section Estimates

private lemma two_mul_integral_quadFp_eq_innerPosMoment {p : ℕ} (hp : p ≤ 4)
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    2 * ∫ v in (0 : ℝ)..b, quadFp p v = 2 * ∫ v in (0 : ℝ)..b, innerPosMoment p v := by
  congr 1
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le hb0] at hv
  exact quadFp_eq_innerPosMoment hp ⟨hv.1, hv.2.trans hb1⟩

private lemma two_mul_integral_quadFm_eq_innerNegMoment {p : ℕ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) :
    2 * ∫ v in (1 / 6)..(1 / 2), quadFm p v =
      2 * ∫ v in (1 / 6)..(1 / 2), innerNegMoment p v := by
  congr 1
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hv
  exact quadFm_eq_innerNegMoment hp2 hp4 ⟨by linarith [hv.1], hv.2⟩

private lemma counterexample_estimates_bundle :
    counterexampleF 1 < 4 / 5 ∧
      counterexampleF 2 < 3 / 5 ∧
      counterexampleF 3 < 1 / 2 ∧
      counterexampleG 2 < 6 / 5 ∧
      counterexampleG 3 < 13 / 10 := by
  have hqb := quad_moment_bounds
    (fun p hp ↦ quadFp_monoOn (Nat.lt_succ_iff.1 hp))
    (fun p hp2 hp5 ↦ quadFm_antiOn hp2 (Nat.lt_succ_iff.1 hp5))
    (fun p _ v hv ↦ quadFp_eq_zero_of_mem_zero_119 p hv)
    (fun p hp ↦ intervalIntegrable_quadFp (Nat.lt_succ_iff.1 hp))
    (fun p hp2 hp5 ↦ intervalIntegrable_quadFm hp2 (Nat.lt_succ_iff.1 hp5))
  dsimp only at hqb
  rcases hqb with ⟨_, _, _, _, _, hr01, hr12, hr23, hrm32, hrm43⟩
  have hIp0 : 2 * ∫ v in (0 : ℝ)..(1 / 2), quadFp 0 v =
      ∫ z, counterexamplePsi z ^ (1 - 1 : ℝ) ∂counterexamplePosMeasure := by
    rw [two_mul_integral_quadFp_eq_innerPosMoment (by norm_num) (1 / 2) (by norm_num) (by norm_num),
      ← posMeasure_univ_real_eq]
    have hcongr : ∫ z, counterexamplePsi z ^ (1 - 1 : ℝ) ∂counterexamplePosMeasure =
        ∫ _ : UnitAddTorus (Fin 3), (1 : ℝ) ∂counterexamplePosMeasure := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp
    rw [hcongr, integral_const, smul_eq_mul, mul_one]
  have hIp1 : 2 * ∫ v in (0 : ℝ)..(1 / 2), quadFp 1 v =
      ∫ z, counterexamplePsi z ^ (1 : ℝ) ∂counterexamplePosMeasure := by
    rw [two_mul_integral_quadFp_eq_innerPosMoment (by norm_num) (1 / 2) (by norm_num) (by norm_num)]
    simpa using (integral_pos_pow_eq 1).symm
  have hIp2 : 2 * ∫ v in (0 : ℝ)..(1 / 2), quadFp 2 v =
      ∫ z, counterexamplePsi z ^ (2 : ℝ) ∂counterexamplePosMeasure := by
    rw [two_mul_integral_quadFp_eq_innerPosMoment (by norm_num) (1 / 2) (by norm_num) (by norm_num)]
    simpa using (integral_pos_pow_eq 2).symm
  have hIp3 : 2 * ∫ v in (0 : ℝ)..(1 / 2), quadFp 3 v =
      ∫ z, counterexamplePsi z ^ (3 : ℝ) ∂counterexamplePosMeasure := by
    rw [two_mul_integral_quadFp_eq_innerPosMoment (by norm_num) (1 / 2) (by norm_num) (by norm_num)]
    simpa using (integral_pos_pow_eq 3).symm
  have hIm2 : exactZeroToSixth 2 +
        (if (2 : ℕ) = 3 then 2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp 2 v
        else -(2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp 2 v)) +
        2 * ∫ v in (1 / 6)..(1 / 2), quadFm 2 v =
      ∫ z, (-counterexamplePsi z) ^ (2 : ℝ) ∂counterexampleNegMeasure := by
    simp only [exactZeroToSixth_def, Nat.reduceEqDiff, ↓reduceIte]
    rw [two_mul_integral_quadFp_eq_innerPosMoment (by norm_num) (1 / 6) (by norm_num) (by norm_num),
      two_mul_integral_quadFm_eq_innerNegMoment (by norm_num) (by norm_num),
      integral_neg_pow_two_eq]
    ring
  have hIm3 : exactZeroToSixth 3 +
        (if (3 : ℕ) = 3 then 2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp 3 v
        else -(2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp 3 v)) +
        2 * ∫ v in (1 / 6)..(1 / 2), quadFm 3 v =
      ∫ z, (-counterexamplePsi z) ^ (3 : ℝ) ∂counterexampleNegMeasure := by
    simp only [exactZeroToSixth_def, Nat.reduceEqDiff, ↓reduceIte]
    rw [two_mul_integral_quadFp_eq_innerPosMoment (by norm_num) (1 / 6) (by norm_num) (by norm_num),
      two_mul_integral_quadFm_eq_innerNegMoment (by norm_num) (by norm_num),
      integral_neg_pow_three_eq]
  have hIm4 : exactZeroToSixth 4 +
        (if (4 : ℕ) = 3 then 2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp 4 v
        else -(2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp 4 v)) +
        2 * ∫ v in (1 / 6)..(1 / 2), quadFm 4 v =
      ∫ z, (-counterexamplePsi z) ^ (4 : ℝ) ∂counterexampleNegMeasure := by
    simp only [exactZeroToSixth_def, Nat.reduceEqDiff, ↓reduceIte]
    rw [two_mul_integral_quadFp_eq_innerPosMoment (by norm_num) (1 / 6) (by norm_num) (by norm_num),
      two_mul_integral_quadFm_eq_innerNegMoment (by norm_num) (by norm_num),
      integral_neg_pow_four_eq]
    ring
  rw [hIp0, hIp1] at hr01
  rw [hIp1, hIp2] at hr12
  rw [hIp2, hIp3] at hr23
  rw [hIm3, hIm2] at hrm32
  rw [hIm4, hIm3] at hrm43
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [counterexampleF_def]
  · rw [counterexampleF_def]; simpa [show (2 - 1 : ℝ) = 1 by norm_num] using hr12
  · rw [counterexampleF_def]; simpa [show (3 - 1 : ℝ) = 2 by norm_num] using hr23
  · rw [counterexampleG_def]; simpa [show (2 + 1 : ℝ) = 3 by norm_num] using hrm32
  · rw [counterexampleG_def]; simpa [show (3 + 1 : ℝ) = 4 by norm_num] using hrm43

/-- Estimate `counterexampleF 1 < 4 / 5`. -/
theorem counterexampleF_one_lt : counterexampleF 1 < 4 / 5 :=
  counterexample_estimates_bundle.1

/-- Estimate `counterexampleF 2 < 3 / 5`. -/
theorem counterexampleF_two_lt : counterexampleF 2 < 3 / 5 :=
  counterexample_estimates_bundle.2.1

/-- Estimate `counterexampleF 3 < 1 / 2`. -/
theorem counterexampleF_three_lt : counterexampleF 3 < 1 / 2 :=
  counterexample_estimates_bundle.2.2.1

/-- Estimate `counterexampleG 2 < 6 / 5`. -/
theorem counterexampleG_two_lt : counterexampleG 2 < 6 / 5 :=
  counterexample_estimates_bundle.2.2.2.1

/-- Estimate `counterexampleG 3 < 13 / 10`. -/
theorem counterexampleG_three_lt : counterexampleG 3 < 13 / 10 :=
  counterexample_estimates_bundle.2.2.2.2

/-- Combined moment-ratio estimates:
`f(1) < 4 / 5`, `f(2) < 3 / 5`, `f(3) < 1 / 2`, `∀ q ≥ 0, |g(q)| ≤ 3 / 2`,
`g(2) < 6 / 5`, and `g(3) < 13 / 10`. -/
theorem lem_estimates :
    counterexampleF 1 < 4 / 5 ∧
      counterexampleF 2 < 3 / 5 ∧
      counterexampleF 3 < 1 / 2 ∧
      (∀ q ≥ 0, |counterexampleG q| ≤ 3 / 2) ∧
      counterexampleG 2 < 6 / 5 ∧
      counterexampleG 3 < 13 / 10 :=
  ⟨counterexampleF_one_lt, counterexampleF_two_lt, counterexampleF_three_lt,
    abs_counterexampleG_le, counterexampleG_two_lt, counterexampleG_three_lt⟩

end Estimates

/-! ### Three-Interval Estimate and the 3-Torus Proposition (`prop:counter`) -/

section ThreeTorusCounterexample

/-- Combining monotonicity of `counterexampleF` and `counterexampleG` with the certified bounds
yields `counterexampleF p + counterexampleG p < 2` for all `p ≥ 1`. -/
theorem counterexampleF_add_counterexampleG_lt_two :
    ∀ p ≥ 1, counterexampleF p + counterexampleG p < 2 := by
  intro p hp
  rcases le_or_gt p 2 with hp2 | hp2
  · have hf : counterexampleF p ≤ counterexampleF 1 :=
      antitoneOn_counterexampleF (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hp) hp
    have hg : counterexampleG p ≤ counterexampleG 2 :=
      monotoneOn_counterexampleG (Set.mem_Ici.2 (by linarith))
        (Set.mem_Ici.2 (by norm_num)) hp2
    linarith [counterexampleF_one_lt, counterexampleG_two_lt]
  · rcases le_or_gt p 3 with hp3 | hp3
    · have hf : counterexampleF p ≤ counterexampleF 2 :=
        antitoneOn_counterexampleF (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 hp) hp2.le
      have hg : counterexampleG p ≤ counterexampleG 3 :=
        monotoneOn_counterexampleG (Set.mem_Ici.2 (by linarith))
          (Set.mem_Ici.2 (by norm_num)) hp3
      linarith [counterexampleF_two_lt, counterexampleG_three_lt]
    · have hf : counterexampleF p ≤ counterexampleF 3 :=
        antitoneOn_counterexampleF (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 hp) hp3.le
      have hg : counterexampleG p ≤ 3 / 2 := counterexampleG_le p (by linarith)
      linarith [counterexampleF_three_lt]

/-- Strict moment asymmetry `1 < counterexampleMomentRatio p` for all `p > 1`. -/
theorem counterexampleMomentRatio_gt_one : ∀ p > 1, 1 < counterexampleMomentRatio p :=
  counterexampleMomentRatio_gt_one_of_add_lt_two counterexampleF_add_counterexampleG_lt_two

/-- For every `p : ℝ≥0∞` with `1 < p`, the positive-to-negative $L^p$ norm ratio of
`counterexamplePsi` is strictly greater than `1`. -/
theorem eLpNorm_pos_div_neg_gt_one :
    ∀ p : ℝ≥0∞, 1 < p →
      1 < (eLpNorm ({z | 0 < counterexamplePsi z}.indicator counterexamplePsi) p volume).toReal /
        (eLpNorm ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) p
          volume).toReal := by
  intro p hp
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [eLpNorm_top_counterexamplePsi_pos, eLpNorm_top_counterexamplePsi_neg,
      ENNReal.toReal_div]
    norm_num
  · have hp1 : 1 ≤ p := hp.le
    have hp_real : 1 < p.toReal := by
      simpa using ENNReal.toReal_strict_mono hp_top hp
    have hexp_pos : 0 < 1 / p.toReal := by positivity
    rw [eLpNorm_toReal_pos_eq_integral_rpow hp1 hp_top,
      eLpNorm_toReal_neg_eq_integral_rpow hp1 hp_top]
    have hnum_nn : 0 ≤ ∫ z, counterexamplePsi z ^ p.toReal ∂counterexamplePosMeasure := by
      refine integral_nonneg_of_ae ?_
      rw [counterexamplePosMeasure_def]
      refine (ae_restrict_mem
        (isOpen_lt continuous_const continuous_counterexamplePsi).measurableSet).mono
        fun z hz ↦ Real.rpow_nonneg (le_of_lt hz) _
    have hden_nn : 0 ≤ ∫ z, (-counterexamplePsi z) ^ p.toReal ∂counterexampleNegMeasure := by
      refine integral_nonneg_of_ae ?_
      rw [counterexampleNegMeasure_def]
      refine (ae_restrict_mem
        (isOpen_lt continuous_counterexamplePsi continuous_const).measurableSet).mono
        fun z hz ↦ Real.rpow_nonneg (neg_nonneg.2 (le_of_lt hz)) _
    rw [← Real.div_rpow hnum_nn hden_nn, ← counterexampleMomentRatio_def]
    exact Real.one_lt_rpow (counterexampleMomentRatio_gt_one p.toReal hp_real) hexp_pos

/-- For every `p : ℝ≥0∞` with `1 < p`, the positive and negative parts of `counterexamplePsi` have
unequal $L^p$ norms on `UnitAddTorus (Fin 3)`. -/
theorem eLpNorm_pos_ne_neg_counterexamplePsi :
    ∀ p : ℝ≥0∞, 1 < p →
      eLpNorm ({z | 0 < counterexamplePsi z}.indicator counterexamplePsi) p volume ≠
        eLpNorm ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) p volume := by
  intro p hp h_eq
  have hgt := eLpNorm_pos_div_neg_gt_one p hp
  rw [h_eq] at hgt
  set r := (eLpNorm ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) p volume).toReal
  have hle : r / r ≤ 1 := by
    by_cases h0 : r = 0
    · rw [h0, zero_div]
      exact zero_le_one
    · rw [div_self h0]
  linarith

/-- On `(UnitAddTorus (Fin 3), flatMetric 3)`, there exists a nonconstant Laplace eigenfunction
whose positive and negative parts have distinct $L^p$ norms for every `1 < p ≤ ∞`. -/
theorem prop_counterexample_threeTorus :
    ∃ u : UnitAddTorus (Fin 3) → ℝ, ∃ lam : ℝ,
      IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) u lam ∧
      (∃ x y, u x ≠ u y) ∧
      ∀ p : ℝ≥0∞, 1 < p →
        eLpNorm ({z | 0 < u z}.indicator u) p
          (riemannianVolume (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 3))) ≠
        eLpNorm ({z | u z < 0}.indicator (-u)) p
          (riemannianVolume (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
            (UnitAddTorus (Fin 3))) := by
  refine ⟨counterexamplePsi, 8 * π ^ 2, isLaplaceEigenfunction_counterexamplePsi,
    exists_ne_counterexamplePsi, fun p hp ↦ ?_⟩
  rw [riemannianVolume_flatMetric_eq_volume]
  exact eLpNorm_pos_ne_neg_counterexamplePsi p hp

end ThreeTorusCounterexample

/-! ### Higher-Dimensional Lift, Eigenfunction Sequence, and Main Theorem (`thm:counter`) -/

section MainTheorem

/-- Lift of `counterexamplePsi` to `UnitAddTorus (Fin d)` (`3 ≤ d`) via projection onto the first
three coordinates. -/
@[expose] def counterexampleLift (d : ℕ) (hd : 3 ≤ d) (z : UnitAddTorus (Fin d)) : ℝ :=
  counterexamplePsi fun i : Fin 3 ↦ z (Fin.castLE hd i)

/-- Unfolding lemma for `Papers.arxiv_2208_14880.counterexampleLift`. -/
theorem counterexampleLift_def (d : ℕ) (hd : 3 ≤ d) (z : UnitAddTorus (Fin d)) :
    counterexampleLift d hd z = counterexamplePsi fun i : Fin 3 ↦ z (Fin.castLE hd i) :=
  rfl

/-- Frequency-scaled sequence `z ↦ counterexampleLift d hd ((n + 1) • z)` on
`UnitAddTorus (Fin d)` (`3 ≤ d`). -/
@[expose] def counterexampleSeq (d : ℕ) (hd : 3 ≤ d) (n : ℕ) (z : UnitAddTorus (Fin d)) : ℝ :=
  counterexampleLift d hd ((n + 1 : ℕ) • z)

/-- Unfolding lemma for `Papers.arxiv_2208_14880.counterexampleSeq`. -/
theorem counterexampleSeq_def (d : ℕ) (hd : 3 ≤ d) (n : ℕ) (z : UnitAddTorus (Fin d)) :
    counterexampleSeq d hd n z = counterexampleLift d hd ((n + 1 : ℕ) • z) :=
  rfl

private lemma continuous_counterexampleLift (d : ℕ) (hd : 3 ≤ d) :
    Continuous (counterexampleLift d hd) := by
  have hfun : counterexampleLift d hd =
      counterexamplePsi ∘ fun (z : UnitAddTorus (Fin d)) (i : Fin 3) ↦ z (Fin.castLE hd i) :=
    funext (counterexampleLift_def d hd)
  rw [hfun]
  exact continuous_counterexamplePsi.comp (continuous_pi fun i ↦ continuous_apply (Fin.castLE hd i))

/-- Each `counterexampleSeq d hd n` is a Laplace–Beltrami eigenfunction on
`(UnitAddTorus (Fin d), flatMetric d)` with eigenvalue `((n + 1 : ℕ) : ℝ) ^ 2 * (8 * π ^ 2)`. -/
theorem isLaplaceEigenfunction_counterexampleSeq (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (counterexampleSeq d hd n) (((n + 1 : ℕ) : ℝ) ^ 2 * (8 * π ^ 2)) := by
  have hlift : IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (counterexampleLift d hd) (8 * π ^ 2) := by
    have hfun : counterexampleLift d hd =
        fun w : UnitAddTorus (Fin d) ↦ counterexamplePsi fun i ↦ w (Fin.castLE hd i) :=
      funext (counterexampleLift_def d hd)
    rw [hfun]
    exact isLaplaceEigenfunction_comp_castLE hd isLaplaceEigenfunction_counterexamplePsi
  have hseq : counterexampleSeq d hd n =
      fun w ↦ counterexampleLift d hd ((n + 1 : ℕ) • w) :=
    funext (counterexampleSeq_def d hd n)
  rw [hseq]
  exact isLaplaceEigenfunction_comp_nsmul (n + 1) hlift

/-- Every function `counterexampleSeq d hd n` is nonconstant on `UnitAddTorus (Fin d)`. -/
theorem exists_ne_counterexampleSeq (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    ∃ x y, counterexampleSeq d hd n x ≠ counterexampleSeq d hd n y := by
  obtain ⟨x₃, y₃, hne⟩ := exists_ne_counterexamplePsi
  let liftPt : UnitAddTorus (Fin 3) → UnitAddTorus (Fin d) :=
    fun w j ↦ if hj : (j : ℕ) < 3 then w ⟨j, hj⟩ else 0
  have hproj (w : UnitAddTorus (Fin 3)) :
      (fun i : Fin 3 ↦ liftPt w (Fin.castLE hd i)) = w := by
    ext i
    simp [liftPt, i.isLt]
  have hsurj (z : UnitAddTorus (Fin d)) : ∃ w, (n + 1 : ℕ) • w = z := by
    obtain ⟨v, rfl⟩ := surjective_ofEuclidean d z
    refine ⟨ofEuclidean d (((((n + 1 : ℕ) : ℝ))⁻¹) • v), ?_⟩
    rw [← ofEuclidean_nsmul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  obtain ⟨x, hx⟩ := hsurj (liftPt x₃)
  obtain ⟨y, hy⟩ := hsurj (liftPt y₃)
  refine ⟨x, y, ?_⟩
  rw [counterexampleSeq_def, counterexampleSeq_def, hx, hy,
    counterexampleLift_def, counterexampleLift_def, hproj x₃, hproj y₃]
  exact hne

/-- The positive-to-negative $L^p$ norm ratio of `counterexampleSeq d hd n` on
`(UnitAddTorus (Fin d), flatMetric d)` equals that of `counterexamplePsi` on `UnitAddTorus (Fin 3)`
for every `n : ℕ` and `p : ℝ≥0∞`. -/
theorem eLpNorm_counterexampleSeq_pos_div_neg_eq (d : ℕ) (hd : 3 ≤ d) (n : ℕ) (p : ℝ≥0∞) :
    (eLpNorm ({z | 0 < counterexampleSeq d hd n z}.indicator (counterexampleSeq d hd n)) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
          (UnitAddTorus (Fin d)))).toReal /
      (eLpNorm ({z | counterexampleSeq d hd n z < 0}.indicator (-counterexampleSeq d hd n)) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
          (UnitAddTorus (Fin d)))).toReal =
      (eLpNorm ({z | 0 < counterexamplePsi z}.indicator counterexamplePsi) p volume).toReal /
        (eLpNorm ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) p
          volume).toReal := by
  have hpos_seq :
      ({z | 0 < counterexampleSeq d hd n z}.indicator (counterexampleSeq d hd n)) =
        ({z | 0 < counterexampleLift d hd ((n + 1 : ℕ) • z)}.indicator
          (fun z ↦ counterexampleLift d hd ((n + 1 : ℕ) • z))) := by
    ext z
    simp [Set.indicator_apply, counterexampleSeq_def]
  have hneg_seq :
      ({z | counterexampleSeq d hd n z < 0}.indicator (-counterexampleSeq d hd n)) =
        ({z | counterexampleLift d hd ((n + 1 : ℕ) • z) < 0}.indicator
          (fun z ↦ -(counterexampleLift d hd ((n + 1 : ℕ) • z)))) := by
    ext z
    simp [Set.indicator_apply, counterexampleSeq_def]
  have hpos_lift :
      ({w | 0 < counterexampleLift d hd w}.indicator (counterexampleLift d hd)) =
        ({w | 0 < counterexamplePsi fun i ↦ w (Fin.castLE hd i)}.indicator
          (fun w ↦ counterexamplePsi fun i ↦ w (Fin.castLE hd i))) := by
    ext w
    simp [Set.indicator_apply, counterexampleLift_def]
  have hneg_lift :
      ({w | counterexampleLift d hd w < 0}.indicator (-counterexampleLift d hd)) =
        ({w | (counterexamplePsi fun i ↦ w (Fin.castLE hd i)) < 0}.indicator
          (fun w ↦ -(counterexamplePsi fun i ↦ w (Fin.castLE hd i)))) := by
    ext w
    simp [Set.indicator_apply, counterexampleLift_def]
  have hpos_eq :
      eLpNorm ({z | 0 < counterexampleSeq d hd n z}.indicator (counterexampleSeq d hd n)) p
          (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))) =
        eLpNorm ({z | 0 < counterexamplePsi z}.indicator counterexamplePsi) p volume := by
    rw [hpos_seq, eLpNorm_indicator_pos_comp_nsmul
        (continuous_counterexampleLift d hd).aestronglyMeasurable (Nat.succ_ne_zero n) p,
      hpos_lift, eLpNorm_indicator_pos_comp_castLE hd
        continuous_counterexamplePsi.aestronglyMeasurable p,
      riemannianVolume_flatMetric_eq_volume]
  have hneg_eq :
      eLpNorm ({z | counterexampleSeq d hd n z < 0}.indicator (-counterexampleSeq d hd n)) p
          (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))) =
        eLpNorm ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) p volume := by
    rw [hneg_seq, eLpNorm_indicator_neg_comp_nsmul
        (continuous_counterexampleLift d hd).aestronglyMeasurable (Nat.succ_ne_zero n) p,
      hneg_lift, eLpNorm_indicator_neg_comp_castLE hd
        continuous_counterexamplePsi.aestronglyMeasurable p,
      riemannianVolume_flatMetric_eq_volume]
  rw [hpos_eq, hneg_eq]

/-- On the flat $d$-torus `(UnitAddTorus (Fin d), flatMetric d)` for `d ≥ 3`, there exists a
sequence of nonconstant Laplace–Beltrami eigenfunctions `ψ n` with eigenvalues `lam n → ∞` such
that `‖(ψ n)₊‖_p / ‖(ψ n)₋‖_p` does not converge to `1` for any `1 < p ≤ ∞`. -/
theorem thm_counterexample_flatTorus {d : ℕ} (hd : 3 ≤ d) :
    ∃ (ψ : ℕ → UnitAddTorus (Fin d) → ℝ) (lam : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (ψ n) (lam n)) ∧
      (∀ n, ∃ x y, ψ n x ≠ ψ n y) ∧
      Tendsto lam atTop atTop ∧
      ∀ p : ℝ≥0∞, 1 < p →
        ¬ Tendsto (fun n ↦
          (eLpNorm ({z | 0 < ψ n z}.indicator (ψ n)) p
            (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
              (UnitAddTorus (Fin d)))).toReal /
          (eLpNorm ({z | ψ n z < 0}.indicator (-ψ n)) p
            (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
              (UnitAddTorus (Fin d)))).toReal)
          atTop (𝓝 1) := by
  refine ⟨counterexampleSeq d hd, fun n ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * (8 * π ^ 2),
    fun n ↦ isLaplaceEigenfunction_counterexampleSeq d hd n,
    fun n ↦ exists_ne_counterexampleSeq d hd n, ?_, fun p hp hlim ↦ ?_⟩
  · have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
    exact h2.atTop_mul_const (by positivity)
  · simp_rw [eLpNorm_counterexampleSeq_pos_div_neg_eq] at hlim
    have hconst :
        (eLpNorm ({z | 0 < counterexamplePsi z}.indicator counterexamplePsi) p volume).toReal /
          (eLpNorm ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) p
            volume).toReal = 1 :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    linarith [eLpNorm_pos_div_neg_gt_one p hp]

/-- Negative answer to the Jakobson–Nadirashvili asymptotic $L^p$ symmetry question on the flat
$d$-torus `(UnitAddTorus (Fin d), flatMetric d)` for `d ≥ 3` and every `1 < p ≤ ∞`. -/
theorem not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus {d : ℕ} (hd : 3 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) :
    ¬ HasAsymptoticLpEigenfunctionSymmetry
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d)) p := by
  obtain ⟨ψ, lam, heig, hnc, hlim, hnot⟩ := thm_counterexample_flatTorus hd
  exact not_hasAsymptoticLpEigenfunctionSymmetry_of_seq
    (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))
    hlim heig hnc (hnot p hp)

/-- Negative answer to the Jakobson–Nadirashvili question on `(UnitAddTorus (Fin d),
flatMetric d)` (`d ≥ 3`) for every real exponent `1 < p < ∞`. -/
theorem not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus_real {d : ℕ} (hd : 3 ≤ d)
    {p : ℝ} (hp : 1 < p) :
    ¬ HasAsymptoticLpEigenfunctionSymmetry
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d)) (ENNReal.ofReal p) :=
  not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus hd (ENNReal.one_lt_ofReal.2 hp)

/-- Every Laplace eigenfunction with nonzero eigenvalue on a closed Riemannian manifold has mean
zero against Riemannian volume (Section 1 `p = 1` remark). -/
theorem integral_eq_zero_closedManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {u : M → ℝ} {lam : ℝ} (hu : IsLaplaceEigenfunction I u lam) (hlam : lam ≠ 0) :
    ∫ x, u x ∂riemannianVolume I M = 0 :=
  integral_eq_zero_of_isLaplaceEigenfunction hu hlam

/-- For every nonconstant Laplace eigenfunction on a closed preconnected Riemannian manifold,
the $L^1$ ratio of positive and negative parts equals `1` (Section 1 `p = 1` remark). -/
theorem eLpNorm_one_ratio_eq_one_closedManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {u : M → ℝ} {lam : ℝ} (hu : IsLaplaceEigenfunction I u lam) (hnc : ∃ x y, u x ≠ u y) :
    (eLpNorm ({x | 0 < u x}.indicator u) 1 (riemannianVolume I M)).toReal /
      (eLpNorm ({x | u x < 0}.indicator (-u)) 1 (riemannianVolume I M)).toReal = 1 :=
  eLpNorm_toReal_ratio_one_of_isLaplaceEigenfunction hu hnc

/-- Affirmative `p = 1` endpoint on every closed preconnected Riemannian manifold (Section 1
remark). -/
theorem hasAsymptoticLpEigenfunctionSymmetry_closedManifold_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M] :
    HasAsymptoticLpEigenfunctionSymmetry I M 1 :=
  hasAsymptoticLpEigenfunctionSymmetry_one I M

/-- Affirmative `p = 1` endpoint on the flat $d$-torus `(UnitAddTorus (Fin d), flatMetric d)` for
every dimension `d : ℕ`. -/
theorem hasAsymptoticLpEigenfunctionSymmetry_flatTorus_one (d : ℕ) :
    HasAsymptoticLpEigenfunctionSymmetry
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d)) 1 :=
  hasAsymptoticLpEigenfunctionSymmetry_one
    (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))

/-- Concrete intended-domain non-vacuity and sharpness witness on `(UnitAddTorus (Fin 3),
flatMetric 3)`: asymptotic $L^1$ symmetry holds while asymptotic $L^2$ and $L^\infty$ symmetries
fail simultaneously. -/
theorem witness_flatTorus_asymmetry_finThree :
    HasAsymptoticLpEigenfunctionSymmetry
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 3)) 1 ∧
      ¬ HasAsymptoticLpEigenfunctionSymmetry
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 3)) 2 ∧
      ¬ HasAsymptoticLpEigenfunctionSymmetry
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 3)) ⊤ :=
  ⟨hasAsymptoticLpEigenfunctionSymmetry_flatTorus_one 3,
    not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus le_rfl (by norm_num),
    not_hasAsymptoticLpEigenfunctionSymmetry_flatTorus le_rfl (by norm_num)⟩

end MainTheorem

end Papers.arxiv_2208_14880
