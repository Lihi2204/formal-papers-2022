module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2212_05644.EnvelopeBlowUp
public import Papers.arxiv_2212_05644.Equilibrium

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bifurcation Diagram, Linear Stability, and Regime Witnesses for the Reduced Polar System

Formalization of the Figure 7 bifurcation curves (`1 + 12 A B r₁² = 0`, `1 - 4 A B r₁² = 0`, and
`A + B = 0`), equilibrium domain inclusions and boundary orderings, pure-imaginary vs. hyperbolic
saddle stability, `Atilde < 0` phase-angle discrepancy counterexample, energy-localization sign
equivalence (`Δ > 0 ↔ ‖q₂‖ < ‖q₁‖`), and concrete parameter witnesses from Section 4.2 of
Zulkarnain, H. Susanto, and C. G. Antonopoulos, *Energy-recurrence Breakdown and Chaos in Disordered
Fermi-Pasta-Ulam-Tsingou Lattices* (`arXiv:2212.05644v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_05644.eqDisc_init`, `Papers.arxiv_2212_05644.eqTheta1_init`,
  `Papers.arxiv_2212_05644.polarDelta_pos_iff_norm_lt`,
  `Papers.arxiv_2212_05644.reducedThetaRHS_eqDelta2_pi_div_two_eq_one_of_Atilde_neg`,
  `Papers.arxiv_2212_05644.theta2_pi_div_two_counterexample_neg_Atilde`: initial-data
  discriminant, phase sign split, `Δ > 0` localization characterization, and the `Atilde < 0`
  counterexample for Eq. (21).
* `Papers.arxiv_2212_05644.antidiagonal_line_invI1_eq_polarDelta`,
  `Papers.arxiv_2212_05644.antidiagonal_line_polarDelta_eq_on`,
  `Papers.arxiv_2212_05644.blue_curve_intersection_antidiagonal`,
  `Papers.arxiv_2212_05644.eqDelta1_eq_eqDelta2_of_blue_curve`,
  `Papers.arxiv_2212_05644.no_equilibrium_below_blue_curve`,
  `Papers.arxiv_2212_05644.eqDelta2_eq_deltaCrit2_of_red_curve`,
  `Papers.arxiv_2212_05644.equilibrium_above_red_curve`,
  `Papers.arxiv_2212_05644.equilibrium_between_zero_and_red_curve`,
  `Papers.arxiv_2212_05644.equilibrium_below_zero_above_blue_curve`,
  `Papers.arxiv_2212_05644.equilibrium_below_zero_above_blue_curve_ordering`: complete analytic
  classification of every curve and open region in Figure 7 (`lines 480–499`).
* `Papers.arxiv_2212_05644.equilibrium_witness_tau0`,
  `Papers.arxiv_2212_05644.equilibrium_witness_tau10`,
  `Papers.arxiv_2212_05644.equilibrium_witness_blowup_saddle`: certified numerical witnesses for
  `τ = 0%` (`Atilde = 3.63, Btilde = 0.91`), `τ = 10%` (`4.97, 0.05`), and `τ ≈ 10.0833% > τ_c`
  (`5.3932, -0.0015`) including unstable saddle verification and finite-time envelope blow-up.

## Source correspondence

Covers `fput_csf_arXiv.tex`, Section 4.2 (`lines 460–553`) and
Figure 7 (`Figs/bifurcationdiag.pdf`):
- Initial-data discriminant & thresholds (`lines 481–499`): `eqDisc_init`, `eqTheta1_init`,
  `eqDelta1_eq_eqDelta2_of_blue_curve`, `no_equilibrium_below_blue_curve`,
  `eqDelta2_eq_deltaCrit2_of_red_curve`, `equilibrium_above_red_curve`,
  `equilibrium_between_zero_and_red_curve`, `equilibrium_below_zero_above_blue_curve`,
  `equilibrium_below_zero_above_blue_curve_ordering`, `blue_curve_intersection_antidiagonal`.
- Energy localization (`line 525`): `polarDelta_pos_iff_norm_lt`.
- Numerical phase-space regimes (`lines 520, 545`): `equilibrium_witness_tau0`,
  `equilibrium_witness_tau10`, `equilibrium_witness_blowup_saddle`.

## Formalization Notes

* In `fput_csf_arXiv.tex` (`lines 461–464`, Eq. (21)), the second equilibrium is stated as
  `θ₂ = π / 2` unconditionally. `reducedThetaRHS_eqDelta2_pi_div_two_eq_one_of_Atilde_neg` proves
  that whenever `Atilde < 0` (`Btilde ≠ 0`, `Atilde + Btilde ≠ 0`, `0 ≤ eqDisc e C`),
  `reducedThetaRHS` evaluates to `1 ≠ 0` at `(eqDelta2 e C, π / 2)`, whereas `eqTheta2 e = 0` is an
  exact equilibrium (`theta2_pi_div_two_counterexample_neg_Atilde` at `e = ⟨-1, 2⟩, C = 0`).
* In `fput_csf_arXiv.tex` (`line 520`), exact evaluation at the 2-decimal rounded `τ = 10%`
  parameters `(4.97, 0.05)` gives `Δ₁ ≈ 6.2978 ∈ (6.29, 6.31)` and `Δ₂ ≈ 4.0294 ∈ (4.02, 4.04)`
  (`equilibrium_witness_tau10`), whereas the paper prints `(6.27, 4.08)` from unrounded
  realization values.
-/

public section

namespace Papers.arxiv_2212_05644

open Filter Set
open scoped Topology

/-! ### 1. Initial-Data Discriminant, Localization Characterization, and `Atilde < 0` Note -/

/-- Discriminant formula `eqDisc e (polarConst e q₁₀ 0) = 1 + 12 * Atilde * Btilde * r₁ ^ 2`
for single-mode initial data `q₂ 0 = 0`, `‖q₁ 0‖ = r₁` (`line 482`). -/
theorem eqDisc_init (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0)
    {q₁₀ : ℂ} {r₁ : ℝ} (hq₁ : ‖q₁₀‖ = r₁) :
    eqDisc e (polarConst e q₁₀ 0) = 1 + 12 * e.Atilde * e.Btilde * r₁ ^ 2 := by
  rw [eqDisc_apply, polarConst_init e hAB hq₁]; field_simp [hAB]; ring

/-- Under `q₂ 0 = 0`, `‖q₁ 0‖ = r₁` with `0 < Atilde`, `Btilde ≠ 0`, `Atilde + Btilde ≠ 0`, and
`0 < r₁`, `eqTheta1` equals `if 0 < Btilde then 0 else π / 2` (`line 464`). -/
theorem eqTheta1_init {e : EnvelopeCoeffs} (hA : 0 < e.Atilde) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {q₁₀ : ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁) (hq₁ : ‖q₁₀‖ = r₁) :
    eqTheta1 e (polarConst e q₁₀ 0) = if 0 < e.Btilde then 0 else Real.pi / 2 := by
  rw [eqTheta1_of_Atilde_pos hA, eqDisc_init e hAB hq₁]
  by_cases hBpos : 0 < e.Btilde
  · have hmul := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 12) hA) hBpos)
      (sq_pos_of_pos hr₁)
    rw [ite_eq_left (Real.lt_sqrt_of_sq_lt (by linarith)), ite_eq_left hBpos]
  · have hBneg : e.Btilde < 0 := lt_of_le_of_ne (not_lt.mp hBpos) hB
    have hmul := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 12)
      hA) hBneg) (sq_pos_of_pos hr₁)
    have hlt := (Real.sqrt_lt' zero_lt_one).mpr
      (by linarith : 1 + 12 * e.Atilde * e.Btilde * r₁ ^ 2 < 1 ^ 2)
    rw [ite_eq_right hlt.not_gt, ite_eq_right hBpos]

/-- Energy-localization interpretation of `Δ` (`line 525`): `0 < polarDelta q₁ q₂` holds if and
only if the first mode strictly dominates the second (`‖q₂‖ < ‖q₁‖`). -/
theorem polarDelta_pos_iff_norm_lt (q₁ q₂ : ℂ) :
    0 < polarDelta q₁ q₂ ↔ ‖q₂‖ < ‖q₁‖ := by
  rw [polarDelta_apply, sub_pos]
  constructor <;> intro h
  · exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
  · exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero

/-- Whenever `Atilde < 0` (`Btilde ≠ 0`, `Atilde + Btilde ≠ 0`, `0 ≤ eqDisc e C`), `reducedThetaRHS`
evaluates identically to `1` at `(eqDelta2 e C, π / 2)` (showing why `eqTheta2 e = 0` rather than
`π / 2` is required for Eq. (21) when `Atilde < 0`). -/
theorem reducedThetaRHS_eqDelta2_pi_div_two_eq_one_of_Atilde_neg {e : EnvelopeCoeffs}
    (hA : e.Atilde < 0) (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0)
    {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    reducedThetaRHS e C (eqDelta2 e C) (Real.pi / 2) = 1 := by
  let D := Real.sqrt (eqDisc e C)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  let s := (D + 1) / (-3 * e.Atilde)
  have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
  have h2P : 2 * (polarPFromDelta e C (eqDelta2 e C) - eqDelta2 e C) = s ^ 2 := by
    rw [eq_two_mul_P_sub_Delta2 hA.ne hB hAB hdisc]; dsimp only [s, D]; ring
  have hsqrt : Real.sqrt (2 * (polarPFromDelta e C (eqDelta2 e C) - eqDelta2 e C)) = s := by
    rw [h2P, Real.sqrt_sq hs_pos.le]
  have hP_add : e.Btilde * (eqDelta2 e C + polarPFromDelta e C (eqDelta2 e C)) =
      (D - 2) * (D + 1) / (9 * e.Atilde) := by
    have h9 := eq_nine_mul_P_add_Delta2 hA.ne hB hAB hdisc; field_simp [hA.ne]; linarith
  have hcos : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  rw [reducedThetaRHS_apply, hsqrt, hcos,
    show eqDelta2 e C - polarPFromDelta e C (eqDelta2 e C) = -s ^ 2 / 2 by linarith,
    show e.Btilde * (-1 : ℝ) * (eqDelta2 e C + polarPFromDelta e C (eqDelta2 e C)) =
      -(e.Btilde * (eqDelta2 e C + polarPFromDelta e C (eqDelta2 e C))) by ring, hP_add]
  dsimp only [s, D]
  field_simp [hA.ne, show D + 1 ≠ 0 by linarith]; ring

/-- Concrete counterexample in `reducedOpenDomain` demonstrating the Eq. (21) phase
discrepancy when `Atilde < 0`: for `e = ⟨-1, 2⟩` and `C = 0`, `eqDelta2 e 0 = -1 / 18 ∈
reducedOpenDomain e 0`, `(eqDelta2 e 0, eqTheta2 e)` (`eqTheta2 e = 0`) is a true equilibrium,
whereas `(eqDelta2 e 0, π / 2)` fails `reducedVectorField = 0` (`reducedThetaRHS = 1`). -/
theorem theta2_pi_div_two_counterexample_neg_Atilde :
    let e : EnvelopeCoeffs := ⟨-1, 2⟩
    let C : ℝ := 0
    eqDelta2 e C ∈ reducedOpenDomain e C ∧
      eqTheta2 e = 0 ∧
      reducedVectorField e C (eqDelta2 e C, eqTheta2 e) = 0 ∧
      reducedThetaRHS e C (eqDelta2 e C) (Real.pi / 2) = 1 ∧
      reducedVectorField e C (eqDelta2 e C, Real.pi / 2) ≠ 0 := by
  intro e C
  have hdisc : eqDisc e C = 1 := by dsimp only [e, C]; rw [eqDisc_apply]; norm_num
  have hmem : eqDelta2 e C ∈ reducedOpenDomain e C := by
    rw [mem_reducedOpenDomain_iff]
    simp only [eqDelta2_apply, polarPFromDelta_apply, hdisc, Real.sqrt_one, e, C]
    norm_num
  have hth2 : eqTheta2 e = 0 := eqTheta2_of_Atilde_neg (by dsimp only [e]; norm_num)
  have hzero : reducedVectorField e C (eqDelta2 e C, eqTheta2 e) = 0 :=
    reducedVectorField_eqDelta2_eq_zero (by dsimp only [e]; norm_num)
      (by dsimp only [e]; norm_num) (by dsimp only [e]; norm_num) (by linarith)
  have hrhs : reducedThetaRHS e C (eqDelta2 e C) (Real.pi / 2) = 1 :=
    reducedThetaRHS_eqDelta2_pi_div_two_eq_one_of_Atilde_neg (by dsimp only [e]; norm_num)
      (by dsimp only [e]; norm_num) (by dsimp only [e]; norm_num) (by linarith)
  have hne : reducedVectorField e C (eqDelta2 e C, Real.pi / 2) ≠ 0 := fun h ↦ by
    have hsnd := congrArg Prod.snd h
    rw [reducedVectorField_apply, hrhs] at hsnd
    exact one_ne_zero hsnd
  exact ⟨hmem, hth2, hzero, hrhs, hne⟩

/-! ### 2. Figure 7 Bifurcation Curves, Open Regions, and Linear Stability -/

private lemma eqDelta1_P_sub_pos {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C)
    (hD : Real.sqrt (eqDisc e C) ≠ 1) :
    0 < polarPFromDelta e C (eqDelta1 e C) - eqDelta1 e C := by
  have h2 := eq_two_mul_P_sub_Delta1 hA hB hAB hdisc
  linarith [sq_pos_of_ne_zero
    (div_ne_zero (sub_ne_zero.mpr hD) (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hA))]

private lemma eqDelta2_P_sub_pos {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    0 < polarPFromDelta e C (eqDelta2 e C) - eqDelta2 e C := by
  have h2 := eq_two_mul_P_sub_Delta2 hA hB hAB hdisc
  have hD : 0 < Real.sqrt (eqDisc e C) + 1 := by linarith [Real.sqrt_nonneg (eqDisc e C)]
  linarith [sq_pos_of_ne_zero
    (div_ne_zero hD.ne' (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hA))]

private lemma eqDelta1_P_add_pos {e : EnvelopeCoeffs} (hA : 0 < e.Atilde) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C)
    (hsgn : 0 < e.Btilde * (Real.sqrt (eqDisc e C) - 1)) :
    0 < polarPFromDelta e C (eqDelta1 e C) + eqDelta1 e C := by
  have h9 := eq_nine_mul_P_add_Delta1 hA.ne' hB hAB hdisc
  have hD_nn : 0 ≤ Real.sqrt (eqDisc e C) := Real.sqrt_nonneg _
  have hmul : 0 < (9 * e.Atilde * e.Btilde) *
      (polarPFromDelta e C (eqDelta1 e C) + eqDelta1 e C) * e.Btilde := by
    rw [h9]; nlinarith [mul_pos hsgn (by linarith : 0 < Real.sqrt (eqDisc e C) + 2)]
  nlinarith [mul_pos (by linarith : 0 < 9 * e.Atilde) (sq_pos_of_ne_zero hB)]

private lemma eqDelta2_P_add_pos_of_gt2 {e : EnvelopeCoeffs} (hA : 0 < e.Atilde) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C)
    (hsgn : 0 < e.Btilde * (Real.sqrt (eqDisc e C) - 2)) :
    0 < polarPFromDelta e C (eqDelta2 e C) + eqDelta2 e C := by
  have h9 := eq_nine_mul_P_add_Delta2 hA.ne' hB hAB hdisc
  have hD_nn : 0 ≤ Real.sqrt (eqDisc e C) := Real.sqrt_nonneg _
  have hmul : 0 < (9 * e.Atilde * e.Btilde) *
      (polarPFromDelta e C (eqDelta2 e C) + eqDelta2 e C) * e.Btilde := by
    rw [h9]; nlinarith [mul_pos hsgn (by linarith : 0 < Real.sqrt (eqDisc e C) + 1)]
  nlinarith [mul_pos (by linarith : 0 < 9 * e.Atilde) (sq_pos_of_ne_zero hB)]

private lemma eqEigSq1_neg_of_sqrt_pos {e : EnvelopeCoeffs} {C : ℝ} (hdisc : 0 ≤ eqDisc e C)
    (hD : 0 < Real.sqrt (eqDisc e C)) : eqEigSq1 e C < 0 :=
  eqEigSq1_factor e hdisc ▸
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by norm_num)

private lemma re_eq_zero_and_im_sq_of_charpoly_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    {lamSq : ℝ} (hlam : lamSq < 0)
    (hchar : ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ ^ 2 = (lamSq : ℂ))
    {μ : ℂ} (hμ : (M.map Complex.ofReal).charpoly.eval μ = 0) :
    μ.re = 0 ∧ μ.im ^ 2 = -lamSq := by
  have hsq : μ ^ 2 = (lamSq : ℂ) := (hchar μ).mp hμ
  have hre := congrArg Complex.re hsq
  have him := congrArg Complex.im hsq
  rw [sq] at hre him
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have him0 : μ.im ≠ 0 := fun h ↦ by
    rw [h, mul_zero, sub_zero] at hre; linarith [sq_nonneg μ.re]
  have hre0 : μ.re = 0 := (mul_eq_zero.mp (by linarith : μ.re * μ.im = 0)).resolve_right him0
  rw [hre0, mul_zero, zero_sub] at hre
  exact ⟨hre0, by linarith [show μ.im * μ.im = μ.im ^ 2 by ring]⟩

private lemma domain_ordering_of_A_B_pos {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : 0 < e.Btilde) {C Δ : ℝ} (hmem : Δ ∈ reducedOpenDomain e C) :
    deltaCrit2 e C < Δ ∧ Δ < deltaCrit1 e C := by
  have hAB : e.Atilde + e.Btilde ≠ 0 := by linarith
  have hslope_lo : -1 < (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hslope_hi : (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) < 1 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  exact (mem_reducedOpenDomain_iff_of_slope_abs_lt_one hA.ne' hB.ne' hAB
    hslope_lo hslope_hi C Δ).mp hmem

private lemma domain_ordering_of_AB_pos_B_neg {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : e.Btilde < 0) (hAB : 0 < e.Atilde + e.Btilde) {q₁₀ : ℂ} {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hq₁ : ‖q₁₀‖ = r₁) {Δ : ℝ}
    (hPsub : 0 < polarPFromDelta e (polarConst e q₁₀ 0) Δ - Δ) :
    deltaCrit2 e (polarConst e q₁₀ 0) < deltaCrit1 e (polarConst e q₁₀ 0) ∧
      deltaCrit1 e (polarConst e q₁₀ 0) < Δ := by
  let C := polarConst e q₁₀ 0
  have hcrit : deltaCrit2 e C < deltaCrit1 e C := by
    rw [deltaCrit1_init e hB.ne hAB.ne' hq₁, deltaCrit2_init e hA.ne' hAB.ne' hq₁]
    have hrat : -(e.Btilde / e.Atilde) < 1 := by
      rw [← neg_div, div_lt_one hA]; linarith
    have hmul : (-(e.Btilde / e.Atilde)) * r₁ ^ 2 < 1 * r₁ ^ 2 :=
      mul_lt_mul_of_pos_right hrat (sq_pos_of_pos hr₁)
    simpa only [one_mul] using hmul
  have hfac := polar_diff_factor hB.ne hAB.ne' C Δ
  have hpos_coeff : 0 < -2 * e.Btilde / (e.Atilde + e.Btilde) := div_pos (by linarith) hAB
  rw [hfac] at hPsub
  exact ⟨hcrit, sub_pos.mp ((mul_pos_iff_of_pos_left hpos_coeff).mp hPsub)⟩

private lemma domain_ordering_of_AB_neg_A_pos {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : e.Btilde < 0) (hAB : e.Atilde + e.Btilde < 0) {q₁₀ : ℂ} {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hq₁ : ‖q₁₀‖ = r₁) {Δ : ℝ}
    (hPsub : 0 < polarPFromDelta e (polarConst e q₁₀ 0) Δ - Δ) :
    Δ < deltaCrit1 e (polarConst e q₁₀ 0) ∧
      deltaCrit1 e (polarConst e q₁₀ 0) < deltaCrit2 e (polarConst e q₁₀ 0) := by
  let C := polarConst e q₁₀ 0
  have hcrit : deltaCrit1 e C < deltaCrit2 e C := by
    rw [deltaCrit1_init e hB.ne hAB.ne hq₁, deltaCrit2_init e hA.ne' hAB.ne hq₁]
    have hrat : 1 < -(e.Btilde / e.Atilde) := by
      rw [← neg_div, one_lt_div hA]; linarith
    have hmul : 1 * r₁ ^ 2 < (-(e.Btilde / e.Atilde)) * r₁ ^ 2 :=
      mul_lt_mul_of_pos_right hrat (sq_pos_of_pos hr₁)
    simpa only [one_mul] using hmul
  have hfac := polar_diff_factor hB.ne hAB.ne C Δ
  have hneg_coeff : -2 * e.Btilde / (e.Atilde + e.Btilde) < 0 :=
    div_neg_of_pos_of_neg (by linarith) hAB
  rw [hfac] at hPsub
  have hsub_neg : Δ - deltaCrit1 e C < 0 := by nlinarith
  exact ⟨sub_neg.mp hsub_neg, hcrit⟩

/-- **Anti-diagonal line `Atilde + Btilde = 0`** (black dashed line in Fig. 7): on this line
the exact invariant `invI1` equals `-Atilde * polarDelta`, so `polarDelta` itself is conserved
along every envelope solution (`Atilde ≠ 0`). -/
theorem antidiagonal_line_invI1_eq_polarDelta {e : EnvelopeCoeffs} (hAB : e.Atilde + e.Btilde = 0)
    (q₁ q₂ : ℂ) : invI1 e q₁ q₂ = -e.Atilde * polarDelta q₁ q₂ := by
  have hB : e.Btilde = -e.Atilde := by linarith
  simp only [invI1_apply, polarDelta_apply, hB]; ring

/-- Exact conservation of `polarDelta` along envelope solutions on the line `Atilde + Btilde = 0`
(`Atilde ≠ 0`). -/
theorem antidiagonal_line_polarDelta_eq_on {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hAB : e.Atilde + e.Btilde = 0) {q₁ q₂ : ℝ → ℂ} {T : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) :
    ∀ t ∈ Ico 0 T, polarDelta (q₁ t) (q₂ t) = polarDelta (q₁ 0) (q₂ 0) := fun t ht ↦ by
  have hI1 := invI1_eq_on hsol t ht
  rw [antidiagonal_line_invI1_eq_polarDelta hAB,
    antidiagonal_line_invI1_eq_polarDelta hAB] at hI1
  exact mul_left_cancel₀ (neg_ne_zero.mpr hA) hI1

/-- **Intersection of `Atilde + Btilde = 0` with the blue curve `1 + 12 A B r₁² = 0`**:
for `0 < Atilde` and `0 < r₁` with `Btilde = -Atilde`, the blue curve equation holds if and only if
`Atilde = 1 / (2 * Real.sqrt 3 * r₁)`. -/
theorem blue_curve_intersection_antidiagonal {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hAB : e.Atilde + e.Btilde = 0) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    1 + 12 * e.Atilde * e.Btilde * r₁ ^ 2 = 0 ↔ e.Atilde = 1 / (2 * Real.sqrt 3 * r₁) := by
  have hB : e.Btilde = -e.Atilde := by linarith
  rw [hB]
  have hsq : (2 * Real.sqrt 3 * r₁) ^ 2 = 12 * r₁ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hpos : 0 < 2 * Real.sqrt 3 * r₁ := by positivity
  constructor
  · intro h
    have hmul : (e.Atilde * (2 * Real.sqrt 3 * r₁)) ^ 2 = 1 ^ 2 := by
      calc (e.Atilde * (2 * Real.sqrt 3 * r₁)) ^ 2
          = e.Atilde ^ 2 * (2 * Real.sqrt 3 * r₁) ^ 2 := by ring
        _ = 12 * e.Atilde ^ 2 * r₁ ^ 2 := by rw [hsq]; ring
        _ = 1 ^ 2 := by linarith
    have hprod : e.Atilde * (2 * Real.sqrt 3 * r₁) = 1 :=
      (sq_eq_sq₀ (mul_pos hA hpos).le zero_le_one).mp hmul
    exact (eq_div_iff hpos.ne').mpr hprod
  · intro h
    have hprod : e.Atilde * (2 * Real.sqrt 3 * r₁) = 1 := (eq_div_iff hpos.ne').mp h
    have hmul : (e.Atilde * (2 * Real.sqrt 3 * r₁)) ^ 2 = 1 := by rw [hprod, one_pow]
    rw [mul_pow, hsq] at hmul
    linarith

/-- **Blue bifurcation curve (`1 + 12 * Atilde * Btilde * r₁² = 0`)**: `eqDisc = 0`, `Δ₁ = Δ₂`,
`eqEigSq1 = eqEigSq2 = 0`, `Δ₁ ∈ reducedOpenDomain`, and domain-boundary ordering matching both
the solid (`0 < Atilde + Btilde`) and dashed (`Atilde + Btilde < 0`) branches of Fig. 7. -/
theorem eqDelta1_eq_eqDelta2_of_blue_curve {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : e.Btilde < 0) (hAB : e.Atilde + e.Btilde ≠ 0) {q₁₀ : ℂ} {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hq₁ : ‖q₁₀‖ = r₁) (hblue : 1 + 12 * e.Atilde * e.Btilde * r₁ ^ 2 = 0) :
    let C := polarConst e q₁₀ 0
    eqDisc e C = 0 ∧ eqDelta1 e C = eqDelta2 e C ∧ eqTheta1 e C = Real.pi / 2 ∧
      eqEigSq1 e C = 0 ∧ eqEigSq2 e C = 0 ∧ eqDelta1 e C ∈ reducedOpenDomain e C ∧
      reducedVectorField e C (eqDelta1 e C, eqTheta1 e C) = 0 ∧
      (0 < e.Atilde + e.Btilde → deltaCrit2 e C < deltaCrit1 e C ∧ deltaCrit1 e C < eqDelta1 e C) ∧
      (e.Atilde + e.Btilde < 0 →
        eqDelta1 e C < deltaCrit1 e C ∧ deltaCrit1 e C < deltaCrit2 e C) := by
  intro C
  have hdisc0 : eqDisc e C = 0 := by dsimp only [C]; rw [eqDisc_init e hAB hq₁, hblue]
  have hsq0 : Real.sqrt (eqDisc e C) = 0 := by rw [hdisc0, Real.sqrt_zero]
  have hPsub := eqDelta1_P_sub_pos hA.ne' hB.ne hAB hdisc0.ge (by rw [hsq0]; norm_num)
  have hPadd := eqDelta1_P_add_pos hA hB.ne hAB hdisc0.ge (by rw [hsq0]; linarith)
  exact ⟨hdisc0, by simp only [eqDelta1_apply, eqDelta2_apply, hsq0, add_zero, sub_zero],
    by rw [eqTheta1_of_Atilde_pos hA, hsq0, ite_eq_right (by norm_num)],
    by rw [eqEigSq1_factor e hdisc0.ge, hsq0]; ring,
    by rw [eqEigSq2_factor e hdisc0.ge, hsq0]; ring,
    mem_reducedOpenDomain_iff.mpr ⟨hPsub, hPadd⟩,
    reducedVectorField_eqDelta1_eq_zero hA.ne' hB.ne hAB hdisc0.ge (by rw [hdisc0]; norm_num),
    fun hpos ↦ domain_ordering_of_AB_pos_B_neg hA hB hpos hr₁ hq₁ hPsub,
    fun hneg ↦ domain_ordering_of_AB_neg_A_pos hA hB hneg hr₁ hq₁ hPsub⟩

/-- **Below the blue curve ("No Equilibrium" in Fig. 7)**: whenever `Atilde + Btilde ≠ 0` and
`1 + 12 * Atilde * Btilde * r₁ ^ 2 < 0`, `eqDisc e C < 0`, so `reducedVectorField e C` has no
zeros anywhere in `reducedDomain e C × ℝ`. -/
theorem no_equilibrium_below_blue_curve {e : EnvelopeCoeffs} (hAB : e.Atilde + e.Btilde ≠ 0)
    {q₁₀ : ℂ} {r₁ : ℝ} (hq₁ : ‖q₁₀‖ = r₁)
    (hbelow : 1 + 12 * e.Atilde * e.Btilde * r₁ ^ 2 < 0) :
    let C := polarConst e q₁₀ 0
    eqDisc e C < 0 ∧
      ∀ Δ ∈ reducedDomain e C, ∀ θ : ℝ, reducedVectorField e C (Δ, θ) ≠ 0 := by
  intro C
  have hdisc_neg : eqDisc e C < 0 := by dsimp only [C]; rw [eqDisc_init e hAB hq₁]; exact hbelow
  exact ⟨hdisc_neg, fun Δ hΔ θ ↦
    reducedVectorField_ne_zero_of_eqDisc_neg hAB hdisc_neg (mem_reducedDomain_iff.mp hΔ).1⟩

/-- **Red bifurcation curve (`1 - 4 * Atilde * Btilde * r₁² = 0`)**: `eqDisc = 4`,
`Δ₂ = deltaCrit2 e C ∈ reducedDomain e C \ reducedOpenDomain e C` (`P(Δ₂) + Δ₂ = 0`,
`eqEigSq2 = 0`), while `Δ₁ ∈ reducedOpenDomain e C` (`deltaCrit2 < Δ₁ < deltaCrit1`) is a
linear centre (`eqEigSq1 < 0`). -/
theorem eqDelta2_eq_deltaCrit2_of_red_curve {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : 0 < e.Btilde) {q₁₀ : ℂ} {r₁ : ℝ} (hq₁ : ‖q₁₀‖ = r₁)
    (hred : 1 - 4 * e.Atilde * e.Btilde * r₁ ^ 2 = 0) :
    let C := polarConst e q₁₀ 0
    eqDisc e C = 4 ∧ eqDelta2 e C = deltaCrit2 e C ∧
      polarPFromDelta e C (eqDelta2 e C) + eqDelta2 e C = 0 ∧ eqEigSq2 e C = 0 ∧
      eqDelta2 e C ∈ reducedDomain e C ∧ eqDelta2 e C ∉ reducedOpenDomain e C ∧
      eqDelta1 e C ∈ reducedOpenDomain e C ∧
      (deltaCrit2 e C < eqDelta1 e C ∧ eqDelta1 e C < deltaCrit1 e C) ∧
      eqEigSq1 e C < 0 := by
  intro C
  have hAB : e.Atilde + e.Btilde ≠ 0 := by linarith
  have hdisc4 : eqDisc e C = 4 := by dsimp only [C]; rw [eqDisc_init e hAB hq₁]; linarith
  have hD2 : Real.sqrt (eqDisc e C) = 2 := by
    rw [hdisc4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h9₂ := eq_nine_mul_P_add_Delta2 hA.ne' hB.ne' hAB (by linarith : 0 ≤ eqDisc e C)
  rw [hD2, sub_self, zero_mul] at h9₂
  have hPadd2 : polarPFromDelta e C (eqDelta2 e C) + eqDelta2 e C = 0 :=
    (mul_eq_zero.mp h9₂).resolve_left (by positivity)
  have hcrit2 : eqDelta2 e C = deltaCrit2 e C := by
    have hp := polar_sum_factor hA.ne' hAB C (eqDelta2 e C); rw [hPadd2] at hp
    linarith [(mul_eq_zero.mp hp.symm).resolve_left (div_ne_zero (by linarith) hAB)]
  have hmem1 : eqDelta1 e C ∈ reducedOpenDomain e C :=
    mem_reducedOpenDomain_iff.mpr
      ⟨eqDelta1_P_sub_pos hA.ne' hB.ne' hAB (by linarith) (by rw [hD2]; norm_num),
        eqDelta1_P_add_pos hA hB.ne' hAB (by linarith) (by rw [hD2]; linarith)⟩
  exact ⟨hdisc4, hcrit2, hPadd2, by rw [eqEigSq2_factor e (by linarith), hD2]; ring,
    mem_reducedDomain_iff.mpr ⟨eqDelta2_P_sub_pos hA.ne' hB.ne' hAB (by linarith), hPadd2.ge⟩,
    fun hmem ↦ by linarith [(mem_reducedOpenDomain_iff.mp hmem).2],
    hmem1, domain_ordering_of_A_B_pos hA hB hmem1,
    eqEigSq1_neg_of_sqrt_pos (by linarith) (by rw [hD2]; norm_num)⟩

/-- **Above the red curve (`0 < Atilde, 0 < Btilde, 1 - 4 * Atilde * Btilde * r₁² < 0`)**:
both `Δ₁, Δ₂ ∈ reducedOpenDomain` (`deltaCrit2 < Δ₁, Δ₂ < deltaCrit1`), `θ₁ = 0`, `θ₂ = π / 2`,
and both are linear centres (`eqEigSq1 < 0`, `eqEigSq2 < 0`, so every Jacobian characteristic root
is strictly nonzero and purely imaginary). -/
theorem equilibrium_above_red_curve {e : EnvelopeCoeffs} (hA : 0 < e.Atilde) (hB : 0 < e.Btilde)
    {q₁₀ : ℂ} {r₁ : ℝ} (hq₁ : ‖q₁₀‖ = r₁)
    (habove : 1 - 4 * e.Atilde * e.Btilde * r₁ ^ 2 < 0) :
    let C := polarConst e q₁₀ 0
    eqDelta1 e C ∈ reducedOpenDomain e C ∧ eqDelta2 e C ∈ reducedOpenDomain e C ∧
      (deltaCrit2 e C < eqDelta1 e C ∧ eqDelta1 e C < deltaCrit1 e C) ∧
      (deltaCrit2 e C < eqDelta2 e C ∧ eqDelta2 e C < deltaCrit1 e C) ∧
      eqTheta1 e C = 0 ∧ eqTheta2 e = Real.pi / 2 ∧
      eqEigSq1 e C < 0 ∧ eqEigSq2 e C < 0 ∧
      (∀ μ : ℂ, ((reducedJacobian e C (eqDelta1 e C) (eqTheta1 e C)).map
        Complex.ofReal).charpoly.eval μ = 0 → μ.re = 0 ∧ μ.im ^ 2 = -eqEigSq1 e C) ∧
      (∀ μ : ℂ, ((reducedJacobian e C (eqDelta2 e C) (eqTheta2 e)).map
        Complex.ofReal).charpoly.eval μ = 0 → μ.re = 0 ∧ μ.im ^ 2 = -eqEigSq2 e C) := by
  intro C
  have hAB : e.Atilde + e.Btilde ≠ 0 := by linarith
  have hdisc_gt4 : 4 < eqDisc e C := by dsimp only [C]; rw [eqDisc_init e hAB hq₁]; linarith
  have hD_gt2 : 2 < Real.sqrt (eqDisc e C) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hmem1 : eqDelta1 e C ∈ reducedOpenDomain e C :=
    mem_reducedOpenDomain_iff.mpr
      ⟨eqDelta1_P_sub_pos hA.ne' hB.ne' hAB (by linarith) (by linarith),
        eqDelta1_P_add_pos hA hB.ne' hAB (by linarith) (mul_pos hB (by linarith))⟩
  have hmem2 : eqDelta2 e C ∈ reducedOpenDomain e C :=
    mem_reducedOpenDomain_iff.mpr
      ⟨eqDelta2_P_sub_pos hA.ne' hB.ne' hAB (by linarith),
        eqDelta2_P_add_pos_of_gt2 hA hB.ne' hAB (by linarith) (mul_pos hB (by linarith))⟩
  have he1 : eqEigSq1 e C < 0 := eqEigSq1_neg_of_sqrt_pos (by linarith) (by linarith)
  have he2 : eqEigSq2 e C < 0 := by
    rw [eqEigSq2_factor e (by linarith)]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by norm_num)
  exact ⟨hmem1, hmem2, domain_ordering_of_A_B_pos hA hB hmem1,
    domain_ordering_of_A_B_pos hA hB hmem2,
    by rw [eqTheta1_of_Atilde_pos hA, ite_eq_left (by linarith)],
    eqTheta2_of_Atilde_nonneg hA.le, he1, he2,
    fun μ hμ ↦ re_eq_zero_and_im_sq_of_charpoly_eq_zero he1
      (charpoly_reducedJacobian_eq1_iff hA.ne' hB.ne' hAB (by linarith) (by linarith)) hμ,
    fun μ hμ ↦ re_eq_zero_and_im_sq_of_charpoly_eq_zero he2
      (charpoly_reducedJacobian_eq2_iff hA.ne' hB.ne' hAB (by linarith)) hμ⟩

/-- **Between `Btilde = 0` and the red curve (`0 < Atilde, Btilde, r₁`, `0 < 1 - 4 A B r₁²`)**:
`Δ₁ ∈ reducedOpenDomain` (`deltaCrit2 < Δ₁ < deltaCrit1`) is a linear centre (`θ₁ = 0`,
`eqEigSq1 < 0`), while `Δ₂ < deltaCrit2` (`P(Δ₂) + Δ₂ < 0`, `Δ₂ ∉ reducedDomain`) is a saddle
of Eqs. (20a)–(20c) (`0 < eqEigSq2`, `det < 0`, `¬ IsLyapunovStable`) outside the physical
amplitude domain of Eqs. (16a)–(16b). -/
theorem equilibrium_between_zero_and_red_curve {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : 0 < e.Btilde) {q₁₀ : ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁) (hq₁ : ‖q₁₀‖ = r₁)
    (hbetween : 0 < 1 - 4 * e.Atilde * e.Btilde * r₁ ^ 2) :
    let C := polarConst e q₁₀ 0
    eqDelta1 e C ∈ reducedOpenDomain e C ∧
      (deltaCrit2 e C < eqDelta1 e C ∧ eqDelta1 e C < deltaCrit1 e C) ∧
      eqTheta1 e C = 0 ∧ eqEigSq1 e C < 0 ∧
      polarPFromDelta e C (eqDelta2 e C) + eqDelta2 e C < 0 ∧
      eqDelta2 e C < deltaCrit2 e C ∧ eqDelta2 e C ∉ reducedDomain e C ∧
      0 < eqEigSq2 e C ∧ (reducedJacobian e C (eqDelta2 e C) (Real.pi / 2)).det < 0 ∧
      ¬ ODE.IsLyapunovStable (reducedVectorField e C) (eqDelta2 e C, Real.pi / 2) := by
  intro C
  have hAB : e.Atilde + e.Btilde ≠ 0 := by linarith
  have hmul_pos := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 12) hA) hB)
    (sq_pos_of_pos hr₁)
  have hdisc_gt1 : 1 < eqDisc e C := by dsimp only [C]; rw [eqDisc_init e hAB hq₁]; linarith
  have hdisc_lt4 : eqDisc e C < 4 := by dsimp only [C]; rw [eqDisc_init e hAB hq₁]; linarith
  have hD_gt1 : 1 < Real.sqrt (eqDisc e C) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hD_lt2 : Real.sqrt (eqDisc e C) < 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by linarith : eqDisc e C < 2 ^ 2)
  have h9_2 := eq_nine_mul_P_add_Delta2 hA.ne' hB.ne' hAB (by linarith)
  have hPadd2 : polarPFromDelta e C (eqDelta2 e C) + eqDelta2 e C < 0 := by
    have hpos : 0 < 9 * e.Atilde * e.Btilde := by positivity
    nlinarith [mul_neg_of_neg_of_pos (show Real.sqrt (eqDisc e C) - 2 < 0 by linarith)
      (show 0 < Real.sqrt (eqDisc e C) + 1 by linarith)]
  have hlt_crit2 : eqDelta2 e C < deltaCrit2 e C := by
    have hp := polar_sum_factor hA.ne' hAB C (eqDelta2 e C)
    have hcoeff : 0 < 2 * e.Atilde / (e.Atilde + e.Btilde) := div_pos (by linarith) (by linarith)
    nlinarith
  have hmem1 : eqDelta1 e C ∈ reducedOpenDomain e C :=
    mem_reducedOpenDomain_iff.mpr
      ⟨eqDelta1_P_sub_pos hA.ne' hB.ne' hAB (by linarith) hD_gt1.ne',
        eqDelta1_P_add_pos hA hB.ne' hAB (by linarith) (mul_pos hB (by linarith))⟩
  have hPsub2 := eqDelta2_P_sub_pos hA.ne' hB.ne' hAB (by linarith)
  have he2 : 0 < eqEigSq2 e C := eqEigSq2_factor e (by linarith) ▸
    div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by norm_num)
  have hdet_neg : (reducedJacobian e C (eqDelta2 e C) (Real.pi / 2)).det < 0 :=
    neg_pos.mp <| (reducedJacobian_eq2_pi_div_two_det hA hB.ne' hAB (by linarith)).symm ▸ he2
  have hfd := hasFDerivAt_reducedVectorField e C (eqDelta2 e C) (Real.pi / 2) hPsub2
  exact ⟨hmem1, domain_ordering_of_A_B_pos hA hB hmem1,
    by rw [eqTheta1_of_Atilde_pos hA, ite_eq_left hD_gt1],
    eqEigSq1_neg_of_sqrt_pos (by linarith) (by linarith), hPadd2, hlt_crit2,
    fun hmem ↦ by linarith [(mem_reducedDomain_iff.mp hmem).2],
    he2, hdet_neg,
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg
      (reducedVectorField_eqDelta2_pi_div_two_eq_zero hA hB.ne' hAB (by linarith))
      hfd.1 hfd.2 hdet_neg⟩

/-- **Below `Btilde = 0` and above the blue curve (`0 < Atilde, Btilde < 0, A + B ≠ 0`, `0 < r₁`,
`0 < 1 + 12 A B r₁²`)**: both `Δ₁, Δ₂ ∈ reducedOpenDomain`, `θ₁ = θ₂ = π / 2`, `eqEigSq1 < 0`
(linear centre), `0 < eqEigSq2`, `det < 0`, and `¬ IsLyapunovStable` at `(eqDelta2 e C, π / 2)`
(unstable saddle). -/
theorem equilibrium_below_zero_above_blue_curve {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : e.Btilde < 0) (hAB : e.Atilde + e.Btilde ≠ 0) {q₁₀ : ℂ} {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hq₁ : ‖q₁₀‖ = r₁)
    (habove : 0 < 1 + 12 * e.Atilde * e.Btilde * r₁ ^ 2) :
    let C := polarConst e q₁₀ 0
    eqDelta1 e C ∈ reducedOpenDomain e C ∧ eqDelta2 e C ∈ reducedOpenDomain e C ∧
      eqTheta1 e C = Real.pi / 2 ∧ eqEigSq1 e C < 0 ∧ 0 < eqEigSq2 e C ∧
      (reducedJacobian e C (eqDelta2 e C) (Real.pi / 2)).det < 0 ∧
      ¬ ODE.IsLyapunovStable (reducedVectorField e C) (eqDelta2 e C, Real.pi / 2) := by
  intro C
  have hdisc_pos : 0 < eqDisc e C := by dsimp only [C]; rw [eqDisc_init e hAB hq₁]; exact habove
  have hmul_neg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos (by norm_num : (0 : ℝ) < 12) hA) hB) (sq_pos_of_pos hr₁)
  have hdisc_lt1 : eqDisc e C < 1 := by dsimp only [C]; rw [eqDisc_init e hAB hq₁]; linarith
  have hD_pos : 0 < Real.sqrt (eqDisc e C) := Real.sqrt_pos.mpr hdisc_pos
  have hD_lt1 : Real.sqrt (eqDisc e C) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith : eqDisc e C < 1 ^ 2)
  have hPsub2 := eqDelta2_P_sub_pos hA.ne' hB.ne hAB hdisc_pos.le
  have he2 : 0 < eqEigSq2 e C := eqEigSq2_factor e hdisc_pos.le ▸
    div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by norm_num)
  have hdet_neg : (reducedJacobian e C (eqDelta2 e C) (Real.pi / 2)).det < 0 :=
    neg_pos.mp <| (reducedJacobian_eq2_pi_div_two_det hA hB.ne hAB hdisc_pos.le).symm ▸ he2
  have hfd := hasFDerivAt_reducedVectorField e C (eqDelta2 e C) (Real.pi / 2) hPsub2
  exact ⟨mem_reducedOpenDomain_iff.mpr
      ⟨eqDelta1_P_sub_pos hA.ne' hB.ne hAB hdisc_pos.le hD_lt1.ne,
        eqDelta1_P_add_pos hA hB.ne hAB hdisc_pos.le (mul_pos_of_neg_of_neg hB (by linarith))⟩,
    mem_reducedOpenDomain_iff.mpr ⟨hPsub2, eqDelta2_P_add_pos_of_gt2 hA hB.ne hAB hdisc_pos.le
      (mul_pos_of_neg_of_neg hB (by linarith))⟩,
    by rw [eqTheta1_of_Atilde_pos hA, ite_eq_right hD_lt1.not_gt],
    eqEigSq1_neg_of_sqrt_pos hdisc_pos.le hD_pos, he2, hdet_neg,
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg
      (reducedVectorField_eqDelta2_pi_div_two_eq_zero hA hB.ne hAB hdisc_pos.le)
      hfd.1 hfd.2 hdet_neg⟩

/-- **Exact ordering of `deltaCrit2`, `deltaCrit1`, `eqDelta1`, and `eqDelta2` in the two left
inset panels of Fig. 7**: when `0 < Atilde + Btilde` (above the black dashed line `A + B = 0`),
`deltaCrit2 < deltaCrit1 < eqDelta1 < eqDelta2`; when `Atilde + Btilde < 0` (below `A + B = 0`),
`eqDelta2 < eqDelta1 < deltaCrit1 < deltaCrit2`. -/
theorem equilibrium_below_zero_above_blue_curve_ordering {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : e.Btilde < 0) (hAB : e.Atilde + e.Btilde ≠ 0) {q₁₀ : ℂ} {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hq₁ : ‖q₁₀‖ = r₁)
    (habove : 0 < 1 + 12 * e.Atilde * e.Btilde * r₁ ^ 2) :
    let C := polarConst e q₁₀ 0
    (0 < e.Atilde + e.Btilde →
      deltaCrit2 e C < deltaCrit1 e C ∧ deltaCrit1 e C < eqDelta1 e C ∧
        eqDelta1 e C < eqDelta2 e C) ∧
    (e.Atilde + e.Btilde < 0 →
      eqDelta2 e C < eqDelta1 e C ∧ eqDelta1 e C < deltaCrit1 e C ∧
        deltaCrit1 e C < deltaCrit2 e C) := by
  intro C
  have hdisc_pos : 0 < eqDisc e C := by dsimp only [C]; rw [eqDisc_init e hAB hq₁]; exact habove
  have hmul_neg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos (by norm_num : (0 : ℝ) < 12) hA) hB) (sq_pos_of_pos hr₁)
  have hdisc_lt1 : eqDisc e C < 1 := by dsimp only [C]; rw [eqDisc_init e hAB hq₁]; linarith
  have hD_pos : 0 < Real.sqrt (eqDisc e C) := Real.sqrt_pos.mpr hdisc_pos
  have hD_lt1 : Real.sqrt (eqDisc e C) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith : eqDisc e C < 1 ^ 2)
  have hPsub1 := eqDelta1_P_sub_pos hA.ne' hB.ne hAB hdisc_pos.le hD_lt1.ne
  have hdiff : eqDelta2 e C - eqDelta1 e C =
      2 * Real.sqrt (eqDisc e C) * (e.Atilde + e.Btilde) / (-18 * e.Atilde ^ 2 * e.Btilde) := by
    rw [eqDelta2_apply, eqDelta1_apply]; ring
  have hden_pos : 0 < -18 * e.Atilde ^ 2 * e.Btilde := by
    have := sq_pos_of_pos hA; nlinarith
  constructor
  · intro hAB_pos
    have hord := domain_ordering_of_AB_pos_B_neg hA hB hAB_pos hr₁ hq₁ hPsub1
    have h12 : eqDelta1 e C < eqDelta2 e C := by
      have : 0 < eqDelta2 e C - eqDelta1 e C := by
        rw [hdiff]; exact div_pos (mul_pos (mul_pos two_pos hD_pos) hAB_pos) hden_pos
      linarith
    exact ⟨hord.1, hord.2, h12⟩
  · intro hAB_neg
    have hord := domain_ordering_of_AB_neg_A_pos hA hB hAB_neg hr₁ hq₁ hPsub1
    have h21 : eqDelta2 e C < eqDelta1 e C := by
      have : eqDelta2 e C - eqDelta1 e C < 0 := by
        rw [hdiff]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos two_pos hD_pos) hAB_neg)
          hden_pos
      linarith
    exact ⟨h21, hord.1, hord.2⟩

/-! ### 3. Concrete Numerical Regime Witnesses (`τ = 0%, 10%, 10.0833%`) -/

private lemma sqrt_between {a b x : ℝ} (hb : 0 < b) (ha : a ^ 2 < x) (hxb : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := ⟨Real.lt_sqrt_of_sq_lt ha, (Real.sqrt_lt' hb).mpr hxb⟩

private lemma eqDisc_init_65_8 (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0) :
    let q₁₀ : ℂ := (Real.sqrt (65 / 8) : ℂ)
    eqDisc e (polarConst e q₁₀ 0) = 1 + 12 * e.Atilde * e.Btilde * (65 / 8 : ℝ) := by
  intro q₁₀
  have hr₁ : ‖q₁₀‖ = Real.sqrt (65 / 8) := by
    dsimp only [q₁₀]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [eqDisc_init e hAB hr₁, Real.sq_sqrt (by norm_num)]

private lemma eqDelta1_init_65_8 (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0) :
    let q₁₀ : ℂ := (Real.sqrt (65 / 8) : ℂ); let C : ℝ := polarConst e q₁₀ 0
    eqDelta1 e C = (6 * e.Atilde ^ 2 * (2 * e.Btilde * (65 / 8 : ℝ)) -
      3 * e.Atilde * e.Btilde * (2 * e.Btilde * (65 / 8 : ℝ)) +
      (Real.sqrt (eqDisc e C) - 1) * (e.Atilde + e.Btilde)) / (18 * e.Atilde ^ 2 * e.Btilde) := by
  intro q₁₀ C
  have hr₁ : ‖q₁₀‖ = Real.sqrt (65 / 8) := by
    dsimp only [q₁₀]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hC : C * (e.Atilde + e.Btilde) = 2 * e.Btilde * (65 / 8 : ℝ) := by
    dsimp only [C]; rw [polarConst_init e hAB hr₁, Real.sq_sqrt (by norm_num)]; field_simp [hAB]
  rw [show eqDelta1 e C = (6 * e.Atilde ^ 2 * (C * (e.Atilde + e.Btilde)) - 3 * e.Atilde *
    e.Btilde * (C * (e.Atilde + e.Btilde)) + (Real.sqrt (eqDisc e C) - 1) *
    (e.Atilde + e.Btilde)) / (18 * e.Atilde ^ 2 * e.Btilde) by rw [eqDelta1_apply]; ring, hC]

private lemma eqDelta2_init_65_8 (e : EnvelopeCoeffs) (hAB : e.Atilde + e.Btilde ≠ 0) :
    let q₁₀ : ℂ := (Real.sqrt (65 / 8) : ℂ); let C : ℝ := polarConst e q₁₀ 0
    eqDelta2 e C = (6 * e.Atilde ^ 2 * (2 * e.Btilde * (65 / 8 : ℝ)) -
      3 * e.Atilde * e.Btilde * (2 * e.Btilde * (65 / 8 : ℝ)) -
      (Real.sqrt (eqDisc e C) + 1) * (e.Atilde + e.Btilde)) / (18 * e.Atilde ^ 2 * e.Btilde) := by
  intro q₁₀ C
  have hr₁ : ‖q₁₀‖ = Real.sqrt (65 / 8) := by
    dsimp only [q₁₀]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hC : C * (e.Atilde + e.Btilde) = 2 * e.Btilde * (65 / 8 : ℝ) := by
    dsimp only [C]; rw [polarConst_init e hAB hr₁, Real.sq_sqrt (by norm_num)]; field_simp [hAB]
  rw [show eqDelta2 e C = (6 * e.Atilde ^ 2 * (C * (e.Atilde + e.Btilde)) - 3 * e.Atilde *
    e.Btilde * (C * (e.Atilde + e.Btilde)) - (Real.sqrt (eqDisc e C) + 1) *
    (e.Atilde + e.Btilde)) / (18 * e.Atilde ^ 2 * e.Btilde) by rw [eqDelta2_apply]; ring, hC]

/-- Concrete witness for `τ = 0%` (`Atilde = 3.63, Btilde = 0.91, r₁² = 65 / 8`, `line 520`):
both equilibria belong to `reducedOpenDomain` (`5.09 < Δ₁ < 5.10`, `4.33 < Δ₂ < 4.35`), with
`θ₁ = 0`, `θ₂ = π / 2`, and both linear centres. -/
theorem equilibrium_witness_tau0 :
    let e : EnvelopeCoeffs := ⟨3.63, 0.91⟩; let q₁₀ : ℂ := (Real.sqrt (65 / 8) : ℂ)
    let C : ℝ := polarConst e q₁₀ 0
    eqDelta1 e C ∈ reducedOpenDomain e C ∧ eqDelta2 e C ∈ reducedOpenDomain e C ∧
      (5.09 < eqDelta1 e C ∧ eqDelta1 e C < 5.10) ∧
      (4.33 < eqDelta2 e C ∧ eqDelta2 e C < 4.35) ∧
      eqTheta1 e C = 0 ∧ eqEigSq1 e C < 0 ∧ eqEigSq2 e C < 0 := by
  intro e q₁₀ C
  have hr₁ : ‖q₁₀‖ = Real.sqrt (65 / 8) := by
    dsimp only [q₁₀]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hAB : e.Atilde + e.Btilde ≠ 0 := by dsimp only [e]; norm_num
  have hmain := equilibrium_above_red_curve (e := e) (by dsimp only [e]; norm_num)
    (by dsimp only [e]; norm_num) hr₁ (by rw [Real.sq_sqrt (by norm_num)]; dsimp only [e]; norm_num)
  have hD_bd : 17.97 < Real.sqrt (eqDisc e C) ∧ Real.sqrt (eqDisc e C) < 17.98 := by
    rw [show C = polarConst e q₁₀ 0 from rfl, eqDisc_init_65_8 e hAB]
    exact sqrt_between (by norm_num) (by dsimp only [e]; norm_num) (by dsimp only [e]; norm_num)
  refine ⟨hmain.1, hmain.2.1, ?_, ?_, hmain.2.2.2.2.1, hmain.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.1⟩
  · rw [eqDelta1_init_65_8 e hAB]; dsimp only [e, C, q₁₀] at hD_bd ⊢
    exact ⟨(lt_div_iff₀ (by norm_num)).mpr (by linarith), (div_lt_iff₀ (by norm_num)).mpr
      (by linarith)⟩
  · rw [eqDelta2_init_65_8 e hAB]; dsimp only [e, C, q₁₀] at hD_bd ⊢
    exact ⟨(lt_div_iff₀ (by norm_num)).mpr (by linarith), (div_lt_iff₀ (by norm_num)).mpr
      (by linarith)⟩

/-- Concrete witness for `τ = 10%` (`Atilde = 4.97, Btilde = 0.05, r₁² = 65 / 8`, `line 520`):
both equilibria belong to `reducedOpenDomain` (`6.29 < Δ₁ < 6.31`, `4.02 < Δ₂ < 4.04`), with
`θ₁ = 0`, `θ₂ = π / 2`, and both linear centres. -/
theorem equilibrium_witness_tau10 :
    let e : EnvelopeCoeffs := ⟨4.97, 0.05⟩; let q₁₀ : ℂ := (Real.sqrt (65 / 8) : ℂ)
    let C : ℝ := polarConst e q₁₀ 0
    eqDelta1 e C ∈ reducedOpenDomain e C ∧ eqDelta2 e C ∈ reducedOpenDomain e C ∧
      (6.29 < eqDelta1 e C ∧ eqDelta1 e C < 6.31) ∧
      (4.02 < eqDelta2 e C ∧ eqDelta2 e C < 4.04) ∧
      eqTheta1 e C = 0 ∧ eqEigSq1 e C < 0 ∧ eqEigSq2 e C < 0 := by
  intro e q₁₀ C
  have hr₁ : ‖q₁₀‖ = Real.sqrt (65 / 8) := by
    dsimp only [q₁₀]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hAB : e.Atilde + e.Btilde ≠ 0 := by dsimp only [e]; norm_num
  have hmain := equilibrium_above_red_curve (e := e) (by dsimp only [e]; norm_num)
    (by dsimp only [e]; norm_num) hr₁ (by rw [Real.sq_sqrt (by norm_num)]; dsimp only [e]; norm_num)
  have hD_bd : 5.02 < Real.sqrt (eqDisc e C) ∧ Real.sqrt (eqDisc e C) < 5.03 := by
    rw [show C = polarConst e q₁₀ 0 from rfl, eqDisc_init_65_8 e hAB]
    exact sqrt_between (by norm_num) (by dsimp only [e]; norm_num) (by dsimp only [e]; norm_num)
  refine ⟨hmain.1, hmain.2.1, ?_, ?_, hmain.2.2.2.2.1, hmain.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.1⟩
  · rw [eqDelta1_init_65_8 e hAB]; dsimp only [e, C, q₁₀] at hD_bd ⊢
    exact ⟨(lt_div_iff₀ (by norm_num)).mpr (by linarith), (div_lt_iff₀ (by norm_num)).mpr
      (by linarith)⟩
  · rw [eqDelta2_init_65_8 e hAB]; dsimp only [e, C, q₁₀] at hD_bd ⊢
    exact ⟨(lt_div_iff₀ (by norm_num)).mpr (by linarith), (div_lt_iff₀ (by norm_num)).mpr
      (by linarith)⟩

/-- Concrete witness for `τ ≈ 10.0833% > τ_c` (`Atilde = 5.3932, Btilde = -0.0015, r₁² = 65 / 8`,
`line 545`): `Δ₁ ∈ (9.127, 9.128)` is a linear centre, `Δ₂ ∈ (15.438, 15.439)` is an unstable
saddle (`¬ IsLyapunovStable`), and the single-mode envelope solution blows up in finite time. -/
theorem equilibrium_witness_blowup_saddle :
    let e : EnvelopeCoeffs := ⟨5.3932, -0.0015⟩; let q₁₀ : ℂ := (Real.sqrt (65 / 8) : ℂ)
    let C : ℝ := polarConst e q₁₀ 0
    eqDelta1 e C ∈ reducedOpenDomain e C ∧ eqDelta2 e C ∈ reducedOpenDomain e C ∧
      (9.127 < eqDelta1 e C ∧ eqDelta1 e C < 9.128) ∧
      (15.438 < eqDelta2 e C ∧ eqDelta2 e C < 15.439) ∧
      eqTheta1 e C = Real.pi / 2 ∧ eqEigSq1 e C < 0 ∧ 0 < eqEigSq2 e C ∧
      ¬ ODE.IsLyapunovStable (reducedVectorField e C) (eqDelta2 e C, Real.pi / 2) ∧
      ∃ T_max > (0 : ℝ), ∃ q₁ q₂ : ℝ → ℂ,
        IsEnvelopeSolOn e q₁ q₂ T_max ∧ q₁ 0 = q₁₀ ∧ q₂ 0 = 0 ∧
        Tendsto (fun t ↦ ‖q₁ t‖) (𝓝[<] T_max) atTop ∧
        Tendsto (fun t ↦ ‖q₂ t‖) (𝓝[<] T_max) atTop := by
  intro e q₁₀ C
  have hr₁_pos : 0 < Real.sqrt (65 / 8) := Real.sqrt_pos.mpr (by norm_num)
  have hr₁ : ‖q₁₀‖ = Real.sqrt (65 / 8) := by
    dsimp only [q₁₀]; rw [Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
  have hAB : e.Atilde + e.Btilde ≠ 0 := by dsimp only [e]; norm_num
  have hstab := equilibrium_below_zero_above_blue_curve (e := e) (by dsimp only [e]; norm_num)
    (by dsimp only [e]; norm_num) hAB hr₁_pos hr₁
    (by rw [Real.sq_sqrt (by norm_num)]; dsimp only [e]; norm_num)
  have hD_bd : 0.45961 < Real.sqrt (eqDisc e C) ∧ Real.sqrt (eqDisc e C) < 0.45962 := by
    rw [show C = polarConst e q₁₀ 0 from rfl, eqDisc_init_65_8 e hAB]
    exact sqrt_between (by norm_num) (by dsimp only [e]; norm_num) (by dsimp only [e]; norm_num)
  obtain ⟨T_max, hT_pos, q₁, q₂, -, -, -, hsol, hq₁0, hq₂0, -, hq₂_top, hq₁_top⟩ :=
    exists_maximal_envelopeSol_blowup e (by dsimp only [e]; norm_num) (by dsimp only [e]; norm_num)
      hr₁_pos hr₁ (by rw [Real.sq_sqrt (by norm_num)]; dsimp only [e]; norm_num)
  refine ⟨hstab.1, hstab.2.1, ?_, ?_, hstab.2.2.1, hstab.2.2.2.1, hstab.2.2.2.2.1,
    hstab.2.2.2.2.2.2, T_max, hT_pos, q₁, q₂, hsol, hq₁0, hq₂0, hq₁_top, hq₂_top⟩
  · rw [eqDelta1_init_65_8 e hAB]; dsimp only [e, C, q₁₀] at hD_bd ⊢
    exact ⟨(lt_div_iff_of_neg (by norm_num)).mpr (by linarith),
      (div_lt_iff_of_neg (by norm_num)).mpr (by linarith)⟩
  · rw [eqDelta2_init_65_8 e hAB]; dsimp only [e, C, q₁₀] at hD_bd ⊢
    exact ⟨(lt_div_iff_of_neg (by norm_num)).mpr (by linarith),
      (div_lt_iff_of_neg (by norm_num)).mpr (by linarith)⟩

end Papers.arxiv_2212_05644
