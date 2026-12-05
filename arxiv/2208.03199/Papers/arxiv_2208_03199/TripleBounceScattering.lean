module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03199.HirotaTwoSoliton
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dark Double-Peakon Triple Bouncing and Asymptotic Time-Delays

Complete formalization of Sections 3.6 and 3.7 of `arXiv:2208.03199v1` under standard Lean axioms:
the four dark double-peakon singularity trajectories `x_\pm^\pm(t)` in `0 < \kappa < \sqrt{3}`,
their strict spatial ordering, the closed-form collective coordinates `u_\pm(t)`, the exact
analytical triple-bounce turning-point structure and its smearing-out phase transition across
`\kappa^4 - 9\kappa^2 + 9 = 0`, and asymptotic two-peakon trajectories, spatial displacements, and
time-delays.

## Main declarations

- **Dark double-peakon singularities & collective coordinates (Section 3.6)**:
  `three_mul_paramP_sq_sub_paramQ_pos`, `one_lt_darkPoleArgMinus`,
  `darkPoleArgMinus_lt_darkPoleArgPlus`, `darkTwoSoliton_pole_iff`, `darkPoles_strict_order`,
  `tripleBounceModulusPlus_eq_arcosh`, `tripleBounceModulusMinus_eq_arcosh`.
- **Analytical triple-bounce phase transition (Section 3.6, Figs. 3b & 4b)**:
  `four_mul_paramQ_sub_three_mul_paramP_sq`, `tripleBounceTurningTime`,
  `tripleBounceModulusPlus_strictMonoOn`, `tripleBounceModulusPlus_zero_lt`,
  `tripleBounceTurningTime_pos`, `tripleBounceModulusMinus_at_turningTime`,
  `tripleBounceModulusMinus_strict_global_min`, `tripleBounceModulusMinus_turningTime_lt_zero`,
  `tripleBounceModulusMinus_strictAntiOn_Icc`, `tripleBounceModulusMinus_strictMonoOn_Ici`,
  `tripleBounceModulusMinus_smeared_strictMonoOn`, `tripleBounceModulusMinus_smeared_zero_lt`,
  `tripleBounce_regime_half`, `tripleBounce_smeared_regime_three_halves`.
- **Asymptotic spatial displacements & time-delays (Section 3.7)**:
  `tendsto_arcosh_sub_log_two_mul`, `tendsto_brightTwoSolitonPolePlus_atTop`,
  `tendsto_brightTwoSolitonPolePlus_atBot`, `tendsto_brightTwoSolitonPoleMinus_atTop`,
  `tendsto_brightTwoSolitonPoleMinus_atBot`, `tendsto_brightOnePeakon_sub_polePlus_atBot`,
  `tendsto_brightOnePeakon_sub_poleMinus_atTop`, `velocity_mul_timeDelay_eq_spatialDisplacement`,
  `tendsto_moduli_spatialDisplacement_atTop`, `tendsto_moduli_spatialDisplacement_atBot`.

## Source correspondence

Corresponds to Sections 3.6 and 3.7 of `NHModuli.tex`
(`arXiv:2208.03199v1`, lines 385–449): , , , and
.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Filter Set
open scoped Real Topology

/-! ### Section 3.6: Dark double-peakon singularities and collective coordinates -/

private lemma real_cosh_eq_iff' {z r : ℝ} (hr : 1 ≤ r) :
    Real.cosh z = r ↔ z = Real.arcosh r ∨ z = -Real.arcosh r := by
  refine ⟨fun hz ↦ abs_eq (Real.arcosh_nonneg hr) |>.mp ?_, ?_⟩
  · rw [← hz, Real.arcosh_cosh_eq_abs]
  · rintro (rfl | rfl) <;> simp [Real.cosh_arcosh hr]

private lemma cosh_lt_cosh_iff_abs_lt (a b : ℝ) :
    Real.cosh a < Real.cosh b ↔ |a| < |b| := by
  rw [← Real.arcosh_lt_arcosh_iff (Real.one_le_cosh a) (Real.one_le_cosh b),
    Real.arcosh_cosh_eq_abs, Real.arcosh_cosh_eq_abs]

private lemma three_mul_paramP_sq_sub_paramQ_eq {κ : ℝ} (hκ3 : κ ^ 2 ≠ 3) :
    3 * paramP κ ^ 2 - paramQ κ =
      27 * κ ^ 2 * (κ ^ 2 + 3) ^ 2 / ((κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9)) := by
  have hP2 : paramP κ ^ 2 = (κ ^ 2 + 3) ^ 2 * (κ ^ 4 + 3 * κ ^ 2 + 9) /
      ((κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9)) := by
    simp only [paramP_apply, div_pow, mul_pow,
      Real.sq_sqrt (kappa_quartic_add_pos κ).le, Real.sq_sqrt (kappa_quartic_sub_pos κ).le]
  have h1 : κ ^ 2 - 3 ≠ 0 := sub_ne_zero.mpr hκ3
  have h2 : κ ^ 4 - 3 * κ ^ 2 + 9 ≠ 0 := (kappa_quartic_sub_pos κ).ne'
  have h2' : κ ^ 2 * (κ ^ 2 - 3) + 9 ≠ 0 := by linarith [kappa_quartic_sub_pos κ]
  rw [hP2, paramQ_apply]; field_simp; ring

private lemma three_mul_paramP_sq_sub_paramQ_base_pos {κ : ℝ} (hκ0 : κ ≠ 0) (hκ3 : κ ^ 2 ≠ 3) :
    0 < 3 * paramP κ ^ 2 - paramQ κ := by
  rw [three_mul_paramP_sq_sub_paramQ_eq hκ3]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hκ0)) (by positivity))
    (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hκ3)) (kappa_quartic_sub_pos κ))

/-- Strict positivity of the quadratic discriminant `3 P(\kappa)^2 C_t^2 - Q(\kappa) > 0` for all
`\kappa \notin \{0, \sqrt{3}, -\sqrt{3}\}` and all arguments `s`. -/
theorem three_mul_paramP_sq_sub_paramQ_pos {κ : ℝ} (hκ0 : κ ≠ 0) (hκ3 : κ ^ 2 ≠ 3) (s : ℝ) :
    0 < 3 * paramP κ ^ 2 * Real.cosh s ^ 2 - paramQ κ := by
  have hbase := three_mul_paramP_sq_sub_paramQ_base_pos hκ0 hκ3
  have hc : 1 ≤ Real.cosh s ^ 2 := by nlinarith [Real.one_le_cosh s]
  nlinarith [sq_nonneg (paramP κ)]

private def darkInnerArg (κ C : ℝ) : ℝ :=
  -2 * paramP κ * C - √(3 * paramP κ ^ 2 * C ^ 2 - paramQ κ)

private lemma dark_kappa_facts {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) :
    κ ≠ 0 ∧ |κ| < √3 ∧ κ ^ 2 ≠ 3 ∧ paramP κ < -1 ∧ 0 < 3 * paramP κ ^ 2 - paramQ κ := by
  have hne : κ ≠ 0 := hκ0.ne'
  have habs : |κ| < √3 := by rwa [abs_of_pos hκ0]
  have hsq : κ ^ 2 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs κ, abs_nonneg κ]
  have hκ3 : κ ^ 2 ≠ 3 := by linarith
  exact ⟨hne, habs, hκ3, paramP_lt_neg_one_of_abs_lt_sqrt_three hne habs,
    three_mul_paramP_sq_sub_paramQ_base_pos hne hκ3⟩

private lemma darkInnerArg_gt_one {κ C : ℝ} (hκ0 : κ ≠ 0) (hκ : |κ| < √3) (hC : 1 ≤ C) :
    1 < darkInnerArg κ C := by
  have hsq : κ ^ 2 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs κ, abs_nonneg κ]
  have hP : paramP κ < -1 := paramP_lt_neg_one_of_abs_lt_sqrt_three hκ0 hκ
  have hbase := three_mul_paramP_sq_sub_paramQ_base_pos hκ0 (by linarith)
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hdisc : 0 < 3 * paramP κ ^ 2 * C ^ 2 - paramQ κ := by nlinarith [sq_nonneg (paramP κ)]
  have hQ_gt : 3 < paramQ κ := lt_of_le_of_ne (three_le_paramQ κ) (paramQ_ne_three hκ0).symm
  have hlhs_pos : 0 < -2 * paramP κ * C - 1 := by nlinarith
  have hsq_gt : √(3 * paramP κ ^ 2 * C ^ 2 - paramQ κ) ^ 2 < (-2 * paramP κ * C - 1) ^ 2 := by
    rw [Real.sq_sqrt hdisc.le]; nlinarith [sq_nonneg (paramP κ * C + 2)]
  have hlt := lt_of_pow_lt_pow_left₀ 2 hlhs_pos.le hsq_gt
  rw [darkInnerArg]; linarith

/-- Lower arccosh domain bound `1 < -2 P(\kappa) C_t - \sqrt{3 P(\kappa)^2 C_t^2 - Q(\kappa)}`
in the dark regime `0 < |\kappa| < \sqrt{3}`. -/
theorem one_lt_darkPoleArgMinus {κ : ℝ} (hκ0 : κ ≠ 0) (hκ : |κ| < √3) (s : ℝ) :
    1 < -2 * paramP κ * Real.cosh s - √(3 * paramP κ ^ 2 * Real.cosh s ^ 2 - paramQ κ) :=
  darkInnerArg_gt_one hκ0 hκ (Real.one_le_cosh s)

/-- Strict root separation between the `-` and `+` arccosh arguments in the dark regime. -/
theorem darkPoleArgMinus_lt_darkPoleArgPlus {κ : ℝ} (hκ0 : κ ≠ 0) (hκ3 : κ ^ 2 ≠ 3) (s : ℝ) :
    -2 * paramP κ * Real.cosh s - √(3 * paramP κ ^ 2 * Real.cosh s ^ 2 - paramQ κ) <
      -2 * paramP κ * Real.cosh s + √(3 * paramP κ ^ 2 * Real.cosh s ^ 2 - paramQ κ) := by
  linarith [Real.sqrt_pos.mpr (three_mul_paramP_sq_sub_paramQ_pos hκ0 hκ3 s)]

/-- Exact characterization of the four dark two-double-peakon singularities `x_\pm^\pm(t)` as the
zeros of the numerator of `phiTwoDegenerateRatio` for `0 < \kappa < \sqrt{3}`. -/
theorem darkTwoSoliton_pole_iff {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) (lam x t : ℝ) :
    (paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
        Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) ^ 2 +
      (paramQ κ + 6 * paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) *
        Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) = 0 ↔
      x = darkPolePlusPlus κ lam t ∨ x = darkPolePlusMinus κ lam t ∨
        x = darkPoleMinusPlus κ lam t ∨ x = darkPoleMinusMinus κ lam t := by
  obtain ⟨hκ_ne, hκ_abs, hκ3, _, _⟩ := dark_kappa_facts hκ0 hκ
  have hk_pos : 0 < waveNumberFromKappa κ := by rw [waveNumberFromKappa_apply]; positivity
  have hk_ne : waveNumberFromKappa κ ≠ 0 := hk_pos.ne'
  set s := (κ ^ 2 - 3) / (2 * κ) * t
  have hfreq : (3 / (2 * κ) - κ / 2) * t = -s := by simp only [s]; field_simp; ring
  rw [hfreq, Real.cosh_neg]
  set Ct := Real.cosh s; set Δ := 3 * paramP κ ^ 2 * Ct ^ 2 - paramQ κ
  have hΔ : 0 < Δ := three_mul_paramP_sq_sub_paramQ_pos hκ_ne hκ3 s
  set rp := -2 * paramP κ * Ct + √Δ; set rm := -2 * paramP κ * Ct - √Δ
  have hrm1 : 1 < rm := one_lt_darkPoleArgMinus hκ_ne hκ_abs s
  have hrp1 : 1 < rp := lt_trans hrm1 (darkPoleArgMinus_lt_darkPoleArgPlus hκ_ne hκ3 s)
  set z := waveNumberFromKappa κ * x + paramBeta κ lam
  have hz_eq : (3 / (2 * κ) + κ / 2) * x + paramBeta κ lam = z := by
    simp only [z, waveNumberFromKappa_apply]
  rw [hz_eq]
  have hquad : (paramP κ * Ct - Real.cosh z) ^ 2 + (paramQ κ + 6 * paramP κ * Ct * Real.cosh z) =
      (Real.cosh z - rp) * (Real.cosh z - rm) := by
    dsimp only [rp, rm]
    rw [show (Real.cosh z - (-2 * paramP κ * Ct + √Δ)) * (Real.cosh z - (-2 * paramP κ * Ct - √Δ)) =
        (Real.cosh z + 2 * paramP κ * Ct) ^ 2 - √Δ ^ 2 by ring, Real.sq_sqrt hΔ.le]
    dsimp only [Δ]; ring
  have hsolve : ∀ a : ℝ, z = a ↔
      x = (waveNumberFromKappa κ)⁻¹ * a - paramBeta κ lam / waveNumberFromKappa κ := by
    intro a; simp only [z]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h]; field_simp; ring
    · rw [h]; field_simp; ring
  have hsolve_neg : ∀ a : ℝ, z = -a ↔
      x = -(waveNumberFromKappa κ)⁻¹ * a - paramBeta κ lam / waveNumberFromKappa κ := by
    intro a; rw [hsolve (-a)]; ring_nf
  rw [hquad, mul_eq_zero, sub_eq_zero, sub_eq_zero, real_cosh_eq_iff' hrp1.le,
    real_cosh_eq_iff' hrm1.le, hsolve (Real.arcosh rp), hsolve_neg (Real.arcosh rp),
    hsolve (Real.arcosh rm), hsolve_neg (Real.arcosh rm),
    darkPolePlusPlus_apply, darkPolePlusMinus_apply, darkPoleMinusPlus_apply,
    darkPoleMinusMinus_apply]
  dsimp only [rp, rm, Δ, Ct, s]; tauto

/-- Strict spatial ordering `x_-^+(t) < x_-^-(t) < x_+^-(t) < x_+^+(t)` of all four dark
double-peakon singularities for `0 < \kappa < \sqrt{3}`. -/
theorem darkPoles_strict_order {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) (lam t : ℝ) :
    darkPoleMinusPlus κ lam t < darkPoleMinusMinus κ lam t ∧
      darkPoleMinusMinus κ lam t < darkPolePlusMinus κ lam t ∧
        darkPolePlusMinus κ lam t < darkPolePlusPlus κ lam t := by
  obtain ⟨hκ_ne, hκ_abs, hκ3, _, _⟩ := dark_kappa_facts hκ0 hκ
  have hk_pos : 0 < waveNumberFromKappa κ := by rw [waveNumberFromKappa_apply]; positivity
  have hkinv : 0 < (waveNumberFromKappa κ)⁻¹ := inv_pos.mpr hk_pos
  set s := (κ ^ 2 - 3) / (2 * κ) * t
  set rm := -2 * paramP κ * Real.cosh s - √(3 * paramP κ ^ 2 * Real.cosh s ^ 2 - paramQ κ)
  set rp := -2 * paramP κ * Real.cosh s + √(3 * paramP κ ^ 2 * Real.cosh s ^ 2 - paramQ κ)
  have hrm1 : 1 < rm := one_lt_darkPoleArgMinus hκ_ne hκ_abs s
  have hrm_lt_rp : rm < rp := darkPoleArgMinus_lt_darkPoleArgPlus hκ_ne hκ3 s
  have harc_pos : 0 < Real.arcosh rm := (Real.arcosh_pos_iff hrm1.le).mpr hrm1
  have harc_lt : Real.arcosh rm < Real.arcosh rp :=
    (Real.arcosh_lt_arcosh_iff hrm1.le (lt_trans hrm1 hrm_lt_rp).le).mpr hrm_lt_rp
  rw [darkPoleMinusPlus_apply, darkPoleMinusMinus_apply, darkPolePlusMinus_apply,
    darkPolePlusPlus_apply]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma dark_disp_sqrt {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) :
    0 < √(waveNumberFromKappa κ ^ 2 - 3) ∧
      √(waveNumberFromKappa κ ^ 2 - 3) = -(κ ^ 2 - 3) / (2 * κ) := by
  have hκ_ne : κ ≠ 0 := hκ0.ne'
  have hlt : κ ^ 2 - 3 < 0 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs κ, abs_of_pos hκ0]
  have hsqrt : √(waveNumberFromKappa κ ^ 2 - 3) = -(κ ^ 2 - 3) / (2 * κ) := by
    rw [sqrt_waveNumberFromKappa_sq_sub_three hκ_ne, abs_of_pos hκ0, abs_of_neg hlt]
  exact ⟨by rw [hsqrt]; exact div_pos (by linarith) (by positivity), hsqrt⟩

/-- Closed-form expression for the outer collective coordinate `u_+(t)` in `0 < \kappa < \sqrt{3}`.
-/
theorem tripleBounceModulusPlus_eq_arcosh {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) (lam t : ℝ) :
    tripleBounceModulusPlus κ lam t =
      Real.arcosh
        (√(3 * paramP κ ^ 2 * Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3)) ^ 2 - paramQ κ) -
          2 * paramP κ * Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3))) := by
  have hk_pos : 0 < waveNumberFromKappa κ := by rw [waveNumberFromKappa_apply]; positivity
  have hk_ne : waveNumberFromKappa κ ≠ 0 := hk_pos.ne'
  obtain ⟨_, hsqrt⟩ := dark_disp_sqrt hκ0 hκ
  have harg : (κ ^ 2 - 3) / (2 * κ) * t = -(t * √(waveNumberFromKappa κ ^ 2 - 3)) := by
    rw [hsqrt]; ring
  have hcosh1 : Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) =
      Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3)) := by rw [harg, Real.cosh_neg]
  rw [tripleBounceModulusPlus_apply, darkPolePlusPlus_apply, darkPoleMinusPlus_apply, hcosh1]
  set A := Real.arcosh (-2 * paramP κ * Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3)) +
    √(3 * paramP κ ^ 2 * Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3)) ^ 2 - paramQ κ))
  have hsimp : waveNumberFromKappa κ / 2 *
      ((waveNumberFromKappa κ)⁻¹ * A - paramBeta κ lam / waveNumberFromKappa κ -
        (-(waveNumberFromKappa κ)⁻¹ * A - paramBeta κ lam / waveNumberFromKappa κ)) = A := by
    field_simp; ring
  rw [hsimp]; dsimp only [A]; congr 1; ring_nf

/-- Closed-form expression for the inner triple-bouncing collective coordinate `u_-(t)` in
`0 < \kappa < \sqrt{3}`. -/
theorem tripleBounceModulusMinus_eq_arcosh {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) (lam t : ℝ) :
    tripleBounceModulusMinus κ lam t =
      Real.arcosh
        (-√(3 * paramP κ ^ 2 * Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3)) ^ 2 - paramQ κ) -
          2 * paramP κ * Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3))) := by
  have hk_pos : 0 < waveNumberFromKappa κ := by rw [waveNumberFromKappa_apply]; positivity
  have hk_ne : waveNumberFromKappa κ ≠ 0 := hk_pos.ne'
  obtain ⟨_, hsqrt⟩ := dark_disp_sqrt hκ0 hκ
  have harg : (κ ^ 2 - 3) / (2 * κ) * t = -(t * √(waveNumberFromKappa κ ^ 2 - 3)) := by
    rw [hsqrt]; ring
  have hcosh1 : Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) =
      Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3)) := by rw [harg, Real.cosh_neg]
  rw [tripleBounceModulusMinus_apply, darkPolePlusMinus_apply, darkPoleMinusMinus_apply, hcosh1]
  set A := Real.arcosh (-2 * paramP κ * Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3)) -
    √(3 * paramP κ ^ 2 * Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3)) ^ 2 - paramQ κ))
  have hsimp : waveNumberFromKappa κ / 2 *
      ((waveNumberFromKappa κ)⁻¹ * A - paramBeta κ lam / waveNumberFromKappa κ -
        (-(waveNumberFromKappa κ)⁻¹ * A - paramBeta κ lam / waveNumberFromKappa κ)) = A := by
    field_simp; ring
  rw [hsimp]; dsimp only [A]; congr 1; ring_nf

private lemma tripleBounceModulusMinus_eq_darkInnerArg {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (lam t : ℝ) :
    tripleBounceModulusMinus κ lam t =
      Real.arcosh (darkInnerArg κ (Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3)))) := by
  rw [tripleBounceModulusMinus_eq_arcosh hκ0 hκ, darkInnerArg]; congr 1; ring

/-! ### Analytical triple-bounce turning-point structure and smearing-out transition -/

/-- Exact rational identity governing the triple-bounce critical threshold
`4 Q(\kappa) - 3 P(\kappa)^2`: its sign in `0 < |\kappa| < \sqrt{3}` is controlled by the quartic
`\kappa^4 - 9\kappa^2 + 9`. -/
theorem four_mul_paramQ_sub_three_mul_paramP_sq {κ : ℝ} (hκ3 : κ ^ 2 ≠ 3) :
    4 * paramQ κ - 3 * paramP κ ^ 2 =
      9 * (κ ^ 2 + 3) ^ 2 * (κ ^ 4 - 9 * κ ^ 2 + 9) /
        ((κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9)) := by
  have hP2 : paramP κ ^ 2 = (κ ^ 2 + 3) ^ 2 * (κ ^ 4 + 3 * κ ^ 2 + 9) /
      ((κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9)) := by
    simp only [paramP_apply, div_pow, mul_pow,
      Real.sq_sqrt (kappa_quartic_add_pos κ).le, Real.sq_sqrt (kappa_quartic_sub_pos κ).le]
  have h1 : κ ^ 2 - 3 ≠ 0 := sub_ne_zero.mpr hκ3
  have h2 : κ ^ 4 - 3 * κ ^ 2 + 9 ≠ 0 := (kappa_quartic_sub_pos κ).ne'
  have h2' : κ ^ 2 * (κ ^ 2 - 3) + 9 ≠ 0 := by linarith [kappa_quartic_sub_pos κ]
  rw [hP2, paramQ_apply]; field_simp; ring

/-- Positive turning-point time `t_*(\kappa) = \mathrm{arccosh}(2\sqrt{Q(\kappa)/3}/(-P(\kappa))) /
\sqrt{k(\kappa)^2 - 3}` at which the inner dark collective coordinate `u_-(t)` attains its two
symmetric bounce minima in the triple-bounce regime `\kappa^4 - 9\kappa^2 + 9 > 0`. -/
def tripleBounceTurningTime (κ : ℝ) : ℝ :=
  Real.arcosh (2 * √(paramQ κ / 3) / (-paramP κ)) / √(waveNumberFromKappa κ ^ 2 - 3)

theorem tripleBounceTurningTime_def :
    tripleBounceTurningTime = fun κ : ℝ ↦
      Real.arcosh (2 * √(paramQ κ / 3) / (-paramP κ)) / √(waveNumberFromKappa κ ^ 2 - 3) := by rfl

@[simp]
theorem tripleBounceTurningTime_apply (κ : ℝ) :
    tripleBounceTurningTime κ =
      Real.arcosh (2 * √(paramQ κ / 3) / (-paramP κ)) / √(waveNumberFromKappa κ ^ 2 - 3) := by rfl

/-- Time-reversal symmetry `u_+(-t) = u_+(t)` of the outer dark collective coordinate. -/
theorem tripleBounceModulusPlus_neg (κ lam t : ℝ) :
    tripleBounceModulusPlus κ lam (-t) = tripleBounceModulusPlus κ lam t := by
  simp only [tripleBounceModulusPlus_apply, darkPolePlusPlus_apply, darkPoleMinusPlus_apply,
    mul_neg, Real.cosh_neg]

/-- Time-reversal symmetry `u_-(-t) = u_-(t)` of the inner dark collective coordinate. -/
theorem tripleBounceModulusMinus_neg (κ lam t : ℝ) :
    tripleBounceModulusMinus κ lam (-t) = tripleBounceModulusMinus κ lam t := by
  simp only [tripleBounceModulusMinus_apply, darkPolePlusMinus_apply, darkPoleMinusMinus_apply,
    mul_neg, Real.cosh_neg]

/-- Strict increase of the outer dark collective coordinate `u_+(t)` on `[0, \infty)` for
`0 < \kappa < \sqrt{3}` (single-bounce outer trajectory). -/
theorem tripleBounceModulusPlus_strictMonoOn {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) (lam : ℝ) :
    StrictMonoOn (tripleBounceModulusPlus κ lam) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨hκ_ne, _, hκ3, hP, _⟩ := dark_kappa_facts hκ0 hκ
  obtain ⟨hω, _⟩ := dark_disp_sqrt hκ0 hκ
  rw [tripleBounceModulusPlus_eq_arcosh hκ0 hκ, tripleBounceModulusPlus_eq_arcosh hκ0 hκ]
  set s₁ := t₁ * √(waveNumberFromKappa κ ^ 2 - 3)
  set s₂ := t₂ * √(waveNumberFromKappa κ ^ 2 - 3)
  have hs_lt : |s₁| < |s₂| := by
    rw [abs_of_nonneg (mul_nonneg ht₁ hω.le), abs_of_nonneg (mul_nonneg ht₂ hω.le)]
    exact mul_lt_mul_of_pos_right hlt hω
  have hC_lt : Real.cosh s₁ < Real.cosh s₂ := (cosh_lt_cosh_iff_abs_lt s₁ s₂).mpr hs_lt
  have hC₁ : 1 ≤ Real.cosh s₁ := Real.one_le_cosh s₁
  have hΔ₁ : 0 < 3 * paramP κ ^ 2 * Real.cosh s₁ ^ 2 - paramQ κ :=
    three_mul_paramP_sq_sub_paramQ_pos hκ_ne hκ3 s₁
  have hC_sq_lt : Real.cosh s₁ ^ 2 < Real.cosh s₂ ^ 2 := by nlinarith
  have hΔ_lt : 3 * paramP κ ^ 2 * Real.cosh s₁ ^ 2 - paramQ κ <
      3 * paramP κ ^ 2 * Real.cosh s₂ ^ 2 - paramQ κ := by
    nlinarith [sq_pos_of_ne_zero (by linarith : paramP κ ≠ 0)]
  have hsqrt_lt : √(3 * paramP κ ^ 2 * Real.cosh s₁ ^ 2 - paramQ κ) <
      √(3 * paramP κ ^ 2 * Real.cosh s₂ ^ 2 - paramQ κ) :=
    Real.sqrt_lt_sqrt hΔ₁.le hΔ_lt
  have ha₁ : 1 ≤ √(3 * paramP κ ^ 2 * Real.cosh s₁ ^ 2 - paramQ κ) -
      2 * paramP κ * Real.cosh s₁ := by
    nlinarith [Real.sqrt_nonneg (3 * paramP κ ^ 2 * Real.cosh s₁ ^ 2 - paramQ κ)]
  have ha_lt : √(3 * paramP κ ^ 2 * Real.cosh s₁ ^ 2 - paramQ κ) - 2 * paramP κ * Real.cosh s₁ <
      √(3 * paramP κ ^ 2 * Real.cosh s₂ ^ 2 - paramQ κ) - 2 * paramP κ * Real.cosh s₂ := by
    nlinarith
  exact (Real.arcosh_lt_arcosh_iff ha₁ (le_trans ha₁ ha_lt.le)).mpr ha_lt

/-- Unique global minimum `u_+(0) < u_+(t)` (`t \neq 0`) of the outer dark collective coordinate in
`0 < \kappa < \sqrt{3}` (single bounce at `t = 0`). -/
theorem tripleBounceModulusPlus_zero_lt {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) (lam : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    tripleBounceModulusPlus κ lam 0 < tripleBounceModulusPlus κ lam t := by
  have habs : tripleBounceModulusPlus κ lam |t| = tripleBounceModulusPlus κ lam t := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, tripleBounceModulusPlus_neg]
  rw [← habs]
  exact tripleBounceModulusPlus_strictMonoOn hκ0 hκ lam (le_refl 0) (abs_nonneg t)
    (abs_pos.mpr ht)

private lemma crit_sq_eq {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) :
    3 * paramP κ ^ 2 * (2 * √(paramQ κ / 3) / (-paramP κ)) ^ 2 = 4 * paramQ κ := by
  obtain ⟨_, _, _, hP, _⟩ := dark_kappa_facts hκ0 hκ
  have hP_ne : paramP κ ≠ 0 := by linarith
  have hQ_pos : 0 < paramQ κ := lt_of_lt_of_le (by norm_num) (three_le_paramQ κ)
  have hm : √(paramQ κ / 3) ^ 2 = paramQ κ / 3 := Real.sq_sqrt (by positivity)
  have hp : paramP κ ^ 2 * (2 * √(paramQ κ / 3) / (-paramP κ)) ^ 2 =
      4 * √(paramQ κ / 3) ^ 2 := by field_simp; ring
  rw [show 3 * paramP κ ^ 2 * (2 * √(paramQ κ / 3) / (-paramP κ)) ^ 2 =
    3 * (paramP κ ^ 2 * (2 * √(paramQ κ / 3) / (-paramP κ)) ^ 2) by ring, hp, hm]; ring

private lemma darkInnerArg_at_crit {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) :
    darkInnerArg κ (2 * √(paramQ κ / 3) / (-paramP κ)) = √(paramQ κ / 3) := by
  obtain ⟨_, _, _, hP, _⟩ := dark_kappa_facts hκ0 hκ
  have hP_ne : paramP κ ≠ 0 := by linarith
  have hQ_pos : 0 < paramQ κ := lt_of_lt_of_le (by norm_num) (three_le_paramQ κ)
  set m := √(paramQ κ / 3)
  have hm_sq : m ^ 2 = paramQ κ / 3 := Real.sq_sqrt (by positivity)
  rw [darkInnerArg]
  have hlin : -2 * paramP κ * (2 * m / (-paramP κ)) = 4 * m := by field_simp; ring
  have hrad : 3 * paramP κ ^ 2 * (2 * m / (-paramP κ)) ^ 2 - paramQ κ = (3 * m) ^ 2 := by
    dsimp only [m]; rw [crit_sq_eq hκ0 hκ]; change 4 * paramQ κ - paramQ κ = (3 * m) ^ 2
    nlinarith [hm_sq]
  rw [hlin, hrad, Real.sqrt_sq (by positivity)]; ring

private lemma darkInnerArg_gt_crit {κ C : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3) (hC : 1 ≤ C)
    (hne : C ≠ 2 * √(paramQ κ / 3) / (-paramP κ)) :
    √(paramQ κ / 3) < darkInnerArg κ C := by
  obtain ⟨hκ_ne, _, _, hP, hbase⟩ := dark_kappa_facts hκ0 hκ
  have hQ_gt : 3 < paramQ κ := lt_of_le_of_ne (three_le_paramQ κ) (paramQ_ne_three hκ_ne).symm
  set m := √(paramQ κ / 3)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have hm_sq : m ^ 2 = paramQ κ / 3 := Real.sq_sqrt (by positivity)
  have hm_lt_negP : m < -paramP κ := by nlinarith
  have hlhs_pos : 0 < -2 * paramP κ * C - m := by nlinarith
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hdisc : 0 < 3 * paramP κ ^ 2 * C ^ 2 - paramQ κ := by nlinarith [sq_nonneg (paramP κ)]
  have hlin_ne : paramP κ * C + 2 * m ≠ 0 := by
    intro h0; apply hne
    rw [eq_div_iff (by linarith : -paramP κ ≠ 0)]; linarith
  have hsq_gt : √(3 * paramP κ ^ 2 * C ^ 2 - paramQ κ) ^ 2 < (-2 * paramP κ * C - m) ^ 2 := by
    rw [Real.sq_sqrt hdisc.le]
    have hid : (-2 * paramP κ * C - m) ^ 2 - (3 * paramP κ ^ 2 * C ^ 2 - paramQ κ) =
        (paramP κ * C + 2 * m) ^ 2 := by linear_combination -3 * hm_sq
    nlinarith [sq_pos_of_ne_zero hlin_ne]
  have hlt := lt_of_pow_lt_pow_left₀ 2 hlhs_pos.le hsq_gt
  rw [darkInnerArg]; linarith

private lemma darkInnerArg_disc_pair {κ C₁ C₂ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hC₁ : 1 ≤ C₁) (hlt : C₁ < C₂) :
    let Δ₁ := 3 * paramP κ ^ 2 * C₁ ^ 2 - paramQ κ
    let Δ₂ := 3 * paramP κ ^ 2 * C₂ ^ 2 - paramQ κ
    0 < √Δ₁ ∧ 0 < √Δ₂ ∧ √Δ₁ ^ 2 = Δ₁ ∧ √Δ₂ ^ 2 = Δ₂ ∧
      (√Δ₂ - √Δ₁) * (√Δ₁ + √Δ₂) = 3 * paramP κ ^ 2 * (C₂ ^ 2 - C₁ ^ 2) := by
  intro Δ₁ Δ₂
  obtain ⟨_, _, _, _, hbase⟩ := dark_kappa_facts hκ0 hκ
  have hC₁2 : 1 ≤ C₁ ^ 2 := by nlinarith
  have hC_sq_lt : C₁ ^ 2 < C₂ ^ 2 := by nlinarith
  have hΔ₁ : 0 < Δ₁ := by dsimp only [Δ₁]; nlinarith [sq_nonneg (paramP κ)]
  have hΔ₂ : 0 < Δ₂ := by dsimp only [Δ₂]; nlinarith [sq_nonneg (paramP κ)]
  have hsq₁ : √Δ₁ ^ 2 = Δ₁ := Real.sq_sqrt hΔ₁.le
  have hsq₂ : √Δ₂ ^ 2 = Δ₂ := Real.sq_sqrt hΔ₂.le
  exact ⟨Real.sqrt_pos.mpr hΔ₁, Real.sqrt_pos.mpr hΔ₂, hsq₁, hsq₂, by
    linear_combination hsq₂ - hsq₁⟩

private lemma darkInnerArg_lt_of_ge_crit {κ C₁ C₂ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hC₁ : 1 ≤ C₁) (hcrit : 4 * paramQ κ ≤ 3 * paramP κ ^ 2 * C₁ ^ 2) (hlt : C₁ < C₂) :
    darkInnerArg κ C₁ < darkInnerArg κ C₂ := by
  obtain ⟨_, _, _, hP, _⟩ := dark_kappa_facts hκ0 hκ
  obtain ⟨hs₁, hs₂, hsq₁, hsq₂, hdiff_sq⟩ := darkInnerArg_disc_pair hκ0 hκ hC₁ hlt
  have hC_sq_lt : C₁ ^ 2 < C₂ ^ 2 := by nlinarith
  set Δ₁ := 3 * paramP κ ^ 2 * C₁ ^ 2 - paramQ κ
  set Δ₂ := 3 * paramP κ ^ 2 * C₂ ^ 2 - paramQ κ
  have hb₁ : -3 * paramP κ * C₁ ≤ 2 * √Δ₁ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc (-3 * paramP κ * C₁) ^ 2 = 9 * paramP κ ^ 2 * C₁ ^ 2 := by ring
      _ ≤ 4 * Δ₁ := by dsimp only [Δ₁]; linarith
      _ = (2 * √Δ₁) ^ 2 := by rw [mul_pow, hsq₁]; ring
  have hb₂ : -3 * paramP κ * C₂ < 2 * √Δ₂ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    calc (-3 * paramP κ * C₂) ^ 2 = 9 * paramP κ ^ 2 * C₂ ^ 2 := by ring
      _ < 4 * Δ₂ := by dsimp only [Δ₂]; nlinarith [sq_pos_of_ne_zero (by linarith : paramP κ ≠ 0)]
      _ = (2 * √Δ₂) ^ 2 := by rw [mul_pow, hsq₂]; ring
  have hprod : 3 * paramP κ ^ 2 * (C₂ ^ 2 - C₁ ^ 2) <
      (-2 * paramP κ) * (C₂ - C₁) * (√Δ₁ + √Δ₂) := by
    nlinarith [mul_pos (by linarith : 0 < -paramP κ) (by linarith : 0 < C₂ - C₁)]
  rw [darkInnerArg, darkInnerArg]; nlinarith

private lemma darkInnerArg_gt_of_le_crit {κ C₁ C₂ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hC₁ : 1 ≤ C₁) (hcrit : 3 * paramP κ ^ 2 * C₂ ^ 2 ≤ 4 * paramQ κ) (hlt : C₁ < C₂) :
    darkInnerArg κ C₂ < darkInnerArg κ C₁ := by
  obtain ⟨_, _, _, hP, _⟩ := dark_kappa_facts hκ0 hκ
  obtain ⟨hs₁, hs₂, hsq₁, hsq₂, hdiff_sq⟩ := darkInnerArg_disc_pair hκ0 hκ hC₁ hlt
  have hC_sq_lt : C₁ ^ 2 < C₂ ^ 2 := by nlinarith
  set Δ₁ := 3 * paramP κ ^ 2 * C₁ ^ 2 - paramQ κ
  set Δ₂ := 3 * paramP κ ^ 2 * C₂ ^ 2 - paramQ κ
  have hb₂ : 2 * √Δ₂ ≤ -3 * paramP κ * C₂ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by nlinarith) ?_
    calc (2 * √Δ₂) ^ 2 = 4 * Δ₂ := by rw [mul_pow, hsq₂]; ring
      _ ≤ 9 * paramP κ ^ 2 * C₂ ^ 2 := by dsimp only [Δ₂]; linarith
      _ = (-3 * paramP κ * C₂) ^ 2 := by ring
  have hb₁ : 2 * √Δ₁ < -3 * paramP κ * C₁ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by nlinarith) ?_
    calc (2 * √Δ₁) ^ 2 = 4 * Δ₁ := by rw [mul_pow, hsq₁]; ring
      _ < 9 * paramP κ ^ 2 * C₁ ^ 2 := by
        dsimp only [Δ₁]; nlinarith [sq_pos_of_ne_zero (by linarith : paramP κ ≠ 0)]
      _ = (-3 * paramP κ * C₁) ^ 2 := by ring
  have hprod : (-2 * paramP κ) * (C₂ - C₁) * (√Δ₁ + √Δ₂) <
      3 * paramP κ ^ 2 * (C₂ ^ 2 - C₁ ^ 2) := by
    nlinarith [mul_pos (by linarith : 0 < -paramP κ) (by linarith : 0 < C₂ - C₁)]
  have hsub_pos : (-2 * paramP κ) * (C₂ - C₁) < √Δ₂ - √Δ₁ := by nlinarith
  rw [darkInnerArg, darkInnerArg]; linarith

private lemma one_lt_crit_of_quartic_pos {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : 0 < κ ^ 4 - 9 * κ ^ 2 + 9) :
    1 < 2 * √(paramQ κ / 3) / (-paramP κ) := by
  obtain ⟨_, _, hκ3, hP, _⟩ := dark_kappa_facts hκ0 hκ
  have h4Q_gt : 3 * paramP κ ^ 2 < 4 * paramQ κ := by
    have hid := four_mul_paramQ_sub_three_mul_paramP_sq hκ3
    have hpos : 0 < 9 * (κ ^ 2 + 3) ^ 2 * (κ ^ 4 - 9 * κ ^ 2 + 9) /
        ((κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9)) :=
      div_pos (mul_pos (by positivity) hquart)
        (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hκ3)) (kappa_quartic_sub_pos κ))
    linarith
  have hQ_pos : 0 < paramQ κ := lt_of_lt_of_le (by norm_num) (three_le_paramQ κ)
  have hm_sq : √(paramQ κ / 3) ^ 2 = paramQ κ / 3 := Real.sq_sqrt (by positivity)
  have hsq_lt : (-paramP κ) ^ 2 < (2 * √(paramQ κ / 3)) ^ 2 := by rw [mul_pow, hm_sq]; linarith
  have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity : 0 ≤ 2 * √(paramQ κ / 3)) hsq_lt
  exact (lt_div_iff₀ (by linarith)).mpr (by linarith)

/-- Strict positivity `t_*(\kappa) > 0` of the symmetric turning-point time in the triple-bounce
regime `0 < \kappa < \sqrt{3}`, `\kappa^4 - 9\kappa^2 + 9 > 0`. -/
theorem tripleBounceTurningTime_pos {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : 0 < κ ^ 4 - 9 * κ ^ 2 + 9) :
    0 < tripleBounceTurningTime κ := by
  have hc := one_lt_crit_of_quartic_pos hκ0 hκ hquart
  rw [tripleBounceTurningTime_apply]
  exact div_pos ((Real.arcosh_pos_iff hc.le).mpr hc) (dark_disp_sqrt hκ0 hκ).1

private lemma cosh_turningTime_mul_disp {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : 0 < κ ^ 4 - 9 * κ ^ 2 + 9) :
    Real.cosh (tripleBounceTurningTime κ * √(waveNumberFromKappa κ ^ 2 - 3)) =
      2 * √(paramQ κ / 3) / (-paramP κ) := by
  rw [tripleBounceTurningTime_apply, div_mul_cancel₀ _ (dark_disp_sqrt hκ0 hκ).1.ne',
    Real.cosh_arcosh (one_lt_crit_of_quartic_pos hκ0 hκ hquart).le]

/-- Exact minimum value `u_-(\pm t_*(\kappa)) = \mathrm{arccosh}(\sqrt{Q(\kappa)/3})` at both
symmetric turning points in the triple-bounce regime. -/
theorem tripleBounceModulusMinus_at_turningTime {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : 0 < κ ^ 4 - 9 * κ ^ 2 + 9) (lam : ℝ) :
    tripleBounceModulusMinus κ lam (tripleBounceTurningTime κ) =
        Real.arcosh (√(paramQ κ / 3)) ∧
      tripleBounceModulusMinus κ lam (-tripleBounceTurningTime κ) =
        Real.arcosh (√(paramQ κ / 3)) := by
  have hval : tripleBounceModulusMinus κ lam (tripleBounceTurningTime κ) =
      Real.arcosh (√(paramQ κ / 3)) := by
    rw [tripleBounceModulusMinus_eq_darkInnerArg hκ0 hκ, cosh_turningTime_mul_disp hκ0 hκ hquart,
      darkInnerArg_at_crit hκ0 hκ]
  exact ⟨hval, by rw [tripleBounceModulusMinus_neg, hval]⟩

/-- Strict global optimality `u_-(t_*(\kappa)) < u_-(t)` for every `t \notin \{-t_*, t_*\}` in the
triple-bounce regime `0 < \kappa < \sqrt{3}`, `\kappa^4 - 9\kappa^2 + 9 > 0`. -/
theorem tripleBounceModulusMinus_strict_global_min {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : 0 < κ ^ 4 - 9 * κ ^ 2 + 9) (lam : ℝ) {t : ℝ}
    (htp : t ≠ tripleBounceTurningTime κ) (htm : t ≠ -tripleBounceTurningTime κ) :
    tripleBounceModulusMinus κ lam (tripleBounceTurningTime κ) <
      tripleBounceModulusMinus κ lam t := by
  obtain ⟨hω, _⟩ := dark_disp_sqrt hκ0 hκ
  have ht_pos := tripleBounceTurningTime_pos hκ0 hκ hquart
  rw [(tripleBounceModulusMinus_at_turningTime hκ0 hκ hquart lam).1,
    tripleBounceModulusMinus_eq_darkInnerArg hκ0 hκ]
  set Ct := Real.cosh (t * √(waveNumberFromKappa κ ^ 2 - 3))
  have hCt_ne : Ct ≠ 2 * √(paramQ κ / 3) / (-paramP κ) := by
    rw [← cosh_turningTime_mul_disp hκ0 hκ hquart]
    intro heq
    have habs : |t * √(waveNumberFromKappa κ ^ 2 - 3)| =
        |tripleBounceTurningTime κ * √(waveNumberFromKappa κ ^ 2 - 3)| := by
      dsimp only [Ct] at heq
      rw [← Real.arcosh_cosh_eq_abs, ← Real.arcosh_cosh_eq_abs, heq]
    rw [abs_mul, abs_mul, abs_of_pos hω, abs_of_pos ht_pos] at habs
    rcases abs_eq ht_pos.le |>.mp (mul_right_cancel₀ hω.ne' habs) with rfl | rfl <;> contradiction
  have hgt := darkInnerArg_gt_crit hκ0 hκ (Real.one_le_cosh _) hCt_ne
  have hm1 : 1 ≤ √(paramQ κ / 3) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [three_le_paramQ κ])
  exact (Real.arcosh_lt_arcosh_iff hm1 (le_trans hm1 hgt.le)).mpr hgt

/-- Genuine triple-bounce inequality `u_-(t_*(\kappa)) < u_-(0)` confirming that the central
collision time `t = 0` is strictly higher than the two symmetric bounce minima `\pm t_*(\kappa)`. -/
theorem tripleBounceModulusMinus_turningTime_lt_zero {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : 0 < κ ^ 4 - 9 * κ ^ 2 + 9) (lam : ℝ) :
    tripleBounceModulusMinus κ lam (tripleBounceTurningTime κ) <
      tripleBounceModulusMinus κ lam 0 := by
  have ht_pos := tripleBounceTurningTime_pos hκ0 hκ hquart
  exact tripleBounceModulusMinus_strict_global_min hκ0 hκ hquart lam ht_pos.ne (by linarith)

/-- Strict decrease of `u_-(t)` on `[0, t_*(\kappa)]` from its central local-maximum bounce at
`t = 0` down to the turning-point minimum at `t_*(\kappa)`. -/
theorem tripleBounceModulusMinus_strictAntiOn_Icc {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : 0 < κ ^ 4 - 9 * κ ^ 2 + 9) (lam : ℝ) :
    StrictAntiOn (tripleBounceModulusMinus κ lam) (Icc 0 (tripleBounceTurningTime κ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨hω, _⟩ := dark_disp_sqrt hκ0 hκ
  obtain ⟨hκ_ne, hκ_abs, _, _, _⟩ := dark_kappa_facts hκ0 hκ
  set s₁ := t₁ * √(waveNumberFromKappa κ ^ 2 - 3)
  set s₂ := t₂ * √(waveNumberFromKappa κ ^ 2 - 3)
  set sStar := tripleBounceTurningTime κ * √(waveNumberFromKappa κ ^ 2 - 3)
  have hC₁_lt_C₂ : Real.cosh s₁ < Real.cosh s₂ := by
    rw [cosh_lt_cosh_iff_abs_lt, abs_of_nonneg (mul_nonneg ht₁.1 hω.le),
      abs_of_nonneg (mul_nonneg ht₂.1 hω.le)]
    exact mul_lt_mul_of_pos_right hlt hω
  have hC₂_le : Real.cosh s₂ ≤ 2 * √(paramQ κ / 3) / (-paramP κ) := by
    rw [← cosh_turningTime_mul_disp hκ0 hκ hquart]
    rcases eq_or_lt_of_le ht₂.2 with rfl | hlt_star
    · exact le_refl _
    · refine (cosh_lt_cosh_iff_abs_lt s₂ sStar).mpr ?_ |>.le
      rw [abs_of_nonneg (mul_nonneg ht₂.1 hω.le),
        abs_of_nonneg (mul_nonneg (le_trans ht₂.1 ht₂.2) hω.le)]
      exact mul_lt_mul_of_pos_right hlt_star hω
  have hcrit : 3 * paramP κ ^ 2 * Real.cosh s₂ ^ 2 ≤ 4 * paramQ κ := by
    have h1 := pow_le_pow_left₀ (by positivity) hC₂_le 2
    nlinarith [sq_nonneg (paramP κ), crit_sq_eq hκ0 hκ]
  have hgt := darkInnerArg_gt_of_le_crit hκ0 hκ (Real.one_le_cosh s₁) hcrit hC₁_lt_C₂
  have hd₂ : 1 ≤ darkInnerArg κ (Real.cosh s₂) :=
    (darkInnerArg_gt_one hκ_ne hκ_abs (Real.one_le_cosh s₂)).le
  rw [tripleBounceModulusMinus_eq_darkInnerArg hκ0 hκ,
    tripleBounceModulusMinus_eq_darkInnerArg hκ0 hκ]
  exact (Real.arcosh_lt_arcosh_iff hd₂ (le_trans hd₂ hgt.le)).mpr hgt

/-- Strict increase of `u_-(t)` on `[t_*(\kappa), \infty)` after the third bounce. -/
theorem tripleBounceModulusMinus_strictMonoOn_Ici {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : 0 < κ ^ 4 - 9 * κ ^ 2 + 9) (lam : ℝ) :
    StrictMonoOn (tripleBounceModulusMinus κ lam) (Ici (tripleBounceTurningTime κ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨hω, _⟩ := dark_disp_sqrt hκ0 hκ
  obtain ⟨hκ_ne, hκ_abs, _, hP, _⟩ := dark_kappa_facts hκ0 hκ
  have ht_pos := tripleBounceTurningTime_pos hκ0 hκ hquart
  have hQ_pos : 0 < paramQ κ := lt_of_lt_of_le (by norm_num) (three_le_paramQ κ)
  set s₁ := t₁ * √(waveNumberFromKappa κ ^ 2 - 3)
  set s₂ := t₂ * √(waveNumberFromKappa κ ^ 2 - 3)
  set sStar := tripleBounceTurningTime κ * √(waveNumberFromKappa κ ^ 2 - 3)
  have ht₁_pos : 0 ≤ t₁ := le_trans ht_pos.le ht₁
  have hC₁_lt_C₂ : Real.cosh s₁ < Real.cosh s₂ := by
    rw [cosh_lt_cosh_iff_abs_lt, abs_of_nonneg (mul_nonneg ht₁_pos hω.le),
      abs_of_nonneg (mul_nonneg (le_trans ht₁_pos hlt.le) hω.le)]
    exact mul_lt_mul_of_pos_right hlt hω
  have hC₁_ge : 2 * √(paramQ κ / 3) / (-paramP κ) ≤ Real.cosh s₁ := by
    rw [← cosh_turningTime_mul_disp hκ0 hκ hquart]
    rcases eq_or_lt_of_le ht₁ with rfl | hgt_star
    · exact le_refl _
    · refine (cosh_lt_cosh_iff_abs_lt sStar s₁).mpr ?_ |>.le
      rw [abs_of_nonneg (mul_nonneg ht_pos.le hω.le), abs_of_nonneg (mul_nonneg ht₁_pos hω.le)]
      exact mul_lt_mul_of_pos_right hgt_star hω
  have hcrit : 4 * paramQ κ ≤ 3 * paramP κ ^ 2 * Real.cosh s₁ ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) hC₁_ge 2
    nlinarith [sq_nonneg (paramP κ), crit_sq_eq hκ0 hκ]
  have hlt_arg := darkInnerArg_lt_of_ge_crit hκ0 hκ (Real.one_le_cosh s₁) hcrit hC₁_lt_C₂
  have hd₁ : 1 ≤ darkInnerArg κ (Real.cosh s₁) :=
    (darkInnerArg_gt_one hκ_ne hκ_abs (Real.one_le_cosh s₁)).le
  rw [tripleBounceModulusMinus_eq_darkInnerArg hκ0 hκ,
    tripleBounceModulusMinus_eq_darkInnerArg hκ0 hκ]
  exact (Real.arcosh_lt_arcosh_iff hd₁ (le_trans hd₁ hlt_arg.le)).mpr hlt_arg

/-- Smearing-out phase transition (`\kappa^4 - 9\kappa^2 + 9 \le 0` in `0 < \kappa < \sqrt{3}`):
the two off-center turning points merge into `t = 0` and `u_-(t)` becomes strictly increasing on
`[0, \infty)`. -/
theorem tripleBounceModulusMinus_smeared_strictMonoOn {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : κ ^ 4 - 9 * κ ^ 2 + 9 ≤ 0) (lam : ℝ) :
    StrictMonoOn (tripleBounceModulusMinus κ lam) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨hω, _⟩ := dark_disp_sqrt hκ0 hκ
  obtain ⟨hκ_ne, hκ_abs, hκ3, _, _⟩ := dark_kappa_facts hκ0 hκ
  have h4Q_le : 4 * paramQ κ ≤ 3 * paramP κ ^ 2 := by
    have hid := four_mul_paramQ_sub_three_mul_paramP_sq hκ3
    have hnonpos : 9 * (κ ^ 2 + 3) ^ 2 * (κ ^ 4 - 9 * κ ^ 2 + 9) /
        ((κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hquart)
        (mul_nonneg (sq_nonneg _) (kappa_quartic_sub_pos κ).le)
    linarith
  set s₁ := t₁ * √(waveNumberFromKappa κ ^ 2 - 3)
  set s₂ := t₂ * √(waveNumberFromKappa κ ^ 2 - 3)
  have hC₁_lt_C₂ : Real.cosh s₁ < Real.cosh s₂ := by
    rw [cosh_lt_cosh_iff_abs_lt, abs_of_nonneg (mul_nonneg ht₁ hω.le),
      abs_of_nonneg (mul_nonneg ht₂ hω.le)]
    exact mul_lt_mul_of_pos_right hlt hω
  have hC₁2 : 1 ≤ Real.cosh s₁ ^ 2 := by nlinarith [Real.one_le_cosh s₁]
  have hcrit : 4 * paramQ κ ≤ 3 * paramP κ ^ 2 * Real.cosh s₁ ^ 2 := by
    nlinarith [sq_nonneg (paramP κ)]
  have hlt_arg := darkInnerArg_lt_of_ge_crit hκ0 hκ (Real.one_le_cosh s₁) hcrit hC₁_lt_C₂
  have hd₁ : 1 ≤ darkInnerArg κ (Real.cosh s₁) :=
    (darkInnerArg_gt_one hκ_ne hκ_abs (Real.one_le_cosh s₁)).le
  rw [tripleBounceModulusMinus_eq_darkInnerArg hκ0 hκ,
    tripleBounceModulusMinus_eq_darkInnerArg hκ0 hκ]
  exact (Real.arcosh_lt_arcosh_iff hd₁ (le_trans hd₁ hlt_arg.le)).mpr hlt_arg

/-- Unique global minimum `u_-(0) < u_-(t)` (`t \neq 0`) when `\kappa^4 - 9\kappa^2 + 9 \le 0` in
`0 < \kappa < \sqrt{3}` (triple bouncing smears out into a single minimum at `t = 0`). -/
theorem tripleBounceModulusMinus_smeared_zero_lt {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < √3)
    (hquart : κ ^ 4 - 9 * κ ^ 2 + 9 ≤ 0) (lam : ℝ) {t : ℝ} (ht : t ≠ 0) :
    tripleBounceModulusMinus κ lam 0 < tripleBounceModulusMinus κ lam t := by
  have habs : tripleBounceModulusMinus κ lam |t| = tripleBounceModulusMinus κ lam t := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, tripleBounceModulusMinus_neg]
  rw [← habs]
  exact tripleBounceModulusMinus_smeared_strictMonoOn hκ0 hκ hquart lam (le_refl 0) (abs_nonneg t)
    (abs_pos.mpr ht)

/-- Concrete parameter witness `\kappa = 1/2` (plotted in Figure 4b of `arXiv:2208.03199v1`) lying
strictly inside the genuine triple-bounce regime. -/
theorem tripleBounce_regime_half :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < √3 ∧ 0 < (1 / 2 : ℝ) ^ 4 - 9 * (1 / 2 : ℝ) ^ 2 + 9 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  have hsq : (1 / 2 : ℝ) ^ 2 < √3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 3) hsq

/-- Concrete parameter witness `\kappa = 3/2 \in (0, \sqrt{3})` lying strictly inside the
smeared-out single-minimum regime `\kappa^4 - 9\kappa^2 + 9 < 0`. -/
theorem tripleBounce_smeared_regime_three_halves :
    (0 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < √3 ∧ (3 / 2 : ℝ) ^ 4 - 9 * (3 / 2 : ℝ) ^ 2 + 9 < 0 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  have hsq : (3 / 2 : ℝ) ^ 2 < √3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 3) hsq

/-! ### Section 3.7: Asymptotic spatial displacements and time-delays -/

/-- Logarithmic asymptotic `\mathrm{arccosh}(x) - \ln(2x) \to 0` as `x \to +\infty`. -/
theorem tendsto_arcosh_sub_log_two_mul :
    Tendsto (fun x : ℝ ↦ Real.arcosh x - Real.log (2 * x)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hinner : Tendsto (fun x : ℝ ↦ (1 + √(1 - x⁻¹ ^ 2)) / 2) atTop (𝓝 1) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x⁻¹ ^ 2) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hsqrt : Tendsto (fun x : ℝ ↦ √(1 - x⁻¹ ^ 2)) atTop (𝓝 (√(1 - 0))) := hsub.sqrt
    have hadd : Tendsto (fun x : ℝ ↦ 1 + √(1 - x⁻¹ ^ 2)) atTop (𝓝 (1 + √(1 - 0))) :=
      tendsto_const_nhds.add hsqrt
    simpa using hadd.div_const 2
  have hlog : Tendsto (fun x : ℝ ↦ Real.log ((1 + √(1 - x⁻¹ ^ 2)) / 2)) atTop (𝓝 0) := by
    have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
    simpa [Function.comp_def, Real.log_one] using h0
  refine hlog.congr' ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
  have hx1 : 1 ≤ x := hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hx_ne : x ≠ 0 := hx_pos.ne'
  rw [Real.arcosh_def]
  have hnum_pos : 0 < x + √(x ^ 2 - 1) := Real.add_sqrt_sq_sub_one_pos hx1
  rw [← Real.log_div hnum_pos.ne' (by positivity)]
  congr 1
  have hsqrt_div : √(x ^ 2 - 1) / x = √(1 - x⁻¹ ^ 2) := by
    have h0 : 0 ≤ x ^ 2 - 1 := by nlinarith
    have hdiv : √(x ^ 2 - 1) / √(x ^ 2) = √((x ^ 2 - 1) / x ^ 2) := (Real.sqrt_div h0 (x ^ 2)).symm
    rw [Real.sqrt_sq hx_pos.le] at hdiv
    rw [hdiv]; congr 1; field_simp
  calc
    (1 + √(1 - x⁻¹ ^ 2)) / 2 = (1 + √(x ^ 2 - 1) / x) / 2 := by rw [hsqrt_div]
    _ = (x + √(x ^ 2 - 1)) / (2 * x) := by field_simp

private lemma tendsto_arcosh_mul_cosh_sub_atTop {P ω : ℝ} (hP : 0 < P) (hω : 0 < ω) :
    Tendsto (fun t : ℝ ↦ Real.arcosh (P * Real.cosh (ω * t)) - (Real.log P + ω * t))
      atTop (𝓝 0) := by
  have hωt : Tendsto (fun t : ℝ ↦ ω * t) atTop atTop := Tendsto.const_mul_atTop hω tendsto_id
  have hcosh : Tendsto Real.cosh atTop atTop := by
    have he2 : Tendsto (fun u : ℝ ↦ Real.exp u / 2) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono (fun u ↦ ?_) he2
    rw [Real.cosh_eq]; have hpos := Real.exp_pos (-u); linarith
  have hPcosh : Tendsto (fun t : ℝ ↦ P * Real.cosh (ω * t)) atTop atTop :=
    Tendsto.const_mul_atTop hP (hcosh.comp hωt)
  have h1 := tendsto_arcosh_sub_log_two_mul.comp hPcosh
  have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 + Real.exp (-2 * ω * t))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * ω * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(2 * ω * t)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * ω * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa [neg_mul, mul_assoc] using h0
    have h1add : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-2 * ω * t)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp
    have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1add
    simpa [Function.comp_def, Real.log_one] using h0
  have hsum : Tendsto (fun t : ℝ ↦
      (Real.arcosh (P * Real.cosh (ω * t)) - Real.log (2 * (P * Real.cosh (ω * t)))) +
        Real.log (1 + Real.exp (-2 * ω * t))) atTop (𝓝 0) := by simpa using h1.add h2
  refine hsum.congr (fun t ↦ ?_)
  have hcosh_id : 2 * (P * Real.cosh (ω * t)) =
      P * Real.exp (ω * t) * (1 + Real.exp (-2 * ω * t)) := by
    rw [Real.cosh_eq, show -2 * ω * t = -(ω * t) + -(ω * t) by ring, Real.exp_add]
    have hinv : Real.exp (-(ω * t)) * Real.exp (ω * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -P * Real.exp (-(ω * t)) * hinv
  have hpos1 : 0 < P * Real.exp (ω * t) := mul_pos hP (Real.exp_pos _)
  have hpos2 : 0 < 1 + Real.exp (-2 * ω * t) := by positivity
  rw [hcosh_id, Real.log_mul hpos1.ne' hpos2.ne', Real.log_mul hP.ne' (Real.exp_pos _).ne',
    Real.log_exp]; ring

private lemma tendsto_arcosh_mul_cosh_sub_atBot {P ω : ℝ} (hP : 0 < P) (hω : 0 < ω) :
    Tendsto (fun t : ℝ ↦ Real.arcosh (P * Real.cosh (ω * t)) - (Real.log P - ω * t))
      atBot (𝓝 0) := by
  refine ((tendsto_arcosh_mul_cosh_sub_atTop hP hω).comp tendsto_neg_atBot_atTop).congr (fun t ↦ ?_)
  simp only [Function.comp_apply, mul_neg, Real.cosh_neg]; ring

private lemma paramBeta_one_eq_log_paramP {κ : ℝ} (hκ : √3 < κ) :
    paramBeta κ 1 = Real.log (paramP κ) := by
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ
  have hP : 1 < paramP κ := one_lt_paramP_of_sqrt_three_lt_abs (by rwa [abs_of_pos hκ_pos])
  rw [paramBeta_apply, one_pow, div_one, Real.log_pow]; push_cast; ring

private lemma bright_kinematic_helpers {κ : ℝ} (hκ : √3 < κ) :
    0 < waveNumberFromKappa κ ∧
      2 * κ / (κ ^ 2 + 3) = (waveNumberFromKappa κ)⁻¹ ∧
      0 < (κ ^ 2 - 3) / (2 * κ) ∧
      √(waveNumberFromKappa κ ^ 2 - 3) = (κ ^ 2 - 3) / (2 * κ) := by
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  have hsq : 3 < κ ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs κ, abs_of_pos hκ_pos,
      Real.sqrt_nonneg 3]
  have hk_pos : 0 < waveNumberFromKappa κ := by rw [waveNumberFromKappa_apply]; positivity
  have hk_inv : 2 * κ / (κ ^ 2 + 3) = (waveNumberFromKappa κ)⁻¹ := by
    have hd : κ ^ 2 + 3 ≠ 0 := by positivity
    have hk_ne : 3 / (2 * κ) + κ / 2 ≠ 0 := by
      rw [← waveNumberFromKappa_apply]; exact hk_pos.ne'
    rw [waveNumberFromKappa_apply]; field_simp; ring
  have hω_pos : 0 < (κ ^ 2 - 3) / (2 * κ) := div_pos (by linarith) (by positivity)
  have hsqrt : √(waveNumberFromKappa κ ^ 2 - 3) = (κ ^ 2 - 3) / (2 * κ) := by
    rw [sqrt_waveNumberFromKappa_sq_sub_three hκ_ne, abs_of_pos (by linarith), abs_of_pos hκ_pos]
  exact ⟨hk_pos, hk_inv, hω_pos, hsqrt⟩

/-- Future asymptotic trajectory `x_+(t) - \frac{\sqrt{k^2 - 3}}{k} t \to 0` as `t \to +\infty`
for `\kappa > \sqrt{3}` and `\lambda = 1`. -/
theorem tendsto_brightTwoSolitonPolePlus_atTop {κ : ℝ} (hκ : √3 < κ) :
    Tendsto (fun t : ℝ ↦ brightTwoSolitonPolePlus κ 1 t -
        √(waveNumberFromKappa κ ^ 2 - 3) / waveNumberFromKappa κ * t) atTop (𝓝 0) := by
  obtain ⟨hk_pos, hk_inv, hω_pos, hsqrt⟩ := bright_kinematic_helpers hκ
  have hk_ne : waveNumberFromKappa κ ≠ 0 := hk_pos.ne'
  have hP := one_lt_paramP_of_sqrt_three_lt_abs (by rwa [abs_of_pos (lt_trans (by positivity) hκ)])
  have hbase := (tendsto_arcosh_mul_cosh_sub_atTop (lt_trans zero_lt_one hP) hω_pos).const_mul
    (waveNumberFromKappa κ)⁻¹
  rw [mul_zero] at hbase
  refine hbase.congr (fun t ↦ ?_)
  rw [brightTwoSolitonPolePlus_apply, hk_inv, paramBeta_one_eq_log_paramP hκ, hsqrt]
  field_simp; ring

/-- Past asymptotic trajectory `x_+(t) - (-\frac{\sqrt{k^2 - 3}}{k} t) \to 0` as `t \to -\infty`
for `\kappa > \sqrt{3}` and `\lambda = 1`. -/
theorem tendsto_brightTwoSolitonPolePlus_atBot {κ : ℝ} (hκ : √3 < κ) :
    Tendsto (fun t : ℝ ↦ brightTwoSolitonPolePlus κ 1 t -
        (-(√(waveNumberFromKappa κ ^ 2 - 3) / waveNumberFromKappa κ) * t)) atBot (𝓝 0) := by
  obtain ⟨hk_pos, hk_inv, hω_pos, hsqrt⟩ := bright_kinematic_helpers hκ
  have hk_ne : waveNumberFromKappa κ ≠ 0 := hk_pos.ne'
  have hP := one_lt_paramP_of_sqrt_three_lt_abs (by rwa [abs_of_pos (lt_trans (by positivity) hκ)])
  have hbase := (tendsto_arcosh_mul_cosh_sub_atBot (lt_trans zero_lt_one hP) hω_pos).const_mul
    (waveNumberFromKappa κ)⁻¹
  rw [mul_zero] at hbase
  refine hbase.congr (fun t ↦ ?_)
  rw [brightTwoSolitonPolePlus_apply, hk_inv, paramBeta_one_eq_log_paramP hκ, hsqrt]
  field_simp; ring

/-- Future asymptotic trajectory `x_-(t) - (-\frac{\sqrt{k^2 - 3}}{k} t - \frac{2}{k}\beta) \to 0`
as `t \to +\infty` for `\kappa > \sqrt{3}` and `\lambda = 1`. -/
theorem tendsto_brightTwoSolitonPoleMinus_atTop {κ : ℝ} (hκ : √3 < κ) :
    Tendsto (fun t : ℝ ↦ brightTwoSolitonPoleMinus κ 1 t -
        (-(√(waveNumberFromKappa κ ^ 2 - 3) / waveNumberFromKappa κ) * t -
          (2 / waveNumberFromKappa κ) * paramBeta κ 1)) atTop (𝓝 0) := by
  obtain ⟨hk_pos, hk_inv, hω_pos, hsqrt⟩ := bright_kinematic_helpers hκ
  have hk_ne : waveNumberFromKappa κ ≠ 0 := hk_pos.ne'
  have hP := one_lt_paramP_of_sqrt_three_lt_abs (by rwa [abs_of_pos (lt_trans (by positivity) hκ)])
  have hbase := (tendsto_arcosh_mul_cosh_sub_atTop (lt_trans zero_lt_one hP) hω_pos).const_mul
    (-(waveNumberFromKappa κ)⁻¹)
  rw [mul_zero] at hbase
  refine hbase.congr (fun t ↦ ?_)
  rw [brightTwoSolitonPoleMinus_apply, hk_inv, paramBeta_one_eq_log_paramP hκ, hsqrt]; field_simp
  ring

/-- Past asymptotic trajectory `x_-(t) - (\frac{\sqrt{k^2 - 3}}{k} t - \frac{2}{k}\beta) \to 0`
as `t \to -\infty` for `\kappa > \sqrt{3}` and `\lambda = 1`. -/
theorem tendsto_brightTwoSolitonPoleMinus_atBot {κ : ℝ} (hκ : √3 < κ) :
    Tendsto (fun t : ℝ ↦ brightTwoSolitonPoleMinus κ 1 t -
        (√(waveNumberFromKappa κ ^ 2 - 3) / waveNumberFromKappa κ * t -
          (2 / waveNumberFromKappa κ) * paramBeta κ 1)) atBot (𝓝 0) := by
  obtain ⟨hk_pos, hk_inv, hω_pos, hsqrt⟩ := bright_kinematic_helpers hκ
  have hk_ne : waveNumberFromKappa κ ≠ 0 := hk_pos.ne'
  have hP := one_lt_paramP_of_sqrt_three_lt_abs (by rwa [abs_of_pos (lt_trans (by positivity) hκ)])
  have hbase := (tendsto_arcosh_mul_cosh_sub_atBot (lt_trans zero_lt_one hP) hω_pos).const_mul
    (-(waveNumberFromKappa κ)⁻¹)
  rw [mul_zero] at hbase
  refine hbase.congr (fun t ↦ ?_)
  rw [brightTwoSolitonPoleMinus_apply, hk_inv, paramBeta_one_eq_log_paramP hκ, hsqrt]; field_simp
  ring

/-- Asymptotic past matching `x_0(t) - x_+(t) \to 0` as `t \to -\infty` between a free bright
one-peakon through the origin and the upper two-peakon branch (`\lambda = 1`). -/
theorem tendsto_brightOnePeakon_sub_polePlus_atBot {κ : ℝ} (hκ : √3 < κ) :
    Tendsto (fun t : ℝ ↦
        brightOnePeakonPole 0 (waveNumberFromKappa κ) t - brightTwoSolitonPolePlus κ 1 t)
      atBot (𝓝 0) := by
  have h := (tendsto_brightTwoSolitonPolePlus_atBot hκ).neg
  rw [neg_zero] at h
  refine h.congr (fun t ↦ ?_); rw [brightOnePeakonPole_apply]; ring

/-- Asymptotic future matching `x_0(t) - (x_-(t) + \Delta x) \to 0` as `t \to +\infty` extracting
the spatial displacement `\Delta x = \frac{2}{k}\beta` (`\lambda = 1`). -/
theorem tendsto_brightOnePeakon_sub_poleMinus_atTop {κ : ℝ} (hκ : √3 < κ) :
    Tendsto (fun t : ℝ ↦
        brightOnePeakonPole 0 (waveNumberFromKappa κ) t -
          (brightTwoSolitonPoleMinus κ 1 t + spatialDisplacement κ 1)) atTop (𝓝 0) := by
  have h := (tendsto_brightTwoSolitonPoleMinus_atTop hκ).neg
  rw [neg_zero] at h
  refine h.congr (fun t ↦ ?_); rw [brightOnePeakonPole_apply, spatialDisplacement_apply]; ring

/-- Kinematic velocity relation `v \Delta t = \Delta x` connecting time-delay and spatial
displacement outside the breather locus `\kappa \notin \{0, \sqrt{3}, -\sqrt{3}\}`. -/
theorem velocity_mul_timeDelay_eq_spatialDisplacement {κ : ℝ} (hκ0 : κ ≠ 0) (hκp : κ ≠ √3)
    (hκm : κ ≠ -√3) (lam : ℝ) :
    (√(waveNumberFromKappa κ ^ 2 - 3) / waveNumberFromKappa κ) * timeDelay κ lam =
      spatialDisplacement κ lam := by
  have habs := sqrt_three_lt_abs_waveNumberFromKappa hκ0 hκp hκm
  have hsq : 3 < waveNumberFromKappa κ ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs (waveNumberFromKappa κ),
      Real.sqrt_nonneg 3]
  have hsqrt_ne : √(waveNumberFromKappa κ ^ 2 - 3) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hk_ne : waveNumberFromKappa κ ≠ 0 := by intro h0; rw [h0] at hsq; norm_num at hsq
  rw [timeDelay_apply, spatialDisplacement_apply]; field_simp

/-- Moduli-space extraction `\frac{2}{k} u_2(t) - (u_1^+(t) - u_1^-(t)) \to \Delta x` as
`t \to +\infty` for `\kappa > \sqrt{3}` (`\lambda = 1`). -/
theorem tendsto_moduli_spatialDisplacement_atTop {κ : ℝ} (hκ : √3 < κ) :
    Tendsto (fun t : ℝ ↦
        (2 / waveNumberFromKappa κ) * exactModulus κ t -
          (onePeakonModulusPlus (waveNumberFromKappa κ) t -
            onePeakonModulusMinus (waveNumberFromKappa κ) t))
      atTop (𝓝 (spatialDisplacement κ 1)) := by
  obtain ⟨hk_pos, _, hω_pos, hsqrt⟩ := bright_kinematic_helpers hκ
  have hk_ne : waveNumberFromKappa κ ≠ 0 := hk_pos.ne'
  have hκ_ne : κ ≠ 0 := (lt_trans (by positivity) hκ).ne'
  have hP := one_lt_paramP_of_sqrt_three_lt_abs (by rwa [abs_of_pos (lt_trans (by positivity) hκ)])
  have hshift := ((tendsto_arcosh_mul_cosh_sub_atTop (lt_trans zero_lt_one hP) hω_pos).const_mul
    (2 / waveNumberFromKappa κ)).add_const (spatialDisplacement κ 1)
  rw [mul_zero, zero_add] at hshift
  refine hshift.congr (fun t ↦ ?_)
  have hfreq : (3 / (2 * κ) - κ / 2) * t = -((κ ^ 2 - 3) / (2 * κ) * t) := by field_simp; ring
  rw [exactModulus_apply, hfreq, Real.cosh_neg, onePeakonModulusPlus_apply,
    onePeakonModulusMinus_apply, spatialDisplacement_apply, paramBeta_one_eq_log_paramP hκ, hsqrt]
  field_simp; ring

/-- Moduli-space extraction `\frac{2}{k} u_2(t) + (u_1^+(t) - u_1^-(t)) \to \Delta x` as
`t \to -\infty` for `\kappa > \sqrt{3}` (`\lambda = 1`). -/
theorem tendsto_moduli_spatialDisplacement_atBot {κ : ℝ} (hκ : √3 < κ) :
    Tendsto (fun t : ℝ ↦
        (2 / waveNumberFromKappa κ) * exactModulus κ t +
          (onePeakonModulusPlus (waveNumberFromKappa κ) t -
            onePeakonModulusMinus (waveNumberFromKappa κ) t))
      atBot (𝓝 (spatialDisplacement κ 1)) := by
  obtain ⟨hk_pos, _, hω_pos, hsqrt⟩ := bright_kinematic_helpers hκ
  have hk_ne : waveNumberFromKappa κ ≠ 0 := hk_pos.ne'
  have hκ_ne : κ ≠ 0 := (lt_trans (by positivity) hκ).ne'
  have hP := one_lt_paramP_of_sqrt_three_lt_abs (by rwa [abs_of_pos (lt_trans (by positivity) hκ)])
  have hshift := ((tendsto_arcosh_mul_cosh_sub_atBot (lt_trans zero_lt_one hP) hω_pos).const_mul
    (2 / waveNumberFromKappa κ)).add_const (spatialDisplacement κ 1)
  rw [mul_zero, zero_add] at hshift
  refine hshift.congr (fun t ↦ ?_)
  have hfreq : (3 / (2 * κ) - κ / 2) * t = -((κ ^ 2 - 3) / (2 * κ) * t) := by field_simp; ring
  rw [exactModulus_apply, hfreq, Real.cosh_neg, onePeakonModulusPlus_apply,
    onePeakonModulusMinus_apply, spatialDisplacement_apply, paramBeta_one_eq_log_paramP hκ, hsqrt]
  field_simp; ring

end Papers.arxiv_2208_03199
