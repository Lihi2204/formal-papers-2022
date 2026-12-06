module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Papers.arxiv_2206_09510.PantographSeries

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Global Analytic Continuation of Mirror Pantograph Solutions

Formalization of the local complex seed and doubling analytic continuation underlying Theorem 2
(l. 480) from Section 5 of Sergiy Koshkin and Ivan Rocha, *Caustics of light rays and Euler's
angle of inclination* (`arXiv:2206.09510v1`), under standard Lean axioms.

Starting from the local holomorphic seed `localMirrorSeedC m a₀` on `Metric.ball 0 2` built out of
`PaperLib.Complex.sinc z * z ^ m` and `auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 z`, repeated
application of the doubling operator Eq. (26) (`mirrorDoublingStep`) yields coherent holomorphic
extensions `mirrorIteratedC m a₀ n` on `Metric.ball 0 (2 ^ (n + 1) * (π / 4))`, gluing to an
entire function `globalMirrorPantographC m a₀` on `ℂ` that agrees with `localMirrorSeedC m a₀` on
the disk `Metric.ball 0 2`. Its real restriction `globalMirrorPantograph m a₀` is globally
real-analytic on `ℝ` and solves the mirror pantograph equation globally (see `README.md`,
`## Formalization Notes`, regarding the Eq. (20) vs. Eq. (19) cross-reference in `main.tex`
l. 480).

## Main declarations

- **Mirror ratio & local complex seed**:
  `Papers.arxiv_2206_09510.mirrorRatio`, `Papers.arxiv_2206_09510.mirrorRatio_eq`,
  `Papers.arxiv_2206_09510.mirrorRatio_pos`, `Papers.arxiv_2206_09510.mirrorRatio_strictAnti`,
  `Papers.arxiv_2206_09510.mirrorRatio_inj`, `Papers.arxiv_2206_09510.localMirrorSeedC`,
  `Papers.arxiv_2206_09510.localMirrorSeedC_eq_sin_mul_aux`,
  `Papers.arxiv_2206_09510.analyticOnNhd_localMirrorSeedC_two`,
  `Papers.arxiv_2206_09510.analyticOnNhd_localMirrorSeedC`,
  `Papers.arxiv_2206_09510.isComplexMirrorPantograph_localMirrorSeedC`.
- **Analytic continuation by doubling**:
  `Papers.arxiv_2206_09510.mirrorDoublingStep`, `Papers.arxiv_2206_09510.mirrorIteratedC`,
  `Papers.arxiv_2206_09510.analyticOnNhd_mirrorIteratedC`,
  `Papers.arxiv_2206_09510.isComplexMirrorPantograph_mirrorIteratedC`,
  `Papers.arxiv_2206_09510.mirrorIteratedC_succ_eqOn`,
  `Papers.arxiv_2206_09510.mirrorIteratedC_eq_of_le`,
  `Papers.arxiv_2206_09510.globalMirrorPantographC`,
  `Papers.arxiv_2206_09510.globalMirrorPantographC_eq_mirrorIteratedC`,
  `Papers.arxiv_2206_09510.globalMirrorPantographC_eq_localMirrorSeedC`,
  `Papers.arxiv_2206_09510.globalMirrorPantographC_eq_localMirrorSeedC_two`,
  `Papers.arxiv_2206_09510.analyticOnNhd_globalMirrorPantographC`,
  `Papers.arxiv_2206_09510.isComplexMirrorPantograph_globalMirrorPantographC`,
  `Papers.arxiv_2206_09510.globalMirrorPantographC_smul`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph`,
  `Papers.arxiv_2206_09510.analyticOnNhd_globalMirrorPantograph`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_of_abs_lt_two`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_eq_sin_mul_aux_of_abs_lt_two`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_of_abs_lt_pi_div_two`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_ode`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_doubling`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_smul`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_zero`.

## Source correspondence

- `main.tex` (Theorem 2, ll. 479–497):
  - Global analytic continuation (Eq. (26), ll. 480–497): `mirrorRatio`,
    `localMirrorSeedC`, `mirrorDoublingStep`, `mirrorIteratedC`, `globalMirrorPantographC`,
    `globalMirrorPantograph`, `globalMirrorPantograph_ode`, `globalMirrorPantograph_doubling`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_09510

/-! ### Section 1: Mirror Ratio and Local Analytic Seed -/

section LocalSeed

/-- Characteristic similarity ratio `a_m = (m + 3) / 2 ^ (m + 2)` for `m : ℕ`, corresponding to
`pantographRatio ((m : ℤ) - 1)`. -/
noncomputable def mirrorRatio (m : ℕ) : ℝ :=
  pantographRatio ((m : ℤ) - 1)

/-- Definitional unfolding of `mirrorRatio`. -/
theorem mirrorRatio_def (m : ℕ) : mirrorRatio m = pantographRatio ((m : ℤ) - 1) := by
  rw [mirrorRatio]

/-- Closed algebraic formula `mirrorRatio m = (m + 3) / 2 ^ (m + 2)`. -/
theorem mirrorRatio_eq (m : ℕ) : mirrorRatio m = ((m : ℝ) + 3) / (2 : ℝ) ^ (m + 2) := by
  rw [mirrorRatio_def, pantographRatio_def]
  have hpow : (2 : ℝ) ^ (((m : ℤ) - 1) + 3) = (2 : ℝ) ^ (m + 2) := by
    rw [show ((m : ℤ) - 1) + 3 = ((m + 2 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hpow]
  push_cast
  ring

/-- Positivity of `mirrorRatio m` for every `m : ℕ`. -/
theorem mirrorRatio_pos (m : ℕ) : 0 < mirrorRatio m := by
  rw [mirrorRatio_eq]
  positivity

/-- Nonvanishing of `mirrorRatio m` for every `m : ℕ`. -/
theorem mirrorRatio_ne_zero (m : ℕ) : mirrorRatio m ≠ 0 :=
  (mirrorRatio_pos m).ne'

@[simp, grind =]
theorem mirrorRatio_zero : mirrorRatio 0 = 3 / 4 := by
  rw [mirrorRatio_eq]; norm_num

@[simp, grind =]
theorem mirrorRatio_one : mirrorRatio 1 = 1 / 2 := by
  rw [mirrorRatio_eq]; norm_num

@[simp, grind =]
theorem mirrorRatio_two : mirrorRatio 2 = 5 / 16 := by
  rw [mirrorRatio_eq]; norm_num

@[simp, grind =]
theorem mirrorRatio_three : mirrorRatio 3 = 3 / 16 := by
  rw [mirrorRatio_eq]; norm_num

/-- `mirrorRatio` is strictly decreasing on `ℕ`. -/
theorem mirrorRatio_strictAnti : StrictAnti mirrorRatio := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  rw [mirrorRatio_eq, mirrorRatio_eq, pow_succ]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
  rw [div_lt_div_iff₀ (mul_pos hpow two_pos) hpow]
  push_cast
  nlinarith

/-- `mirrorRatio` is injective on `ℕ`. -/
theorem mirrorRatio_inj : Function.Injective mirrorRatio :=
  mirrorRatio_strictAnti.injective

/-- Local holomorphic seed
`PaperLib.Complex.sinc z * z ^ m * auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 z`
of the mirror pantograph solution on `Metric.ball (0 : ℂ) 2`. -/
noncomputable def localMirrorSeedC (m : ℕ) (a₀ : ℝ) (z : ℂ) : ℂ :=
  PaperLib.Complex.sinc z * z ^ m * auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 z

/-- Definitional unfolding of `localMirrorSeedC`. -/
theorem localMirrorSeedC_def (m : ℕ) (a₀ : ℝ) (z : ℂ) :
    localMirrorSeedC m a₀ z =
      PaperLib.Complex.sinc z * z ^ m * auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 z := by
  rw [localMirrorSeedC]

@[simp, grind =]
theorem localMirrorSeedC_zero_zero (a₀ : ℝ) : localMirrorSeedC 0 a₀ 0 = (a₀ : ℂ) := by
  rw [localMirrorSeedC_def, PaperLib.Complex.sinc_zero, pow_zero, one_mul, one_mul,
    auxPantographPowerPart_zero]

@[simp, grind =]
theorem localMirrorSeedC_succ_zero (m : ℕ) (a₀ : ℝ) : localMirrorSeedC (m + 1) a₀ 0 = 0 := by
  rw [localMirrorSeedC_def, PaperLib.Complex.sinc_zero, one_mul,
    zero_pow (Nat.succ_ne_zero m), zero_mul]

/-- Away from `0`, `localMirrorSeedC m a₀ z` factors as
`Complex.sin z * complexAuxPantographSol ((m : ℤ) - 1) a₀ 0 z`. -/
theorem localMirrorSeedC_eq_sin_mul_aux (m : ℕ) (a₀ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    localMirrorSeedC m a₀ z =
      Complex.sin z * complexAuxPantographSol ((m : ℤ) - 1) a₀ 0 z := by
  rw [localMirrorSeedC_def, PaperLib.Complex.sinc_of_ne_zero hz, complexAuxPantographSol_def]
  have hpow : z ^ m = z * z ^ ((m : ℤ) - 1) := by
    conv_lhs => rw [← zpow_natCast z m, show (m : ℤ) = 1 + ((m : ℤ) - 1) by omega,
      zpow_add₀ hz, zpow_one]
  rw [hpow]
  have hdiv : Complex.sin z / z * (z * z ^ ((m : ℤ) - 1)) = Complex.sin z * z ^ ((m : ℤ) - 1) := by
    field_simp [hz]
  calc
    Complex.sin z / z * (z * z ^ ((m : ℤ) - 1)) * auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 z
      = Complex.sin z * z ^ ((m : ℤ) - 1) * auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 z := by
          rw [hdiv]
    _ = Complex.sin z * (z ^ ((m : ℤ) - 1) * auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 z) := by
          ring

/-- `localMirrorSeedC m a₀` is complex-analytic on `Metric.ball (0 : ℂ) 2`. -/
theorem analyticOnNhd_localMirrorSeedC_two (m : ℕ) (a₀ : ℝ) :
    AnalyticOnNhd ℂ (localMirrorSeedC m a₀) (Metric.ball 0 2) := by
  intro z hz
  have hfun : localMirrorSeedC m a₀ = fun w : ℂ ↦
      PaperLib.Complex.sinc w * w ^ m * auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 w :=
    funext (localMirrorSeedC_def m a₀)
  rw [hfun]
  exact (((PaperLib.Complex.analyticAt_sinc z).mul (analyticAt_id.pow m)).mul
    (analyticOnNhd_auxPantographPowerPart_two ((m : ℤ) - 1) a₀ 0 z hz))

/-- `localMirrorSeedC m a₀` is complex-analytic on `Metric.ball (0 : ℂ) (π / 2)`. -/
theorem analyticOnNhd_localMirrorSeedC (m : ℕ) (a₀ : ℝ) :
    AnalyticOnNhd ℂ (localMirrorSeedC m a₀) (Metric.ball 0 (π / 2)) :=
  (analyticOnNhd_localMirrorSeedC_two m a₀).mono
    (Metric.ball_subset_ball (by linarith [Real.pi_lt_four]))

/-- On `Metric.ball (0 : ℂ) (π / 4)`, `localMirrorSeedC m a₀` satisfies the complex mirror
pantograph equation with similarity ratio `mirrorRatio m`. -/
theorem isComplexMirrorPantograph_localMirrorSeedC (m : ℕ) (a₀ : ℝ) :
    ∀ z ∈ Metric.ball (0 : ℂ) (π / 4),
      Complex.sin z * deriv (localMirrorSeedC m a₀) z =
        4 * (mirrorRatio m : ℂ) * localMirrorSeedC m a₀ (2 * z) -
          3 * Complex.cos z * localMirrorSeedC m a₀ z := by
  let S := localMirrorSeedC m a₀
  let Q := complexAuxPantographSol ((m : ℤ) - 1) a₀ 0
  let LHS : ℂ → ℂ := fun w ↦ Complex.sin w * deriv S w
  let RHS : ℂ → ℂ := fun w ↦
    4 * (mirrorRatio m : ℂ) * S (2 * w) - 3 * Complex.cos w * S w
  have haway : ∀ w ∈ Metric.ball (0 : ℂ) (π / 4) \ {0}, LHS w = RHS w := by
    intro w hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) (π / 4) := hw.1
    have hw0 : w ≠ 0 := hw.2
    have hnorm : ‖w‖ < π / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    have hcos : Complex.cos w ≠ 0 :=
      Complex.cos_ne_zero_of_norm_lt_pi_div_two (lt_trans hnorm (by linarith [Real.pi_pos]))
    have hf_diff : DifferentiableAt ℂ (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0) w :=
      (analyticOnNhd_auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 w (by
        rw [Metric.mem_ball, dist_zero_right]; linarith [Real.pi_pos])).differentiableAt
    have hQ_diff : DifferentiableAt ℂ Q w := by
      have hfun : Q = fun t : ℂ ↦
          t ^ ((m : ℤ) - 1) * auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 t :=
        funext (complexAuxPantographSol_def ((m : ℤ) - 1) a₀ 0)
      rw [hfun]
      exact (differentiableAt_zpow.mpr (Or.inl hw0)).mul hf_diff
    have hS_ev : S =ᶠ[𝓝 w] fun t : ℂ ↦ Complex.sin t * Q t := by
      filter_upwards [isOpen_ne.mem_nhds hw0] with t ht
      exact localMirrorSeedC_eq_sin_mul_aux m a₀ ht
    have hS_deriv : deriv S w = Complex.cos w * Q w + Complex.sin w * deriv Q w := by
      rw [hS_ev.deriv_eq]
      exact ((Complex.hasDerivAt_sin w).mul hQ_diff.hasDerivAt).deriv
    have hQ_ode := (isComplexAuxPantographSolOn_iff.mp
      (isComplexAuxPantographSolOn_auxPantographSol ((m : ℤ) - 1) a₀ 0)) w hw
    have hQ_ode' : Complex.tan w * deriv Q w =
        8 * (mirrorRatio m : ℂ) * Q (2 * w) - 4 * Q w := by
      simpa [mirrorRatio_def] using hQ_ode
    have hsin_eq : Complex.sin w = Complex.cos w * Complex.tan w := by
      rw [Complex.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos]
    have hS_2w : S (2 * w) = Complex.sin (2 * w) * Q (2 * w) :=
      localMirrorSeedC_eq_sin_mul_aux m a₀ (mul_ne_zero two_ne_zero hw0)
    have hS_w : S w = Complex.sin w * Q w := localMirrorSeedC_eq_sin_mul_aux m a₀ hw0
    dsimp only [LHS, RHS]
    rw [hS_deriv, hS_2w, hS_w, Complex.sin_two_mul]
    calc
      Complex.sin w * (Complex.cos w * Q w + Complex.sin w * deriv Q w)
        = Complex.sin w * Complex.cos w * Q w +
            Complex.sin w * (Complex.sin w * deriv Q w) := by
          ring
      _ = Complex.sin w * Complex.cos w * Q w +
            Complex.sin w * Complex.cos w * (Complex.tan w * deriv Q w) := by
          rw [hsin_eq]; ring
      _ = Complex.sin w * Complex.cos w * Q w +
            Complex.sin w * Complex.cos w * (8 * (mirrorRatio m : ℂ) * Q (2 * w) - 4 * Q w) := by
          rw [hQ_ode']
      _ = 4 * (mirrorRatio m : ℂ) * (2 * Complex.sin w * Complex.cos w * Q (2 * w)) -
            3 * Complex.cos w * (Complex.sin w * Q w) := by
          ring
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    have hS_an : AnalyticOnNhd ℂ S (Metric.ball 0 (π / 2)) := analyticOnNhd_localMirrorSeedC m a₀
    have hS_at : AnalyticAt ℂ S 0 := hS_an 0 (Metric.mem_ball_self Real.pi_div_two_pos)
    have hLHS_cont : ContinuousAt LHS 0 :=
      Complex.continuous_sin.continuousAt.mul hS_at.deriv.continuousAt
    have h2_at : AnalyticAt ℂ (fun w : ℂ ↦ S (2 * w)) 0 := by
      have h0 : (2 : ℂ) * 0 = 0 := mul_zero 2
      exact (h0 ▸ hS_at).comp (analyticAt_const.mul analyticAt_id)
    have hRHS_cont : ContinuousAt RHS 0 :=
      ((continuousAt_const.mul h2_at.continuousAt).sub
        ((continuousAt_const.mul Complex.continuous_cos.continuousAt).mul hS_at.continuousAt))
    have hev : LHS =ᶠ[𝓝[≠] (0 : ℂ)] RHS := by
      filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < π / 4)),
        self_mem_nhdsWithin] with w hw1 hw2
      exact haway w ⟨hw1, hw2⟩
    exact tendsto_nhds_unique_of_eventuallyEq hLHS_cont.continuousWithinAt.tendsto
      hRHS_cont.continuousWithinAt.tendsto hev
  · exact haway z ⟨hz, hz0⟩

end LocalSeed

/-! ### Section 2: Global Analytic Continuation by Doubling -/

section GlobalContinuation

/-- Doubling continuation operator:
`F ↦ (z ↦ (1 / (4 * a)) * (3 * cos (z / 2) * F (z / 2) + sin (z / 2) * deriv F (z / 2)))`. -/
noncomputable def mirrorDoublingStep (a : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / (4 * a)) * (3 * Complex.cos (z / 2) * F (z / 2) + Complex.sin (z / 2) * deriv F (z / 2))

/-- Definitional unfolding of `mirrorDoublingStep`. -/
theorem mirrorDoublingStep_def (a : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    mirrorDoublingStep a F z =
      (1 / (4 * a)) *
        (3 * Complex.cos (z / 2) * F (z / 2) + Complex.sin (z / 2) * deriv F (z / 2)) := by
  rw [mirrorDoublingStep]

/-- `n`-fold iterate of `mirrorDoublingStep (mirrorRatio m : ℂ)` applied to
`localMirrorSeedC m a₀`. -/
noncomputable def mirrorIteratedC (m : ℕ) (a₀ : ℝ) (n : ℕ) : ℂ → ℂ :=
  (mirrorDoublingStep (mirrorRatio m : ℂ))^[n] (localMirrorSeedC m a₀)

/-- Definitional unfolding of `mirrorIteratedC`. -/
theorem mirrorIteratedC_def (m : ℕ) (a₀ : ℝ) (n : ℕ) :
    mirrorIteratedC m a₀ n =
      (mirrorDoublingStep (mirrorRatio m : ℂ))^[n] (localMirrorSeedC m a₀) := by
  rw [mirrorIteratedC]

@[simp, grind =]
theorem mirrorIteratedC_zero (m : ℕ) (a₀ : ℝ) :
    mirrorIteratedC m a₀ 0 = localMirrorSeedC m a₀ := by
  rw [mirrorIteratedC_def, Function.iterate_zero, id_eq]

@[simp, grind =]
theorem mirrorIteratedC_succ (m : ℕ) (a₀ : ℝ) (n : ℕ) :
    mirrorIteratedC m a₀ (n + 1) =
      mirrorDoublingStep (mirrorRatio m : ℂ) (mirrorIteratedC m a₀ n) := by
  rw [mirrorIteratedC_def, mirrorIteratedC_def, Function.iterate_succ_apply']

private lemma analyticOnNhd_mirrorDoublingStep {a : ℂ} {F : ℂ → ℂ} {R : ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R)) :
    AnalyticOnNhd ℂ (mirrorDoublingStep a F) (Metric.ball 0 (2 * R)) := by
  intro z hz
  have hz_half : z / 2 ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hF_at : AnalyticAt ℂ F (z / 2) := hF (z / 2) hz_half
  have hd_at : AnalyticAt ℂ (deriv F) (z / 2) := hF.deriv (z / 2) hz_half
  have hhalf : AnalyticAt ℂ (fun w : ℂ ↦ w / 2) z := by
    have hmul : AnalyticAt ℂ (fun w : ℂ ↦ w * (2 : ℂ)⁻¹) z :=
      analyticAt_id.mul analyticAt_const
    simpa only [← div_eq_mul_inv] using hmul
  have hF_comp : AnalyticAt ℂ (fun w : ℂ ↦ F (w / 2)) z :=
    AnalyticAt.comp (g := F) (f := fun w : ℂ ↦ w / 2) hF_at hhalf
  have hd_comp : AnalyticAt ℂ (fun w : ℂ ↦ deriv F (w / 2)) z :=
    AnalyticAt.comp (g := deriv F) (f := fun w : ℂ ↦ w / 2) hd_at hhalf
  have hcos : AnalyticAt ℂ (fun w : ℂ ↦ Complex.cos (w / 2)) z :=
    AnalyticAt.comp (g := Complex.cos) (f := fun w : ℂ ↦ w / 2) Complex.analyticAt_cos hhalf
  have hsin : AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin (w / 2)) z :=
    AnalyticAt.comp (g := Complex.sin) (f := fun w : ℂ ↦ w / 2) Complex.analyticAt_sin hhalf
  have hfun : mirrorDoublingStep a F = fun w : ℂ ↦
      (1 / (4 * a)) *
        (3 * Complex.cos (w / 2) * F (w / 2) + Complex.sin (w / 2) * deriv F (w / 2)) :=
    funext (mirrorDoublingStep_def a F)
  rw [hfun]
  exact analyticAt_const.mul
    (((analyticAt_const.mul hcos).mul hF_comp).add (hsin.mul hd_comp))

private lemma mirrorDoublingStep_eqOn_of_ode {a : ℂ} (ha : a ≠ 0) {F : ℂ → ℂ} {R : ℝ}
    (hode : ∀ w ∈ Metric.ball (0 : ℂ) R,
      Complex.sin w * deriv F w = 4 * a * F (2 * w) - 3 * Complex.cos w * F w) :
    Set.EqOn (mirrorDoublingStep a F) F (Metric.ball 0 (2 * R)) := by
  intro z hz
  have hz_half : z / 2 ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hw := hode (z / 2) hz_half
  have h2 : 2 * (z / 2) = z := by ring
  rw [h2] at hw
  have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  rw [mirrorDoublingStep_def]
  have hsum : 3 * Complex.cos (z / 2) * F (z / 2) + Complex.sin (z / 2) * deriv F (z / 2) =
      4 * a * F z := by linear_combination hw
  rw [hsum, one_div, inv_mul_cancel_left₀ h4a]

private lemma mirrorIteratedC_an_and_ode (m : ℕ) (a₀ : ℝ) (n : ℕ) :
    AnalyticOnNhd ℂ (mirrorIteratedC m a₀ n) (Metric.ball 0 ((2 : ℝ) ^ (n + 1) * (π / 4))) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ n * (π / 4)),
        Complex.sin z * deriv (mirrorIteratedC m a₀ n) z =
          4 * (mirrorRatio m : ℂ) * mirrorIteratedC m a₀ n (2 * z) -
            3 * Complex.cos z * mirrorIteratedC m a₀ n z := by
  have ha : (mirrorRatio m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mirrorRatio_ne_zero m)
  have h4a : 4 * (mirrorRatio m : ℂ) ≠ 0 := mul_ne_zero (by norm_num) ha
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [show (2 : ℝ) ^ (0 + 1) * (π / 4) = π / 2 by ring]
      exact analyticOnNhd_localMirrorSeedC m a₀
    · rw [show (2 : ℝ) ^ 0 * (π / 4) = π / 4 by ring]
      exact isComplexMirrorPantograph_localMirrorSeedC m a₀
  | succ n ih =>
    have heq : Set.EqOn (mirrorIteratedC m a₀ (n + 1)) (mirrorIteratedC m a₀ n)
        (Metric.ball 0 ((2 : ℝ) ^ (n + 1) * (π / 4))) := by
      rw [mirrorIteratedC_succ]
      have hstep := mirrorDoublingStep_eqOn_of_ode ha ih.2
      convert hstep using 2
      rw [pow_succ']
      ring
    refine ⟨?_, ?_⟩
    · rw [mirrorIteratedC_succ]
      have han := analyticOnNhd_mirrorDoublingStep (a := (mirrorRatio m : ℂ)) ih.1
      convert han using 2
      rw [pow_succ']
      ring
    · intro z hz
      have hev : mirrorIteratedC m a₀ (n + 1) =ᶠ[𝓝 z] mirrorIteratedC m a₀ n := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact heq hw
      have hderiv : deriv (mirrorIteratedC m a₀ (n + 1)) z = deriv (mirrorIteratedC m a₀ n) z :=
        hev.deriv_eq
      have hz_eq : mirrorIteratedC m a₀ (n + 1) z = mirrorIteratedC m a₀ n z := heq hz
      have h2z_eq : 4 * (mirrorRatio m : ℂ) * mirrorIteratedC m a₀ (n + 1) (2 * z) =
          3 * Complex.cos z * mirrorIteratedC m a₀ n z +
            Complex.sin z * deriv (mirrorIteratedC m a₀ n) z := by
        rw [mirrorIteratedC_succ, mirrorDoublingStep_def]
        have hhalf : (2 * z) / 2 = z := by ring
        rw [hhalf, one_div, ← mul_assoc, mul_inv_cancel₀ h4a, one_mul]
      rw [hderiv, hz_eq, h2z_eq]
      ring

/-- `mirrorIteratedC m a₀ n` is complex-analytic on `Metric.ball 0 ((2 : ℝ) ^ (n + 1) * (π / 4))`.
-/
theorem analyticOnNhd_mirrorIteratedC (m : ℕ) (a₀ : ℝ) (n : ℕ) :
    AnalyticOnNhd ℂ (mirrorIteratedC m a₀ n) (Metric.ball 0 ((2 : ℝ) ^ (n + 1) * (π / 4))) :=
  (mirrorIteratedC_an_and_ode m a₀ n).1

/-- On `Metric.ball (0 : ℂ) ((2 : ℝ) ^ n * (π / 4))`, `mirrorIteratedC m a₀ n` satisfies the
complex mirror pantograph equation with similarity ratio `mirrorRatio m`. -/
theorem isComplexMirrorPantograph_mirrorIteratedC (m : ℕ) (a₀ : ℝ) (n : ℕ) :
    ∀ z ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ n * (π / 4)),
      Complex.sin z * deriv (mirrorIteratedC m a₀ n) z =
        4 * (mirrorRatio m : ℂ) * mirrorIteratedC m a₀ n (2 * z) -
          3 * Complex.cos z * mirrorIteratedC m a₀ n z :=
  (mirrorIteratedC_an_and_ode m a₀ n).2

/-- One step of the doubling operator agrees with the previous iterate on
`Metric.ball 0 ((2 : ℝ) ^ (n + 1) * (π / 4))`. -/
theorem mirrorIteratedC_succ_eqOn (m : ℕ) (a₀ : ℝ) (n : ℕ) :
    Set.EqOn (mirrorIteratedC m a₀ (n + 1)) (mirrorIteratedC m a₀ n)
      (Metric.ball 0 ((2 : ℝ) ^ (n + 1) * (π / 4))) := by
  have ha : (mirrorRatio m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mirrorRatio_ne_zero m)
  rw [mirrorIteratedC_succ]
  have hstep := mirrorDoublingStep_eqOn_of_ode ha (isComplexMirrorPantograph_mirrorIteratedC m a₀ n)
  convert hstep using 2
  rw [pow_succ']
  ring

/-- Coherence of the analytic continuation tower: for `n₁ ≤ n₂`, `mirrorIteratedC m a₀ n₁` and
`mirrorIteratedC m a₀ n₂` agree on `Metric.ball 0 ((2 : ℝ) ^ (n₁ + 1) * (π / 4))`. -/
theorem mirrorIteratedC_eq_of_le (m : ℕ) (a₀ : ℝ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    Set.EqOn (mirrorIteratedC m a₀ n₁) (mirrorIteratedC m a₀ n₂)
      (Metric.ball 0 ((2 : ℝ) ^ (n₁ + 1) * (π / 4))) := by
  induction n₂, hle using Nat.le_induction with
  | base => exact Set.eqOn_refl _ _
  | succ k hk ih =>
    intro z hz
    have hz_k : z ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (k + 1) * (π / 4)) := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      have hpow : (2 : ℝ) ^ (n₁ + 1) ≤ (2 : ℝ) ^ (k + 1) := by gcongr; norm_num
      have hmul : (2 : ℝ) ^ (n₁ + 1) * (π / 4) ≤ (2 : ℝ) ^ (k + 1) * (π / 4) :=
        mul_le_mul_of_nonneg_right hpow (by positivity [Real.pi_pos])
      exact lt_of_lt_of_le hz hmul
    exact (ih hz).trans (mirrorIteratedC_succ_eqOn m a₀ k hz_k).symm

private lemma exists_pow_mul_pi_div_four_gt (r : ℝ) : ∃ n : ℕ, r < (2 : ℝ) ^ n * (π / 4) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (r / (π / 4))
  refine ⟨N, ?_⟩
  have hN2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hlt : r < (N : ℝ) * (π / 4) := (div_lt_iff₀ (by positivity [Real.pi_pos])).mp hN
  exact hlt.trans (mul_lt_mul_of_pos_right hN2 (by positivity [Real.pi_pos]))

/-- Global entire complex analytic continuation `globalMirrorPantographC m a₀ : ℂ → ℂ` of
`localMirrorSeedC m a₀`, constructed by gluing `mirrorIteratedC m a₀ n`. -/
noncomputable def globalMirrorPantographC (m : ℕ) (a₀ : ℝ) (z : ℂ) : ℂ :=
  let hex : ∃ n : ℕ, ‖z‖ < (2 : ℝ) ^ n * (π / 4) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ / (π / 4))
    refine ⟨N, ?_⟩
    have hN2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hlt : ‖z‖ < (N : ℝ) * (π / 4) := (div_lt_iff₀ (by positivity [Real.pi_pos])).mp hN
    exact hlt.trans (mul_lt_mul_of_pos_right hN2 (by positivity [Real.pi_pos]))
  mirrorIteratedC m a₀ (Nat.find hex) z

/-- On `Metric.ball 0 ((2 : ℝ) ^ (n + 1) * (π / 4))`, `globalMirrorPantographC m a₀` agrees with
the `n`-th doubling iterate `mirrorIteratedC m a₀ n`. -/
theorem globalMirrorPantographC_eq_mirrorIteratedC (m : ℕ) (a₀ : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball 0 ((2 : ℝ) ^ (n + 1) * (π / 4))) :
    globalMirrorPantographC m a₀ z = mirrorIteratedC m a₀ n z := by
  dsimp only [globalMirrorPantographC]
  set k := Nat.find (exists_pow_mul_pi_div_four_gt ‖z‖)
  have hk_ball : z ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (k + 1) * (π / 4)) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hk_spec : ‖z‖ < (2 : ℝ) ^ k * (π / 4) :=
      Nat.find_spec (exists_pow_mul_pi_div_four_gt ‖z‖)
    have hle : (2 : ℝ) ^ k * (π / 4) ≤ (2 : ℝ) ^ (k + 1) * (π / 4) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
        (by positivity [Real.pi_pos])
    exact lt_of_lt_of_le hk_spec hle
  have h1 := mirrorIteratedC_eq_of_le m a₀ (le_max_left k n) hk_ball
  have h2 := mirrorIteratedC_eq_of_le m a₀ (le_max_right k n) hz
  exact h1.trans h2.symm

/-- On `Metric.ball 0 (π / 2)`, `globalMirrorPantographC m a₀` agrees with `localMirrorSeedC m a₀`.
-/
theorem globalMirrorPantographC_eq_localMirrorSeedC (m : ℕ) (a₀ : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball 0 (π / 2)) :
    globalMirrorPantographC m a₀ z = localMirrorSeedC m a₀ z := by
  have hz0 : z ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (0 + 1) * (π / 4)) := by
    rw [show (2 : ℝ) ^ (0 + 1) * (π / 4) = π / 2 by ring]
    exact hz
  simpa using globalMirrorPantographC_eq_mirrorIteratedC m a₀ 0 hz0

/-- `globalMirrorPantographC m a₀` is entire (complex-analytic on `Set.univ`). -/
theorem analyticOnNhd_globalMirrorPantographC (m : ℕ) (a₀ : ℝ) :
    AnalyticOnNhd ℂ (globalMirrorPantographC m a₀) Set.univ := by
  intro z _
  obtain ⟨n, hn⟩ := exists_pow_mul_pi_div_four_gt ‖z‖
  have hball : z ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (n + 1) * (π / 4)) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : (2 : ℝ) ^ n * (π / 4) ≤ (2 : ℝ) ^ (n + 1) * (π / 4) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
        (by positivity [Real.pi_pos])
    exact lt_of_lt_of_le hn hle
  have hev : globalMirrorPantographC m a₀ =ᶠ[𝓝 z] mirrorIteratedC m a₀ n := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with w hw
    exact globalMirrorPantographC_eq_mirrorIteratedC m a₀ n hw
  exact (analyticOnNhd_mirrorIteratedC m a₀ n z hball).congr hev.symm

/-- On the larger disk `‖z‖ < 2`, `globalMirrorPantographC m a₀` agrees with
`localMirrorSeedC m a₀` by the identity theorem. -/
theorem globalMirrorPantographC_eq_localMirrorSeedC_two (m : ℕ) (a₀ : ℝ) {z : ℂ} (hz : ‖z‖ < 2) :
    globalMirrorPantographC m a₀ z = localMirrorSeedC m a₀ z := by
  have hEqOn : Set.EqOn (globalMirrorPantographC m a₀) (localMirrorSeedC m a₀)
      (Metric.ball 0 2) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_globalMirrorPantographC m a₀).mono (Set.subset_univ _))
      (analyticOnNhd_localMirrorSeedC_two m a₀)
      (convex_ball (0 : ℂ) 2).isPreconnected
      (Metric.mem_ball_self two_pos) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_div_two_pos] with w hw
    exact globalMirrorPantographC_eq_localMirrorSeedC m a₀ hw
  exact hEqOn (by simpa [Metric.mem_ball, dist_zero_right] using hz)

/-- `globalMirrorPantographC m a₀` satisfies the complex mirror pantograph equation globally on
`ℂ`. -/
theorem isComplexMirrorPantograph_globalMirrorPantographC (m : ℕ) (a₀ : ℝ) (z : ℂ) :
    Complex.sin z * deriv (globalMirrorPantographC m a₀) z =
      4 * (mirrorRatio m : ℂ) * globalMirrorPantographC m a₀ (2 * z) -
        3 * Complex.cos z * globalMirrorPantographC m a₀ z := by
  obtain ⟨n, hn⟩ := exists_pow_mul_pi_div_four_gt ‖z‖
  have hz_n : z ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ n * (π / 4)) := by
    simpa [Metric.mem_ball, dist_zero_right] using hn
  have hz_n1 : z ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (n + 1) * (π / 4)) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : (2 : ℝ) ^ n * (π / 4) ≤ (2 : ℝ) ^ (n + 1) * (π / 4) := by
      gcongr <;> norm_num
    exact lt_of_lt_of_le hn hle
  have h2z_n1 : 2 * z ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (n + 1) * (π / 4)) := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_ofNat, pow_succ']
    linarith
  have hev : globalMirrorPantographC m a₀ =ᶠ[𝓝 z] mirrorIteratedC m a₀ n := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_n1] with w hw
    exact globalMirrorPantographC_eq_mirrorIteratedC m a₀ n hw
  rw [hev.deriv_eq, globalMirrorPantographC_eq_mirrorIteratedC m a₀ n hz_n1,
    globalMirrorPantographC_eq_mirrorIteratedC m a₀ n h2z_n1]
  exact isComplexMirrorPantograph_mirrorIteratedC m a₀ n z hz_n

/-- Scaling equivariance of `globalMirrorPantographC m a₀` in `a₀`. -/
theorem globalMirrorPantographC_smul (m : ℕ) (c a₀ : ℝ) (z : ℂ) :
    globalMirrorPantographC m (c * a₀) z = (c : ℂ) * globalMirrorPantographC m a₀ z := by
  have heq : globalMirrorPantographC m (c * a₀) =
      fun w : ℂ ↦ (c : ℂ) * globalMirrorPantographC m a₀ w := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (analyticOnNhd_globalMirrorPantographC m (c * a₀))
      (fun w _ ↦ analyticAt_const.mul (analyticOnNhd_globalMirrorPantographC m a₀ w trivial))
      (z₀ := 0) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_div_two_pos] with w hw
    rw [globalMirrorPantographC_eq_localMirrorSeedC m (c * a₀) hw,
      globalMirrorPantographC_eq_localMirrorSeedC m a₀ hw,
      localMirrorSeedC_def, localMirrorSeedC_def]
    have hpow : auxPantographPowerPart ((m : ℤ) - 1) (c * a₀) 0 w =
        (c : ℂ) * auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 w := by
      rw [auxPantographPowerPart_def, auxPantographPowerPart_def, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hsmul := auxPantographCoeff_smul ((m : ℤ) - 1) c a₀ 0 j
      rw [mul_zero] at hsmul
      rw [hsmul]
      push_cast
      ring
    rw [hpow]
    ring
  exact congrFun heq z

/-- Real restriction `globalMirrorPantograph m a₀ θ := (globalMirrorPantographC m a₀ (θ : ℂ)).re`
of the entire mirror pantograph solution. -/
noncomputable def globalMirrorPantograph (m : ℕ) (a₀ : ℝ) (θ : ℝ) : ℝ :=
  (globalMirrorPantographC m a₀ (θ : ℂ)).re

/-- Definitional unfolding of `globalMirrorPantograph`. -/
theorem globalMirrorPantograph_def (m : ℕ) (a₀ : ℝ) (θ : ℝ) :
    globalMirrorPantograph m a₀ θ = (globalMirrorPantographC m a₀ (θ : ℂ)).re := by
  rw [globalMirrorPantograph]

/-- `globalMirrorPantograph m a₀` is globally real-analytic on `ℝ` (`Set.univ`). -/
theorem analyticOnNhd_globalMirrorPantograph (m : ℕ) (a₀ : ℝ) :
    AnalyticOnNhd ℝ (globalMirrorPantograph m a₀) Set.univ := by
  intro θ _
  have hC := analyticOnNhd_globalMirrorPantographC m a₀ (θ : ℂ) trivial
  have hfun : globalMirrorPantograph m a₀ =
      Complex.reCLM ∘ globalMirrorPantographC m a₀ ∘ Complex.ofRealCLM :=
    funext fun t ↦ by simp [globalMirrorPantograph_def]
  rw [hfun]
  exact (Complex.reCLM.analyticAt _).comp
    ((hC.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt θ))

/-- On `|θ| < 2`, `globalMirrorPantograph m a₀ θ` agrees with the real part of the local complex
seed `localMirrorSeedC m a₀ (θ : ℂ)`. -/
theorem globalMirrorPantograph_of_abs_lt_two (m : ℕ) (a₀ : ℝ) {θ : ℝ} (hθ : |θ| < 2) :
    globalMirrorPantograph m a₀ θ = (localMirrorSeedC m a₀ (θ : ℂ)).re := by
  have hz : ‖(θ : ℂ)‖ < 2 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ
  rw [globalMirrorPantograph_def, globalMirrorPantographC_eq_localMirrorSeedC_two m a₀ hz]

/-- On `|θ| < 2` with `θ ≠ 0`, `globalMirrorPantograph m a₀ θ` factors as
`Real.sin θ * auxPantographSol ((m : ℤ) - 1) a₀ 0 θ`. -/
theorem globalMirrorPantograph_eq_sin_mul_aux_of_abs_lt_two (m : ℕ) (a₀ : ℝ) {θ : ℝ}
    (hθ : |θ| < 2) (hθ0 : θ ≠ 0) :
    globalMirrorPantograph m a₀ θ = Real.sin θ * auxPantographSol ((m : ℤ) - 1) a₀ 0 θ := by
  rw [globalMirrorPantograph_of_abs_lt_two m a₀ hθ,
    localMirrorSeedC_eq_sin_mul_aux m a₀ (Complex.ofReal_ne_zero.mpr hθ0),
    ← Complex.ofReal_sin, complexAuxPantographSol_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- On `|θ| < 2`, `globalMirrorPantograph m a₀ θ` has the explicit factorization
`θ ^ m * (Real.sinc θ * (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re)`. -/
theorem globalMirrorPantograph_eq_pow_mul_sinc_of_abs_lt_two (m : ℕ) (a₀ : ℝ) {θ : ℝ}
    (hθ : |θ| < 2) :
    globalMirrorPantograph m a₀ θ =
      θ ^ m * (Real.sinc θ * (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re) := by
  rw [globalMirrorPantograph_of_abs_lt_two m a₀ hθ, localMirrorSeedC_def,
    PaperLib.Complex.sinc_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring

/-- On `|θ| < π / 2`, `globalMirrorPantograph m a₀ θ` has the explicit factorization
`θ ^ m * (Real.sinc θ * (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re)`. -/
theorem globalMirrorPantograph_of_abs_lt_pi_div_two (m : ℕ) (a₀ : ℝ) {θ : ℝ}
    (hθ : |θ| < π / 2) :
    globalMirrorPantograph m a₀ θ =
      θ ^ m * (Real.sinc θ * (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re) :=
  globalMirrorPantograph_eq_pow_mul_sinc_of_abs_lt_two m a₀
    (lt_trans hθ (by linarith [Real.pi_lt_four]))

/-- Global real-axis ODE verification: `globalMirrorPantograph m a₀` satisfies the mirror
pantograph equation on all of `ℝ`. -/
theorem globalMirrorPantograph_ode (m : ℕ) (a₀ θ : ℝ) :
    Real.sin θ * deriv (globalMirrorPantograph m a₀) θ =
      4 * mirrorRatio m * globalMirrorPantograph m a₀ (2 * θ) -
        3 * Real.cos θ * globalMirrorPantograph m a₀ θ := by
  have hC_diff : DifferentiableAt ℂ (globalMirrorPantographC m a₀) (θ : ℂ) :=
    (analyticOnNhd_globalMirrorPantographC m a₀ (θ : ℂ) trivial).differentiableAt
  have hR_deriv : HasDerivAt (globalMirrorPantograph m a₀)
      (deriv (globalMirrorPantographC m a₀) (θ : ℂ)).re θ := by
    have hfun : globalMirrorPantograph m a₀ =
        fun t : ℝ ↦ Complex.reCLM (globalMirrorPantographC m a₀ (t : ℂ)) :=
      funext fun t ↦ by rw [globalMirrorPantograph_def, Complex.reCLM_apply]
    rw [hfun]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hC_diff.hasDerivAt.comp_ofReal
  have hode := congrArg Complex.re (isComplexMirrorPantograph_globalMirrorPantographC m a₀ (θ : ℂ))
  have h2C : (2 * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) := by push_cast; rfl
  have h4_eq : (4 * (mirrorRatio m : ℂ) * globalMirrorPantographC m a₀ (2 * (θ : ℂ))).re =
      4 * mirrorRatio m * globalMirrorPantograph m a₀ (2 * θ) := by
    rw [h2C, show (4 : ℂ) * (mirrorRatio m : ℂ) = ((4 * mirrorRatio m : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul, globalMirrorPantograph_def]
  have h3_eq : (3 * Complex.cos (θ : ℂ) * globalMirrorPantographC m a₀ (θ : ℂ)).re =
      3 * Real.cos θ * globalMirrorPantograph m a₀ θ := by
    rw [← Complex.ofReal_cos, show (3 : ℂ) * (Real.cos θ : ℂ) = ((3 * Real.cos θ : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul, globalMirrorPantograph_def]
  rw [← Complex.ofReal_sin, Complex.re_ofReal_mul, ← hR_deriv.deriv, Complex.sub_re,
    h4_eq, h3_eq] at hode
  exact hode

/-- Global real doubling identity for `globalMirrorPantograph m a₀`. -/
theorem globalMirrorPantograph_doubling (m : ℕ) (a₀ θ : ℝ) :
    globalMirrorPantograph m a₀ (2 * θ) =
      (1 / (4 * mirrorRatio m)) *
        (3 * Real.cos θ * globalMirrorPantograph m a₀ θ +
          Real.sin θ * deriv (globalMirrorPantograph m a₀) θ) := by
  have h4a : 4 * mirrorRatio m ≠ 0 := mul_ne_zero (by norm_num) (mirrorRatio_ne_zero m)
  have hode := globalMirrorPantograph_ode m a₀ θ
  have hsum : 3 * Real.cos θ * globalMirrorPantograph m a₀ θ +
      Real.sin θ * deriv (globalMirrorPantograph m a₀) θ =
      4 * mirrorRatio m * globalMirrorPantograph m a₀ (2 * θ) := by linarith
  rw [hsum, one_div, inv_mul_cancel_left₀ h4a]

/-- Scaling equivariance of `globalMirrorPantograph m a₀` in `a₀`. -/
theorem globalMirrorPantograph_smul (m : ℕ) (c a₀ θ : ℝ) :
    globalMirrorPantograph m (c * a₀) θ = c * globalMirrorPantograph m a₀ θ := by
  rw [globalMirrorPantograph_def, globalMirrorPantographC_smul, Complex.re_ofReal_mul,
    globalMirrorPantograph_def]

@[simp, grind =]
theorem globalMirrorPantograph_zero_zero (a₀ : ℝ) : globalMirrorPantograph 0 a₀ 0 = a₀ := by
  rw [globalMirrorPantograph_of_abs_lt_two 0 a₀ (by norm_num), Complex.ofReal_zero,
    localMirrorSeedC_zero_zero, Complex.ofReal_re]

@[simp, grind =]
theorem globalMirrorPantograph_succ_zero (m : ℕ) (a₀ : ℝ) :
    globalMirrorPantograph (m + 1) a₀ 0 = 0 := by
  rw [globalMirrorPantograph_of_abs_lt_two (m + 1) a₀ (by norm_num), Complex.ofReal_zero,
    localMirrorSeedC_succ_zero, Complex.zero_re]

/-- Value at `0`: `globalMirrorPantograph m a₀ 0 = if m = 0 then a₀ else 0`. -/
theorem globalMirrorPantograph_zero (m : ℕ) (a₀ : ℝ) :
    globalMirrorPantograph m a₀ 0 = if m = 0 then a₀ else 0 := by
  cases m with
  | zero => simp
  | succ n => simp

end GlobalContinuation

end Papers.arxiv_2206_09510
