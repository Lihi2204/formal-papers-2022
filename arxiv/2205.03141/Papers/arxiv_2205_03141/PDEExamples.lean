module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Burdzy, Adam J. Ostaszewski,
   "Freezing in space-time: A functional equation linked with a PDE system", arXiv:2205.03141,
   https://arxiv.org/abs/2205.03141, DOI: https://doi.org/10.1016/j.jmaa.2023.127018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03141.Examples
public import Papers.arxiv_2205_03141.FreezingPDE

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit PDE Freezing Regimes: Progressive and Simultaneous Examples

Formalization of Examples 4.4 and 4.5 (lines 590–652) of Burdzy and Ostaszewski,
*"Freezing in space-time: A functional equation linked with a PDE system"* (`arXiv:2205.03141`),
illustrating continuous front progression and simultaneous full-interval freezing at a terminal
time, together with formal counterexamples and sharp repairs for the source discrepancies in these
examples (see `Papers.arxiv_2205_03141.MixedFreezingPDE` for Example 4.6).

## Main declarations

- **Progressive logarithmic freezing**:
  `logWaveA`, `logWaveT`, `logWaveH`, `logWaveProfile`, `logWaveFreezingF`,
  `sqrt_sq_add_exp_neg_four_add_pos`, `logWave_hypotheses`,
  `exists_freezing_pde_solution_logWave`, `freezingWaveProfile_logWave_eq`,
  `freezingStdDev_and_freezingMeanVel_logWave_eq`,
  `freezingStdDev_and_freezingMeanVel_logWave_zero`,
  `not_logWave_formulas_for_all_nonneg_t`, `logWaveFreezingF_spec`.
- **Simultaneous linear freezing**:
  `simultaneousWaveProfile`, `simultaneousStdDev`, `simultaneousMeanVel`,
  `not_simultaneousMeanVel_two_mul_t_of_neg`,
  `not_simultaneousStdDev_formula_for_all_nonneg_t`,
  `simultaneousStdDev_and_simultaneousMeanVel_eq_wave`,
  `simultaneousStdDev_and_simultaneousMeanVel_spec`,
  `simultaneousFreezingF_spec`.

## Source correspondence

- `main.tex`:
  - Example 4.4 (lines 595–618): progressive freezing with logarithmic wave profile
    and rational quadratic freezing generator.
  - Example 4.5 (lines 620–652): simultaneous freezing at $T(x) = 1$ with tent
    traveling-wave profile $f(x) = 1 - |x|$ and affine solution $F(x) = -2(x + 1/2)$.

## Formalization Notes

1. **Example 4.4 (line 602)**: asserts the closed-form logarithmic formulas for
   $\sigma(x, t)$ and $\mu(x, t)$ for all $t \ge 0$ and $x \in [-a, a]$ without restricting to the
   unfrozen regime $t \le T(x)$. At $x = 0$ and $t = 2 - \tfrac{1}{2} e^{-2} > T(0) = 2 - e^{-2}$,
   both logarithmic arguments remain strictly positive while
   $\log(0 - t + 2) + \log(-0 - t + 2) + 4 = -2 \log 2 < 0$
   (`not_logWave_formulas_for_all_nonneg_t`); the canonical solution freezes to $\sigma = 0$
   and $\mu(x, t) = h(x)$ for $t \ge T(x)$, and the logarithmic formulas hold sharply for
   $0 \le t \le T(x)$ (`freezingStdDev_and_freezingMeanVel_logWave_eq`).
2. **Example 4.5 (lines 631 and 641)**:
   - Line 631 omits $t \le 1$ (or piecewise freezing to $\sigma = 0$, $\mu = 2x$ for $t \ge 1$):
     at $x = 0$ and $t = 2$, $f(0 - 2) + f(-0 - 2) = 2 - 2t = -2 < 0$
     (`not_simultaneousStdDev_formula_for_all_nonneg_t`).
   - Line 641 writes $\mu(x, t) = 2t$ for $|x| > t$, which has the wrong sign when $x < -t$: at
     $x = -1/2$ and $t = 1/4$, $f(x - t) - f(-x - t) = -1/2 = -2t \neq 2t$
     (`not_simultaneousMeanVel_two_mul_t_of_neg`). The sharp repaired formula has $2t$ for
     $x > t$, $-2t$ for $x < -t$, and $2x$ for $|x| \le t$ with $t < 1$ (and $2x$ for $t \ge 1$).
-/

public section

namespace Papers.arxiv_2205_03141

open Real

section LogWaveExample

/-- Spatial half-width $a = \sqrt{4 - e^{-4}}$ for the progressive logarithmic freezing example. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logWaveA : ℝ :=
  √(4 - Real.exp (-4))

/-- Definitional unfolding of `logWaveA`. -/
theorem logWaveA_def : logWaveA = √(4 - Real.exp (-4)) :=
  rfl

/-- Progressive freezing-time profile $T(x) = 2 - \sqrt{x^2 + e^{-4}}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logWaveT (x : ℝ) : ℝ :=
  2 - √(x ^ 2 + Real.exp (-4))

/-- Definitional unfolding of `logWaveT`. -/
theorem logWaveT_def : logWaveT = fun x ↦ 2 - √(x ^ 2 + Real.exp (-4)) :=
  rfl

/-- Pointwise evaluation of `logWaveT`. -/
@[simp, grind =]
theorem logWaveT_apply (x : ℝ) : logWaveT x = 2 - √(x ^ 2 + Real.exp (-4)) :=
  rfl

/-- Terminal mean-velocity profile $h(x) = 2 \log(\sqrt{x^2 + e^{-4}} + x) + 4$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logWaveH (x : ℝ) : ℝ :=
  2 * Real.log (√(x ^ 2 + Real.exp (-4)) + x) + 4

/-- Definitional unfolding of `logWaveH`. -/
theorem logWaveH_def :
    logWaveH = fun x ↦ 2 * Real.log (√(x ^ 2 + Real.exp (-4)) + x) + 4 :=
  rfl

/-- Pointwise evaluation of `logWaveH`. -/
@[simp, grind =]
theorem logWaveH_apply (x : ℝ) :
    logWaveH x = 2 * Real.log (√(x ^ 2 + Real.exp (-4)) + x) + 4 :=
  rfl

/-- Logarithmic traveling-wave profile $f(x) = \log(x + 2) + 2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logWaveProfile (x : ℝ) : ℝ :=
  Real.log (x + 2) + 2

/-- Definitional unfolding of `logWaveProfile`. -/
theorem logWaveProfile_def : logWaveProfile = fun x ↦ Real.log (x + 2) + 2 :=
  rfl

/-- Pointwise evaluation of `logWaveProfile`. -/
@[simp, grind =]
theorem logWaveProfile_apply (x : ℝ) : logWaveProfile x = Real.log (x + 2) + 2 :=
  rfl

/-- Rational quadratic freezing function
$F(x) = -((2x + 2)^2 - e^{-4}) / (4x + 4)$ for $x \neq -1$, extended by $0$ at $x = -1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logWaveFreezingF (x : ℝ) : ℝ :=
  if x = -1 then 0 else -((2 * x + 2) ^ 2 - Real.exp (-4)) / (4 * x + 4)

/-- Definitional unfolding of `logWaveFreezingF`. -/
theorem logWaveFreezingF_def :
    logWaveFreezingF =
      fun x ↦ if x = -1 then 0 else -((2 * x + 2) ^ 2 - Real.exp (-4)) / (4 * x + 4) :=
  rfl

/-- Evaluation of `logWaveFreezingF` at the pole $x = -1$. -/
@[simp, grind =]
theorem logWaveFreezingF_neg_one : logWaveFreezingF (-1) = 0 := by
  simp [logWaveFreezingF]

/-- Evaluation of `logWaveFreezingF` away from $x = -1$. -/
theorem logWaveFreezingF_of_ne_neg_one {x : ℝ} (hx : x ≠ -1) :
    logWaveFreezingF x = -((2 * x + 2) ^ 2 - Real.exp (-4)) / (4 * x + 4) :=
  ite_eq_right hx

private theorem exp_neg_four_lt_four : Real.exp (-4) < 4 := by
  have h1 : Real.exp (-4) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_zero] at h1
  linarith

private theorem logWaveA_pos_and_lt_two :
    0 < logWaveA ∧ logWaveA < 2 ∧ logWaveA ^ 2 = 4 - Real.exp (-4) := by
  have hsub_pos : 0 < 4 - Real.exp (-4) := sub_pos.mpr exp_neg_four_lt_four
  have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos (-4)
  refine ⟨Real.sqrt_pos.mpr hsub_pos, ?_, ?_⟩
  · rw [logWaveA_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt hsub_pos.le (by linarith)
  · rw [logWaveA_def, Real.sq_sqrt hsub_pos.le]

private theorem abs_lt_sqrt_sq_add_exp_neg_four (x : ℝ) :
    |x| < √(x ^ 2 + Real.exp (-4)) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [Real.exp_pos (-4)])

/-- Strict positivity of the logarithmic argument $\sqrt{x^2 + e^{-4}} + x$ of `logWaveH` for
every $x \in \mathbb{R}$. -/
theorem sqrt_sq_add_exp_neg_four_add_pos (x : ℝ) :
    0 < √(x ^ 2 + Real.exp (-4)) + x := by
  linarith [neg_abs_le x, abs_lt_sqrt_sq_add_exp_neg_four x]

private theorem hasDerivAt_logWaveT (x : ℝ) :
    HasDerivAt logWaveT (-x / √(x ^ 2 + Real.exp (-4))) x := by
  have hpos : 0 < x ^ 2 + Real.exp (-4) := by positivity
  have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 + Real.exp (-4)) (2 * x) x :=
    ((hasDerivAt_pow 2 x).add_const (Real.exp (-4))).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun u : ℝ ↦ √(u ^ 2 + Real.exp (-4)))
      (x / √(x ^ 2 + Real.exp (-4))) x := by
    refine ((Real.hasDerivAt_sqrt hpos.ne').comp x hpoly).congr_deriv ?_
    have hne : √(x ^ 2 + Real.exp (-4)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
  exact ((hasDerivAt_const x (2 : ℝ)).sub hsqrt).congr_deriv (by ring)

private theorem hasDerivAt_logWaveH (x : ℝ) :
    HasDerivAt logWaveH (2 / √(x ^ 2 + Real.exp (-4))) x := by
  have hpos : 0 < x ^ 2 + Real.exp (-4) := by positivity
  have hs_pos : 0 < √(x ^ 2 + Real.exp (-4)) := Real.sqrt_pos.mpr hpos
  have hw_pos : 0 < √(x ^ 2 + Real.exp (-4)) + x := sqrt_sq_add_exp_neg_four_add_pos x
  have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 + Real.exp (-4)) (2 * x) x :=
    ((hasDerivAt_pow 2 x).add_const (Real.exp (-4))).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun u : ℝ ↦ √(u ^ 2 + Real.exp (-4)))
      (x / √(x ^ 2 + Real.exp (-4))) x := by
    refine ((Real.hasDerivAt_sqrt hpos.ne').comp x hpoly).congr_deriv ?_
    field_simp [hs_pos.ne']
  have hw : HasDerivAt (fun u : ℝ ↦ √(u ^ 2 + Real.exp (-4)) + u)
      ((√(x ^ 2 + Real.exp (-4)) + x) / √(x ^ 2 + Real.exp (-4))) x := by
    refine (hsqrt.add (hasDerivAt_id x)).congr_deriv ?_
    field_simp [hs_pos.ne']
    ring
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (√(u ^ 2 + Real.exp (-4)) + u))
      (1 / √(x ^ 2 + Real.exp (-4))) x := by
    refine (hw.log hw_pos.ne').congr_deriv ?_
    field_simp [hs_pos.ne', hw_pos.ne']
  exact ((hlog.const_mul (2 : ℝ)).add_const (4 : ℝ)).congr_deriv (by ring)

/-- Complete verification of all progressive freezing hypotheses for
$(a, h, T) = (\mathrm{logWaveA}, \mathrm{logWaveH}, \mathrm{logWaveT})$, together with
$\mathrm{logWaveT}(\mathrm{logWaveA}) = 0$. -/
theorem logWave_hypotheses :
    0 < logWaveA ∧
      StrictMonoOn logWaveH (Set.Icc (-logWaveA) logWaveA) ∧
      DifferentiableOn ℝ logWaveH (Set.Icc (-logWaveA) logWaveA) ∧
      (∀ x ∈ Set.Icc (-logWaveA) logWaveA, logWaveH (-x) = -logWaveH x) ∧
      (∀ x ∈ Set.Icc (-logWaveA) logWaveA, logWaveT (-x) = logWaveT x) ∧
      DifferentiableOn ℝ logWaveT (Set.Icc (-logWaveA) logWaveA) ∧
      StrictAntiOn logWaveT (Set.Icc 0 logWaveA) ∧
      (∀ x ∈ Set.Ioo (-logWaveA) logWaveA, |deriv logWaveT x| < 1) ∧
      logWaveT logWaveA = 0 ∧
      0 ≤ logWaveT logWaveA := by
  obtain ⟨ha_pos, _, ha_sq⟩ := logWaveA_pos_and_lt_two
  have hh_diff : Differentiable ℝ logWaveH := fun x ↦ (hasDerivAt_logWaveH x).differentiableAt
  have hT_diff : Differentiable ℝ logWaveT := fun x ↦ (hasDerivAt_logWaveT x).differentiableAt
  have hh_mono : StrictMono logWaveH := strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_logWaveH x).deriv]
    positivity
  have hTa : logWaveT logWaveA = 0 := by
    rw [logWaveT_apply, ha_sq]
    have h4 : 4 - Real.exp (-4) + Real.exp (-4) = (2 : ℝ) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), sub_self]
  refine ⟨ha_pos, hh_mono.strictMonoOn _, hh_diff.differentiableOn, ?_,
    fun x _ ↦ by simp [logWaveT_apply], hT_diff.differentiableOn, ?_, ?_, hTa,
    by linarith⟩
  · intro x _
    have hpos₁ : 0 < √(x ^ 2 + Real.exp (-4)) - x := by
      linarith [le_abs_self x, abs_lt_sqrt_sq_add_exp_neg_four x]
    have hpos₂ : 0 < √(x ^ 2 + Real.exp (-4)) + x := sqrt_sq_add_exp_neg_four_add_pos x
    have hprod :
        (√(x ^ 2 + Real.exp (-4)) - x) * (√(x ^ 2 + Real.exp (-4)) + x) = Real.exp (-4) := by
      have hsq : √(x ^ 2 + Real.exp (-4)) ^ 2 = x ^ 2 + Real.exp (-4) :=
        Real.sq_sqrt (by positivity)
      nlinarith
    have hsum : logWaveH (-x) + logWaveH x = 0 := by
      simp only [logWaveH_apply, neg_sq, ← sub_eq_add_neg]
      have hlog := Real.log_mul hpos₁.ne' hpos₂.ne'
      rw [hprod, Real.log_exp] at hlog
      linarith
    linarith
  · intro x hx y hy hxy
    simp only [logWaveT_apply]
    have hlt : √(x ^ 2 + Real.exp (-4)) < √(y ^ 2 + Real.exp (-4)) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hx.1, hy.1])
    linarith
  · intro x _
    have hs_pos : 0 < √(x ^ 2 + Real.exp (-4)) := Real.sqrt_pos.mpr (by positivity)
    rw [(hasDerivAt_logWaveT x).deriv, abs_div, abs_neg, abs_of_pos hs_pos, div_lt_one hs_pos]
    exact abs_lt_sqrt_sq_add_exp_neg_four x

/-- Existence of a space-time freezing PDE solution on $[-\mathrm{logWaveA}, \mathrm{logWaveA}]
\times \mathbb{R}$ realizing freezing time `logWaveT` and terminal velocity `logWaveH`. -/
theorem exists_freezing_pde_solution_logWave :
    ∃ σ μ : ℝ × ℝ → ℝ,
      ContinuousOn σ (Set.Icc (-logWaveA) logWaveA ×ˢ Set.univ) ∧
      ContinuousOn μ (Set.Icc (-logWaveA) logWaveA ×ˢ Set.univ) ∧
      (∀ x ∈ Set.Icc (-logWaveA) logWaveA, ∀ t : ℝ, 0 ≤ σ (x, t)) ∧
      (∀ x ∈ Set.Ioo (-logWaveA) logWaveA, ∀ t : ℝ, 0 < σ (x, t) →
        DifferentiableAt ℝ σ (x, t) ∧ DifferentiableAt ℝ μ (x, t) ∧
        deriv (fun s ↦ μ (x, s)) t = -deriv (fun y ↦ σ (y, t)) x ∧
        deriv (fun s ↦ σ (x, s)) t = -deriv (fun y ↦ μ (y, t)) x) ∧
      (∀ x ∈ Set.Icc (-logWaveA) logWaveA,
        ({t : ℝ | 0 ≤ t ∧ σ (x, t) = 0}).Nonempty ∧
        BddBelow {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} ∧
        sInf {t : ℝ | 0 ≤ t ∧ σ (x, t) = 0} = logWaveT x) ∧
      (∀ x ∈ Set.Icc (-logWaveA) logWaveA, μ (x, logWaveT x) = logWaveH x) := by
  obtain ⟨ha, hh_mono, hh_diff, hh_odd, hT_even, hT_diff, hT_anti, hT_deriv, _, hT_nonneg⟩ :=
    logWave_hypotheses
  exact exists_freezing_pde_solution ha hh_mono hh_diff hh_odd hT_even hT_diff hT_anti hT_deriv
    hT_nonneg

private theorem strictMonoOn_id_sub_logWaveT :
    StrictMonoOn (fun u ↦ u - logWaveT u) (Set.Icc (-logWaveA) logWaveA) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u ↦ u - logWaveT u) (1 - (-x / √(x ^ 2 + Real.exp (-4)))) x :=
    fun x ↦ (hasDerivAt_id x).sub (hasDerivAt_logWaveT x)
  refine (strictMono_of_deriv_pos fun x ↦ ?_).strictMonoOn _
  rw [(hd x).deriv, neg_div]
  have hs_pos : 0 < √(x ^ 2 + Real.exp (-4)) := Real.sqrt_pos.mpr (by positivity)
  have hlt : |x| / √(x ^ 2 + Real.exp (-4)) < 1 :=
    (div_lt_one hs_pos).mpr (abs_lt_sqrt_sq_add_exp_neg_four x)
  have hle : -(|x| / √(x ^ 2 + Real.exp (-4))) ≤ x / √(x ^ 2 + Real.exp (-4)) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_abs_le x) hs_pos.le
  linarith

private theorem invFunOn_logWaveT_spec {z : ℝ} (hz : z ∈ Set.Icc (-logWaveA) logWaveA) :
    let G := Function.invFunOn (fun u ↦ u - logWaveT u) (Set.Icc (-logWaveA) logWaveA)
    0 < z + 2 ∧
      √((G z) ^ 2 + Real.exp (-4)) + G z = z + 2 ∧
      G z = ((z + 2) ^ 2 - Real.exp (-4)) / (2 * (z + 2)) := by
  intro G
  obtain ⟨ha_pos, _, _, _, hT_even, hT_diff, _, _, hTa, _⟩ := logWave_hypotheses
  obtain ⟨_, ha_lt_two, _⟩ := logWaveA_pos_and_lt_two
  have hz_pos : 0 < z + 2 := by linarith [hz.1]
  have hz_mem : z ∈ Set.Icc (-logWaveA - logWaveT logWaveA) (logWaveA - logWaveT logWaveA) := by
    rwa [hTa, sub_zero, sub_zero]
  have hsub := invFunOn_id_sub_sub_apply ha_pos.le hT_even hT_diff.continuousOn
    strictMonoOn_id_sub_logWaveT hz_mem
  dsimp only at hsub
  rw [logWaveT_apply] at hsub
  have hsum : √((G z) ^ 2 + Real.exp (-4)) + G z = z + 2 := by linarith
  have hsqrt_eq : √((G z) ^ 2 + Real.exp (-4)) = z + 2 - G z := by linarith
  have hsq : (G z) ^ 2 + Real.exp (-4) = (z + 2 - G z) ^ 2 := by
    rw [← hsqrt_eq, Real.sq_sqrt (by positivity)]
  have hlin : 2 * (z + 2) * G z = (z + 2) ^ 2 - Real.exp (-4) := by linarith
  have hden : 2 * (z + 2) ≠ 0 := by positivity
  exact ⟨hz_pos, hsum, eq_div_of_mul_eq hden (by linarith)⟩

/-- On $[-\mathrm{logWaveA}, \mathrm{logWaveA}]$, $z + 2 > 0$ and the canonical wave profile
`freezingWaveProfile logWaveA logWaveH logWaveT z` equals $\log(z + 2) + 2$. -/
theorem freezingWaveProfile_logWave_eq {z : ℝ} (hz : z ∈ Set.Icc (-logWaveA) logWaveA) :
    0 < z + 2 ∧
      freezingWaveProfile logWaveA logWaveH logWaveT z = logWaveProfile z := by
  obtain ⟨_, _, _, _, _, _, _, _, hTa, _⟩ := logWave_hypotheses
  obtain ⟨hz_pos, hsum, _⟩ := invFunOn_logWaveT_spec hz
  refine ⟨hz_pos, ?_⟩
  have hz_le : z ≤ logWaveA - logWaveT logWaveA := by
    rw [hTa, sub_zero]
    exact hz.2
  rw [freezingWaveProfile_of_le hz_le, logWaveH_apply, hsum, logWaveProfile_apply]
  ring

/-- For $x \in [-\mathrm{logWaveA}, \mathrm{logWaveA}]$ and $0 \le t \le \mathrm{logWaveT}(x)$,
both logarithmic arguments $x - t + 2$ and $-x - t + 2$ are strictly positive and the canonical
freezing PDE solution satisfies
$\sigma(x, t) = \log(x - t + 2) + \log(-x - t + 2) + 4$ and
$\mu(x, t) = \log(x - t + 2) - \log(-x - t + 2)$. -/
theorem freezingStdDev_and_freezingMeanVel_logWave_eq {x t : ℝ}
    (hx : x ∈ Set.Icc (-logWaveA) logWaveA) (ht₀ : 0 ≤ t) (ht : t ≤ logWaveT x) :
    0 < x - t + 2 ∧
      0 < -x - t + 2 ∧
      freezingStdDev logWaveA logWaveH logWaveT (x, t) =
        Real.log (x - t + 2) + Real.log (-x - t + 2) + 4 ∧
      freezingMeanVel logWaveA logWaveH logWaveT (x, t) =
        Real.log (x - t + 2) - Real.log (-x - t + 2) := by
  obtain ⟨ha_pos, _, _, _, hT_even, _, _, _, hTa, _⟩ := logWave_hypotheses
  have hneg_a : -logWaveA ∈ Set.Icc (-logWaveA) logWaveA := ⟨le_rfl, by linarith⟩
  have hnx : -x ∈ Set.Icc (-logWaveA) logWaveA := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hT_neg_a : logWaveT (-logWaveA) = 0 := by
    rw [hT_even logWaveA ⟨by linarith, le_rfl⟩, hTa]
  have hz₁_lo : -logWaveA ≤ x - logWaveT x := by
    have h := strictMonoOn_id_sub_logWaveT.monotoneOn hneg_a hx hx.1
    linarith
  have hz₂_lo : -logWaveA ≤ -x - logWaveT x := by
    have h := strictMonoOn_id_sub_logWaveT.monotoneOn hneg_a hnx hnx.1
    rw [hT_even x hx] at h
    linarith
  have hz₁_mem : x - t ∈ Set.Icc (-logWaveA) logWaveA := ⟨by linarith, by linarith [hx.2]⟩
  have hz₂_mem : -x - t ∈ Set.Icc (-logWaveA) logWaveA := ⟨by linarith, by linarith [hx.1]⟩
  obtain ⟨hp₁, hf₁⟩ := freezingWaveProfile_logWave_eq hz₁_mem
  obtain ⟨hp₂, hf₂⟩ := freezingWaveProfile_logWave_eq hz₂_mem
  refine ⟨hp₁, hp₂, ?_, ?_⟩
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [freezingStdDev_of_lt (p := (x, t)) hlt, hf₁, hf₂, logWaveProfile_apply,
        logWaveProfile_apply]
      ring
    · rw [freezingStdDev_of_ge (p := (x, logWaveT x)) le_rfl]
      have harg₁ : x - logWaveT x + 2 = √(x ^ 2 + Real.exp (-4)) + x := by
        rw [logWaveT_apply]; ring
      have harg₂ : -x - logWaveT x + 2 = √(x ^ 2 + Real.exp (-4)) - x := by
        rw [logWaveT_apply]; ring
      have hprod :
          (x - logWaveT x + 2) * (-x - logWaveT x + 2) = Real.exp (-4) := by
        rw [harg₁, harg₂]
        have hsq : √(x ^ 2 + Real.exp (-4)) ^ 2 = x ^ 2 + Real.exp (-4) :=
          Real.sq_sqrt (by positivity)
        nlinarith
      have hlog := Real.log_mul hp₁.ne' hp₂.ne'
      rw [hprod, Real.log_exp] at hlog
      linarith
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [freezingMeanVel_of_lt (p := (x, t)) hlt, hf₁, hf₂, logWaveProfile_apply,
        logWaveProfile_apply]
      ring
    · rw [freezingMeanVel_of_ge (p := (x, logWaveT x)) le_rfl, logWaveH_apply]
      have harg₁ : x - logWaveT x + 2 = √(x ^ 2 + Real.exp (-4)) + x := by
        rw [logWaveT_apply]; ring
      have harg₂ : -x - logWaveT x + 2 = √(x ^ 2 + Real.exp (-4)) - x := by
        rw [logWaveT_apply]; ring
      have hprod :
          (x - logWaveT x + 2) * (-x - logWaveT x + 2) = Real.exp (-4) := by
        rw [harg₁, harg₂]
        have hsq : √(x ^ 2 + Real.exp (-4)) ^ 2 = x ^ 2 + Real.exp (-4) :=
          Real.sq_sqrt (by positivity)
        nlinarith
      have hlog := Real.log_mul hp₁.ne' hp₂.ne'
      rw [hprod, Real.log_exp] at hlog
      rw [← harg₁]
      linarith

/-- Initial profiles at $t = 0$ on $[-\mathrm{logWaveA}, \mathrm{logWaveA}]$: $0 \le
\mathrm{logWaveT}(x)$, $2 - x > 0$, $x + 2 > 0$, $\sigma(x, 0) = \log(2 - x) + \log(x + 2) + 4$,
and $\mu(x, 0) = \log(x + 2) - \log(2 - x)$. -/
theorem freezingStdDev_and_freezingMeanVel_logWave_zero {x : ℝ}
    (hx : x ∈ Set.Icc (-logWaveA) logWaveA) :
    0 ≤ logWaveT x ∧
      0 < 2 - x ∧
      0 < x + 2 ∧
      freezingStdDev logWaveA logWaveH logWaveT (x, 0) =
        Real.log (2 - x) + Real.log (x + 2) + 4 ∧
      freezingMeanVel logWaveA logWaveH logWaveT (x, 0) =
        Real.log (x + 2) - Real.log (2 - x) := by
  obtain ⟨ha_pos, _, _, _, hT_even, _, hT_anti, _, hTa, _⟩ := logWave_hypotheses
  have hTx_nonneg : 0 ≤ logWaveT x := by
    have habs_mem : |x| ∈ Set.Icc 0 logWaveA := ⟨abs_nonneg x, abs_le.mpr hx⟩
    have hTabs : logWaveT |x| = logWaveT x := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, hT_even x hx]
    rw [← hTabs, ← hTa]
    rcases eq_or_lt_of_le habs_mem.2 with heq | hlt
    · rw [heq]
    · exact (hT_anti habs_mem ⟨ha_pos.le, le_rfl⟩ hlt).le
  obtain ⟨hp₁, hp₂, hσ, hμ⟩ :=
    freezingStdDev_and_freezingMeanVel_logWave_eq hx le_rfl hTx_nonneg
  have h1 : x - (0 : ℝ) + 2 = x + 2 := by ring
  have h2 : -x - (0 : ℝ) + 2 = 2 - x := by ring
  rw [h1] at hp₁ hσ hμ
  rw [h2] at hp₂ hσ hμ
  exact ⟨hTx_nonneg, hp₂, hp₁, by linarith, hμ⟩

/-- Disproof of the unguarded $t \ge 0$ domain for the logarithmic formulas: at
$x = 0 \in [-\mathrm{logWaveA}, \mathrm{logWaveA}]$ and $t = 2 - \tfrac{1}{2} e^{-2} >
\mathrm{logWaveT}(0) \ge 0$, both $0 - t + 2$ and $-0 - t + 2$ are strictly positive yet
$\log(0 - t + 2) + \log(-0 - t + 2) + 4 < 0$, while
`freezingStdDev logWaveA logWaveH logWaveT (0, t) = 0`. -/
theorem not_logWave_formulas_for_all_nonneg_t :
    let x : ℝ := 0
    let t : ℝ := 2 - Real.exp (-2) / 2
    x ∈ Set.Icc (-logWaveA) logWaveA ∧
      0 ≤ logWaveT x ∧
      logWaveT x < t ∧
      0 < x - t + 2 ∧
      0 < -x - t + 2 ∧
      Real.log (x - t + 2) + Real.log (-x - t + 2) + 4 < 0 ∧
      freezingStdDev logWaveA logWaveH logWaveT (x, t) = 0 ∧
      freezingStdDev logWaveA logWaveH logWaveT (x, t) ≠
        Real.log (x - t + 2) + Real.log (-x - t + 2) + 4 := by
  intro x t
  obtain ⟨ha_pos, _⟩ := logWaveA_pos_and_lt_two
  have hx_mem : x ∈ Set.Icc (-logWaveA) logWaveA :=
    ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hexp_lt_one : Real.exp (-2) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 0)
  have hT0 : logWaveT x = 2 - Real.exp (-2) := by
    dsimp only [x]
    rw [logWaveT_apply]
    have hsq : (0 : ℝ) ^ 2 + Real.exp (-4) = (Real.exp (-2)) ^ 2 := by
      rw [zero_pow two_ne_zero, zero_add, sq, ← Real.exp_add]
      norm_num
    rw [hsq, Real.sqrt_sq hexp_pos.le]
  have hT0_nonneg : 0 ≤ logWaveT x := by linarith
  have hT0_lt_t : logWaveT x < t := by dsimp only [t]; linarith
  have harg : x - t + 2 = Real.exp (-2) / 2 := by dsimp only [x, t]; ring
  have harg' : -x - t + 2 = Real.exp (-2) / 2 := by dsimp only [x, t]; ring
  have harg_pos : 0 < Real.exp (-2) / 2 := half_pos hexp_pos
  have hlog_val : Real.log (Real.exp (-2) / 2) = -2 - Real.log 2 := by
    rw [Real.log_div hexp_pos.ne' two_ne_zero, Real.log_exp]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_neg : Real.log (x - t + 2) + Real.log (-x - t + 2) + 4 < 0 := by
    rw [harg, harg', hlog_val]
    linarith
  have hσ_zero : freezingStdDev logWaveA logWaveH logWaveT (x, t) = 0 :=
    freezingStdDev_of_ge (p := (x, t)) hT0_lt_t.le
  exact ⟨hx_mem, hT0_nonneg, hT0_lt_t, harg ▸ harg_pos, harg' ▸ harg_pos, hsum_neg, hσ_zero,
    by linarith⟩

/-- Functional-equation properties of `logWaveFreezingF`: it coincides globally with
`quadraticFreezing 1 2 (1 - Real.exp (-4) / 4)`, solves $F(x + F(x)) = -F(x)$ globally on
$\mathbb{R}$ and as a domain-invariant solution on $[-\mathrm{logWaveA} / 2, \mathrm{logWaveA} /
2]$, and agrees on $[-\mathrm{logWaveA} / 2, \mathrm{logWaveA} / 2]$ with
$-\mathrm{invFunOn}(u \mapsto u - \mathrm{logWaveT}(u), [-\mathrm{logWaveA}, \mathrm{logWaveA}])
(2x)$ (where $4x + 4 \neq 0$). -/
theorem logWaveFreezingF_spec :
    logWaveFreezingF = quadraticFreezing 1 2 (1 - Real.exp (-4) / 4) ∧
      IsFreezingEq logWaveFreezingF ∧
      IsFreezingEqOn logWaveFreezingF (Set.Icc (-logWaveA / 2) (logWaveA / 2)) ∧
      ∀ x ∈ Set.Icc (-logWaveA / 2) (logWaveA / 2),
        4 * x + 4 ≠ 0 ∧
        logWaveFreezingF x =
          -Function.invFunOn (fun u ↦ u - logWaveT u) (Set.Icc (-logWaveA) logWaveA) (2 * x) := by
  have heq : logWaveFreezingF = quadraticFreezing 1 2 (1 - Real.exp (-4) / 4) := by
    ext x
    by_cases hx : x = -1
    · subst hx
      rw [logWaveFreezingF_neg_one, quadraticFreezing_apply_eq_zero (by ring)]
    · have hden₁ : 2 * (1 : ℝ) * x + 2 ≠ 0 := fun h ↦ hx (by linarith)
      have hden₂ : 4 * x + 4 ≠ 0 := fun h ↦ hx (by linarith)
      rw [logWaveFreezingF_of_ne_neg_one hx, quadraticFreezing_apply_ne_zero hden₁]
      field_simp [hden₁, hden₂]
      ring
  have hΔ : (2 : ℝ) ^ 2 - 4 * 1 * (1 - Real.exp (-4) / 4) ≠ 0 := by
    have h : (2 : ℝ) ^ 2 - 4 * 1 * (1 - Real.exp (-4) / 4) = Real.exp (-4) := by ring
    rw [h]
    exact (Real.exp_pos (-4)).ne'
  have hGlobal : IsFreezingEq logWaveFreezingF := by
    rw [heq]
    exact isFreezingEq_quadraticFreezing hΔ
  obtain ⟨ha_pos, _, _, _, hT_even, hT_diff, _, _, hTa, _⟩ := logWave_hypotheses
  obtain ⟨_, ha_lt_two, _⟩ := logWaveA_pos_and_lt_two
  have hGen :
      IsFreezingGeneratorOn
        (Function.invFunOn (fun u ↦ u - logWaveT u) (Set.Icc (-logWaveA) logWaveA))
        (Set.Icc (-logWaveA) logWaveA) := by
    simpa only [hTa, sub_zero] using
      isFreezingGeneratorOn_invFunOn_id_sub ha_pos.le hT_even hT_diff.continuousOn
        strictMonoOn_id_sub_logWaveT
  have hSetEq :
      {x : ℝ | 2 * x ∈ Set.Icc (-logWaveA) logWaveA} =
        Set.Icc (-logWaveA / 2) (logWaveA / 2) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hAgree :
      ∀ x ∈ Set.Icc (-logWaveA / 2) (logWaveA / 2),
        4 * x + 4 ≠ 0 ∧
        logWaveFreezingF x =
          -Function.invFunOn (fun u ↦ u - logWaveT u) (Set.Icc (-logWaveA) logWaveA) (2 * x) := by
    intro x hx
    have hx_gt : -1 < x := by linarith [hx.1]
    have hx_ne : x ≠ -1 := ne_of_gt hx_gt
    have hden : 4 * x + 4 ≠ 0 := by linarith
    have h2x : 2 * x ∈ Set.Icc (-logWaveA) logWaveA := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨_, _, hG⟩ := invFunOn_logWaveT_spec h2x
    refine ⟨hden, ?_⟩
    rw [logWaveFreezingF_of_ne_neg_one hx_ne, hG]
    field_simp [hden]
    ring
  have hOnNegG :
      IsFreezingEqOn
        (fun x ↦
          -Function.invFunOn (fun u ↦ u - logWaveT u) (Set.Icc (-logWaveA) logWaveA) (2 * x))
        (Set.Icc (-logWaveA / 2) (logWaveA / 2)) := by
    rw [← hSetEq]
    exact isFreezingEqOn_neg_comp_mul_two_iff_isFreezingGeneratorOn.mpr hGen
  have hOn : IsFreezingEqOn logWaveFreezingF (Set.Icc (-logWaveA / 2) (logWaveA / 2)) := by
    rw [isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap]
    refine (isInvolutionOn_congr (φ₁ := freezingAssocMap
      (fun x ↦ -Function.invFunOn (fun u ↦ u - logWaveT u) (Set.Icc (-logWaveA) logWaveA) (2 * x)))
      fun x hx ↦ ?_).mp
        (isFreezingEqOn_iff_isInvolutionOn_freezingAssocMap.mp hOnNegG)
    simp only [freezingAssocMap_apply, (hAgree x hx).2]
  exact ⟨heq, hGlobal, hOn, hAgree⟩

end LogWaveExample

section SimultaneousExample

/-- Tent traveling-wave profile $f(x) = 1 + x$ for $x \le 0$ and $1 - x$ for $x > 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simultaneousWaveProfile (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 + x else 1 - x

/-- Definitional unfolding of `simultaneousWaveProfile`. -/
theorem simultaneousWaveProfile_def :
    simultaneousWaveProfile = fun x ↦ if x ≤ 0 then 1 + x else 1 - x :=
  rfl

/-- Evaluation of `simultaneousWaveProfile` for $x \le 0$. -/
theorem simultaneousWaveProfile_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    simultaneousWaveProfile x = 1 + x :=
  ite_eq_left hx

/-- Evaluation of `simultaneousWaveProfile` for $x > 0$. -/
theorem simultaneousWaveProfile_of_pos {x : ℝ} (hx : 0 < x) :
    simultaneousWaveProfile x = 1 - x :=
  ite_eq_right (not_le_of_gt hx)

/-- Closed-form identity `simultaneousWaveProfile x = 1 - |x|` on $\mathbb{R}$. -/
@[simp, grind =]
theorem simultaneousWaveProfile_eq_one_sub_abs (x : ℝ) :
    simultaneousWaveProfile x = 1 - |x| := by
  rcases le_or_gt x 0 with hx | hx
  · rw [simultaneousWaveProfile_of_nonpos hx, abs_of_nonpos hx]
    ring
  · rw [simultaneousWaveProfile_of_pos hx, abs_of_pos hx]

/-- Space-time standard deviation $\sigma(x, t)$ for simultaneous freezing on $(-1, 1)$ at terminal
time $T(x) = 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simultaneousStdDev (p : ℝ × ℝ) : ℝ :=
  if p.2 < 1 then (if p.2 < |p.1| then 2 - 2 * |p.1| else 2 - 2 * p.2) else 0

/-- Definitional unfolding of `simultaneousStdDev`. -/
theorem simultaneousStdDev_def (p : ℝ × ℝ) :
    simultaneousStdDev p =
      if p.2 < 1 then (if p.2 < |p.1| then 2 - 2 * |p.1| else 2 - 2 * p.2) else 0 :=
  rfl

/-- Space-time mean velocity $\mu(x, t)$ for simultaneous freezing on $(-1, 1)$ with terminal
velocity $h(x) = 2x$ at $T(x) = 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simultaneousMeanVel (p : ℝ × ℝ) : ℝ :=
  if p.2 < 1 then
    (if p.2 < p.1 then 2 * p.2 else if p.2 < -p.1 then -2 * p.2 else 2 * p.1)
  else
    2 * p.1

/-- Definitional unfolding of `simultaneousMeanVel`. -/
theorem simultaneousMeanVel_def (p : ℝ × ℝ) :
    simultaneousMeanVel p =
      if p.2 < 1 then
        (if p.2 < p.1 then 2 * p.2 else if p.2 < -p.1 then -2 * p.2 else 2 * p.1)
      else
        2 * p.1 :=
  rfl

/-- Disproof of the unsigned $\mu(x, t) = 2t$ formula for $|x| > t$: at $x = -1/2 \in (-1, 1)$ and
$t = 1/4 \ge 0$, we have $|x| > t$, yet
$f(x - t) - f(-x - t) = -1/2 = -2t \neq 2t$. -/
theorem not_simultaneousMeanVel_two_mul_t_of_neg :
    let x : ℝ := -1 / 2
    let t : ℝ := 1 / 4
    x ∈ Set.Ioo (-1) 1 ∧
      0 ≤ t ∧
      t < |x| ∧
      simultaneousWaveProfile (x - t) - simultaneousWaveProfile (-x - t) = -1 / 2 ∧
      simultaneousWaveProfile (x - t) - simultaneousWaveProfile (-x - t) = -2 * t ∧
      simultaneousWaveProfile (x - t) - simultaneousWaveProfile (-x - t) ≠ 2 * t := by
  intro x t
  refine ⟨by norm_num [x], by norm_num [t], by norm_num [x, t], ?_, ?_, ?_⟩ <;>
    norm_num [x, t, simultaneousWaveProfile_eq_one_sub_abs]

/-- Disproof of the unguarded $t \ge 0$ formula for $\sigma(x, t)$ without $t \le 1$: at
$x = 0 \in (-1, 1)$ and $t = 2 \ge 0$, both $f(0 - 2) + f(-0 - 2)$ and $2 - 2t$ equal $-2 < 0$. -/
theorem not_simultaneousStdDev_formula_for_all_nonneg_t :
    let x : ℝ := 0
    let t : ℝ := 2
    x ∈ Set.Ioo (-1) 1 ∧
      0 ≤ t ∧
      |x| ≤ t ∧
      simultaneousWaveProfile (x - t) + simultaneousWaveProfile (-x - t) = -2 ∧
      2 - 2 * t = -2 ∧
      simultaneousWaveProfile (x - t) + simultaneousWaveProfile (-x - t) < 0 ∧
      2 - 2 * t < 0 := by
  intro x t
  refine ⟨by norm_num [x], by norm_num [t], by norm_num [x, t], ?_, ?_, ?_, ?_⟩ <;>
    norm_num [x, t, simultaneousWaveProfile_eq_one_sub_abs]

/-- Traveling-wave superposition identities for $x \in (-1, 1)$ and $t \in [0, 1]$:
$f(x - t) + f(-x - t) = \mathrm{simultaneousStdDev}(x, t)$ and
$f(x - t) - f(-x - t) = \mathrm{simultaneousMeanVel}(x, t)$. -/
theorem simultaneousStdDev_and_simultaneousMeanVel_eq_wave {x t : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) (ht : t ∈ Set.Icc 0 1) :
    simultaneousWaveProfile (x - t) + simultaneousWaveProfile (-x - t) =
        simultaneousStdDev (x, t) ∧
      simultaneousWaveProfile (x - t) - simultaneousWaveProfile (-x - t) =
        simultaneousMeanVel (x, t) := by
  have ht0 : 0 ≤ t := ht.1
  simp only [simultaneousWaveProfile_eq_one_sub_abs, simultaneousStdDev_def,
    simultaneousMeanVel_def]
  rcases lt_or_eq_of_le ht.2 with ht1 | rfl
  · rw [ite_eq_left ht1, ite_eq_left ht1]
    constructor
    · by_cases htx : t < |x|
      · rw [ite_eq_left htx]
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at htx ⊢
          rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
          ring
        · rw [abs_of_neg hx0] at htx ⊢
          rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
          ring
      · rw [ite_eq_right htx]
        have habs : |x| ≤ t := le_of_not_gt htx
        obtain ⟨hnx_le, hx_le⟩ := abs_le.mp habs
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
    · by_cases h1 : t < x
      · rw [ite_eq_left h1, abs_of_pos (by linarith), abs_of_neg (by linarith)]
        ring
      · rw [ite_eq_right h1]
        by_cases h2 : t < -x
        · rw [ite_eq_left h2, abs_of_neg (by linarith), abs_of_pos (by linarith)]
          ring
        · rw [ite_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          ring
  · rw [ite_eq_right (lt_irrefl (1 : ℝ)), ite_eq_right (lt_irrefl (1 : ℝ)),
      abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hx.1])]
    exact ⟨by ring, by ring⟩

private theorem simultaneousStdDev_eq_closed_form {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-1) 1 ×ˢ Set.Ici 0) :
    simultaneousStdDev p = max 0 (2 - 2 * max |p.1| p.2) := by
  rcases p with ⟨x, t⟩
  obtain ⟨hx, ht⟩ := hp
  have habs : |x| ≤ 1 := abs_le.mpr hx
  simp only [simultaneousStdDev_def]
  by_cases ht1 : t < 1
  · rw [ite_eq_left ht1]
    by_cases htx : t < |x|
    · rw [ite_eq_left htx, max_eq_left htx.le, max_eq_right (by linarith)]
    · have hle : |x| ≤ t := le_of_not_gt htx
      rw [ite_eq_right htx, max_eq_right hle, max_eq_right (by linarith)]
  · have hge : 1 ≤ t := le_of_not_gt ht1
    rw [ite_eq_right ht1, max_eq_right (habs.trans hge), max_eq_left (by linarith)]

private theorem simultaneousMeanVel_eq_closed_form {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-1) 1 ×ˢ Set.Ici 0) :
    simultaneousMeanVel p = max (-2 * p.2) (min (2 * p.2) (2 * p.1)) := by
  rcases p with ⟨x, t⟩
  obtain ⟨hx, ht⟩ := hp
  have ht0 : 0 ≤ t := ht
  simp only [simultaneousMeanVel_def]
  by_cases ht1 : t < 1
  · rw [ite_eq_left ht1]
    by_cases h1 : t < x
    · rw [ite_eq_left h1, min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [ite_eq_right h1]
      by_cases h2 : t < -x
      · rw [ite_eq_left h2, min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [ite_eq_right h2, min_eq_right (by linarith), max_eq_right (by linarith)]
  · have hge : 1 ≤ t := le_of_not_gt ht1
    rw [ite_eq_right ht1, min_eq_right (by linarith [hx.2]), max_eq_right (by linarith [hx.1])]

private theorem differentiableAt_simultaneousWaveProfile {z : ℝ} (hz : z ≠ 0) :
    DifferentiableAt ℝ simultaneousWaveProfile z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · refine ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with w hw
    exact simultaneousWaveProfile_of_nonpos hw.le
  · refine ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with w hw
    exact simultaneousWaveProfile_of_pos hw

/-- Complete repaired specification of simultaneous freezing on $(-1, 1)$: continuity of
`simultaneousStdDev` and `simultaneousMeanVel` on $[-1, 1] \times [0, \infty)$, nonnegativity,
strict positivity iff $t < 1$, initial profiles $\sigma(x, 0) = 2 - 2|x|$ and $\mu(x, 0) = 0$,
simultaneous first freezing time $\inf \{t \ge 0 \mid \sigma(x, t) = 0\} = 1$, terminal velocity
$\mu(x, 1) = 2x$, and direct satisfaction of the freezing PDE system on all three open space-time
subregions where $\sigma > 0$ and the wave characteristics avoid the corner $z = 0$. -/
theorem simultaneousStdDev_and_simultaneousMeanVel_spec :
    ContinuousOn simultaneousStdDev (Set.Icc (-1) 1 ×ˢ Set.Ici 0) ∧
      ContinuousOn simultaneousMeanVel (Set.Icc (-1) 1 ×ˢ Set.Ici 0) ∧
      (∀ x ∈ Set.Icc (-1) 1, ∀ t : ℝ, 0 ≤ t → 0 ≤ simultaneousStdDev (x, t)) ∧
      (∀ x ∈ Set.Ioo (-1) 1, ∀ t : ℝ, 0 ≤ t → (0 < simultaneousStdDev (x, t) ↔ t < 1)) ∧
      (∀ x ∈ Set.Ioo (-1) 1,
        simultaneousStdDev (x, 0) = 2 - 2 * |x| ∧ simultaneousMeanVel (x, 0) = 0) ∧
      (∀ x ∈ Set.Ioo (-1) 1,
        ({t : ℝ | 0 ≤ t ∧ simultaneousStdDev (x, t) = 0}).Nonempty ∧
        BddBelow {t : ℝ | 0 ≤ t ∧ simultaneousStdDev (x, t) = 0} ∧
        sInf {t : ℝ | 0 ≤ t ∧ simultaneousStdDev (x, t) = 0} = 1 ∧
        simultaneousMeanVel (x, 1) = 2 * x) ∧
      (∀ x ∈ Set.Ioo (-1) 1, ∀ t : ℝ, 0 < t →
        (t < x ∨ t < -x ∨ (|x| < t ∧ t < 1)) →
        DifferentiableAt ℝ simultaneousStdDev (x, t) ∧
        DifferentiableAt ℝ simultaneousMeanVel (x, t) ∧
        deriv (fun s ↦ simultaneousMeanVel (x, s)) t =
          -deriv (fun y ↦ simultaneousStdDev (y, t)) x ∧
        deriv (fun s ↦ simultaneousStdDev (x, s)) t =
          -deriv (fun y ↦ simultaneousMeanVel (y, t)) x) := by
  have hσ_cont : ContinuousOn simultaneousStdDev (Set.Icc (-1) 1 ×ˢ Set.Ici 0) := by
    have hc : Continuous fun p : ℝ × ℝ ↦ max 0 (2 - 2 * max |p.1| p.2) := by fun_prop
    exact hc.continuousOn.congr fun p hp ↦ simultaneousStdDev_eq_closed_form hp
  have hμ_cont : ContinuousOn simultaneousMeanVel (Set.Icc (-1) 1 ×ˢ Set.Ici 0) := by
    have hc : Continuous fun p : ℝ × ℝ ↦ max (-2 * p.2) (min (2 * p.2) (2 * p.1)) := by fun_prop
    exact hc.continuousOn.congr fun p hp ↦ simultaneousMeanVel_eq_closed_form hp
  have hσ_nonneg : ∀ x ∈ Set.Icc (-1) 1, ∀ t : ℝ, 0 ≤ t → 0 ≤ simultaneousStdDev (x, t) := by
    intro x hx t ht
    rw [simultaneousStdDev_eq_closed_form (p := (x, t)) ⟨hx, ht⟩]
    exact le_max_left _ _
  have hσ_pos_iff :
      ∀ x ∈ Set.Ioo (-1) 1, ∀ t : ℝ, 0 ≤ t → (0 < simultaneousStdDev (x, t) ↔ t < 1) := by
    intro x hx t _
    have habs : |x| < 1 := abs_lt.mpr hx
    simp only [simultaneousStdDev_def]
    by_cases ht1 : t < 1
    · rw [ite_eq_left ht1]
      refine ⟨fun _ ↦ ht1, fun _ ↦ ?_⟩
      by_cases htx : t < |x|
      · rw [ite_eq_left htx]; linarith
      · rw [ite_eq_right htx]; linarith
    · rw [ite_eq_right ht1]
      exact ⟨fun h0 ↦ (lt_irrefl (0 : ℝ) h0).elim, fun hlt ↦ (ht1 hlt).elim⟩
  refine ⟨hσ_cont, hμ_cont, hσ_nonneg, hσ_pos_iff, ?_, ?_, ?_⟩
  · intro x hx
    have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨hσ0, hμ0⟩ := simultaneousStdDev_and_simultaneousMeanVel_eq_wave hx h0
    rw [← hσ0, ← hμ0, sub_zero, sub_zero, simultaneousWaveProfile_eq_one_sub_abs,
      simultaneousWaveProfile_eq_one_sub_abs, abs_neg]
    exact ⟨by ring, by ring⟩
  · intro x hx
    have h1_mem : (1 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ simultaneousStdDev (x, t) = 0} := by
      refine ⟨zero_le_one, ?_⟩
      rw [simultaneousStdDev_def, ite_eq_right (lt_irrefl (1 : ℝ))]
    have h_least : IsLeast {t : ℝ | 0 ≤ t ∧ simultaneousStdDev (x, t) = 0} 1 := by
      refine ⟨h1_mem, fun t ⟨ht0, ht_zero⟩ ↦ ?_⟩
      by_contra hnot
      have hpos : 0 < simultaneousStdDev (x, t) :=
        (hσ_pos_iff x hx t ht0).mpr (lt_of_not_ge hnot)
      linarith
    have hμ1 : simultaneousMeanVel (x, 1) = 2 * x := by
      rw [simultaneousMeanVel_def, ite_eq_right (lt_irrefl (1 : ℝ))]
    exact ⟨⟨1, h1_mem⟩, ⟨0, fun _ ht ↦ ht.1⟩, h_least.csInf_eq, hμ1⟩
  · intro x hx t ht0 hreg
    have ht1 : t < 1 := by
      rcases hreg with htx | htnx | ⟨_, ht1⟩
      · linarith [hx.2]
      · linarith [hx.1]
      · exact ht1
    have hne₁ : x - t ≠ 0 := by
      rcases hreg with htx | htnx | ⟨hab, _⟩
      · linarith
      · linarith
      · linarith [(abs_lt.mp hab).2]
    have hne₂ : -x - t ≠ 0 := by
      rcases hreg with htx | htnx | ⟨hab, _⟩
      · linarith
      · linarith
      · linarith [(abs_lt.mp hab).1]
    obtain ⟨hd_σ, hd_μ, hpde₁, hpde₂⟩ :=
      travelingWave_freezing_pde (differentiableAt_simultaneousWaveProfile hne₁)
        (differentiableAt_simultaneousWaveProfile hne₂)
    have hU : Set.Ioo (-1) 1 ×ˢ Set.Ioo 0 1 ∈ nhds (x, t) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, ⟨ht0, ht1⟩⟩
    have hσ_ev : simultaneousStdDev =ᶠ[nhds (x, t)]
        fun p ↦ simultaneousWaveProfile (p.1 - p.2) + simultaneousWaveProfile (-p.1 - p.2) := by
      filter_upwards [hU] with p ⟨hpx, hpt⟩
      exact (simultaneousStdDev_and_simultaneousMeanVel_eq_wave hpx
        (Set.Ioo_subset_Icc_self hpt)).1.symm
    have hμ_ev : simultaneousMeanVel =ᶠ[nhds (x, t)]
        fun p ↦ simultaneousWaveProfile (p.1 - p.2) - simultaneousWaveProfile (-p.1 - p.2) := by
      filter_upwards [hU] with p ⟨hpx, hpt⟩
      exact (simultaneousStdDev_and_simultaneousMeanVel_eq_wave hpx
        (Set.Ioo_subset_Icc_self hpt)).2.symm
    have hμ_s_ev : (fun s ↦ simultaneousMeanVel (x, s)) =ᶠ[nhds t]
        fun s ↦ simultaneousWaveProfile (x - s) - simultaneousWaveProfile (-x - s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with s hs
      exact (simultaneousStdDev_and_simultaneousMeanVel_eq_wave hx
        (Set.Ioo_subset_Icc_self hs)).2.symm
    have hσ_s_ev : (fun s ↦ simultaneousStdDev (x, s)) =ᶠ[nhds t]
        fun s ↦ simultaneousWaveProfile (x - s) + simultaneousWaveProfile (-x - s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with s hs
      exact (simultaneousStdDev_and_simultaneousMeanVel_eq_wave hx
        (Set.Ioo_subset_Icc_self hs)).1.symm
    have hσ_y_ev : (fun y ↦ simultaneousStdDev (y, t)) =ᶠ[nhds x]
        fun y ↦ simultaneousWaveProfile (y - t) + simultaneousWaveProfile (-y - t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (simultaneousStdDev_and_simultaneousMeanVel_eq_wave hy ⟨ht0.le, ht1.le⟩).1.symm
    have hμ_y_ev : (fun y ↦ simultaneousMeanVel (y, t)) =ᶠ[nhds x]
        fun y ↦ simultaneousWaveProfile (y - t) - simultaneousWaveProfile (-y - t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (simultaneousStdDev_and_simultaneousMeanVel_eq_wave hy ⟨ht0.le, ht1.le⟩).2.symm
    refine ⟨hd_σ.congr_of_eventuallyEq hσ_ev, hd_μ.congr_of_eventuallyEq hμ_ev, ?_, ?_⟩
    · rw [hμ_s_ev.deriv_eq, hσ_y_ev.deriv_eq]
      exact hpde₁
    · rw [hσ_s_ev.deriv_eq, hμ_y_ev.deriv_eq]
      exact hpde₂

/-- Functional-equation representation for simultaneous freezing at $T(x) = 1$: the affine function
$F(x) = -2(x + 1/2)$ equals `freezingShift (1 / 2) (fun x ↦ -2 * x)` and
`fun x ↦ -Function.invFun (fun u ↦ u - 1) (2 * x)`, and solves $F(x + F(x)) = -F(x)$ globally on
$\mathbb{R}$. -/
theorem simultaneousFreezingF_spec :
    (fun x : ℝ ↦ -2 * (x + 1 / 2)) = freezingShift (1 / 2) (fun x ↦ -2 * x) ∧
      (fun x : ℝ ↦ -2 * (x + 1 / 2)) =
        (fun x : ℝ ↦ -Function.invFun (fun u : ℝ ↦ u - 1) (2 * x)) ∧
      IsFreezingEq (fun x : ℝ ↦ -2 * (x + 1 / 2)) := by
  refine ⟨?_, ?_, isFreezingEq_neg_two_mul_add (1 / 2)⟩
  · ext x
    rw [freezingShift_apply]
    ring
  · ext x
    have hinj : Function.Injective (fun u : ℝ ↦ u - 1) := fun u v h ↦ by linarith
    have hinv : Function.invFun (fun u : ℝ ↦ u - 1) (2 * x) = 2 * x + 1 := by
      have h := Function.leftInverse_invFun hinj (2 * x + 1)
      simpa only [add_sub_cancel_right] using h
    rw [hinv]
    ring

end SimultaneousExample

end Papers.arxiv_2205_03141
