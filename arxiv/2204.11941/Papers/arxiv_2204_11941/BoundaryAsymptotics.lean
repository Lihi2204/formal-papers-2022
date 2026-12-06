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

public import Papers.arxiv_2204_11941.AsymptoticExtinction
public import Papers.arxiv_2204_11941.BicriticalAsymptotics

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Boundary Parameter Regimes for the Backward Kolmogorov System and Extinction Asymptotics

Formalizes the closed-form solutions to `SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB` and
large-time extinction asymptotics from Nam H. Nguyen and Marek Kimmel, *Stochastic Models of Stem
Cells and Their Descendants under Different Criticality Assumptions* (`arXiv:2204.11941`), at the
boundary parameter loci lying outside the generic denominator hypotheses of Theorems 1(a)–(c) and
2(a)–(c):

1. **Theorem 1(a) and 2(a) at $\mu = 1$ ($4\lambda_A = \lambda_B$, $\alpha = 1/2$, $p = 1/2$)**:
   `bicriticalFAMuOne`, `theorem1a_bicritical_mu_one_pgf`,
   `theorem2a_bicritical_backward_asymptotics_of_mu_eq_one`, and
   `witness_theorem1a_and_2a_mu_eq_one_interior`.
2. **Theorem 1(b) and 2(b) at $\alpha = 1$ ($p = 1/2$)**:
   `subcriticalAAlphaOneFA`, `theorem1b_alpha_eq_one_pgf`, and
   `theorem2b_subcriticalA_backward_asymptotics_of_alpha_eq_one`.
3. **Theorem 1(c) and 2(c) at $p = 0$ and at $\alpha = 1$ ($0 < p < q$)**:
   `theorem2c_supercriticalB_backward_asymptotics_of_p_eq_zero`, `supercriticalBAlphaOneFA`,
   `theorem1c_alpha_eq_one_pgf`, and
   `theorem2c_supercriticalB_backward_asymptotics_of_alpha_eq_one`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_11941.bicriticalMuOneConstC`,
  `Papers.arxiv_2204_11941.bicriticalFAMuOne`,
  `Papers.arxiv_2204_11941.theorem1a_bicritical_mu_one_pgf`,
  `Papers.arxiv_2204_11941.theorem2a_bicritical_backward_asymptotics_of_mu_eq_one`,
  `Papers.arxiv_2204_11941.witness_theorem1a_and_2a_mu_eq_one_interior`.
- `Papers.arxiv_2204_11941.subcriticalAAlphaOneFA`,
  `Papers.arxiv_2204_11941.theorem1b_alpha_eq_one_pgf`,
  `Papers.arxiv_2204_11941.theorem2b_subcriticalA_backward_asymptotics_of_alpha_eq_one`.
- `Papers.arxiv_2204_11941.theorem2c_supercriticalB_backward_asymptotics_of_p_eq_zero`,
  `Papers.arxiv_2204_11941.supercriticalBAlphaOneFA`,
  `Papers.arxiv_2204_11941.theorem1c_alpha_eq_one_pgf`,
  `Papers.arxiv_2204_11941.theorem2c_supercriticalB_backward_asymptotics_of_alpha_eq_one`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Interval Topology Real

namespace Papers.arxiv_2204_11941

/-! ### 1. Shared real-analytic calculus and asymptotic helpers -/

private lemma hasDerivAt_ofReal_complex (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
  (Complex.ofRealCLM.hasDerivAt (x := t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma tendsto_id_mul_exp_neg_mul_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
  rw [mul_zero] at h1
  refine h1.congr fun t ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, neg_mul]

private lemma integral_exp_mul (r a b : ℝ) (hr : r ≠ 0) :
    ∫ s in a..b, Real.exp (r * s) = (Real.exp (r * b) - Real.exp (r * a)) / r := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ Real.exp (r * u) / r) (Real.exp (r * s)) s := fun s _ ↦
    (((hasDerivAt_id' s).const_mul r).congr_deriv (mul_one r)).exp.div_const r |>.congr_deriv
      (by field_simp [hr])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable a b)]
  ring

private lemma integral_exp_neg_sub_le {c a t : ℝ} (hc : 0 < c) :
    ∫ s in a..t, Real.exp (-c * (t - s)) ≤ 1 / c := by
  have hd : ∀ s ∈ uIcc a t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-c * (t - u)) / c) (Real.exp (-c * (t - s))) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ -c * (t - u)) c s :=
      (((hasDerivAt_id' s).const_sub t).const_mul (-c)).congr_deriv (by ring)
    exact (hlin.exp.div_const c).congr_deriv (by field_simp [hc.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable a t),
    sub_self, mul_zero, Real.exp_zero, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-c * (t - a))]) hc.le

private lemma intervalIntegrable_of_continuousOn_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  (hf.mono (by rw [uIcc_of_le hab]; exact fun _ hx ↦ ha.trans hx.1)).intervalIntegrable

private lemma hasDerivAt_alphaOne_of_continuous {P : StemCellParams} (hα : P.alpha = 1)
    {FB : ℝ → ℂ} (hFB_meas : Measurable FB)
    (hFB_cont : ∀ s ∈ Ici (0 : ℝ), ContinuousAt FB s) {t : ℝ} (ht : 0 ≤ t) :
    let FA : ℝ → ℂ := fun u ↦
      Complex.exp (-(P.lamA : ℂ) * (u : ℂ)) *
        ∫ s in (0 : ℝ)..u, (P.lamA : ℂ) * Complex.exp ((P.lamA : ℂ) * (s : ℂ)) * (FB s) ^ 2
    HasDerivAt FA
      (-(P.lamA : ℂ) * FA t + (P.lamA : ℂ) * progenyPGFA (P.alpha : ℂ) (FA t) (FB t)) t := by
  intro FA
  let g : ℝ → ℂ := fun s ↦ (P.lamA : ℂ) * Complex.exp ((P.lamA : ℂ) * (s : ℂ)) * (FB s) ^ 2
  have hg_meas : Measurable g :=
    ((measurable_const.mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.continuous_ofReal.measurable))).mul (hFB_meas.pow_const 2))
  have hg_cont : ∀ s ∈ Ici (0 : ℝ), ContinuousAt g s := fun s hs ↦
    ((continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))).mul ((hFB_cont s hs).pow 2))
  have hg_on : ContinuousOn g (uIcc 0 t) := fun s hs ↦
    (hg_cont s (by rw [uIcc_of_le ht] at hs; exact hs.1)).continuousWithinAt
  have hg_int : IntervalIntegrable g volume 0 t := hg_on.intervalIntegrable
  have hd_int := intervalIntegral.integral_hasDerivAt_right hg_int
    hg_meas.stronglyMeasurable.stronglyMeasurableAtFilter (hg_cont t ht)
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(P.lamA : ℂ) * (u : ℂ)))
      (-(P.lamA : ℂ) * Complex.exp (-(P.lamA : ℂ) * (t : ℂ))) t :=
    (((hasDerivAt_ofReal_complex t).const_mul (-(P.lamA : ℂ))).congr_deriv
      (mul_one _)).cexp.congr_deriv (by ring)
  refine (hd_exp.mul hd_int).congr_deriv ?_
  have hαC : (P.alpha : ℂ) = 1 := by rw [hα]; norm_num
  have hexp_c : Complex.exp (-(P.lamA : ℂ) * (t : ℂ)) * Complex.exp ((P.lamA : ℂ) * (t : ℂ)) =
    1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [progenyPGFA_def, hαC]
  dsimp only [FA, g]
  linear_combination (P.lamA : ℂ) * FB t ^ 2 * hexp_c

/-! ### 2. Theorem 1(a) and 2(a) at $\mu = 1$ ($4 \lambda_A = \lambda_B$) -/

/-- Integration constant $C = I_1(1) / K_1(1)$ for the second linearly independent Bessel
solution $T(w) = \sqrt{w}(I_0(\sqrt{w}) + C K_0(\sqrt{w}))$ when $\mu = 1$ ($\theta = 0$). -/
@[nolint defsWithUnderscore]
def bicriticalMuOneConstC : ℝ :=
  Real.besselI 1 1 / Real.besselK 1 1

/-- Positivity of `bicriticalMuOneConstC`. -/
theorem bicriticalMuOneConstC_pos : 0 < bicriticalMuOneConstC :=
  div_pos (Real.besselI_pos (by norm_num) zero_lt_one) (Real.besselK_pos 1 zero_lt_one)

private def muOneDenom (s : ℝ) : ℝ :=
  Real.besselI 0 s + bicriticalMuOneConstC * Real.besselK 0 s

private def muOneNum (s : ℝ) : ℝ :=
  Real.besselI 1 s - bicriticalMuOneConstC * Real.besselK 1 s

private def bicriticalFAMuOneReal (w : ℝ) : ℝ :=
  1 - 1 / w - (2 / Real.sqrt w) * (muOneNum (Real.sqrt w) / muOneDenom (Real.sqrt w))

/-- Closed-form $A$-cell generating function $F_A(0, 0, t)$ in the bi-critical case at the
boundary $\mu = 4\lambda_A / \lambda_B = 1$, using the $K_0, K_1$ second linearly independent
Bessel solution. -/
@[nolint defsWithUnderscore]
def bicriticalFAMuOne (P : StemCellParams) (t : ℝ) : ℂ :=
  (bicriticalFAMuOneReal (P.lamB * t / 4 + 1) : ℂ)

/-- Initial condition `bicriticalFAMuOne P 0 = 0`. -/
theorem bicriticalFAMuOne_zero (P : StemCellParams) : bicriticalFAMuOne P 0 = 0 := by
  have hK1 : Real.besselK 1 1 ≠ 0 := (Real.besselK_pos 1 zero_lt_one).ne'
  dsimp only [bicriticalFAMuOne, bicriticalFAMuOneReal, muOneNum, bicriticalMuOneConstC]
  simp only [mul_zero, zero_div, zero_add, Real.sqrt_one, div_one, sub_self, zero_sub]
  have hnum : Real.besselI 1 1 - Real.besselI 1 1 / Real.besselK 1 1 * Real.besselK 1 1 = 0 := by
    field_simp [hK1]; ring
  rw [hnum, zero_div, mul_zero, neg_zero, Complex.ofReal_zero]

private lemma muOneDenom_pos {s : ℝ} (hs : 0 < s) : 0 < muOneDenom s := by
  have hI := Real.besselI_zero_left_pos s
  have hK := Real.besselK_pos 0 hs
  have hC := bicriticalMuOneConstC_pos
  dsimp only [muOneDenom]; positivity

private lemma hasDerivAt_muOneDenom {s : ℝ} (hs : 0 < s) :
    HasDerivAt muOneDenom (muOneNum s) s := by
  have hI : HasDerivAt (Real.besselI 0) (Real.besselI 1 s) s := by
    simpa using Real.hasDerivAt_besselI 0 hs.ne'
  have hK : HasDerivAt (Real.besselK 0) (-Real.besselK 1 s) s := by
    refine (Real.hasDerivAt_besselK 0 hs).congr_deriv ?_
    rw [show (0 : ℝ) - 1 = -(1 : ℝ) by ring, show (0 : ℝ) + 1 = 1 by ring,
      Real.besselK_neg_left 1 s]
    ring
  exact (hI.add (hK.const_mul bicriticalMuOneConstC)).congr_deriv (by dsimp only [muOneNum]; ring)

private lemma hasDerivAt_muOneNum {s : ℝ} (hs : 0 < s) :
    HasDerivAt muOneNum (muOneDenom s - 1 / s * muOneNum s) s := by
  have hI_rec := Real.besselI_sub_besselI 1 hs.ne'
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hI_rec
  have hI : HasDerivAt (Real.besselI 1) (Real.besselI 0 s - 1 / s * Real.besselI 1 s) s :=
    (Real.hasDerivAt_besselI 1 hs.ne').congr_deriv
      (by rw [show (1 : ℝ) + 1 = 2 by norm_num]; linear_combination -hI_rec)
  have hK_rec := Real.besselK_add_one_sub_besselK_sub_one 1 hs
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hK_rec
  have hK : HasDerivAt (Real.besselK 1) (-(Real.besselK 0 s + 1 / s * Real.besselK 1 s)) s :=
    (Real.hasDerivAt_besselK 1 hs).congr_deriv
      (by
        rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
        linear_combination -hK_rec / 2)
  refine (hI.sub (hK.const_mul bicriticalMuOneConstC)).congr_deriv ?_
  dsimp only [muOneDenom, muOneNum]; ring

private lemma hasDerivAt_bicriticalFAMuOneReal {w : ℝ} (hw : 0 < w) :
    HasDerivAt bicriticalFAMuOneReal
      (1 / 4 * (bicriticalFAMuOneReal w) ^ 2 +
        (1 / 2 * (1 - 1 / w) - 1) * bicriticalFAMuOneReal w + 1 / 4 * (1 - 1 / w) ^ 2) w := by
  set s : ℝ := Real.sqrt w
  have hs : 0 < s := Real.sqrt_pos.mpr hw
  have hs2 : s ^ 2 = w := Real.sq_sqrt hw.le
  have hg_pos : 0 < muOneDenom s := muOneDenom_pos hs
  have hR : HasDerivAt (fun u : ℝ ↦ muOneNum u / muOneDenom u)
      (1 - 1 / s * (muOneNum s / muOneDenom s) - (muOneNum s / muOneDenom s) ^ 2) s := by
    refine ((hasDerivAt_muOneNum hs).div (hasDerivAt_muOneDenom hs) hg_pos.ne').congr_deriv ?_
    generalize muOneDenom s = g at hg_pos ⊢; generalize muOneNum s = h
    field_simp [hg_pos.ne', hs.ne']
  have h2s : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) / u) (-(2 / s ^ 2)) s := by
    refine ((hasDerivAt_const s (2 : ℝ)).div (hasDerivAt_id' s) hs.ne').congr_deriv ?_
    ring
  have hcomp := (h2s.mul hR).comp w (Real.hasDerivAt_sqrt hw.ne')
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 - 1 / u) (1 / w ^ 2) w := by
    refine ((hasDerivAt_const w (1 : ℝ)).sub
      ((hasDerivAt_const w (1 : ℝ)).div (hasDerivAt_id' w) hw.ne')).congr_deriv ?_
    ring
  refine (hlin.sub hcomp).congr_deriv ?_
  dsimp only [bicriticalFAMuOneReal, Function.comp_def]
  generalize muOneNum s / muOneDenom s = R
  change 1 / w ^ 2 - (-(2 / s ^ 2) * R + 2 / s * (1 - 1 / s * R - R ^ 2)) * (1 / (2 * s)) = _
  rw [← hs2, Real.sqrt_sq hs.le]
  field_simp [hs.ne']; ring

/-- **Theorem 1(a) at $\mu = 1$ ($4\lambda_A = \lambda_B$)**: in the bi-critical regime at the
$\mu = 1$ boundary where the generic $I_{\pm\theta}$ basis becomes linearly dependent,
`(bicriticalFAMuOne P, bicriticalFB P 0 0)` solves `SatisfiesBackwardSystem P 0 0 (Ici 0)`. -/
theorem theorem1a_bicritical_mu_one_pgf {P : StemCellParams} (h : P.IsBicritical)
    (hmu : 4 * P.lamA = P.lamB) :
    SatisfiesBackwardSystem P 0 0 (Ici 0) (bicriticalFAMuOne P) (bicriticalFB P 0 0) := by
  refine ⟨bicriticalFAMuOne_zero P, by simp [bicriticalFB_def], fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hB : 0 < P.lamB := P.lamB_pos
  have hw : 0 < P.lamB * t / 4 + 1 := by positivity
  have hden : (P.lamB : ℂ) * (t : ℂ) * (1 - (0 : ℂ)) / 2 + 2 ≠ 0 := by
    rw [show (P.lamB : ℂ) * (t : ℂ) * (1 - (0 : ℂ)) / 2 + 2 =
      ((P.lamB * t / 2 + 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨?_, hasDerivAt_bicriticalFB h.2 0 0 hden⟩
  have hw_d : HasDerivAt (fun s : ℝ ↦ P.lamB * s / 4 + 1) (P.lamB / 4) t :=
    ((((hasDerivAt_id' t).const_mul P.lamB).div_const 4).add_const 1).congr_deriv (by ring)
  have hf_cplx :=
    (hasDerivAt_ofReal_complex _).scomp t ((hasDerivAt_bicriticalFAMuOneReal hw).comp t hw_d)
  refine hf_cplx.congr_deriv ?_
  have hFB_eq : bicriticalFB P 0 0 t = ((1 - 1 / (P.lamB * t / 4 + 1) : ℝ) : ℂ) := by
    have hreal : (P.lamB * t / 2) / (P.lamB * t / 2 + 2) = 1 - 1 / (P.lamB * t / 4 + 1) := by
      have hw0 : P.lamB * t / 4 + 1 ≠ 0 := hw.ne'
      have hd0 : P.lamB * t / 2 + 2 ≠ 0 := by positivity
      field_simp [hw0, hd0]; ring
    rw [bicriticalFB_def, ← hreal]
    simp only [sub_zero, mul_one, mul_zero, add_zero]; push_cast; rfl
  have hαC : (P.alpha : ℂ) = 1 / 2 := by rw [h.1]; norm_num
  have hAC : (P.lamB : ℂ) / 4 = (P.lamA : ℂ) := by
    have : P.lamB = 4 * P.lamA := hmu.symm
    have hC : (P.lamB : ℂ) = 4 * (P.lamA : ℂ) := by exact_mod_cast this
    rw [hC]; ring
  rw [progenyPGFA_def, hFB_eq, hαC]
  dsimp only [Function.comp_def, bicriticalFAMuOne]
  rw [Complex.real_smul, mul_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, hAC]
  push_cast; ring

private lemma bessel_norm_sqrt_prod {s : ℝ} (hs : 0 < s) :
    Real.sqrt (2 * Real.pi * s) * Real.exp (-s) * (Real.sqrt (Real.pi / (2 * s)) * Real.exp (-s)) =
      Real.pi * Real.exp (-2 * s) := by
  have hsq : Real.sqrt (2 * Real.pi * s) * Real.sqrt (Real.pi / (2 * s)) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * Real.pi * s * (Real.pi / (2 * s)) = Real.pi ^ 2 by field_simp [hs.ne'],
      Real.sqrt_sq Real.pi_pos.le]
  have hexp : Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.sqrt (2 * Real.pi * s) * Real.exp (-s) * (Real.sqrt (Real.pi / (2 * s)) * Real.exp (-s))
      = (Real.sqrt (2 * Real.pi * s) * Real.sqrt (Real.pi / (2 * s))) *
          (Real.exp (-s) * Real.exp (-s)) := by ring
    _ = Real.pi * Real.exp (-2 * s) := by rw [hsq, hexp]

private lemma tendsto_norm_besselI_real (ν : ℝ) :
    Tendsto (fun s : ℝ ↦ Real.sqrt (2 * Real.pi * s) * Real.exp (-s) * Real.besselI ν s)
      atTop (𝓝 1) := by
  have hC := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_sqrt_mul_cexp_neg_mul_besselI_complex (ν : ℂ))
  rw [Complex.one_re] at hC
  refine hC.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  dsimp only [Function.comp_def]
  have hsqrt : ((2 * Real.pi * s : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi * s) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-(s : ℂ)) = ((Real.exp (-s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  rw [hsqrt, hexp, ← Real.ofReal_besselI_of_pos ν hs, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma tendsto_norm_besselK_zero :
    Tendsto (fun s : ℝ ↦ Real.sqrt (2 * Real.pi * s) * Real.exp (-s) * Real.besselK 0 s)
      atTop (𝓝 0) := by
  have hdom : Tendsto (fun s : ℝ ↦ Real.pi * Real.exp (-2 * s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by norm_num : (-2 : ℝ) < 0))).const_mul Real.pi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (Real.besselK_pos 0 hs).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hK := (Real.besselK_mono_left hs le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
      (Real.besselK_one_half hs)
    exact (mul_le_mul_of_nonneg_left hK
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).trans_eq (bessel_norm_sqrt_prod hs)

private lemma tendsto_norm_besselK_one :
    Tendsto (fun s : ℝ ↦ Real.sqrt (2 * Real.pi * s) * Real.exp (-s) * Real.besselK 1 s)
      atTop (𝓝 0) := by
  have hdom : Tendsto (fun s : ℝ ↦ Real.pi * Real.exp (-2 * s) * (1 + 1 / s)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by norm_num : (-2 : ℝ) < 0))).const_mul Real.pi
    have h2 : Tendsto (fun s : ℝ ↦ 1 + 1 / s) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    simpa using h1.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (Real.besselK_pos 1 hs).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hK := (Real.besselK_mono_left hs zero_le_one (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans_eq
      (Real.besselK_three_halves hs)
    have hmul := mul_le_mul_of_nonneg_left hK
      (mul_nonneg (Real.sqrt_nonneg (2 * Real.pi * s)) (Real.exp_pos (-s)).le)
    refine hmul.trans_eq ?_
    rw [← mul_assoc, bessel_norm_sqrt_prod hs]

/-- **Theorem 2(a) at $\mu = 1$ ($4\lambda_A = \lambda_B$)**: in the bi-critical regime at the
$\mu = 1$ boundary, any solution `(FA, FB)` of `SatisfiesBackwardSystem P 0 0 (Ici 0)` satisfies
$F_A(t) \to 1$ and $\sqrt{t}\,(1 - F_A(t)) \to 4 / \sqrt{\lambda_B}$ as $t \to \infty$. -/
theorem theorem2a_bicritical_backward_asymptotics_of_mu_eq_one {P : StemCellParams}
    (h : P.IsBicritical) (hmu : 4 * P.lamA = P.lamB) {FA FB : ℝ → ℂ}
    (hsys : SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB) :
    Tendsto FA atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ) * (1 - FA t)) atTop
        (𝓝 ((4 / Real.sqrt P.lamB : ℝ) : ℂ)) := by
  have h1a := theorem1a_bicritical_mu_one_pgf h hmu
  have hev : FA =ᶠ[atTop] bicriticalFAMuOne P := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (satisfiesBackwardSystem_unique_of_Ici hsys h1a ht).1
  let w : ℝ → ℝ := fun t ↦ P.lamB * t / 4 + 1
  have hB : 0 < P.lamB := P.lamB_pos
  have hw_top : Tendsto w atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1
      (tendsto_id.const_mul_atTop (by positivity : 0 < P.lamB / 4))).congr fun t ↦ by
      dsimp only [w, id_eq]; ring
  have hs_top : Tendsto (fun t : ℝ ↦ Real.sqrt (w t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hw_top
  have hR_lim : Tendsto (fun t : ℝ ↦
      muOneNum (Real.sqrt (w t)) / muOneDenom (Real.sqrt (w t))) atTop (𝓝 1) := by
    have hnum := (tendsto_norm_besselI_real 1).sub
      (tendsto_norm_besselK_one.const_mul bicriticalMuOneConstC)
    have hden := (tendsto_norm_besselI_real 0).add
      (tendsto_norm_besselK_zero.const_mul bicriticalMuOneConstC)
    simp only [mul_zero, sub_zero, add_zero] at hnum hden
    have hquot := (hnum.div hden one_ne_zero).comp hs_top
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [hs_top.eventually_gt_atTop 0] with t hs
    dsimp only [Function.comp_def, Pi.div_apply, muOneNum, muOneDenom]
    set φ := Real.sqrt (2 * Real.pi * Real.sqrt (w t)) * Real.exp (-Real.sqrt (w t))
    have hphi : φ ≠ 0 :=
      mul_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)) (Real.exp_ne_zero _)
    rw [show φ * Real.besselI 1 (Real.sqrt (w t)) -
          bicriticalMuOneConstC * (φ * Real.besselK 1 (Real.sqrt (w t))) =
        φ * (Real.besselI 1 (Real.sqrt (w t)) -
          bicriticalMuOneConstC * Real.besselK 1 (Real.sqrt (w t))) by ring,
      show φ * Real.besselI 0 (Real.sqrt (w t)) +
          bicriticalMuOneConstC * (φ * Real.besselK 0 (Real.sqrt (w t))) =
        φ * (Real.besselI 0 (Real.sqrt (w t)) +
          bicriticalMuOneConstC * Real.besselK 0 (Real.sqrt (w t))) by ring,
      mul_div_mul_left _ _ hphi]
  have h_sub_real : Tendsto (fun t : ℝ ↦
      1 / w t + (2 / Real.sqrt (w t)) *
        (muOneNum (Real.sqrt (w t)) / muOneDenom (Real.sqrt (w t)))) atTop (𝓝 0) := by
    have hlim := (tendsto_inv_atTop_zero.comp hw_top).add
      (((tendsto_inv_atTop_zero.comp hs_top).const_mul 2).mul hR_lim)
    simp only [mul_zero, zero_mul, add_zero] at hlim
    exact hlim.congr fun _ ↦ by dsimp only [Function.comp_def]; ring
  have hFA_lim : Tendsto (bicriticalFAMuOne P) atTop (𝓝 1) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℂ))).sub
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h_sub_real)
    rw [Complex.ofReal_zero, sub_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    dsimp only [Function.comp_def, bicriticalFAMuOne, bicriticalFAMuOneReal, w]
    push_cast; ring
  have h_sqrt_div_w : Tendsto (fun t : ℝ ↦ Real.sqrt t / w t) atTop (𝓝 0) := by
    have hgrow : Tendsto (fun t : ℝ ↦ P.lamB / 4 * Real.sqrt t + (Real.sqrt t)⁻¹) atTop atTop :=
      tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg t)))
        (Real.tendsto_sqrt_atTop.const_mul_atTop (by positivity))
    refine (tendsto_inv_atTop_zero.comp hgrow).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_def, w]
    field_simp [(Real.sqrt_ne_zero'.mpr ht)]; rw [Real.sq_sqrt ht.le]
  have h_sqrt_ratio : Tendsto (fun t : ℝ ↦ Real.sqrt t / Real.sqrt (w t)) atTop
      (𝓝 (2 / Real.sqrt P.lamB)) := by
    have hinv : Tendsto (fun t : ℝ ↦ P.lamB / 4 + t⁻¹) atTop (𝓝 (P.lamB / 4)) := by
      simpa using (tendsto_const_nhds (x := P.lamB / 4)).add tendsto_inv_atTop_zero
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hinv).inv₀
      (Real.sqrt_ne_zero'.mpr (by positivity))
    rw [Real.sqrt_div hB.le, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two], inv_div] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : w t = t * (P.lamB / 4 + t⁻¹) := by dsimp only [w]; field_simp [ht.ne']
    dsimp only [Function.comp_def]
    rw [h1, Real.sqrt_mul ht.le, div_mul_eq_div_div, div_self (Real.sqrt_ne_zero'.mpr ht), one_div]
  have h_rate_real : Tendsto (fun t : ℝ ↦
      Real.sqrt t * (1 / w t + (2 / Real.sqrt (w t)) *
        (muOneNum (Real.sqrt (w t)) / muOneDenom (Real.sqrt (w t))))) atTop
      (𝓝 (4 / Real.sqrt P.lamB)) := by
    have hlim := h_sqrt_div_w.add ((h_sqrt_ratio.const_mul 2).mul hR_lim)
    rw [show (0 : ℝ) + 2 * (2 / Real.sqrt P.lamB) * 1 = 4 / Real.sqrt P.lamB by ring] at hlim
    exact hlim.congr fun _ ↦ by ring
  have h_rate : Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ) * (1 - bicriticalFAMuOne P t)) atTop
      (𝓝 ((4 / Real.sqrt P.lamB : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h_rate_real).congr fun t ↦ ?_
    dsimp only [Function.comp_def, bicriticalFAMuOne, bicriticalFAMuOneReal, w]; push_cast; ring
  refine ⟨hFA_lim.congr' hev.symm, h_rate.congr' ?_⟩
  filter_upwards [hev] with t ht
  rw [ht]

/-- Interior joint-hypothesis witness for Theorems 1(a) and 2(a) at the boundary $\mu = 1$
($\lambda_A = 1$, $\lambda_B = 4$, $\alpha = 1/2$, $p = 1/2$). -/
theorem witness_theorem1a_and_2a_mu_eq_one_interior :
    ∃ P : StemCellParams,
      P.IsBicritical ∧ 4 * P.lamA = P.lamB ∧
      (0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1) ∧
      SatisfiesBackwardSystem P 0 0 (Ici 0) (bicriticalFAMuOne P) (bicriticalFB P 0 0) ∧
      Tendsto (bicriticalFAMuOne P) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ) * (1 - bicriticalFAMuOne P t)) atTop
        (𝓝 ((4 / Real.sqrt P.lamB : ℝ) : ℂ)) := by
  let P : StemCellParams := StemCellParams.ofStrict 1 4 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP : P.IsBicritical := ⟨rfl, rfl⟩
  have hmu : 4 * P.lamA = P.lamB := by
    dsimp only [P]
    rw [StemCellParams.ofStrict_lamA, StemCellParams.ofStrict_lamB]
    norm_num
  have hsys := theorem1a_bicritical_mu_one_pgf hP hmu
  obtain ⟨h1, h2⟩ := theorem2a_bicritical_backward_asymptotics_of_mu_eq_one hP hmu hsys
  refine ⟨P, hP, hmu, ?_, hsys, h1, h2⟩
  dsimp only [P]
  rw [StemCellParams.ofStrict_lamA, StemCellParams.ofStrict_lamB, StemCellParams.ofStrict_alpha,
    StemCellParams.ofStrict_p]
  norm_num

/-! ### 3. Theorem 1(b) and 2(b) at boundary $\alpha = 1$ ($p = 1/2$) -/

/-- Closed-form $A$-cell generating function $F_A(0, 0, t)$ at the boundary $\alpha = 1$, $p = 1/2$,
solving the linear backward ODE $F_A'(t) = -\lambda_A F_A(t) + \lambda_A F_B(t)^2$. -/
@[nolint defsWithUnderscore]
def subcriticalAAlphaOneFA (P : StemCellParams) (t : ℝ) : ℂ :=
  Complex.exp (-(P.lamA : ℂ) * (t : ℂ)) *
    ∫ s in (0 : ℝ)..t, (P.lamA : ℂ) * Complex.exp ((P.lamA : ℂ) * (s : ℂ)) *
      (bicriticalFB P 0 0 s) ^ 2

/-- Initial condition `subcriticalAAlphaOneFA P 0 = 0`. -/
theorem subcriticalAAlphaOneFA_zero (P : StemCellParams) : subcriticalAAlphaOneFA P 0 = 0 := by
  simp [subcriticalAAlphaOneFA]

private def fbCritReal (P : StemCellParams) (s : ℝ) : ℝ :=
  (P.lamB * s / 2) / (P.lamB * s / 2 + 2)

private lemma continuousOn_fbCritReal (P : StemCellParams) :
    ContinuousOn (fbCritReal P) (Ici 0) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
  have hB : 0 < P.lamB := P.lamB_pos
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  positivity

/-- **Theorem 1(b) at $\alpha = 1$**: when $\alpha = 1$ and $p = 1/2$,
`(subcriticalAAlphaOneFA P, bicriticalFB P 0 0)` solves `SatisfiesBackwardSystem P 0 0 (Ici 0)`. -/
theorem theorem1b_alpha_eq_one_pgf {P : StemCellParams} (hα : P.alpha = 1) (hp : P.p = 1 / 2) :
    SatisfiesBackwardSystem P 0 0 (Ici 0) (subcriticalAAlphaOneFA P) (bicriticalFB P 0 0) := by
  have hcast : bicriticalFB P 0 0 = fun s : ℝ ↦ (fbCritReal P s : ℂ) := funext fun s ↦ by
    rw [bicriticalFB_def]; dsimp only [fbCritReal]; push_cast; ring
  have hFB_meas : Measurable (bicriticalFB P 0 0) := by
    rw [hcast]; dsimp only [fbCritReal]
    exact Complex.continuous_ofReal.measurable.comp (Measurable.div (by fun_prop) (by fun_prop))
  have hFB_cont : ∀ s ∈ Ici (0 : ℝ), ContinuousAt (bicriticalFB P 0 0) s := by
    intro s hs
    have hB : 0 < P.lamB := P.lamB_pos
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    rw [hcast]; dsimp only [fbCritReal]
    exact Complex.continuous_ofReal.continuousAt.comp
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))
  refine ⟨subcriticalAAlphaOneFA_zero P, by simp [bicriticalFB_def], fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hB : 0 < P.lamB := P.lamB_pos
  have hden : (P.lamB : ℂ) * (t : ℂ) * (1 - (0 : ℂ)) / 2 + 2 ≠ 0 := by
    rw [show (P.lamB : ℂ) * (t : ℂ) * (1 - (0 : ℂ)) / 2 + 2 =
      ((P.lamB * t / 2 + 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact ⟨hasDerivAt_alphaOne_of_continuous hα hFB_meas hFB_cont ht0,
    hasDerivAt_bicriticalFB hp 0 0 hden⟩

private def phiCrit (P : StemCellParams) (s : ℝ) : ℝ :=
  1 - (fbCritReal P s) ^ 2

private def phiCritDeriv (P : StemCellParams) (s : ℝ) : ℝ :=
  -(8 * P.lamB ^ 2 * s) / (P.lamB * s + 4) ^ 3

private lemma continuousOn_phiCritDeriv (P : StemCellParams) :
    ContinuousOn (phiCritDeriv P) (Ici 0) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
  have hB : 0 < P.lamB := P.lamB_pos
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  positivity

private lemma hasDerivAt_phiCrit {P : StemCellParams} {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (phiCrit P) (phiCritDeriv P s) s := by
  have hB : 0 < P.lamB := P.lamB_pos
  have hden : P.lamB * s / 2 + 2 ≠ 0 := by positivity
  have hden4 : P.lamB * s + 4 ≠ 0 := by positivity
  have hnum_d : HasDerivAt (fun u : ℝ ↦ P.lamB * u / 2) (P.lamB / 2) s :=
    (((hasDerivAt_id' s).const_mul P.lamB).div_const 2).congr_deriv (by ring)
  have hfb := (hnum_d.div (hnum_d.add_const 2) hden).pow 2
  refine (hfb.const_sub 1).congr_deriv ?_
  dsimp only [phiCritDeriv, fbCritReal, Pi.div_apply, Pi.pow_apply]
  norm_num
  field_simp [hden, hden4]; ring

private lemma subcriticalAAlphaOne_one_sub_eq {P : StemCellParams} {t : ℝ} (ht : 0 ≤ t) :
    1 - subcriticalAAlphaOneFA P t =
      ((phiCrit P t + ∫ s in (0 : ℝ)..t, Real.exp (-P.lamA * (t - s)) * (-phiCritDeriv P s) :
          ℝ) : ℂ) := by
  have hA : 0 < P.lamA := P.lamA_pos
  have hFA_real : subcriticalAAlphaOneFA P t =
      ((Real.exp (-P.lamA * t) * ∫ s in (0 : ℝ)..t,
          P.lamA * Real.exp (P.lamA * s) * (fbCritReal P s) ^ 2 : ℝ) : ℂ) := by
    dsimp only [subcriticalAAlphaOneFA]
    rw [show -(P.lamA : ℂ) * (t : ℂ) = ((-P.lamA * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_mul]
    congr 1
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [bicriticalFB_def]; dsimp only [fbCritReal]; push_cast; ring
  rw [hFA_real, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  congr 1
  have hc_exp : ContinuousOn (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s)) (Ici 0) :=
    (by fun_prop : Continuous _).continuousOn
  have hc_phi : ContinuousOn (phiCrit P) (Ici 0) :=
    continuousOn_const.sub ((continuousOn_fbCritReal P).pow 2)
  have h_fb : IntervalIntegrable
      (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * (fbCritReal P s) ^ 2) volume 0 t :=
    intervalIntegrable_of_continuousOn_Ici
      (hc_exp.mul ((continuousOn_fbCritReal P).pow 2)) le_rfl ht
  have h_p1 : IntervalIntegrable
      (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * phiCrit P s) volume 0 t :=
    intervalIntegrable_of_continuousOn_Ici (hc_exp.mul hc_phi) le_rfl ht
  have h_p2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (P.lamA * s) * phiCritDeriv P s) volume 0 t :=
    intervalIntegrable_of_continuousOn_Ici
      ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (P.lamA * s))).continuousOn.mul
        (continuousOn_phiCritDeriv P)) le_rfl ht
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (P.lamA * u) * phiCrit P u)
        (P.lamA * Real.exp (P.lamA * s) * phiCrit P s +
          Real.exp (P.lamA * s) * phiCritDeriv P s) s := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (P.lamA * u))
        (P.lamA * Real.exp (P.lamA * s)) s :=
      (((hasDerivAt_id' s).const_mul P.lamA).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
    exact (he.mul (hasDerivAt_phiCrit hs.1)).congr_deriv (by ring)
  have h_ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h_p1.add h_p2)
  rw [mul_zero, Real.exp_zero, show phiCrit P 0 = 1 by simp [phiCrit, fbCritReal], one_mul,
    intervalIntegral.integral_add h_p1 h_p2] at h_ibp
  have hint_exp : ∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) =
    Real.exp (P.lamA * t) - 1 := by
    rw [intervalIntegral.integral_const_mul, integral_exp_mul P.lamA 0 t hA.ne', mul_zero,
      Real.exp_zero]; field_simp [hA.ne']
  have hsum : (∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * (fbCritReal P s) ^ 2) +
      ∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * phiCrit P s =
        Real.exp (P.lamA * t) - 1 := by
    rw [← intervalIntegral.integral_add h_fb h_p1, ← hint_exp]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [phiCrit]; ring
  have h_rearrange : Real.exp (P.lamA * t) -
      ∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * (fbCritReal P s) ^ 2 =
      Real.exp (P.lamA * t) * phiCrit P t -
        ∫ s in (0 : ℝ)..t, Real.exp (P.lamA * s) * phiCritDeriv P s := by linarith
  have h_scale := congrArg (fun x : ℝ ↦ Real.exp (-P.lamA * t) * x) h_rearrange
  have hexp_c : Real.exp (-P.lamA * t) * Real.exp (P.lamA * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have h_int_eq : Real.exp (-P.lamA * t) * ∫ s in (0 : ℝ)..t, Real.exp (P.lamA * s) *
        phiCritDeriv P s =
      -(∫ s in (0 : ℝ)..t, Real.exp (-P.lamA * (t - s)) * (-phiCritDeriv P s)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show -P.lamA * (t - s) = -P.lamA * t + P.lamA * s by ring, Real.exp_add]; ring
  rw [mul_sub, mul_sub, hexp_c, ← mul_assoc, hexp_c, one_mul, h_int_eq, sub_neg_eq_add] at h_scale
  exact h_scale

private lemma phiCrit_J_bound {P : StemCellParams} {t : ℝ} (ht : 0 < t) :
    let J := ∫ s in (0 : ℝ)..t, Real.exp (-P.lamA * (t - s)) * (-phiCritDeriv P s)
    0 ≤ J ∧ J ≤ Real.exp (-P.lamA / 2 * t) + 32 / (P.lamA * P.lamB * t ^ 2) := by
  intro J
  have hA : 0 < P.lamA := P.lamA_pos
  have hB : 0 < P.lamB := P.lamB_pos
  have hcont_J : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s : ℝ ↦ Real.exp (-P.lamA * (t - s)) * (-phiCritDeriv P s))
        volume a b := fun a b ha hab ↦
    intervalIntegrable_of_continuousOn_Ici
      ((by fun_prop : Continuous _).continuousOn.mul (continuousOn_phiCritDeriv P).neg) ha hab
  have hneg_phid : ∀ s : ℝ, 0 ≤ s → 0 ≤ -phiCritDeriv P s := fun s hs ↦ by
    dsimp only [phiCritDeriv]
    rw [show -(-(8 * P.lamB ^ 2 * s) / (P.lamB * s + 4) ^ 3) =
      8 * P.lamB ^ 2 * s / (P.lamB * s + 4) ^ 3 by ring]
    positivity
  refine ⟨intervalIntegral.integral_nonneg ht.le fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (hneg_phid s hs.1), ?_⟩
  have hsplit : J =
      (∫ s in (0 : ℝ)..(t / 2), Real.exp (-P.lamA * (t - s)) * (-phiCritDeriv P s)) +
        (∫ s in (t / 2)..t, Real.exp (-P.lamA * (t - s)) * (-phiCritDeriv P s)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont_J 0 (t / 2) le_rfl (by linarith))
      (hcont_J (t / 2) t (by linarith) (by linarith))).symm
  have hI1_le : ∫ s in (0 : ℝ)..(t / 2), Real.exp (-P.lamA * (t - s)) * (-phiCritDeriv P s) ≤
      Real.exp (-P.lamA / 2 * t) := by
    have hI1_int : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-P.lamA / 2 * t) * (-phiCritDeriv P s)) volume 0 (t / 2) :=
      intervalIntegrable_of_continuousOn_Ici
        (continuousOn_const.mul (continuousOn_phiCritDeriv P).neg) le_rfl (by linarith : 0 ≤ t / 2)
    have hle := intervalIntegral.integral_mono_on (by linarith)
      (hcont_J 0 (t / 2) le_rfl (by linarith)) hI1_int fun s hs ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (hneg_phid s hs.1)
    rw [intervalIntegral.integral_const_mul] at hle
    have hd : ∀ s ∈ uIcc (0 : ℝ) (t / 2),
        HasDerivAt (fun u : ℝ ↦ -phiCrit P u) (-phiCritDeriv P s) s := fun s hs ↦ by
      rw [uIcc_of_le (by linarith)] at hs; exact (hasDerivAt_phiCrit hs.1).neg
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (intervalIntegrable_of_continuousOn_Ici (continuousOn_phiCritDeriv P).neg le_rfl
        (by linarith))
    have hphi_nn : 0 ≤ phiCrit P (t / 2) := by
      dsimp only [phiCrit, fbCritReal]
      have h1 : P.lamB * (t / 2) / 2 / (P.lamB * (t / 2) / 2 + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h2 : 0 ≤ P.lamB * (t / 2) / 2 / (P.lamB * (t / 2) / 2 + 2) := by positivity
      nlinarith
    have hphi0 : phiCrit P 0 = 1 := by simp [phiCrit, fbCritReal]
    rw [h_ftc] at hle
    exact hle.trans (mul_le_of_le_one_right (Real.exp_pos _).le (by linarith))
  have hI2_le : ∫ s in (t / 2)..t, Real.exp (-P.lamA * (t - s)) * (-phiCritDeriv P s) ≤
      32 / (P.lamA * P.lamB * t ^ 2) := by
    have hI2_int : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-P.lamA * (t - s)) * (32 / (P.lamB * t ^ 2))) volume (t / 2) t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hle := intervalIntegral.integral_mono_on (by linarith)
      (hcont_J (t / 2) t (by linarith) (by linarith)) hI2_int fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      have hphid_le : -phiCritDeriv P s ≤ 32 / (P.lamB * t ^ 2) := by
        dsimp only [phiCritDeriv]
        rw [show -(-(8 * P.lamB ^ 2 * s) / (P.lamB * s + 4) ^ 3) =
          8 * P.lamB ^ 2 * s / (P.lamB * s + 4) ^ 3 by ring]
        have h1 : 8 * P.lamB ^ 2 * s / (P.lamB * s + 4) ^ 3 ≤
            8 * P.lamB ^ 2 * s / (P.lamB * s) ^ 3 := by gcongr; linarith
        have h2 : 8 * P.lamB ^ 2 * s / (P.lamB * s) ^ 3 = 8 / (P.lamB * s ^ 2) := by
          field_simp [hB.ne', hs_pos.ne']
        have h3 : 8 / (P.lamB * s ^ 2) ≤ 32 / (P.lamB * t ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : t ^ 2 ≤ 4 * s ^ 2 := by nlinarith [hs.1]
          nlinarith
        linarith
      exact mul_le_mul_of_nonneg_left hphid_le (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const] at hle
    refine hle.trans ((mul_le_mul_of_nonneg_right
      (integral_exp_neg_sub_le hA) (by positivity)).trans_eq ?_)
    field_simp [hA.ne', hB.ne', ht.ne']
  rw [hsplit]
  exact add_le_add hI1_le hI2_le

/-- **Theorem 2(b) at boundary $\alpha = 1$**: when $\alpha = 1$ and $p = 1/2$, any solution
`(FA, FB)` of `SatisfiesBackwardSystem P 0 0 (Ici 0)` satisfies $F_A(t) \to 1$ and
$t\,(1 - F_A(t)) \to \frac{8\alpha}{(2\alpha - 1)\lambda_B} = \frac{8}{\lambda_B}$. -/
theorem theorem2b_subcriticalA_backward_asymptotics_of_alpha_eq_one {P : StemCellParams}
    (hα : P.alpha = 1) (hp : P.p = 1 / 2) {FA FB : ℝ → ℂ}
    (hsys : SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB) :
    Tendsto FA atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (t : ℂ) * (1 - FA t)) atTop
        (𝓝 (((8 * P.alpha / ((2 * P.alpha - 1) * P.lamB) : ℝ) : ℂ))) := by
  have h1b := theorem1b_alpha_eq_one_pgf hα hp
  have hev : FA =ᶠ[atTop] subcriticalAAlphaOneFA P := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (satisfiesBackwardSystem_unique_of_Ici hsys h1b ht).1
  have hA : 0 < P.lamA := P.lamA_pos
  have hB : 0 < P.lamB := P.lamB_pos
  let J : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-P.lamA * (t - s)) * (-phiCritDeriv P s)
  have hJ_lim : Tendsto J atTop (𝓝 0) := by
    have hdom : Tendsto (fun t : ℝ ↦ Real.exp (-P.lamA / 2 * t) + 32 / (P.lamA * P.lamB * t ^ 2))
        atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -P.lamA / 2 < 0))
      have h2 : Tendsto (fun t : ℝ ↦ 32 / (P.lamA * P.lamB * t ^ 2)) atTop (𝓝 0) := by
        have hsq := (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))).const_mul (32 / (P.lamA * P.lamB))
        rw [mul_zero] at hsq
        exact hsq.congr fun t ↦ by dsimp only [Function.comp_def]; ring
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact (phiCrit_J_bound ht).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact (phiCrit_J_bound ht).2
  have htJ_lim : Tendsto (fun t : ℝ ↦ t * J t) atTop (𝓝 0) := by
    have hdom : Tendsto (fun t : ℝ ↦ t * Real.exp (-P.lamA / 2 * t) + 32 / (P.lamA * P.lamB * t))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-P.lamA / 2 * t)) atTop (𝓝 0) :=
        (tendsto_id_mul_exp_neg_mul_zero (by positivity : 0 < P.lamA / 2)).congr fun t ↦ by
          rw [show -(P.lamA / 2) * t = -P.lamA / 2 * t by ring]
      have h2 : Tendsto (fun t : ℝ ↦ 32 / (P.lamA * P.lamB * t)) atTop (𝓝 0) := by
        have hinv := tendsto_inv_atTop_zero.const_mul (32 / (P.lamA * P.lamB))
        rw [mul_zero] at hinv; exact hinv.congr fun t ↦ by ring
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_nonneg ht.le (phiCrit_J_bound ht).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (mul_le_mul_of_nonneg_left (phiCrit_J_bound ht).2 ht.le).trans_eq
        (by field_simp [hA.ne', hB.ne', ht.ne'])
  have hphi_eq : ∀ t : ℝ, 0 < t → phiCrit P t = (8 * P.lamB * t + 16) / (P.lamB * t + 4) ^ 2 := by
    intro t ht; dsimp only [phiCrit, fbCritReal]
    have h1 : P.lamB * t / 2 + 2 ≠ 0 := by positivity
    have h2 : P.lamB * t + 4 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have hden_lim : Tendsto (fun t : ℝ ↦ (P.lamB + 4 * t⁻¹) ^ 2) atTop (𝓝 (P.lamB ^ 2)) := by
    simpa using ((tendsto_const_nhds (x := P.lamB)).add (tendsto_inv_atTop_zero.const_mul 4)).pow 2
  have hphi_lim : Tendsto (phiCrit P) atTop (𝓝 0) := by
    have hnum : Tendsto (fun t : ℝ ↦ 8 * P.lamB * t⁻¹ + (16 : ℝ) * (t⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (8 * P.lamB)).add
        ((tendsto_inv_atTop_zero.pow 2).const_mul (16 : ℝ))
    have hdiv := hnum.div hden_lim (pow_ne_zero 2 hB.ne')
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply]
    rw [hphi_eq t ht]; field_simp [ht.ne']
  have htphi_lim : Tendsto (fun t : ℝ ↦ t * phiCrit P t) atTop (𝓝 (8 / P.lamB)) := by
    have hnum : Tendsto (fun t : ℝ ↦ 8 * P.lamB + 16 * t⁻¹) atTop (𝓝 (8 * P.lamB)) := by
      simpa using (tendsto_const_nhds (x := 8 * P.lamB)).add (tendsto_inv_atTop_zero.const_mul 16)
    have hdiv := hnum.div hden_lim (pow_ne_zero 2 hB.ne')
    have h8 : 8 * P.lamB / P.lamB ^ 2 = 8 / P.lamB := by field_simp [hB.ne']
    rw [h8] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply]
    rw [hphi_eq t ht]; field_simp [ht.ne']
  have hFA_lim : Tendsto (subcriticalAAlphaOneFA P) atTop (𝓝 1) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hphi_lim.add hJ_lim)
    rw [add_zero, Complex.ofReal_zero] at h1
    have hsub : Tendsto (fun t : ℝ ↦ 1 - subcriticalAAlphaOneFA P t) atTop (𝓝 0) :=
      h1.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        (subcriticalAAlphaOne_one_sub_eq ht).symm)
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hsub
  have h_rate_lim : Tendsto (fun t : ℝ ↦ (t : ℂ) * (1 - subcriticalAAlphaOneFA P t)) atTop
      (𝓝 (((8 * P.alpha / ((2 * P.alpha - 1) * P.lamB) : ℝ) : ℂ))) := by
    rw [show 8 * P.alpha / ((2 * P.alpha - 1) * P.lamB) = 8 / P.lamB by rw [hα]; ring]
    have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp (htphi_lim.add htJ_lim)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_def]
    rw [subcriticalAAlphaOne_one_sub_eq ht, ← Complex.ofReal_mul]
    congr 1; ring
  refine ⟨hFA_lim.congr' hev.symm, h_rate_lim.congr' ?_⟩
  filter_upwards [hev] with t ht
  rw [ht]

/-! ### 4. Theorem 1(c) and 2(c) at boundaries $p = 0$ and $\alpha = 1$ -/

/-- **Theorem 2(c) at boundary $p = 0$**: in the supercritical-$B$ regime with $p = 0$ ($q = 1$),
$(0, 0)$ is an equilibrium of the backward Kolmogorov system, so any solution `(FA, FB)` of
`SatisfiesBackwardSystem P 0 0 (Ici 0)` vanishes identically on $[0, \infty)$ and satisfies
$F_A(t) \to 0$. -/
theorem theorem2c_supercriticalB_backward_asymptotics_of_p_eq_zero {P : StemCellParams}
    (hp : P.p = 0) {FA FB : ℝ → ℂ}
    (hsys : SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB) :
    (∀ t : ℝ, 0 ≤ t → FA t = 0 ∧ FB t = 0) ∧ Tendsto FA atTop (𝓝 0) := by
  have hzero_sys : SatisfiesBackwardSystem P 0 0 (Ici 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨rfl, rfl, fun t _ ↦ ⟨?_, ?_⟩⟩
    · refine (hasDerivAt_const t (0 : ℂ)).congr_deriv ?_; rw [progenyPGFA_def]; ring
    · refine (hasDerivAt_const t (0 : ℂ)).congr_deriv ?_
      have hpC : (P.p : ℂ) = 0 := by rw [hp]; norm_num
      rw [progenyPGFB_def, hpC]; ring
  have huniq : ∀ t : ℝ, 0 ≤ t → FA t = 0 ∧ FB t = 0 := fun t ht ↦ by
    simpa using satisfiesBackwardSystem_unique_of_Ici hsys hzero_sys ht
  exact ⟨huniq, tendsto_const_nhds.congr'
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (huniq t ht).1.symm)⟩

/-- Closed-form $A$-cell generating function $F_A(0, 0, t)$ in the supercritical-$B$ regime at the
boundary $\alpha = 1$, solving the linear backward ODE $F_A'(t) = -\lambda_A F_A(t) +
\lambda_A F_B(t)^2$. -/
@[nolint defsWithUnderscore]
def supercriticalBAlphaOneFA (P : StemCellParams) (t : ℝ) : ℂ :=
  Complex.exp (-(P.lamA : ℂ) * (t : ℂ)) *
    ∫ s in (0 : ℝ)..t, (P.lamA : ℂ) * Complex.exp ((P.lamA : ℂ) * (s : ℂ)) *
      (noncriticalBFB P 0 0 s) ^ 2

/-- Initial condition `supercriticalBAlphaOneFA P 0 = 0`. -/
theorem supercriticalBAlphaOneFA_zero (P : StemCellParams) : supercriticalBAlphaOneFA P 0 = 0 := by
  simp [supercriticalBAlphaOneFA]

private def supBeta (P : StemCellParams) : ℝ :=
  P.lamB * (P.q - P.p)

private def z0RealSup (P : StemCellParams) (t : ℝ) : ℝ :=
  P.p ^ 2 * Real.exp (-supBeta P * t)

private lemma z0RealSup_lt_q_sq {P : StemCellParams} (h : P.IsSupercriticalB) {t : ℝ}
    (ht : 0 ≤ t) : z0RealSup P t < P.q ^ 2 := by
  have hbeta : 0 < supBeta P := mul_pos P.lamB_pos (sub_pos.mpr h)
  have hexp : Real.exp (-supBeta P * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbeta.le) ht)
  exact (mul_le_of_le_one_right (sq_nonneg P.p) hexp).trans_lt
    (sq_lt_sq' (by linarith [P.p_nonneg, h.q_pos]) h)

private lemma noncriticalBZ_zero_eq_sup (P : StemCellParams) (t : ℝ) :
    noncriticalBZ P 0 t = (z0RealSup P t : ℂ) := by
  rw [noncriticalBZ_def, noncriticalBP_def]
  dsimp only [z0RealSup, supBeta]; push_cast; simp only [zero_mul, sub_zero, div_one]
  congr 2; ring

private def fbSupReal (P : StemCellParams) (t : ℝ) : ℝ :=
  (z0RealSup P t - P.p ^ 2) / (z0RealSup P t - P.q ^ 2)

private lemma continuousOn_fbSupReal {P : StemCellParams} (h : P.IsSupercriticalB) :
    ContinuousOn (fbSupReal P) (Ici 0) := by
  have hz : Continuous (z0RealSup P) := by
    change Continuous (fun t : ℝ ↦ P.p ^ 2 * Real.exp (-supBeta P * t)); fun_prop
  exact (hz.continuousOn.sub continuousOn_const).div (hz.continuousOn.sub continuousOn_const)
    fun s hs ↦ (sub_neg.mpr (z0RealSup_lt_q_sq h (mem_Ici.mp hs))).ne

private lemma noncriticalBFB_zero_eq_real (P : StemCellParams) (t : ℝ) :
    noncriticalBFB P 0 0 t = (fbSupReal P t : ℂ) := by
  rw [noncriticalBFB_def, noncriticalBZ_zero_eq_sup]; dsimp only [fbSupReal]; push_cast; rfl

/-- **Theorem 1(c) at $\alpha = 1$**: in the supercritical-$B$ regime ($p < q$) with $\alpha = 1$,
`(supercriticalBAlphaOneFA P,
  noncriticalBFB P 0 0)` solves `SatisfiesBackwardSystem P 0 0 (Ici 0)`. -/
theorem theorem1c_alpha_eq_one_pgf {P : StemCellParams} (h : P.IsSupercriticalB)
    (hα : P.alpha = 1) :
    SatisfiesBackwardSystem P 0 0 (Ici 0) (supercriticalBAlphaOneFA P) (noncriticalBFB P 0 0) := by
  have hcast : noncriticalBFB P 0 0 = fun s : ℝ ↦ (fbSupReal P s : ℂ) :=
    funext (noncriticalBFB_zero_eq_real P)
  have hFB_meas : Measurable (noncriticalBFB P 0 0) := by
    rw [hcast]
    have hz_m : Measurable (z0RealSup P) := by
      change Measurable (fun t : ℝ ↦ P.p ^ 2 * Real.exp (-supBeta P * t)); fun_prop
    exact Complex.continuous_ofReal.measurable.comp
      ((hz_m.sub measurable_const).div (hz_m.sub measurable_const))
  have hFB_cont : ∀ s ∈ Ici (0 : ℝ), ContinuousAt (noncriticalBFB P 0 0) s := by
    intro s hs
    have hzq : z0RealSup P s - P.q ^ 2 ≠ 0 := (sub_neg.mpr (z0RealSup_lt_q_sq h (mem_Ici.mp hs))).ne
    have hz : Continuous (z0RealSup P) := by
      change Continuous (fun t : ℝ ↦ P.p ^ 2 * Real.exp (-supBeta P * t)); fun_prop
    rw [hcast]; dsimp only [fbSupReal]
    exact Complex.continuous_ofReal.continuousAt.comp
      ((hz.continuousAt.sub continuousAt_const).div (hz.continuousAt.sub continuousAt_const) hzq)
  have hFB0 : noncriticalBFB P 0 0 0 = 0 := by
    rw [noncriticalBFB_def, noncriticalBZ_def, noncriticalBP_def]
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, sub_zero, div_one, Complex.exp_zero,
      mul_one, sub_self, zero_div]
  refine ⟨supercriticalBAlphaOneFA_zero P, hFB0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hzq : noncriticalBZ P 0 t - (P.q : ℂ) ^ 2 ≠ 0 := by
    rw [noncriticalBZ_zero_eq_sup, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_neg.mpr (z0RealSup_lt_q_sq h ht0)).ne
  exact ⟨hasDerivAt_alphaOne_of_continuous hα hFB_meas hFB_cont ht0,
    hasDerivAt_noncriticalBFB P 0 0 (supercriticalBAlphaOneFA P) hzq⟩

private lemma theta1Real_of_alpha_eq_one {P : StemCellParams} (h : P.IsSupercriticalB)
    (hα : P.alpha = 1) : noncriticalBTheta1Real P = -P.lamA / supBeta P := by
  have hq : 0 < P.q := h.q_pos
  rw [noncriticalBTheta1Real_def, noncriticalBMu_def, hα]
  simp only [sub_self, mul_zero, zero_mul, sub_zero, Real.sqrt_sq hq.le]
  rw [mul_div_cancel_right₀ _ hq.ne',
    show P.lamB * (P.p - P.q) = -supBeta P by dsimp only [supBeta]; ring, div_neg, neg_div]

private lemma fbSupReal_sq_sub_bounds {P : StemCellParams} (h : P.IsSupercriticalB) {s : ℝ}
    (hs : 0 ≤ s) :
    let L : ℝ := (P.p / P.q) ^ 4
    let K1 : ℝ := 2 * (P.p / P.q) ^ 2 * (P.p ^ 2 * (P.p ^ 2 - P.q ^ 2) / P.q ^ 4)
    |(fbSupReal P s) ^ 2 - L| ≤ 3 * (P.p / P.q) ^ 4 * Real.exp (-supBeta P * s) ∧
      |(fbSupReal P s) ^ 2 - L - K1 * Real.exp (-supBeta P * s)| ≤
        (2 * (P.p / P.q) ^ 6 + (P.p / P.q) ^ 4) * Real.exp (-2 * supBeta P * s) := by
  intro L K1
  have hq : 0 < P.q := h.q_pos
  have hpq : P.p < P.q := h
  have hbeta : 0 < supBeta P := mul_pos P.lamB_pos (sub_pos.mpr h)
  have hexp_le : Real.exp (-supBeta P * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbeta.le) hs)
  have hz_nn : 0 ≤ z0RealSup P s := mul_nonneg (sq_nonneg P.p) (Real.exp_pos _).le
  have hz_lt : z0RealSup P s < P.q ^ 2 := z0RealSup_lt_q_sq h hs
  have hz_le : z0RealSup P s ≤ P.p ^ 2 := mul_le_of_le_one_right (sq_nonneg P.p) hexp_le
  have hqp2 : 0 < P.q ^ 2 - P.p ^ 2 := by nlinarith [P.p_nonneg]
  have hzq_ne : z0RealSup P s - P.q ^ 2 ≠ 0 := (sub_neg.mpr hz_lt).ne
  have habs_den : |z0RealSup P s - P.q ^ 2| = P.q ^ 2 - z0RealSup P s := by
    rw [abs_of_neg (sub_neg.mpr hz_lt)]; ring
  have hexp2 : Real.exp (-supBeta P * s) ^ 2 = Real.exp (-2 * supBeta P * s) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  set d : ℝ := fbSupReal P s - P.p ^ 2 / P.q ^ 2
  have hd_eq : d =
    ((P.q ^ 2 - P.p ^ 2) * z0RealSup P s) / (P.q ^ 2 * (z0RealSup P s - P.q ^ 2)) := by
    dsimp only [d, fbSupReal]; field_simp [hq.ne', hzq_ne]; ring
  have hd_abs : |d| ≤ (P.p / P.q) ^ 2 * Real.exp (-supBeta P * s) := by
    rw [hd_eq, abs_div, abs_of_nonneg (mul_nonneg hqp2.le hz_nn), abs_mul,
      abs_of_pos (sq_pos_of_pos hq), habs_den]
    have h1 : (P.q ^ 2 - P.p ^ 2) * z0RealSup P s / (P.q ^ 2 * (P.q ^ 2 - z0RealSup P s)) ≤
        (P.q ^ 2 - P.p ^ 2) * z0RealSup P s / (P.q ^ 2 * (P.q ^ 2 - P.p ^ 2)) := by
      gcongr
    refine h1.trans_eq ?_
    dsimp only [z0RealSup]; field_simp [hq.ne', hqp2.ne']
  have hd_lin_eq : d - (P.p ^ 2 * (P.p ^ 2 - P.q ^ 2) / P.q ^ 4) * Real.exp (-supBeta P * s) =
      ((P.q ^ 2 - P.p ^ 2) * z0RealSup P s ^ 2) / (P.q ^ 4 * (z0RealSup P s - P.q ^ 2)) := by
    rw [hd_eq]; dsimp only [z0RealSup] at hzq_ne ⊢
    generalize Real.exp (-supBeta P * s) = e at hzq_ne ⊢
    field_simp [hq.ne', hzq_ne]; ring
  have hd_lin_abs : |d - (P.p ^ 2 * (P.p ^ 2 - P.q ^ 2) / P.q ^ 4) * Real.exp (-supBeta P * s)| ≤
      (P.p / P.q) ^ 4 * Real.exp (-2 * supBeta P * s) := by
    rw [hd_lin_eq, abs_div, abs_of_nonneg (mul_nonneg hqp2.le (sq_nonneg _)), abs_mul,
      abs_of_pos (pow_pos hq 4), habs_den]
    have h1 : (P.q ^ 2 - P.p ^ 2) * z0RealSup P s ^ 2 / (P.q ^ 4 * (P.q ^ 2 - z0RealSup P s)) ≤
        (P.q ^ 2 - P.p ^ 2) * z0RealSup P s ^ 2 / (P.q ^ 4 * (P.q ^ 2 - P.p ^ 2)) := by
      gcongr
    refine h1.trans_eq ?_
    dsimp only [z0RealSup]; rw [mul_pow, hexp2]; field_simp [hq.ne', hqp2.ne']
  have hd_sq : d ^ 2 ≤ (P.p / P.q) ^ 4 * Real.exp (-2 * supBeta P * s) := by
    have hsq := sq_le_sq' (by linarith [abs_le.mp hd_abs]) (abs_le.mp hd_abs).2
    rwa [mul_pow, hexp2, show ((P.p / P.q) ^ 2) ^ 2 = (P.p / P.q) ^ 4 by ring] at hsq
  have h2_id : (fbSupReal P s) ^ 2 - L = 2 * (P.p / P.q) ^ 2 * d + d ^ 2 := by
    dsimp only [d, L]; ring
  refine ⟨?_, ?_⟩
  · have hexp2_le : Real.exp (-2 * supBeta P * s) ≤ Real.exp (-supBeta P * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : |2 * (P.p / P.q) ^ 2 * d| ≤ 2 * (P.p / P.q) ^ 4 * Real.exp (-supBeta P * s) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (P.p / P.q) ^ 2)]
      exact (mul_le_mul_of_nonneg_left hd_abs (by positivity)).trans_eq (by ring)
    have h2 : |d ^ 2| ≤ (P.p / P.q) ^ 4 * Real.exp (-supBeta P * s) := by
      rw [abs_of_nonneg (sq_nonneg d)]
      exact hd_sq.trans (mul_le_mul_of_nonneg_left hexp2_le (by positivity))
    rw [h2_id]; exact (abs_add_le _ _).trans (by linarith)
  · rw [show (fbSupReal P s) ^ 2 - L - K1 * Real.exp (-supBeta P * s) =
      2 * (P.p / P.q) ^ 2 *
        (d - (P.p ^ 2 * (P.p ^ 2 - P.q ^ 2) / P.q ^ 4) * Real.exp (-supBeta P * s)) + d ^ 2 by
      dsimp only [K1]; rw [h2_id]; ring]
    have h1 : |2 * (P.p / P.q) ^ 2 *
        (d - (P.p ^ 2 * (P.p ^ 2 - P.q ^ 2) / P.q ^ 4) * Real.exp (-supBeta P * s))| ≤
        2 * (P.p / P.q) ^ 6 * Real.exp (-2 * supBeta P * s) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (P.p / P.q) ^ 2)]
      exact (mul_le_mul_of_nonneg_left hd_lin_abs (by positivity)).trans_eq (by ring)
    have h2 : |d ^ 2| ≤ (P.p / P.q) ^ 4 * Real.exp (-2 * supBeta P * s) := by
      rw [abs_of_nonneg (sq_nonneg d)]; exact hd_sq
    exact (abs_add_le _ _).trans (by linarith)

private lemma supercriticalBAlphaOneFA_eq_real (P : StemCellParams) (t : ℝ) :
    supercriticalBAlphaOneFA P t =
      ((Real.exp (-P.lamA * t) * ∫ s in (0 : ℝ)..t,
          P.lamA * Real.exp (P.lamA * s) * (fbSupReal P s) ^ 2 : ℝ) : ℂ) := by
  dsimp only [supercriticalBAlphaOneFA]
  rw [show -(P.lamA : ℂ) * (t : ℂ) = ((-P.lamA * t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_mul]
  congr 1; rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [noncriticalBFB_zero_eq_real P s]; push_cast; ring

private lemma supercriticalBAlphaOne_rate_gt_neg_one {P : StemCellParams}
    (h : P.IsSupercriticalB) (hlt : P.lamA < supBeta P) :
    let L : ℝ := (P.p / P.q) ^ 4
    ∃ c : ℂ, Tendsto (fun t : ℝ ↦
        (Real.exp (P.lamA * t) : ℂ) * (supercriticalBAlphaOneFA P t - (L : ℂ))) atTop (𝓝 c) := by
  intro L
  have hA : 0 < P.lamA := P.lamA_pos
  let f : ℝ → ℝ := fun s ↦ P.lamA * Real.exp (P.lamA * s) * ((fbSupReal P s) ^ 2 - L)
  have hf_meas : Measurable f := by
    have hz_m : Measurable (z0RealSup P) := by
      change Measurable (fun t : ℝ ↦ P.p ^ 2 * Real.exp (-supBeta P * t)); fun_prop
    have hfb_m : Measurable (fbSupReal P) :=
      (hz_m.sub measurable_const).div (hz_m.sub measurable_const)
    dsimp only [f]
    exact (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).mul ((hfb_m.pow_const 2).sub measurable_const)
  let C : ℝ := P.lamA * (3 * (P.p / P.q) ^ 4)
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (a := P.lamA - supBeta P) (by linarith) 0).const_mul C).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hA, abs_of_pos (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left (fbSupReal_sq_sub_bounds h hs.le).1
      (mul_nonneg hA.le (Real.exp_pos (P.lamA * s)).le)
    refine hmul.trans_eq ?_
    have hexp : Real.exp (P.lamA * s) * Real.exp (-supBeta P * s) =
        Real.exp ((P.lamA - supBeta P) * s) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [C]; rw [← hexp]; ring
  refine ⟨((-L + ∫ s in Ioi (0 : ℝ), f s : ℝ) : ℂ), ?_⟩
  have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((intervalIntegral_tendsto_integral_Ioi 0 hf_int tendsto_id).const_add (-L))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_def, id_eq]
  rw [supercriticalBAlphaOneFA_eq_real, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 1
  have hexp_c : Real.exp (P.lamA * t) * Real.exp (-P.lamA * t) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have h_int_L : ∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * L =
      L * (Real.exp (P.lamA * t) - 1) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_exp_mul P.lamA 0 t hA.ne', mul_zero, Real.exp_zero]; field_simp [hA.ne']
  have h_fb_int : IntervalIntegrable
      (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * (fbSupReal P s) ^ 2) volume 0 t :=
    intervalIntegrable_of_continuousOn_Ici
      ((by fun_prop : Continuous (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s))).continuousOn.mul
        ((continuousOn_fbSupReal h).pow 2)) le_rfl ht
  have h_L_int : IntervalIntegrable (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * L) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have h_diff_int : ∫ s in (0 : ℝ)..t, f s =
      (∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * (fbSupReal P s) ^ 2) -
        L * (Real.exp (P.lamA * t) - 1) := by
    rw [← h_int_L, ← intervalIntegral.integral_sub h_fb_int h_L_int]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [f]; ring
  rw [h_diff_int]
  linear_combination
    -(∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * (fbSupReal P s) ^ 2) * hexp_c

private lemma supercriticalBAlphaOne_R_lim {P : StemCellParams} (h : P.IsSupercriticalB)
    (hgt : supBeta P < P.lamA) :
    let L : ℝ := (P.p / P.q) ^ 4
    let K1 : ℝ := 2 * (P.p / P.q) ^ 2 * (P.p ^ 2 * (P.p ^ 2 - P.q ^ 2) / P.q ^ 4)
    let r : ℝ → ℝ := fun s ↦ (fbSupReal P s) ^ 2 - L - K1 * Real.exp (-supBeta P * s)
    Tendsto (fun t : ℝ ↦ P.lamA * Real.exp ((supBeta P - P.lamA) * t) *
      ∫ s in (0 : ℝ)..t, Real.exp (P.lamA * s) * r s) atTop (𝓝 0) := by
  intro L K1 r
  have hA : 0 < P.lamA := P.lamA_pos
  have hbeta : 0 < supBeta P := mul_pos P.lamB_pos (sub_pos.mpr h)
  have hAbeta : 0 < P.lamA - supBeta P := sub_pos.mpr hgt
  let M : ℝ := 2 * (P.p / P.q) ^ 6 + (P.p / P.q) ^ 4
  have hM_nn : 0 ≤ M := by positivity
  have hR_bound : ∀ t : ℝ, 0 < t →
      |P.lamA * Real.exp ((supBeta P - P.lamA) * t) *
          ∫ s in (0 : ℝ)..t, Real.exp (P.lamA * s) * r s| ≤
        P.lamA * M * ((t / 2) * Real.exp (-(P.lamA - supBeta P) / 2 * t) +
          Real.exp (-supBeta P / 2 * t) / (P.lamA - supBeta P)) := by
    intro t ht
    have hr_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (P.lamA * s) * r s) (Ici 0) :=
      (by fun_prop : Continuous _).continuousOn.mul
        (((continuousOn_fbSupReal h).pow 2).sub continuousOn_const |>.sub
          (by fun_prop : Continuous _).continuousOn)
    have hdom_cont : ∀ a b : ℝ, IntervalIntegrable
        (fun s : ℝ ↦ M * Real.exp ((P.lamA - 2 * supBeta P) * s)) volume a b :=
      fun a b ↦ Continuous.intervalIntegrable (by fun_prop) a b
    have h_abs_int : |∫ s in (0 : ℝ)..t, Real.exp (P.lamA * s) * r s| ≤
        ∫ s in (0 : ℝ)..t, M * Real.exp ((P.lamA - 2 * supBeta P) * s) := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht.le).trans
        (intervalIntegral.integral_mono_on ht.le
          (intervalIntegrable_of_continuousOn_Ici hr_cont le_rfl ht.le).abs (hdom_cont 0 t)
          fun s hs ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hmul := mul_le_mul_of_nonneg_left (fbSupReal_sq_sub_bounds h hs.1).2
        (Real.exp_pos (P.lamA * s)).le
      refine hmul.trans_eq ?_
      have hexp : Real.exp (P.lamA * s) * Real.exp (-2 * supBeta P * s) =
          Real.exp ((P.lamA - 2 * supBeta P) * s) := by rw [← Real.exp_add]; congr 1; ring
      rw [mul_left_comm, hexp]
    have hI1_le : Real.exp ((supBeta P - P.lamA) * t) *
        ∫ s in (0 : ℝ)..(t / 2), M * Real.exp ((P.lamA - 2 * supBeta P) * s) ≤
        M * ((t / 2) * Real.exp (-(P.lamA - supBeta P) / 2 * t)) := by
      have hle := intervalIntegral.integral_mono_on (by linarith) (hdom_cont 0 (t / 2))
        (continuous_const.intervalIntegrable _ _) fun s hs ↦ by
        have h1 : (P.lamA - 2 * supBeta P) * s ≤ (P.lamA - supBeta P) * (t / 2) := by
          nlinarith [hs.1, hs.2]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hM_nn
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      refine (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq ?_
      have hexp : Real.exp ((supBeta P - P.lamA) * t) * Real.exp ((P.lamA - supBeta P) * (t / 2)) =
          Real.exp (-(P.lamA - supBeta P) / 2 * t) := by rw [← Real.exp_add]; congr 1; ring
      calc Real.exp ((supBeta P - P.lamA) * t) *
            ((t / 2) * (M * Real.exp ((P.lamA - supBeta P) * (t / 2))))
          = M * ((t / 2) * (Real.exp ((supBeta P - P.lamA) * t) *
              Real.exp ((P.lamA - supBeta P) * (t / 2)))) := by ring
        _ = M * ((t / 2) * Real.exp (-(P.lamA - supBeta P) / 2 * t)) := by rw [hexp]
    have hI2_le : Real.exp ((supBeta P - P.lamA) * t) *
        ∫ s in (t / 2)..t, M * Real.exp ((P.lamA - 2 * supBeta P) * s) ≤
        M * (Real.exp (-supBeta P / 2 * t) / (P.lamA - supBeta P)) := by
      have hrew : Real.exp ((supBeta P - P.lamA) * t) *
          ∫ s in (t / 2)..t, M * Real.exp ((P.lamA - 2 * supBeta P) * s) =
          M * ∫ s in (t / 2)..t, Real.exp (-(P.lamA - supBeta P) * (t - s)) *
            Real.exp (-supBeta P * s) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add,
          show (supBeta P - P.lamA) * t + (P.lamA - 2 * supBeta P) * s =
            -(P.lamA - supBeta P) * (t - s) + -supBeta P * s by ring]
      rw [hrew]
      have hle : ∫ s in (t / 2)..t,
            Real.exp (-(P.lamA - supBeta P) * (t - s)) * Real.exp (-supBeta P * s) ≤
          ∫ s in (t / 2)..t,
            Real.exp (-(P.lamA - supBeta P) * (t - s)) * Real.exp (-supBeta P / 2 * t) :=
        intervalIntegral.integral_mono_on (by linarith)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.1])) (Real.exp_pos _).le
      rw [intervalIntegral.integral_mul_const] at hle
      exact (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right
        (integral_exp_neg_sub_le hAbeta) (Real.exp_pos _).le))
        hM_nn).trans_eq (by ring)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hdom_cont 0 (t / 2))
      (hdom_cont (t / 2) t)).symm
    rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp ((supBeta P - P.lamA) * t) *
        |∫ s in (0 : ℝ)..t, Real.exp (P.lamA * s) * r s| ≤
        M * ((t / 2) * Real.exp (-(P.lamA - supBeta P) / 2 * t)) +
          M * (Real.exp (-supBeta P / 2 * t) / (P.lamA - supBeta P)) := by
      have h1 := mul_le_mul_of_nonneg_left h_abs_int
        (Real.exp_pos ((supBeta P - P.lamA) * t)).le
      rw [hsplit, mul_add] at h1
      exact h1.trans (add_le_add hI1_le hI2_le)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hexp_le hA.le).trans_eq (by ring)
  have hdom : Tendsto (fun t : ℝ ↦ P.lamA * M *
      ((t / 2) * Real.exp (-(P.lamA - supBeta P) / 2 * t) +
        Real.exp (-supBeta P / 2 * t) / (P.lamA - supBeta P))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (t / 2) * Real.exp (-(P.lamA - supBeta P) / 2 * t))
        atTop (𝓝 0) := by
      have h1' := (tendsto_id_mul_exp_neg_mul_zero
        (by positivity : 0 < (P.lamA - supBeta P) / 2)).const_mul (1 / 2)
      rw [mul_zero] at h1'
      exact h1'.congr fun t ↦ by
        rw [show -(P.lamA - supBeta P) / 2 * t = -((P.lamA - supBeta P) / 2) * t by ring]; ring
    have h2 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by linarith : -supBeta P / 2 < 0))).div_const (P.lamA - supBeta P)
    rw [zero_div] at h2
    simpa using (h1.add h2).const_mul (P.lamA * M)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hdom (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]; exact hR_bound t ht

private lemma supercriticalBAlphaOne_rate_lt_neg_one {P : StemCellParams}
    (h : P.IsSupercriticalB) (hgt : supBeta P < P.lamA) :
    let L : ℝ := (P.p / P.q) ^ 4
    let K1 : ℝ := 2 * (P.p / P.q) ^ 2 * (P.p ^ 2 * (P.p ^ 2 - P.q ^ 2) / P.q ^ 4)
    Tendsto (fun t : ℝ ↦ (Real.exp (supBeta P * t) : ℂ) *
        (supercriticalBAlphaOneFA P t - (L : ℂ))) atTop
      (𝓝 ((P.lamA * K1 / (P.lamA - supBeta P) : ℝ) : ℂ)) := by
  intro L K1
  have hA : 0 < P.lamA := P.lamA_pos
  have hbeta : 0 < supBeta P := mul_pos P.lamB_pos (sub_pos.mpr h)
  have hAbeta : 0 < P.lamA - supBeta P := sub_pos.mpr hgt
  let r : ℝ → ℝ := fun s ↦ (fbSupReal P s) ^ 2 - L - K1 * Real.exp (-supBeta P * s)
  have hexp_lim : Tendsto (fun t : ℝ ↦
      (-L - P.lamA * K1 / (P.lamA - supBeta P)) * Real.exp ((supBeta P - P.lamA) * t) +
        P.lamA * K1 / (P.lamA - supBeta P) +
        P.lamA * Real.exp ((supBeta P - P.lamA) * t) *
          ∫ s in (0 : ℝ)..t, Real.exp (P.lamA * s) * r s)
      atTop (𝓝 (P.lamA * K1 / (P.lamA - supBeta P))) := by
    have h1 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by linarith : supBeta P - P.lamA < 0))).const_mul (-L - P.lamA * K1 / (P.lamA - supBeta P))
    rw [mul_zero] at h1
    have htot := (h1.add (tendsto_const_nhds (x := P.lamA * K1 / (P.lamA - supBeta P)))).add
      (supercriticalBAlphaOne_R_lim h hgt)
    rw [zero_add, add_zero] at htot
    exact htot
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hexp_lim).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_def]
  rw [supercriticalBAlphaOneFA_eq_real, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 1
  have h_fb_int : IntervalIntegrable
      (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * (fbSupReal P s) ^ 2) volume 0 t :=
    intervalIntegrable_of_continuousOn_Ici
      ((by fun_prop : Continuous (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s))).continuousOn.mul
        ((continuousOn_fbSupReal h).pow 2)) le_rfl ht
  have h_L_int : IntervalIntegrable (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * L) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have h_K1_int : IntervalIntegrable
      (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * (K1 * Real.exp (-supBeta P * s)))
      volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have h_r_int :
      IntervalIntegrable (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * r s) volume 0 t := by
    have heq : (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * r s) = fun s : ℝ ↦
        (P.lamA * Real.exp (P.lamA * s) * (fbSupReal P s) ^ 2 -
          P.lamA * Real.exp (P.lamA * s) * L) -
          P.lamA * Real.exp (P.lamA * s) * (K1 * Real.exp (-supBeta P * s)) :=
      funext fun s ↦ by dsimp only [r]; ring
    rw [heq]; exact (h_fb_int.sub h_L_int).sub h_K1_int
  have h_decomp : ∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * (fbSupReal P s) ^ 2 =
      L * (Real.exp (P.lamA * t) - 1) +
        P.lamA * K1 * ((Real.exp ((P.lamA - supBeta P) * t) - 1) / (P.lamA - supBeta P)) +
        P.lamA * ∫ s in (0 : ℝ)..t, Real.exp (P.lamA * s) * r s := by
    have hL : ∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * L =
        L * (Real.exp (P.lamA * t) - 1) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        integral_exp_mul P.lamA 0 t hA.ne', mul_zero, Real.exp_zero]; field_simp [hA.ne']
    have hK : ∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * (K1 * Real.exp (-supBeta P * s)) =
        P.lamA * K1 * ((Real.exp ((P.lamA - supBeta P) * t) - 1) / (P.lamA - supBeta P)) := by
      have heq : (fun s : ℝ ↦ P.lamA * Real.exp (P.lamA * s) * (K1 * Real.exp (-supBeta P * s))) =
          fun s : ℝ ↦ (P.lamA * K1) * Real.exp ((P.lamA - supBeta P) * s) := funext fun s ↦ by
        rw [show (P.lamA - supBeta P) * s = P.lamA * s + -supBeta P * s by ring, Real.exp_add]
        ring
      rw [heq, intervalIntegral.integral_const_mul, integral_exp_mul _ 0 t hAbeta.ne',
        mul_zero, Real.exp_zero]
    have hr : ∫ s in (0 : ℝ)..t, P.lamA * Real.exp (P.lamA * s) * r s =
        P.lamA * ∫ s in (0 : ℝ)..t, Real.exp (P.lamA * s) * r s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [← hL, ← hK, ← hr, ← intervalIntegral.integral_add h_L_int h_K1_int,
      ← intervalIntegral.integral_add (h_L_int.add h_K1_int) h_r_int]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [r]; ring
  rw [h_decomp]
  have hexp_1 : Real.exp (supBeta P * t) * Real.exp (-P.lamA * t) =
      Real.exp ((supBeta P - P.lamA) * t) := by rw [← Real.exp_add]; congr 1; ring
  have hexp_2 : Real.exp ((supBeta P - P.lamA) * t) * Real.exp (P.lamA * t) =
      Real.exp (supBeta P * t) := by rw [← Real.exp_add]; congr 1; ring
  have hexp_3 : Real.exp ((supBeta P - P.lamA) * t) * Real.exp ((P.lamA - supBeta P) * t) = 1 := by
    rw [← Real.exp_add, show (supBeta P - P.lamA) * t + (P.lamA - supBeta P) * t = 0 by ring,
      Real.exp_zero]
  rw [mul_sub, ← mul_assoc (Real.exp (supBeta P * t)), hexp_1, mul_add, mul_add,
    show Real.exp ((supBeta P - P.lamA) * t) * (L * (Real.exp (P.lamA * t) - 1)) =
      L * Real.exp (supBeta P * t) - L * Real.exp ((supBeta P - P.lamA) * t) by
      linear_combination L * hexp_2,
    show Real.exp ((supBeta P - P.lamA) * t) *
        (P.lamA * K1 * ((Real.exp ((P.lamA - supBeta P) * t) - 1) / (P.lamA - supBeta P))) =
      P.lamA * K1 / (P.lamA - supBeta P) -
        (P.lamA * K1 / (P.lamA - supBeta P)) * Real.exp ((supBeta P - P.lamA) * t) by
      have hpart : Real.exp ((supBeta P - P.lamA) * t) * (Real.exp ((P.lamA - supBeta P) * t) - 1) =
          1 - Real.exp ((supBeta P - P.lamA) * t) := by rw [mul_sub, hexp_3, mul_one]
      rw [show Real.exp ((supBeta P - P.lamA) * t) *
            (P.lamA * K1 * ((Real.exp ((P.lamA - supBeta P) * t) - 1) / (P.lamA - supBeta P))) =
          P.lamA * K1 / (P.lamA - supBeta P) *
            (Real.exp ((supBeta P - P.lamA) * t) * (Real.exp ((P.lamA - supBeta P) * t) - 1)) by
          ring, hpart]
      ring]
  ring

/-- **Theorem 2(c) at boundary $\alpha = 1$**: in the supercritical-$B$ regime ($p < q$) with
$\alpha = 1$ and $\theta_1 \ne -1$, any solution `(FA, FB)` of
`SatisfiesBackwardSystem P 0 0 (Ici 0)` satisfies $F_A(t) \to (p/q)^4$ at the exact exponential
rate $e^{\lambda_B (p - q) \theta_1 t} = e^{\lambda_A t}$ when $-1 < \theta_1 < 0$ and rate
$e^{-\lambda_B (p - q) t} = e^{\lambda_B (q - p) t}$ when $\theta_1 < -1$. -/
theorem theorem2c_supercriticalB_backward_asymptotics_of_alpha_eq_one {P : StemCellParams}
    (h : P.IsSupercriticalB) (hα : P.alpha = 1)
    (hθ1 : noncriticalBTheta1Real P ≠ -1) {FA FB : ℝ → ℂ}
    (hsys : SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB) :
    Tendsto FA atTop (𝓝 ((((P.p / P.q) ^ 4 : ℝ) : ℂ))) ∧
      ((-1 < noncriticalBTheta1Real P ∧
          ∃ c : ℂ, Tendsto (fun t : ℝ ↦
              (Real.exp (P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t) : ℂ) *
                (FA t - (((P.p / P.q) ^ 4 : ℝ) : ℂ)))
            atTop (𝓝 c)) ∨
        (noncriticalBTheta1Real P < -1 ∧
          Tendsto (fun t : ℝ ↦
              (Real.exp (-P.lamB * (P.p - P.q) * t) : ℂ) *
                (FA t - (((P.p / P.q) ^ 4 : ℝ) : ℂ)))
            atTop
            (𝓝 (((2 * P.lamA / (P.lamA - P.lamB * (P.q - P.p)) *
              ((P.p / P.q) ^ 2 * ((P.p ^ 2 * (P.p ^ 2 - P.q ^ 2)) / P.q ^ 4)) : ℝ) : ℂ))))) := by
  have h1c := theorem1c_alpha_eq_one_pgf h hα
  have hev : FA =ᶠ[atTop] supercriticalBAlphaOneFA P := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (satisfiesBackwardSystem_unique_of_Ici hsys h1c ht).1
  have hbeta : 0 < supBeta P := mul_pos P.lamB_pos (sub_pos.mpr h)
  have hθ1_eq : noncriticalBTheta1Real P = -P.lamA / supBeta P := theta1Real_of_alpha_eq_one h hα
  have hA_ne : P.lamA ≠ supBeta P := fun heq ↦ hθ1 (by rw [hθ1_eq, heq]; field_simp [hbeta.ne'])
  rcases lt_or_gt_of_ne hA_ne with hlt | hgt
  · have hθ1_gt : -1 < noncriticalBTheta1Real P := by rw [hθ1_eq, lt_div_iff₀ hbeta]; linarith
    obtain ⟨c, hc⟩ := supercriticalBAlphaOne_rate_gt_neg_one h hlt
    have hexp_eq : ∀ t : ℝ, P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t = P.lamA * t :=
      fun t ↦ by
        rw [hθ1_eq, show P.lamB * (P.p - P.q) = -supBeta P by dsimp only [supBeta]; ring]
        field_simp [hbeta.ne']
    have hc' : Tendsto (fun t : ℝ ↦
        (Real.exp (P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t) : ℂ) *
          (FA t - (((P.p / P.q) ^ 4 : ℝ) : ℂ))) atTop (𝓝 c) :=
      hc.congr' (hev.mono fun t ht ↦ by dsimp only; rw [hexp_eq t, ht])
    have hdec : Tendsto (fun t : ℝ ↦ (Real.exp (-P.lamA * t) : ℂ)) atTop (𝓝 0) := by
      have h0 := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos P.lamA_pos)))
      rw [Complex.ofReal_zero] at h0
      exact h0.congr fun t ↦ by dsimp only [Function.comp_def, id_eq]
    have hdiff : Tendsto (fun t : ℝ ↦ FA t - (((P.p / P.q) ^ 4 : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hmul := hdec.mul hc'
      rw [zero_mul] at hmul
      exact hmul.congr fun t ↦ by
        rw [hexp_eq t, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel,
          Real.exp_zero, Complex.ofReal_one, one_mul]
    have hFA_lim : Tendsto FA atTop (𝓝 ((((P.p / P.q) ^ 4 : ℝ) : ℂ))) := by
      have hlim := hdiff.add_const ((((P.p / P.q) ^ 4 : ℝ) : ℂ))
      rw [zero_add] at hlim
      exact hlim.congr fun t ↦ by ring
    exact ⟨hFA_lim, Or.inl ⟨hθ1_gt, c, hc'⟩⟩
  · have hθ1_lt : noncriticalBTheta1Real P < -1 := by rw [hθ1_eq, div_lt_iff₀ hbeta]; linarith
    have hrate_raw := supercriticalBAlphaOne_rate_lt_neg_one h hgt
    dsimp only at hrate_raw
    have hexp_eq : ∀ t : ℝ, -P.lamB * (P.p - P.q) * t = supBeta P * t := fun t ↦ by
      dsimp only [supBeta]; ring
    have hval : P.lamA * (2 * (P.p / P.q) ^ 2 * (P.p ^ 2 * (P.p ^ 2 - P.q ^ 2) / P.q ^ 4)) /
          (P.lamA - supBeta P) =
        2 * P.lamA / (P.lamA - P.lamB * (P.q - P.p)) *
          ((P.p / P.q) ^ 2 * ((P.p ^ 2 * (P.p ^ 2 - P.q ^ 2)) / P.q ^ 4)) := by
      dsimp only [supBeta]; ring
    rw [hval] at hrate_raw
    have hrate : Tendsto (fun t : ℝ ↦
        (Real.exp (-P.lamB * (P.p - P.q) * t) : ℂ) *
          (FA t - (((P.p / P.q) ^ 4 : ℝ) : ℂ))) atTop
        (𝓝 (((2 * P.lamA / (P.lamA - P.lamB * (P.q - P.p)) *
          ((P.p / P.q) ^ 2 * ((P.p ^ 2 * (P.p ^ 2 - P.q ^ 2)) / P.q ^ 4)) : ℝ) : ℂ))) :=
      hrate_raw.congr' (hev.mono fun t ht ↦ by dsimp only; rw [hexp_eq t, ht])
    have hdec : Tendsto (fun t : ℝ ↦ (Real.exp (-supBeta P * t) : ℂ)) atTop (𝓝 0) := by
      have h0 := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hbeta)))
      rw [Complex.ofReal_zero] at h0
      exact h0.congr fun t ↦ by dsimp only [Function.comp_def, id_eq]
    have hdiff : Tendsto (fun t : ℝ ↦ FA t - (((P.p / P.q) ^ 4 : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hmul := hdec.mul hrate
      rw [zero_mul] at hmul
      exact hmul.congr fun t ↦ by
        rw [hexp_eq t, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel,
          Real.exp_zero, Complex.ofReal_one, one_mul]
    have hFA_lim : Tendsto FA atTop (𝓝 ((((P.p / P.q) ^ 4 : ℝ) : ℂ))) := by
      have hlim := hdiff.add_const ((((P.p / P.q) ^ 4 : ℝ) : ℂ))
      rw [zero_add] at hlim
      exact hlim.congr fun t ↦ by ring
    exact ⟨hFA_lim, Or.inr ⟨hθ1_lt, hrate⟩⟩

end Papers.arxiv_2204_11941

end
