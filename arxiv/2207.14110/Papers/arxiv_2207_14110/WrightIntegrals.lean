module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.SpecialFunctions
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Integral Identities and Subordination Laplace Transforms for the Mainardi–Wright Function

This module establishes the positivity, change-of-variables subordination equivalence against the
one-sided stable subordinator density, unit-mass normalization, fractional and integer moments,
exponential integrability, and complex, real, and Banach-algebra Mittag–Leffler Laplace integral
identities for `mainardiWrightReal` from Jorge González-Camus, *Well-posedness for Cauchy
fractional problems involving discrete convolution operators* (`arXiv:2207.14110`).

## Main declarations

- `Papers.«arxiv-2207.14110».mainardiWrightReal_pos`,
  `Papers.«arxiv-2207.14110».mainardiWrightReal_nonneg`: strict positivity and nonnegativity of
  $\Phi_\alpha(t)$ on $[0, \infty)$ for $0 < \alpha < 1$.
- `Papers.«arxiv-2207.14110».integrableOn_mainardiWrightReal_smul_iff`,
  `Papers.«arxiv-2207.14110».integral_mainardiWrightReal_smul_eq`: change-of-variables reduction
  $s = t^{-1 / \alpha}$ relating $\Phi_\alpha$-weighted half-line Bochner integrals to
  unit-time stable subordinator integrals.
- `Papers.«arxiv-2207.14110».integrableOn_mainardiWrightReal_Ioi`,
  `Papers.«arxiv-2207.14110».integral_mainardiWrightReal_Ioi`,
  `Papers.«arxiv-2207.14110».integrableOn_rpow_mul_mainardiWrightReal_Ioi`,
  `Papers.«arxiv-2207.14110».integral_rpow_mul_mainardiWrightReal_Ioi`,
  `Papers.«arxiv-2207.14110».integrableOn_pow_mul_mainardiWrightReal_Ioi`,
  `Papers.«arxiv-2207.14110».integral_pow_mul_mainardiWrightReal_Ioi`: probability normalization
  and positive real and integer moments on $(0, \infty)$.
- `Papers.«arxiv-2207.14110».integrableOn_exp_mul_mainardiWrightReal_Ioi`,
  `Papers.«arxiv-2207.14110».integrableOn_mul_exp_mul_mainardiWrightReal_Ioi`,
  `Papers.«arxiv-2207.14110».integral_mainardiWrightReal_mul_exp_complex_Ioi`,
  `Papers.«arxiv-2207.14110».integral_mul_mainardiWrightReal_mul_exp_complex_Ioi`,
  `Papers.«arxiv-2207.14110».integral_mainardiWrightReal_mul_exp_Ioi`,
  `Papers.«arxiv-2207.14110».integral_mul_mainardiWrightReal_mul_exp_Ioi`: exponential
  integrability and complex and real Mittag–Leffler Laplace transforms $E_{\alpha, 1}(z)$ and
  $E_{\alpha, \alpha}(z)$.
- `Papers.«arxiv-2207.14110».integrableOn_mainardiWrightReal_smul_exp_Ioi`,
  `Papers.«arxiv-2207.14110».integrableOn_mul_mainardiWrightReal_smul_exp_Ioi`,
  `Papers.«arxiv-2207.14110».integral_mainardiWrightReal_smul_exp_Ioi_eq_tsum`,
  `Papers.«arxiv-2207.14110».integral_mul_mainardiWrightReal_smul_exp_Ioi_eq_tsum`:
  Banach-algebra Mittag–Leffler series expansions of the subordinated exponential integrals.

## Source correspondence

* `main.tex` (Appendix A.1, lines 743–755):
  `integral_mainardiWrightReal_mul_exp_complex_Ioi`, `integral_mainardiWrightReal_mul_exp_Ioi`,
  `mainardiWrightReal_pos`, `mainardiWrightReal_nonneg`, `integrableOn_mainardiWrightReal_Ioi`,
  and `integral_mainardiWrightReal_Ioi`, together with the subordination moments and Banach-algebra
  expansions used in Section 3.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Nat Real Topology

namespace Papers.arxiv_2207_14110

/-! ### Scaling Bridge to Unit-Time Stable Subordinator Density -/

private lemma stableSubDensity_two_mul_scale {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (s : ℝ) :
    ProbabilityTheory.stableSubDensity (2 * α) t s =
      t ^ (-(1 / α)) * ProbabilityTheory.stableSubDensity (2 * α) 1 (t ^ (-(1 / α)) * s) := by
  have h2α₀ : 0 < 2 * α := by positivity
  have h2α₂ : 2 * α < 2 := by linarith
  set c : ℝ := t ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hcinv : c⁻¹ = t ^ (-(1 / α)) := (Real.rpow_neg ht.le (1 / α)).symm
  rw [← hcinv]
  let f : ℝ → ℝ := ProbabilityTheory.stableSubDensity (2 * α) t
  let g : ℝ → ℝ := fun u ↦ c⁻¹ * ProbabilityTheory.stableSubDensity (2 * α) 1 (c⁻¹ * u)
  have hIoc : ∀ a b : ℝ, a ≤ b → ∫ u in a..b, f u = ∫ u in a..b, g u := by
    intro a b hab
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    have hpre : (fun u : ℝ ↦ c * u) ⁻¹' Ioc a b = Ioc (c⁻¹ * a) (c⁻¹ * b) := by
      ext u
      simp only [mem_preimage, mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [← mul_lt_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
          exact h1
        · rw [← mul_le_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
          exact h2
      · intro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [← mul_lt_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1
          exact h1
        · rw [← mul_le_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h2
          exact h2
    have hm : Measurable (fun u : ℝ ↦ c * u) := measurable_const.mul measurable_id
    have heq_ofReal :
        ENNReal.ofReal (∫ u in Ioc a b, f u) =
          ENNReal.ofReal (∫ u in Ioc (c⁻¹ * a) (c⁻¹ * b),
            ProbabilityTheory.stableSubDensity (2 * α) 1 u) := by
      rw [ofReal_integral_eq_lintegral_ofReal
          (ProbabilityTheory.integrable_stableSubDensity (2 * α) t).integrableOn
          (ae_of_all _ fun u ↦ ProbabilityTheory.stableSubDensity_nonneg _ _ u),
        ofReal_integral_eq_lintegral_ofReal
          (ProbabilityTheory.integrable_stableSubDensity (2 * α) 1).integrableOn
          (ae_of_all _ fun u ↦ ProbabilityTheory.stableSubDensity_nonneg _ _ u),
        ← withDensity_apply _ measurableSet_Ioc, ← withDensity_apply _ measurableSet_Ioc,
        ← ProbabilityTheory.stableSubMeasure_eq_withDensity h2α₀ h2α₂ ht,
        ← ProbabilityTheory.stableSubMeasure_eq_withDensity h2α₀ h2α₂ one_pos,
        ← ProbabilityTheory.stableSubMeasure_map_scale h2α₀ h2α₂ ht,
        show (fun u : ℝ ↦ t ^ (2 / (2 * α)) * u) = fun u : ℝ ↦ c * u from by
          ext u; dsimp only [c]; rw [show 2 / (2 * α) = 1 / α by field_simp],
        Measure.map_apply hm measurableSet_Ioc, hpre]
    have hnn1 : 0 ≤ ∫ u in Ioc a b, f u :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦
        ProbabilityTheory.stableSubDensity_nonneg _ _ u
    have hnn2 : 0 ≤ ∫ u in Ioc (c⁻¹ * a) (c⁻¹ * b),
        ProbabilityTheory.stableSubDensity (2 * α) 1 u :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦
        ProbabilityTheory.stableSubDensity_nonneg _ _ u
    have hLHS : ∫ u in Ioc a b, f u =
        ∫ u in Ioc (c⁻¹ * a) (c⁻¹ * b), ProbabilityTheory.stableSubDensity (2 * α) 1 u :=
      (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp heq_ofReal
    have hRHS : ∫ u in Ioc a b, g u =
        ∫ u in Ioc (c⁻¹ * a) (c⁻¹ * b), ProbabilityTheory.stableSubDensity (2 * α) 1 u := by
      rw [← intervalIntegral.integral_of_le hab]
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left
          (fun y ↦ ProbabilityTheory.stableSubDensity (2 * α) 1 y) (inv_ne_zero hc.ne'),
        inv_inv, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
        intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hc.le))]
    exact hLHS.trans hRHS.symm
  have h0x : ∀ x : ℝ, ∫ u in (0 : ℝ)..x, f u = ∫ u in (0 : ℝ)..x, g u := by
    intro x
    rcases le_total 0 x with hx | hx
    · exact hIoc 0 x hx
    · rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_symm x 0, hIoc x 0 hx]
  have hf_cont : Continuous f := ProbabilityTheory.continuous_stableSubDensity (2 * α) t
  have hg_cont : Continuous g :=
    continuous_const.mul
      ((ProbabilityTheory.continuous_stableSubDensity (2 * α) 1).comp
        (continuous_const.mul continuous_id))
  have hF : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, f u) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 s) (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hG : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, g u) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 s) (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  rw [show (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, f u) = fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, g u from
    funext h0x] at hF
  exact hF.unique hG

/-- Exact scaling relation expressing the positive-axis Mainardi–Wright function in terms of the
unit-time one-sided stable subordinator density: for $0 < \alpha < 1$ and $t > 0$,
$$\Phi_\alpha(t) = (\alpha t)^{-1} t^{-1/\alpha}\,\eta_{2\alpha}(1, t^{-1/\alpha}).$$ -/
theorem mainardiWrightReal_eq_stableSubDensity_one {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) :
    mainardiWrightReal α t =
      (α * t)⁻¹ * t ^ (-(1 / α)) *
        ProbabilityTheory.stableSubDensity (2 * α) 1 (t ^ (-(1 / α))) := by
  rw [mainardiWrightReal_eq_stableSubDensity hα₀ hα₁ ht,
    stableSubDensity_two_mul_scale hα₀ hα₁ ht 1, mul_one, mul_assoc]

/-! ### Positivity and Nonnegativity -/

/-- Strict positivity of the real Mainardi–Wright function on $[0, \infty)$ for
$0 < \alpha < 1$. -/
theorem mainardiWrightReal_pos {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 ≤ t) :
    0 < mainardiWrightReal α t := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [mainardiWrightReal_zero]
    exact inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hα₁))
  · rw [mainardiWrightReal_eq_stableSubDensity hα₀ hα₁ htpos]
    have hdens : 0 < ProbabilityTheory.stableSubDensity (2 * α) t 1 :=
      (ProbabilityTheory.stableSubDensity_pos_iff (by linarith) (by linarith) htpos).mpr one_pos
    exact mul_pos (inv_pos.mpr (mul_pos hα₀ htpos)) hdens

/-- Nonnegativity of the real Mainardi–Wright function on $[0, \infty)$ for
$0 < \alpha < 1$. -/
theorem mainardiWrightReal_nonneg {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 ≤ t) :
    0 ≤ mainardiWrightReal α t :=
  (mainardiWrightReal_pos hα₀ hα₁ ht).le

/-! ### Change-of-Variables Subordination and Moments on `(0, ∞)` -/

private lemma jacobian_rpow_neg_mul_mainardiWrightReal {α s : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hs : 0 < s) :
    (|-α| * s ^ (-α - 1)) * mainardiWrightReal α (s ^ (-α)) =
      ProbabilityTheory.stableSubDensity (2 * α) 1 s := by
  have ht : 0 < s ^ (-α) := Real.rpow_pos_of_pos hs (-α)
  have hpow1 : (s ^ (-α)) ^ (-(1 / α)) = s := by
    rw [← Real.rpow_mul hs.le, neg_mul_neg, mul_one_div_cancel hα₀.ne', Real.rpow_one]
  rw [mainardiWrightReal_eq_stableSubDensity_one hα₀ hα₁ ht, hpow1, abs_neg, abs_of_pos hα₀]
  have hmul : (α * s ^ (-α - 1)) * ((α * s ^ (-α))⁻¹ * s) = 1 := by
    have hpow2 : s ^ (-α - 1) * s = s ^ (-α) := by
      calc s ^ (-α - 1) * s = s ^ (-α - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ ((-α - 1) + 1) := (Real.rpow_add hs _ _).symm
        _ = s ^ (-α) := by ring_nf
    calc (α * s ^ (-α - 1)) * ((α * s ^ (-α))⁻¹ * s)
        = (α * (s ^ (-α - 1) * s)) * (α * s ^ (-α))⁻¹ := by ring
      _ = (α * s ^ (-α)) * (α * s ^ (-α))⁻¹ := by rw [hpow2]
      _ = 1 := mul_inv_cancel₀ (mul_pos hα₀ ht).ne'
  calc (α * s ^ (-α - 1)) *
        ((α * s ^ (-α))⁻¹ * s * ProbabilityTheory.stableSubDensity (2 * α) 1 s)
      = ((α * s ^ (-α - 1)) * ((α * s ^ (-α))⁻¹ * s)) *
          ProbabilityTheory.stableSubDensity (2 * α) 1 s := by ring
    _ = ProbabilityTheory.stableSubDensity (2 * α) 1 s := by rw [hmul, one_mul]

/-- Subordination change-of-variables equivalence for Bochner integrability on $(0, \infty)$:
for $0 < \alpha < 1$, $t \mapsto \Phi_\alpha(t) \cdot f(t)$ is integrable on $(0, \infty)$ if and
only if $s \mapsto \eta_{2\alpha}(1, s) \cdot f(s^{-\alpha})$ is integrable on $(0, \infty)$. -/
theorem integrableOn_mainardiWrightReal_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : ℝ → E) :
    IntegrableOn (fun t : ℝ ↦ mainardiWrightReal α t • f t) (Set.Ioi 0) ↔
      IntegrableOn (fun s : ℝ ↦ ProbabilityTheory.stableSubDensity (2 * α) 1 s • f (s ^ (-α)))
        (Set.Ioi 0) := by
  have hiff := integrableOn_Ioi_comp_rpow_iff (fun t : ℝ ↦ mainardiWrightReal α t • f t)
    (neg_ne_zero.mpr hα₀.ne')
  refine hiff.symm.trans (integrableOn_congr_fun (fun s hs ↦ ?_) measurableSet_Ioi)
  rw [smul_smul, jacobian_rpow_neg_mul_mainardiWrightReal hα₀ hα₁ (mem_Ioi.mp hs)]

/-- Subordination change-of-variables formula for Bochner integrals on $(0, \infty)$:
for $0 < \alpha < 1$,
$$\int_0^\infty \Phi_\alpha(t) \cdot f(t)\,\mathrm{d}t =
  \int_0^\infty \eta_{2\alpha}(1, s) \cdot f(s^{-\alpha})\,\mathrm{d}s.$$ -/
theorem integral_mainardiWrightReal_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : ℝ → E) :
    ∫ t in Set.Ioi 0, mainardiWrightReal α t • f t =
      ∫ s in Set.Ioi 0, ProbabilityTheory.stableSubDensity (2 * α) 1 s • f (s ^ (-α)) := by
  rw [← integral_comp_rpow_Ioi (fun t : ℝ ↦ mainardiWrightReal α t • f t)
    (neg_ne_zero.mpr hα₀.ne')]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [smul_smul, jacobian_rpow_neg_mul_mainardiWrightReal hα₀ hα₁ (mem_Ioi.mp hs)]

/-- Scalar subordination integrability equivalence on $(0, \infty)$ for $0 < \alpha < 1$. -/
theorem integrableOn_mul_mainardiWrightReal_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (f : ℝ → ℝ) :
    IntegrableOn (fun t : ℝ ↦ f t * mainardiWrightReal α t) (Set.Ioi 0) ↔
      IntegrableOn (fun s : ℝ ↦ f (s ^ (-α)) * ProbabilityTheory.stableSubDensity (2 * α) 1 s)
        (Set.Ioi 0) := by
  simpa only [smul_eq_mul, mul_comm] using integrableOn_mainardiWrightReal_smul_iff hα₀ hα₁ f

/-- Scalar subordination integral identity on $(0, \infty)$ for $0 < \alpha < 1$. -/
theorem integral_mul_mainardiWrightReal_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : ℝ → ℝ) :
    ∫ t in Set.Ioi 0, f t * mainardiWrightReal α t =
      ∫ s in Set.Ioi 0, f (s ^ (-α)) * ProbabilityTheory.stableSubDensity (2 * α) 1 s := by
  simpa only [smul_eq_mul, mul_comm] using integral_mainardiWrightReal_smul_eq hα₀ hα₁ f

/-- Extended nonnegative subordination change-of-variables identity on $(0, \infty)$ for
$0 < \alpha < 1$. -/
theorem lintegral_mul_mainardiWrightReal_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (mainardiWrightReal α t) * g t =
      ∫⁻ s in Set.Ioi 0,
        ENNReal.ofReal (ProbabilityTheory.stableSubDensity (2 * α) 1 s) * g (s ^ (-α)) := by
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ (-α)) (-α * s ^ (-α - 1)) (Set.Ioi 0) s :=
    fun s hs ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hs).ne')).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x ^ (-α)) (Set.Ioi 0) :=
    (Real.rpow_left_injOn (neg_ne_zero.mpr hα₀.ne')).mono fun _ hx ↦ (mem_Ioi.mp hx).le
  have himg : (fun x : ℝ ↦ x ^ (-α)) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact Real.rpow_pos_of_pos hs (-α)
    · intro ht
      refine ⟨t ^ (-(1 / α)), Real.rpow_pos_of_pos ht _, ?_⟩
      rw [← Real.rpow_mul ht.le, neg_mul_neg, one_div_mul_cancel hα₀.ne', Real.rpow_one]
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
    (fun t : ℝ ↦ ENNReal.ofReal (mainardiWrightReal α t) * g t)
  rw [himg] at hchg
  rw [hchg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _),
    jacobian_rpow_neg_mul_mainardiWrightReal hα₀ hα₁ (mem_Ioi.mp hs)]

/-- Integrability of `mainardiWrightReal α` on $(0, \infty)$ for $0 < \alpha < 1$. -/
theorem integrableOn_mainardiWrightReal_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IntegrableOn (mainardiWrightReal α) (Set.Ioi 0) := by
  have h := (integrableOn_mul_mainardiWrightReal_iff hα₀ hα₁ (fun _ ↦ (1 : ℝ))).mpr
    (by simpa only [one_mul] using ProbabilityTheory.integrableOn_stableSubDensity (2 * α) 1)
  simpa only [one_mul] using h

/-- Unit-mass probability normalization of the real Mainardi–Wright function on $(0, \infty)$:
for $0 < \alpha < 1$,
$$\int_0^\infty \Phi_\alpha(t)\,\mathrm{d}t = 1.$$ -/
theorem integral_mainardiWrightReal_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∫ t in Set.Ioi 0, mainardiWrightReal α t = 1 := by
  have h := integral_mul_mainardiWrightReal_eq hα₀ hα₁ (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h
  rw [h, ProbabilityTheory.setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) one_pos]

/-- Half-line integrability of positive fractional moments $t \mapsto t^r \Phi_\alpha(t)$ on
$(0, \infty)$ for $0 < \alpha < 1$ and $r > 0$. -/
theorem integrableOn_rpow_mul_mainardiWrightReal_Ioi {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ r * mainardiWrightReal α t) (Set.Ioi 0) := by
  rw [integrableOn_mul_mainardiWrightReal_iff hα₀ hα₁ (fun t : ℝ ↦ t ^ r)]
  have hsub := ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity
    (α := 2 * α) (t := 1) (r := α * r) (by linarith) (by linarith) one_pos (mul_pos hα₀ hr)
  refine hsub.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  rw [← Real.rpow_mul (mem_Ioi.mp hs).le, neg_mul]

/-- Exact fractional moment formula on $(0, \infty)$: for $0 < \alpha < 1$ and $r > 0$,
$$\int_0^\infty t^r \Phi_\alpha(t)\,\mathrm{d}t = \frac{\Gamma(r + 1)}{\Gamma(\alpha r + 1)}.$$ -/
theorem integral_rpow_mul_mainardiWrightReal_Ioi {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr : 0 < r) :
    ∫ t in Set.Ioi 0, t ^ r * mainardiWrightReal α t =
      Real.Gamma (r + 1) / Real.Gamma (α * r + 1) := by
  rw [integral_mul_mainardiWrightReal_eq hα₀ hα₁ (fun t : ℝ ↦ t ^ r)]
  have hcongr :
      (∫ s in Set.Ioi 0, (s ^ (-α)) ^ r * ProbabilityTheory.stableSubDensity (2 * α) 1 s) =
        ∫ s in Set.Ioi 0, s ^ (-(α * r)) * ProbabilityTheory.stableSubDensity (2 * α) 1 s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [← Real.rpow_mul (mem_Ioi.mp hs).le, neg_mul]
  have hint :
      IntegrableOn (fun s : ℝ ↦
        s ^ (-((α * r - 1) + 1)) • ProbabilityTheory.stableSubDensity (2 * α) 1 s) (Set.Ioi 0) := by
    simpa only [sub_add_cancel, smul_eq_mul] using
      ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity
        (α := 2 * α) (t := 1) (r := α * r) (by linarith) (by linarith) one_pos (mul_pos hα₀ hr)
  have hswap := TauCeti.integral_Ioi_rpow_neg_smul (α := α * r - 1)
    (g := ProbabilityTheory.stableSubDensity (2 * α) 1) (by linarith [mul_pos hα₀ hr]) hint
  simp only [sub_add_cancel, smul_eq_mul] at hswap
  have hinner :
      (∫ u in Set.Ioi 0, u ^ (α * r - 1) *
        ∫ s in Set.Ioi 0, Real.exp (-(s * u)) * ProbabilityTheory.stableSubDensity (2 * α) 1 s) =
      ∫ u in Set.Ioi 0, u ^ (α * r - 1) * Real.exp (-u ^ α) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hlap := ProbabilityTheory.laplace_stableSubDensity (α := 2 * α) (t := 1) (u := u)
      (by linarith) (by linarith) one_pos (mem_Ioi.mp hu).le
    rw [show 2 * α / 2 = α by ring, one_mul] at hlap
    have hcomm :
        (∫ s in Set.Ioi 0, Real.exp (-(s * u)) * ProbabilityTheory.stableSubDensity (2 * α) 1 s) =
          ∫ s in Set.Ioi 0, Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * α) 1 s :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [mul_comm s u]
    rw [hcomm, hlap]
  have heval : ∫ u in Set.Ioi 0, u ^ (α * r - 1) * Real.exp (-u ^ α) = α⁻¹ * Real.Gamma r := by
    rw [integral_rpow_mul_exp_neg_rpow hα₀ (by linarith [mul_pos hα₀ hr]), one_div,
      show (α * r - 1 + 1) / α = r by rw [sub_add_cancel, mul_div_cancel_left₀ _ hα₀.ne']]
  rw [hcongr, hswap, hinner, heval]
  have hΓr : Real.Gamma (r + 1) = r * Real.Gamma r := Real.Gamma_add_one hr.ne'
  have hΓαr : Real.Gamma (α * r + 1) = (α * r) * Real.Gamma (α * r) :=
    Real.Gamma_add_one (mul_pos hα₀ hr).ne'
  have hΓαr_ne : Real.Gamma (α * r) ≠ 0 := (Real.Gamma_pos_of_pos (mul_pos hα₀ hr)).ne'
  rw [hΓr, hΓαr]
  field_simp [hα₀.ne', hr.ne', hΓαr_ne]

/-- Half-line integrability of all nonnegative integer moments $t \mapsto t^n \Phi_\alpha(t)$ on
$(0, \infty)$ for $0 < \alpha < 1$. -/
theorem integrableOn_pow_mul_mainardiWrightReal_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * mainardiWrightReal α t) (Set.Ioi 0) := by
  cases n with
  | zero =>
    simpa only [pow_zero, one_mul] using integrableOn_mainardiWrightReal_Ioi hα₀ hα₁
  | succ k =>
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    refine (integrableOn_rpow_mul_mainardiWrightReal_Ioi hα₀ hα₁ hk).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast]

/-- Exact nonnegative integer moment formula on $(0, \infty)$: for $0 < \alpha < 1$ and
$n \in \mathbb{N}$,
$$\int_0^\infty t^n \Phi_\alpha(t)\,\mathrm{d}t = \frac{n!}{\Gamma(\alpha n + 1)}.$$ -/
theorem integral_pow_mul_mainardiWrightReal_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (n : ℕ) :
    ∫ t in Set.Ioi 0, t ^ n * mainardiWrightReal α t =
      (n.factorial : ℝ) / Real.Gamma (α * (n : ℝ) + 1) := by
  cases n with
  | zero =>
    simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, mul_zero,
      zero_add, Real.Gamma_one, div_one] using integral_mainardiWrightReal_Ioi hα₀ hα₁
  | succ k =>
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hcongr :
        ∫ t in Set.Ioi 0, t ^ (k + 1) * mainardiWrightReal α t =
          ∫ t in Set.Ioi 0, t ^ ((k + 1 : ℕ) : ℝ) * mainardiWrightReal α t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_natCast]
    rw [hcongr, integral_rpow_mul_mainardiWrightReal_Ioi hα₀ hα₁ hk]
    congr 1
    rw [← Real.Gamma_nat_eq_factorial (k + 1)]

/-! ### Exponential Integrability and Mittag–Leffler Laplace Integrals -/

private lemma summable_pow_div_Gamma_add_one {α R : ℝ} (hα₀ : 0 < α) (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ n / Real.Gamma (α * (n : ℝ) + 1) := by
  have hC := Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα₀) (1 : ℂ) hR
  refine hC.congr fun n ↦ ?_
  have harg : (α : ℂ) * (n : ℂ) + (1 : ℂ) = ((α * (n : ℝ) + 1 : ℝ) : ℂ) := by
    push_cast; rfl
  have hGpos : 0 < Real.Gamma (α * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [harg, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hGpos.le]

/-- Exponential integrability of $\Phi_\alpha$ on $(0, \infty)$: for every $0 < \alpha < 1$ and
$R \in \mathbb{R}$, $t \mapsto \mathrm{e}^{R t} \Phi_\alpha(t)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_exp_mul_mainardiWrightReal_Ioi {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (R * t) * mainardiWrightReal α t) (Set.Ioi 0) := by
  have hmeas_R :
      AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (R * t) * mainardiWrightReal α t)
        (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_mainardiWrightReal hα₀ hα₁)).aestronglyMeasurable
  have hmeas_abs :
      AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (|R| * t) * mainardiWrightReal α t)
        (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_mainardiWrightReal hα₀ hα₁)).aestronglyMeasurable
  have hint_abs :
      IntegrableOn (fun t : ℝ ↦ Real.exp (|R| * t) * mainardiWrightReal α t) (Set.Ioi 0) := by
    refine ⟨hmeas_abs, ?_⟩
    rw [HasFiniteIntegral]
    let term : ℕ → ℝ → ℝ := fun n t ↦ (|R| ^ n / (n.factorial : ℝ)) *
      (t ^ n * mainardiWrightReal α t)
    have hterm_meas : ∀ n : ℕ, Measurable (fun t : ℝ ↦ ENNReal.ofReal (term n t)) := fun n ↦
      ((measurable_const.mul ((measurable_id.pow_const n).mul
        (continuous_mainardiWrightReal hα₀ hα₁).measurable))).ennreal_ofReal
    have htsum_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
        ‖Real.exp (|R| * t) * mainardiWrightReal α t‖ₑ =
          ∑' n : ℕ, ENNReal.ofReal (term n t) := by
      intro t ht
      have hΦnn : 0 ≤ mainardiWrightReal α t :=
        mainardiWrightReal_nonneg hα₀ hα₁ (mem_Ioi.mp ht).le
      have hprod_nn : 0 ≤ Real.exp (|R| * t) * mainardiWrightReal α t :=
        mul_nonneg (Real.exp_pos _).le hΦnn
      have hexp : HasSum (fun n : ℕ ↦ (|R| * t) ^ n / (n.factorial : ℝ)) (Real.exp (|R| * t)) := by
        simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (|R| * t)
      have hterm_sum : HasSum (fun n : ℕ ↦ term n t)
          (Real.exp (|R| * t) * mainardiWrightReal α t) := by
        refine (hexp.mul_right (mainardiWrightReal α t)).congr_fun fun n ↦ ?_
        dsimp only [term]
        rw [mul_pow]
        ring
      have hterm_nn : ∀ n : ℕ, 0 ≤ term n t := fun n ↦ by
        dsimp only [term]
        exact mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg R) n) (Nat.cast_nonneg _))
          (mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le n) hΦnn)
      rw [Real.eNorm_eq_ofReal hprod_nn, ← hterm_sum.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg hterm_nn hterm_sum.summable]
    have hl : ∫⁻ t in Set.Ioi 0, ‖Real.exp (|R| * t) * mainardiWrightReal α t‖ₑ =
        ∑' n : ℕ, ENNReal.ofReal (|R| ^ n / Real.Gamma (α * (n : ℝ) + 1)) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi htsum_eq,
        lintegral_tsum fun n ↦ (hterm_meas n).aemeasurable]
      congr 1
      ext n
      have hint_n : IntegrableOn (term n) (Set.Ioi 0) :=
        (integrableOn_pow_mul_mainardiWrightReal_Ioi hα₀ hα₁ n).const_mul _
      have hnn_n : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ term n t := fun t ht ↦ by
        dsimp only [term]
        exact mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg R) n) (Nat.cast_nonneg _))
          (mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le n)
            (mainardiWrightReal_nonneg hα₀ hα₁ (mem_Ioi.mp ht).le))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
        (ae_restrict_of_forall_mem measurableSet_Ioi hnn_n)]
      dsimp only [term]
      rw [integral_const_mul, integral_pow_mul_mainardiWrightReal_Ioi hα₀ hα₁ n]
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      congr 1
      field_simp [hfac_ne]
    rw [hl]
    exact (summable_pow_div_Gamma_add_one hα₀ (abs_nonneg R)).tsum_ofReal_lt_top
  refine hint_abs.mono' hmeas_R ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hΦnn : 0 ≤ mainardiWrightReal α t := mainardiWrightReal_nonneg hα₀ hα₁ (mem_Ioi.mp ht).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hΦnn)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self R) (mem_Ioi.mp ht).le)) hΦnn

/-- Exponential integrability of $t \mapsto \alpha t \Phi_\alpha(t)$ on $(0, \infty)$ for every
$0 < \alpha < 1$ and $R \in \mathbb{R}$. -/
theorem integrableOn_mul_exp_mul_mainardiWrightReal_Ioi {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IntegrableOn (fun t : ℝ ↦ (α * t * mainardiWrightReal α t) * Real.exp (R * t)) (Set.Ioi 0) := by
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ ↦ (α * t * mainardiWrightReal α t) * Real.exp (R * t))
        (volume.restrict (Set.Ioi 0)) :=
    (((continuous_const.mul continuous_id).mul (continuous_mainardiWrightReal hα₀ hα₁)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  refine ((integrableOn_exp_mul_mainardiWrightReal_Ioi hα₀ hα₁ (R := R + 1)).const_mul α).mono'
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 ≤ t := (mem_Ioi.mp ht).le
  have hΦnn : 0 ≤ mainardiWrightReal α t := mainardiWrightReal_nonneg hα₀ hα₁ ht₀
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα₀.le ht₀) hΦnn)
    (Real.exp_pos _).le)]
  have ht_le_exp : t ≤ Real.exp t := le_trans (by linarith) (Real.add_one_le_exp t)
  calc (α * t * mainardiWrightReal α t) * Real.exp (R * t)
      ≤ (α * Real.exp t * mainardiWrightReal α t) * Real.exp (R * t) := by gcongr
    _ = α * (Real.exp ((R + 1) * t) * mainardiWrightReal α t) := by
        rw [add_mul, one_mul, Real.exp_add]; ring

/-- Half-line integrability of $t \mapsto \Phi_\alpha(t)\,\mathrm{e}^{z t}$ for $0 < \alpha < 1$
and $z \in \mathbb{C}$. -/
theorem integrableOn_mainardiWrightReal_mul_exp_complex_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (mainardiWrightReal α t : ℂ) * Complex.exp (z * t)) (Set.Ioi 0) := by
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ ↦ (mainardiWrightReal α t : ℂ) * Complex.exp (z * t))
        (volume.restrict (Set.Ioi 0)) :=
    ((Complex.continuous_ofReal.comp (continuous_mainardiWrightReal hα₀ hα₁)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  refine (integrableOn_exp_mul_mainardiWrightReal_Ioi hα₀ hα₁ (R := z.re)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hΦnn : 0 ≤ mainardiWrightReal α t := mainardiWrightReal_nonneg hα₀ hα₁ (mem_Ioi.mp ht).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΦnn, Complex.norm_exp,
    show (z * (t : ℂ)).re = z.re * t by simp [Complex.mul_re], mul_comm]

/-- Half-line integrability of $t \mapsto \alpha t \Phi_\alpha(t)\,\mathrm{e}^{z t}$ for
$0 < \alpha < 1$ and $z \in \mathbb{C}$. -/
theorem integrableOn_mul_mainardiWrightReal_mul_exp_complex_Ioi {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ ((α * t * mainardiWrightReal α t : ℝ) : ℂ) * Complex.exp (z * t))
      (Set.Ioi 0) := by
  have hmeas :
      AEStronglyMeasurable
        (fun t : ℝ ↦ ((α * t * mainardiWrightReal α t : ℝ) : ℂ) * Complex.exp (z * t))
        (volume.restrict (Set.Ioi 0)) :=
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).mul (continuous_mainardiWrightReal hα₀ hα₁))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  refine (integrableOn_mul_exp_mul_mainardiWrightReal_Ioi hα₀ hα₁ (R := z.re)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnn : 0 ≤ α * t * mainardiWrightReal α t :=
    mul_nonneg (mul_nonneg hα₀.le (mem_Ioi.mp ht).le)
      (mainardiWrightReal_nonneg hα₀ hα₁ (mem_Ioi.mp ht).le)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_exp,
    show (z * (t : ℂ)).re = z.re * t by simp [Complex.mul_re]]

/-- Complex Mittag–Leffler subordination identity on $(0, \infty)$: for $0 < \alpha < 1$ and
$z \in \mathbb{C}$,
$$\int_0^\infty \Phi_\alpha(t)\,\mathrm{e}^{z t}\,\mathrm{d}t = E_{\alpha, 1}(z).$$ -/
theorem integral_mainardiWrightReal_mul_exp_complex_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (z : ℂ) :
    ∫ t in Set.Ioi 0, (mainardiWrightReal α t : ℂ) * Complex.exp (z * t) =
      Complex.mittagLeffler α 1 z := by
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (z ^ n / (n.factorial : ℂ)) * ((t ^ n * mainardiWrightReal α t : ℝ) : ℂ)
  let bd : ℕ → ℝ → ℝ := fun n t ↦
    (‖z‖ ^ n / (n.factorial : ℝ)) * (t ^ n * mainardiWrightReal α t)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_pow n).mul (continuous_mainardiWrightReal hα₀ hα₁)))).aestronglyMeasurable
  have hbd_le : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖F n t‖ ≤ bd n t := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn : 0 ≤ t ^ n * mainardiWrightReal α t :=
      mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le n)
        (mainardiWrightReal_nonneg hα₀ hα₁ (mem_Ioi.mp ht).le)
    dsimp only [F, bd]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hnn]
  have hbd_sum : ∀ t : ℝ, HasSum (fun n : ℕ ↦ bd n t)
      (Real.exp (‖z‖ * t) * mainardiWrightReal α t) := by
    intro t
    have hexp : HasSum (fun n : ℕ ↦ (‖z‖ * t) ^ n / (n.factorial : ℝ)) (Real.exp (‖z‖ * t)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (‖z‖ * t)
    refine (hexp.mul_right (mainardiWrightReal α t)).congr_fun fun n ↦ ?_
    dsimp only [bd]
    rw [mul_pow]
    ring
  have hbd_int : IntegrableOn (fun t : ℝ ↦ ∑' n : ℕ, bd n t) (Set.Ioi 0) :=
    (integrableOn_exp_mul_mainardiWrightReal_Ioi hα₀ hα₁ (R := ‖z‖)).congr_fun
      (fun t _ ↦ ((hbd_sum t).tsum_eq).symm) measurableSet_Ioi
  have hF_sum : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasSum (fun n : ℕ ↦ F n t) ((mainardiWrightReal α t : ℂ) * Complex.exp (z * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hexp : HasSum (fun n : ℕ ↦ (z * (t : ℂ)) ^ n / (n.factorial : ℂ))
        (Complex.exp (z * t)) := by
      simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * (t : ℂ))
    refine (hexp.mul_left (mainardiWrightReal α t : ℂ)).congr_fun fun n ↦ ?_
    dsimp only [F]
    rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence bd hF_meas hbd_le
    (ae_of_all _ fun t ↦ (hbd_sum t).summable) hbd_int hF_sum
  have hml : HasSum (fun n : ℕ ↦ ∫ t in Set.Ioi 0, F n t) (Complex.mittagLeffler α 1 z) := by
    refine (Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα₀) 1 z).congr_fun
      fun n ↦ ?_
    dsimp only [F]
    rw [integral_const_mul, integral_complex_ofReal,
      integral_pow_mul_mainardiWrightReal_Ioi hα₀ hα₁ n]
    have harg : (α : ℂ) * (n : ℂ) + (1 : ℂ) = ((α * (n : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; rfl
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [harg, Complex.Gamma_ofReal]
    push_cast
    field_simp [hfac_ne]
  exact hdom.unique hml

/-- Second complex Mittag–Leffler subordination identity on $(0, \infty)$: for $0 < \alpha < 1$
and $z \in \mathbb{C}$,
$$\int_0^\infty \alpha t\,\Phi_\alpha(t)\,\mathrm{e}^{z t}\,\mathrm{d}t =
  E_{\alpha, \alpha}(z).$$ -/
theorem integral_mul_mainardiWrightReal_mul_exp_complex_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (z : ℂ) :
    ∫ t in Set.Ioi 0, ((α * t * mainardiWrightReal α t : ℝ) : ℂ) * Complex.exp (z * t) =
      Complex.mittagLeffler α α z := by
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (z ^ n / (n.factorial : ℂ)) * (((α * (t ^ (n + 1) * mainardiWrightReal α t)) : ℝ) : ℂ)
  let bd : ℕ → ℝ → ℝ := fun n t ↦
    (‖z‖ ^ n / (n.factorial : ℝ)) * (α * (t ^ (n + 1) * mainardiWrightReal α t))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_pow (n + 1)).mul
        (continuous_mainardiWrightReal hα₀ hα₁))))).aestronglyMeasurable
  have hbd_le : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖F n t‖ ≤ bd n t := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn : 0 ≤ α * (t ^ (n + 1) * mainardiWrightReal α t) :=
      mul_nonneg hα₀.le (mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le (n + 1))
        (mainardiWrightReal_nonneg hα₀ hα₁ (mem_Ioi.mp ht).le))
    dsimp only [F, bd]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hnn]
  have hbd_sum : ∀ t : ℝ, HasSum (fun n : ℕ ↦ bd n t)
      ((α * t * mainardiWrightReal α t) * Real.exp (‖z‖ * t)) := by
    intro t
    have hexp : HasSum (fun n : ℕ ↦ (‖z‖ * t) ^ n / (n.factorial : ℝ)) (Real.exp (‖z‖ * t)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (‖z‖ * t)
    refine (hexp.mul_left (α * t * mainardiWrightReal α t)).congr_fun fun n ↦ ?_
    dsimp only [bd]
    rw [mul_pow, pow_succ']
    ring
  have hbd_int : IntegrableOn (fun t : ℝ ↦ ∑' n : ℕ, bd n t) (Set.Ioi 0) :=
    (integrableOn_mul_exp_mul_mainardiWrightReal_Ioi hα₀ hα₁ (R := ‖z‖)).congr_fun
      (fun t _ ↦ ((hbd_sum t).tsum_eq).symm) measurableSet_Ioi
  have hF_sum : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasSum (fun n : ℕ ↦ F n t)
        (((α * t * mainardiWrightReal α t : ℝ) : ℂ) * Complex.exp (z * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hexp : HasSum (fun n : ℕ ↦ (z * (t : ℂ)) ^ n / (n.factorial : ℂ))
        (Complex.exp (z * t)) := by
      simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * (t : ℂ))
    refine (hexp.mul_left ((α * t * mainardiWrightReal α t : ℝ) : ℂ)).congr_fun fun n ↦ ?_
    dsimp only [F]
    rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, pow_succ']
    push_cast
    ring
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence bd hF_meas hbd_le
    (ae_of_all _ fun t ↦ (hbd_sum t).summable) hbd_int hF_sum
  have hml : HasSum (fun n : ℕ ↦ ∫ t in Set.Ioi 0, F n t) (Complex.mittagLeffler α α z) := by
    refine (Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα₀) α z).congr_fun
      fun n ↦ ?_
    dsimp only [F]
    rw [integral_const_mul, integral_complex_ofReal, integral_const_mul,
      integral_pow_mul_mainardiWrightReal_Ioi hα₀ hα₁ (n + 1)]
    have hΓ : Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) =
        (α * ((n : ℝ) + 1)) * Real.Gamma (α * (n : ℝ) + α) := by
      rw [show α * ((n + 1 : ℕ) : ℝ) + 1 = (α * (n : ℝ) + α) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
      congr 1
      ring
    have harg : (α : ℂ) * (n : ℂ) + (α : ℂ) = ((α * (n : ℝ) + α : ℝ) : ℂ) := by
      push_cast; rfl
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
    have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    rw [hΓ, Nat.factorial_succ, Nat.cast_mul, harg, Complex.Gamma_ofReal]
    push_cast
    field_simp [hfac_ne, hα_ne, hn1_ne]
  exact hdom.unique hml

/-- Real Mittag–Leffler subordination identity on $(0, \infty)$: for $0 < \alpha < 1$ and
$x \in \mathbb{R}$,
$$\int_0^\infty \Phi_\alpha(t)\,\mathrm{e}^{x t}\,\mathrm{d}t = E_{\alpha, 1}(x).$$ -/
theorem integral_mainardiWrightReal_mul_exp_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (x : ℝ) :
    ∫ t in Set.Ioi 0, mainardiWrightReal α t * Real.exp (x * t) = Real.mittagLeffler α 1 x := by
  have hint := integrableOn_mainardiWrightReal_mul_exp_complex_Ioi hα₀ hα₁ (x : ℂ)
  have hre := congrArg Complex.re (integral_mainardiWrightReal_mul_exp_complex_Ioi hα₀ hα₁ (x : ℂ))
  have hint_re := integral_re hint
  simp only [RCLike.re_to_complex] at hint_re
  rw [← hint_re] at hre
  rw [Real.mittagLeffler_def, Complex.ofReal_one, ← hre]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Second real Mittag–Leffler subordination identity on $(0, \infty)$: for $0 < \alpha < 1$ and
$x \in \mathbb{R}$,
$$\int_0^\infty \alpha t\,\Phi_\alpha(t)\,\mathrm{e}^{x t}\,\mathrm{d}t =
  E_{\alpha, \alpha}(x).$$ -/
theorem integral_mul_mainardiWrightReal_mul_exp_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (x : ℝ) :
    ∫ t in Set.Ioi 0, (α * t * mainardiWrightReal α t) * Real.exp (x * t) =
      Real.mittagLeffler α α x := by
  have hint := integrableOn_mul_mainardiWrightReal_mul_exp_complex_Ioi hα₀ hα₁ (x : ℂ)
  have hre :=
    congrArg Complex.re (integral_mul_mainardiWrightReal_mul_exp_complex_Ioi hα₀ hα₁ (x : ℂ))
  have hint_re := integral_re hint
  simp only [RCLike.re_to_complex] at hint_re
  rw [← hint_re] at hre
  rw [Real.mittagLeffler_def, ← hre]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Banach-Algebra Extensions -/

section BanachAlgebra

private lemma norm_pow_le_max_one_mul {A : Type*} [NormedRing A] (a : A) (n : ℕ) :
    ‖a ^ n‖ ≤ max ‖(1 : A)‖ 1 * ‖a‖ ^ n := by
  cases n with
  | zero =>
    simp only [pow_zero, mul_one, le_max_iff, le_refl, true_or]
  | succ k =>
    calc ‖a ^ (k + 1)‖ ≤ ‖a‖ ^ (k + 1) := norm_pow_le' a (Nat.succ_pos k)
      _ = 1 * ‖a‖ ^ (k + 1) := (one_mul _).symm
      _ ≤ max ‖(1 : A)‖ 1 * ‖a‖ ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg a) _)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private lemma norm_exp_smul_le_max_one_mul_exp (a : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • a)‖ ≤ max ‖(1 : A)‖ 1 * Real.exp (‖a‖ * t) := by
  let M : ℝ := max ‖(1 : A)‖ 1
  rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • a)).tsum_eq]
  have hsum : HasSum (fun n : ℕ ↦ M * ((n.factorial : ℝ)⁻¹ * (‖a‖ * t) ^ n))
      (M * Real.exp (‖a‖ * t)) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖a‖ * t)).mul_left M
  refine tsum_of_norm_bounded hsum fun n ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_pow,
    norm_smul, Real.norm_of_nonneg (pow_nonneg ht n)]
  calc (n.factorial : ℝ)⁻¹ * (t ^ n * ‖a ^ n‖)
      ≤ (n.factorial : ℝ)⁻¹ * (t ^ n * (M * ‖a‖ ^ n)) := by
        gcongr; exact norm_pow_le_max_one_mul a n
    _ = M * ((n.factorial : ℝ)⁻¹ * (‖a‖ * t) ^ n) := by rw [mul_pow]; ring

/-- Half-line Bochner integrability of $t \mapsto \Phi_\alpha(t) \cdot \exp(t a)$ in any complete
normed $\mathbb{R}$-algebra for $0 < \alpha < 1$. -/
theorem integrableOn_mainardiWrightReal_smul_exp_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (a : A) :
    IntegrableOn (fun t : ℝ ↦ mainardiWrightReal α t • NormedSpace.exp (t • a)) (Set.Ioi 0) := by
  have hexp_cont : Continuous (NormedSpace.exp : A → A) :=
    continuous_iff_continuousAt.mpr fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ ↦ mainardiWrightReal α t • NormedSpace.exp (t • a))
        (volume.restrict (Set.Ioi 0)) :=
    ((continuous_mainardiWrightReal hα₀ hα₁).smul
      (hexp_cont.comp (continuous_id.smul continuous_const))).aestronglyMeasurable
  refine ((integrableOn_exp_mul_mainardiWrightReal_Ioi hα₀ hα₁ (R := ‖a‖)).const_mul
    (max ‖(1 : A)‖ 1)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 ≤ t := (mem_Ioi.mp ht).le
  have hΦnn : 0 ≤ mainardiWrightReal α t := mainardiWrightReal_nonneg hα₀ hα₁ ht₀
  rw [norm_smul, Real.norm_of_nonneg hΦnn]
  calc mainardiWrightReal α t * ‖NormedSpace.exp (t • a)‖
      ≤ mainardiWrightReal α t * (max ‖(1 : A)‖ 1 * Real.exp (‖a‖ * t)) :=
        mul_le_mul_of_nonneg_left (norm_exp_smul_le_max_one_mul_exp a ht₀) hΦnn
    _ = max ‖(1 : A)‖ 1 * (Real.exp (‖a‖ * t) * mainardiWrightReal α t) := by ring

/-- Half-line Bochner integrability of $t \mapsto \alpha t \Phi_\alpha(t) \cdot \exp(t a)$ in any
complete normed $\mathbb{R}$-algebra for $0 < \alpha < 1$. -/
theorem integrableOn_mul_mainardiWrightReal_smul_exp_Ioi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (a : A) :
    IntegrableOn (fun t : ℝ ↦ (α * t * mainardiWrightReal α t) • NormedSpace.exp (t • a))
      (Set.Ioi 0) := by
  have hexp_cont : Continuous (NormedSpace.exp : A → A) :=
    continuous_iff_continuousAt.mpr fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
  have hmeas :
      AEStronglyMeasurable
        (fun t : ℝ ↦ (α * t * mainardiWrightReal α t) • NormedSpace.exp (t • a))
        (volume.restrict (Set.Ioi 0)) :=
    (((continuous_const.mul continuous_id).mul (continuous_mainardiWrightReal hα₀ hα₁)).smul
      (hexp_cont.comp (continuous_id.smul continuous_const))).aestronglyMeasurable
  refine ((integrableOn_mul_exp_mul_mainardiWrightReal_Ioi hα₀ hα₁ (R := ‖a‖)).const_mul
    (max ‖(1 : A)‖ 1)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 ≤ t := (mem_Ioi.mp ht).le
  have hnn : 0 ≤ α * t * mainardiWrightReal α t :=
    mul_nonneg (mul_nonneg hα₀.le ht₀) (mainardiWrightReal_nonneg hα₀ hα₁ ht₀)
  rw [norm_smul, Real.norm_of_nonneg hnn]
  calc (α * t * mainardiWrightReal α t) * ‖NormedSpace.exp (t • a)‖
      ≤ (α * t * mainardiWrightReal α t) * (max ‖(1 : A)‖ 1 * Real.exp (‖a‖ * t)) :=
        mul_le_mul_of_nonneg_left (norm_exp_smul_le_max_one_mul_exp a ht₀) hnn
    _ = max ‖(1 : A)‖ 1 * ((α * t * mainardiWrightReal α t) * Real.exp (‖a‖ * t)) := by ring

/-- Banach-algebra Mittag–Leffler series expansion of the $\Phi_\alpha$-subordinated exponential
integral: for $0 < \alpha < 1$ and $a \in A$,
$$\sum_{n=0}^{\infty} \frac{a^n}{\Gamma(\alpha n + 1)} =
  \int_0^\infty \Phi_\alpha(t)\,\exp(t a)\,\mathrm{d}t.$$ -/
theorem integral_mainardiWrightReal_smul_exp_Ioi_eq_tsum {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (a : A) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (α * (n : ℝ) + 1))⁻¹ • a ^ n)
      (∫ t in Set.Ioi 0, mainardiWrightReal α t • NormedSpace.exp (t • a)) := by
  let M : ℝ := max ‖(1 : A)‖ 1
  let F : ℕ → ℝ → A := fun n t ↦
    ((n.factorial : ℝ)⁻¹ * (t ^ n * mainardiWrightReal α t)) • a ^ n
  let bd : ℕ → ℝ → ℝ := fun n t ↦
    M * ((‖a‖ ^ n / (n.factorial : ℝ)) * (t ^ n * mainardiWrightReal α t))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    ((continuous_const.mul ((continuous_pow n).mul
      (continuous_mainardiWrightReal hα₀ hα₁))).smul continuous_const).aestronglyMeasurable
  have hbd_le : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖F n t‖ ≤ bd n t := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn : 0 ≤ (n.factorial : ℝ)⁻¹ * (t ^ n * mainardiWrightReal α t) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le n)
          (mainardiWrightReal_nonneg hα₀ hα₁ (mem_Ioi.mp ht).le))
    dsimp only [F, bd]
    rw [norm_smul, Real.norm_of_nonneg hnn]
    calc (n.factorial : ℝ)⁻¹ * (t ^ n * mainardiWrightReal α t) * ‖a ^ n‖
        ≤ (n.factorial : ℝ)⁻¹ * (t ^ n * mainardiWrightReal α t) * (M * ‖a‖ ^ n) :=
          mul_le_mul_of_nonneg_left (norm_pow_le_max_one_mul a n) hnn
      _ = M * ((‖a‖ ^ n / (n.factorial : ℝ)) * (t ^ n * mainardiWrightReal α t)) := by
          rw [div_eq_mul_inv]; ring
  have hbd_sum : ∀ t : ℝ, HasSum (fun n : ℕ ↦ bd n t)
      (M * (Real.exp (‖a‖ * t) * mainardiWrightReal α t)) := by
    intro t
    have hexp : HasSum (fun n : ℕ ↦ (‖a‖ * t) ^ n / (n.factorial : ℝ)) (Real.exp (‖a‖ * t)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (‖a‖ * t)
    refine ((hexp.mul_right (mainardiWrightReal α t)).mul_left M).congr_fun fun n ↦ ?_
    dsimp only [bd]
    rw [mul_pow]
    ring
  have hbd_int : IntegrableOn (fun t : ℝ ↦ ∑' n : ℕ, bd n t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_mainardiWrightReal_Ioi hα₀ hα₁ (R := ‖a‖)).const_mul M)
      (fun t _ ↦ ((hbd_sum t).tsum_eq).symm) measurableSet_Ioi
  have hF_sum : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasSum (fun n : ℕ ↦ F n t) (mainardiWrightReal α t • NormedSpace.exp (t • a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hexp := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • a)).const_smul
      (mainardiWrightReal α t)
    refine hexp.congr_fun fun n ↦ ?_
    dsimp only [F]
    rw [smul_pow, smul_smul, smul_smul]
    congr 1
    ring
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence bd hF_meas hbd_le
    (ae_of_all _ fun t ↦ (hbd_sum t).summable) hbd_int hF_sum
  refine hdom.congr_fun fun n ↦ ?_
  dsimp only [F]
  rw [integral_smul_const, integral_const_mul,
    integral_pow_mul_mainardiWrightReal_Ioi hα₀ hα₁ n]
  congr 1
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hfac_ne]

/-- Second Banach-algebra Mittag–Leffler series expansion of the subordinated exponential
integral: for $0 < \alpha < 1$ and $a \in A$,
$$\sum_{n=0}^{\infty} \frac{a^n}{\Gamma(\alpha n + \alpha)} =
  \int_0^\infty \alpha t\,\Phi_\alpha(t)\,\exp(t a)\,\mathrm{d}t.$$ -/
theorem integral_mul_mainardiWrightReal_smul_exp_Ioi_eq_tsum {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (a : A) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (α * (n : ℝ) + α))⁻¹ • a ^ n)
      (∫ t in Set.Ioi 0, (α * t * mainardiWrightReal α t) • NormedSpace.exp (t • a)) := by
  let M : ℝ := max ‖(1 : A)‖ 1
  let F : ℕ → ℝ → A := fun n t ↦
    ((α * (n.factorial : ℝ)⁻¹) * (t ^ (n + 1) * mainardiWrightReal α t)) • a ^ n
  let bd : ℕ → ℝ → ℝ := fun n t ↦
    M * ((‖a‖ ^ n / (n.factorial : ℝ)) * (α * (t ^ (n + 1) * mainardiWrightReal α t)))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    ((continuous_const.mul ((continuous_pow (n + 1)).mul
      (continuous_mainardiWrightReal hα₀ hα₁))).smul continuous_const).aestronglyMeasurable
  have hbd_le : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖F n t‖ ≤ bd n t := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn : 0 ≤ (α * (n.factorial : ℝ)⁻¹) * (t ^ (n + 1) * mainardiWrightReal α t) :=
      mul_nonneg (mul_nonneg hα₀.le (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le (n + 1))
          (mainardiWrightReal_nonneg hα₀ hα₁ (mem_Ioi.mp ht).le))
    dsimp only [F, bd]
    rw [norm_smul, Real.norm_of_nonneg hnn]
    calc (α * (n.factorial : ℝ)⁻¹) * (t ^ (n + 1) * mainardiWrightReal α t) * ‖a ^ n‖
        ≤ (α * (n.factorial : ℝ)⁻¹) * (t ^ (n + 1) * mainardiWrightReal α t) * (M * ‖a‖ ^ n) :=
          mul_le_mul_of_nonneg_left (norm_pow_le_max_one_mul a n) hnn
      _ = M * ((‖a‖ ^ n / (n.factorial : ℝ)) * (α * (t ^ (n + 1) * mainardiWrightReal α t))) := by
          rw [div_eq_mul_inv]; ring
  have hbd_sum : ∀ t : ℝ, HasSum (fun n : ℕ ↦ bd n t)
      (M * ((α * t * mainardiWrightReal α t) * Real.exp (‖a‖ * t))) := by
    intro t
    have hexp : HasSum (fun n : ℕ ↦ (‖a‖ * t) ^ n / (n.factorial : ℝ)) (Real.exp (‖a‖ * t)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (‖a‖ * t)
    refine ((hexp.mul_left (α * t * mainardiWrightReal α t)).mul_left M).congr_fun fun n ↦ ?_
    dsimp only [bd]
    rw [mul_pow, pow_succ']
    ring
  have hbd_int : IntegrableOn (fun t : ℝ ↦ ∑' n : ℕ, bd n t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_mul_exp_mul_mainardiWrightReal_Ioi hα₀ hα₁ (R := ‖a‖)).const_mul M)
      (fun t _ ↦ ((hbd_sum t).tsum_eq).symm) measurableSet_Ioi
  have hF_sum : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasSum (fun n : ℕ ↦ F n t)
        ((α * t * mainardiWrightReal α t) • NormedSpace.exp (t • a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hexp := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • a)).const_smul
      (α * t * mainardiWrightReal α t)
    refine hexp.congr_fun fun n ↦ ?_
    dsimp only [F]
    rw [smul_pow, smul_smul, smul_smul, pow_succ']
    congr 1
    ring
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence bd hF_meas hbd_le
    (ae_of_all _ fun t ↦ (hbd_sum t).summable) hbd_int hF_sum
  refine hdom.congr_fun fun n ↦ ?_
  dsimp only [F]
  rw [integral_smul_const, integral_const_mul,
    integral_pow_mul_mainardiWrightReal_Ioi hα₀ hα₁ (n + 1)]
  congr 1
  have hΓ : Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) =
      (α * ((n : ℝ) + 1)) * Real.Gamma (α * (n : ℝ) + α) := by
    rw [show α * ((n + 1 : ℕ) : ℝ) + 1 = (α * (n : ℝ) + α) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
    congr 1
    ring
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [hΓ, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hfac_ne, hα₀.ne', hn1_ne]

end BanachAlgebra

end Papers.arxiv_2207_14110
