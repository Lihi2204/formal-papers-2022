/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208,
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BoxMomentLimits
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2208_09208.Defs
public import Papers.arxiv_2208_09208.SokhotskiRegularization

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Long Coherence Length Limit: First Magnetic Limit and 2D Alternating Sample Limit

This module formalizes the first-magnetic-term long-coherence-length (`L → ∞`)
discrete-to-continuous momentum limits in Section III.B.1 (`\label{LCLL}`,
`\eqref{firstmagnetic1_org}`) and Appendix D (`\label{AAC}`, `\eqref{firstmagneticI}`,
`\eqref{firstmagneticII}`) of *Gauge-Invariant Semi-Discrete Wigner Theory* (`arXiv:2208.09208v1`,
Phys. Rev. A 106, 052213 (2022)), together with the uniform two-dimensional alternating sample
sum convergence theorem needed for the mixed two-axis magnetic moment in
`LongCoherenceContinuum.lean`, on canonical `Mathlib`,
`PaperLib.Analysis.Fourier.BoxMomentLimits`, and
`Papers.arxiv_2208_09208.SokhotskiRegularization` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_09208.physicalBoxMoment_eq_boxMoment`,
  `Papers.arxiv_2208_09208.tendsto_firstMagneticI`,
  `Papers.arxiv_2208_09208.tendsto_firstMagneticII`,
  `Papers.arxiv_2208_09208.discreteFirstMagneticTerm2D`,
  `Papers.arxiv_2208_09208.tendsto_discreteFirstMagneticTerm2D`:
  direct `L → ∞` discrete-to-continuous momentum limits for the 1D and 2D first magnetic terms.
* `Papers.arxiv_2208_09208.doubleIntervalIntegral_tsum_eq_boxMoment_prod_tsum`,
  `Papers.arxiv_2208_09208.tsum_mode2_zero_first`,
  `Papers.arxiv_2208_09208.tsum_mode2_zero_second`,
  `Papers.arxiv_2208_09208.tendsto_double_alt_sample_sum`:
  2D box-moment sum evaluation and two-dimensional alternating sample sum limit theorem used for the
  mixed second magnetic, electric, and Appendix E continuum limits in `LongCoherenceContinuum.lean`.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v1`):
* Section III.B.1, `\eqref{firstmagnetic1_org}`: `discreteFirstMagneticTerm2D`,
  `tendsto_discreteFirstMagneticTerm2D`.
* Appendix D, `\eqref{firstmagneticI}`, `\eqref{firstmagneticII}`:
  `tendsto_firstMagneticI`, `tendsto_firstMagneticII`.

## Formalization Notes

* `\eqref{firstmagnetic1_org}` (`main.tex` line 801) prints `P_{M_x} s_y - P_{M_y} s_y` as a
  typographical slip for `P_{M_x} s_y - P_{M_y} s_x`, whereas `\eqref{Deafter}` (line 685) and
  `\eqref{firstmagneticII}` (line 1361) write `-P_{M_y} s_x`; `discreteFirstMagneticTerm2D` uses
  `P_x s_y - P_y s_x`. See `SokhotskiRegularization.lean` and `README.md#formalization-notes` for
  `\eqref{IbyParts}`.
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Interval Matrix

namespace Papers.arxiv_2208_09208

/-! ### Section III.B: Direct Discrete-to-Continuous Momentum Limits (`L → ∞`) -/

section DiscreteToContinuousLimits

private lemma exists_radius_vanish_1d {F : Type*} [Zero F] {g : ℝ → F}
    (hsupp : HasCompactSupport g) : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → g x = 0 := by
  obtain ⟨r, hr⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0 + 1, by positivity, fun x hx ↦ ?_⟩
  by_contra hgx
  have hmem := hr (subset_tsupport g hgx)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  linarith [le_max_left r 0]

/-- Identification of the physical-momentum symmetric interval integral
`L⁻¹ ∫_{-L/2}^{L/2} s^k exp(-i n ΔP s / ℏ) ds` (`ΔP = 2π ℏ / L`) with `Fourier.boxMoment L k n`
for `ℏ ≠ 0`. -/
theorem physicalBoxMoment_eq_boxMoment {ℏ : ℝ} (hℏ : ℏ ≠ 0) (L : ℝ) (k : ℕ) (n : ℤ) :
    (L : ℂ)⁻¹ * (∫ s in (-(L / 2))..(L / 2),
      (s : ℂ) ^ k *
        Complex.exp (-Complex.I * ((((n : ℝ) * (2 * Real.pi * ℏ / L) * s) / ℏ : ℝ) : ℂ))) =
      Fourier.boxMoment L k n := by
  rw [Fourier.boxMoment_def]
  refine congrArg ((L : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  congr 2; have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ; push_cast; field_simp [hℏC]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj iht =>
      have hfn : (fun x ↦ ∑ i ∈ insert j t, f i x) = fun x ↦ f j x + ∑ i ∈ t, f i x :=
        funext fun x ↦ Finset.sum_insert hj
      rw [hfn]
      exact (ht j (Finset.mem_insert_self j t)).add
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi, intervalIntegral.integral_add,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
    · exact hf i (Finset.mem_insert_self i s)
    · exact hsum_int s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)

private lemma intervalIntegral_tsum_eq_boxMoment_tsum {φ : ℝ → ℂ} (hsupp : HasCompactSupport φ)
    {ℏ L : ℝ} (hℏ : 0 < ℏ) (hL : 0 < L) (k : ℕ) (P : ℝ) :
    (L : ℂ)⁻¹ * (∫ s in (-(L / 2))..(L / 2),
      ∑' n : ℤ, (s : ℂ) ^ k *
        Complex.exp (-Complex.I * ((((n : ℝ) * (2 * Real.pi * ℏ / L) * s) / ℏ : ℝ) : ℂ)) *
        φ (P - (n : ℝ) * (2 * Real.pi * ℏ / L))) =
      ∑' n : ℤ, Fourier.boxMoment L k n * φ (P - (n : ℝ) * (2 * Real.pi * ℏ / L)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_vanish_1d hsupp
  let h : ℝ := 2 * Real.pi * ℏ / L
  have hh : 0 < h := div_pos (by positivity) hL
  let N : ℤ := Nat.ceil ((R + |P|) / h) + 1
  let S : Finset ℤ := Finset.Icc (-N) N
  have hvan : ∀ n : ℤ, n ∉ S → φ (P - (n : ℝ) * h) = 0 := fun n hn ↦ by
    simp only [S, Finset.mem_Icc, not_and, not_le] at hn
    have hn_abs : (Nat.ceil ((R + |P|) / h) : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast (show (Nat.ceil ((R + |P|) / h) : ℤ) ≤ |n| by
        by_cases h1 : -N ≤ n
        · exact le_trans (by omega) (le_abs_self _)
        · push Not at h1; exact le_trans (by omega) (neg_le_abs _))
    have hnR : R + |P| ≤ |(n : ℝ) * h| := by
      rw [abs_mul, abs_of_pos hh]; exact (div_le_iff₀ hh).1 ((Nat.le_ceil _).trans hn_abs)
    have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) * h) P
    rw [abs_sub_comm ((n : ℝ) * h) P] at h1
    exact hR _ (by linarith)
  have hsum_in (s : ℝ) : (∑' n : ℤ, (s : ℂ) ^ k *
        Complex.exp (-Complex.I * ((((n : ℝ) * h * s) / ℏ : ℝ) : ℂ)) * φ (P - (n : ℝ) * h)) =
      ∑ n ∈ S, (s : ℂ) ^ k *
        Complex.exp (-Complex.I * ((((n : ℝ) * h * s) / ℏ : ℝ) : ℂ)) * φ (P - (n : ℝ) * h) :=
    tsum_eq_sum fun n hn ↦ by rw [hvan n hn, mul_zero]
  change (L : ℂ)⁻¹ * (∫ s in (-(L / 2))..(L / 2),
      ∑' n : ℤ, (s : ℂ) ^ k *
        Complex.exp (-Complex.I * ((((n : ℝ) * h * s) / ℏ : ℝ) : ℂ)) * φ (P - (n : ℝ) * h)) =
    ∑' n : ℤ, Fourier.boxMoment L k n * φ (P - (n : ℝ) * h)
  rw [intervalIntegral.integral_congr fun s _ ↦ hsum_in s,
    tsum_eq_sum (s := S) (fun n hn ↦ by rw [hvan n hn, mul_zero]),
    intervalIntegral_finset_sum]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, ← mul_assoc,
      physicalBoxMoment_eq_boxMoment hℏ.ne' L k n]
  · intro n _; exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- First one-dimensional magnetic long-coherence-length limit (`L_y → ∞`): the discrete momentum
series with factor `P_x s_y` converges to `(B(y) e / m) P_x g'(P_y)`. -/
theorem tendsto_firstMagneticI {ℏ : ℝ} (hℏ : 0 < ℏ) (e : ℝ) {m : ℝ} (hm : m ≠ 0)
    (B₀ B₁ y Px Py : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    Tendsto (fun Ly : ℝ ↦
      magneticCouplingConst ℏ e m B₀ B₁ y *
        ∫ sy in (-(Ly / 2))..(Ly / 2), (2 * Real.pi * (ℏ : ℂ))⁻¹ *
          (∑' my : ℤ, (Px : ℂ) * (sy : ℂ) *
            Complex.exp (-Complex.I * ((((my : ℝ) * (2 * Real.pi * ℏ / Ly) * sy) / ℏ : ℝ) : ℂ)) *
            g (Py - (my : ℝ) * (2 * Real.pi * ℏ / Ly)) *
            ((2 * Real.pi * ℏ / Ly : ℝ) : ℂ)))
      atTop
      (𝓝 (((linearMagneticScalar B₀ B₁ y * e / m : ℝ) : ℂ) * (Px : ℂ) * deriv g Py)) := by
  have hlim := (Fourier.tendsto_boxMoment_one_sum hg hsupp hℏ Py).const_mul
    (magneticCouplingConst ℏ e m B₀ B₁ y * (Px : ℂ))
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  have htarget : magneticCouplingConst ℏ e m B₀ B₁ y * (Px : ℂ) *
      (Complex.I * (ℏ : ℂ) * deriv g Py) =
      ((linearMagneticScalar B₀ B₁ y * e / m : ℝ) : ℂ) * (Px : ℂ) * deriv g Py := by
    rw [magneticCouplingConst_def]; push_cast; field_simp [hℏC, hmC, Complex.I_ne_zero]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ly hLy
  have hLyC : (Ly : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hLy.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hint := intervalIntegral_tsum_eq_boxMoment_tsum hsupp hℏ hLy 1 Py
  simp only [pow_one] at hint
  rw [mul_assoc, ← hint, ← mul_assoc]
  have hrew : (∫ sy in (-(Ly / 2))..(Ly / 2), (2 * Real.pi * (ℏ : ℂ))⁻¹ *
        ∑' my : ℤ, (Px : ℂ) * (sy : ℂ) *
          Complex.exp (-Complex.I * ((((my : ℝ) * (2 * Real.pi * ℏ / Ly) * sy) / ℏ : ℝ) : ℂ)) *
          g (Py - (my : ℝ) * (2 * Real.pi * ℏ / Ly)) * ((2 * Real.pi * ℏ / Ly : ℝ) : ℂ)) =
      ((Px : ℂ) * (Ly : ℂ)⁻¹) * ∫ sy in (-(Ly / 2))..(Ly / 2),
        ∑' my : ℤ, (sy : ℂ) *
          Complex.exp (-Complex.I * ((((my : ℝ) * (2 * Real.pi * ℏ / Ly) * sy) / ℏ : ℝ) : ℂ)) *
          g (Py - (my : ℝ) * (2 * Real.pi * ℏ / Ly)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun sy _ ↦ ?_
    have hc (my : ℤ) : (Px : ℂ) * (sy : ℂ) *
          Complex.exp (-Complex.I * ((((my : ℝ) * (2 * Real.pi * ℏ / Ly) * sy) / ℏ : ℝ) : ℂ)) *
          g (Py - (my : ℝ) * (2 * Real.pi * ℏ / Ly)) * ((2 * Real.pi * ℏ / Ly : ℝ) : ℂ) =
        ((Px : ℂ) * ((2 * Real.pi * ℏ / Ly : ℝ) : ℂ)) *
          ((sy : ℂ) *
            Complex.exp (-Complex.I * ((((my : ℝ) * (2 * Real.pi * ℏ / Ly) * sy) / ℏ : ℝ) : ℂ)) *
            g (Py - (my : ℝ) * (2 * Real.pi * ℏ / Ly))) := by ring
    simp_rw [hc, tsum_mul_left, ← mul_assoc]
    congr 1; push_cast; field_simp [hℏC, hLyC, hpiC]
  rw [hrew]; ring

/-- Second one-dimensional magnetic long-coherence-length limit (`L_x → ∞`): the discrete momentum
series with factor `-P_y s_x` converges to `-(B(y) e / m) P_y g'(P_x)`. -/
theorem tendsto_firstMagneticII {ℏ : ℝ} (hℏ : 0 < ℏ) (e : ℝ) {m : ℝ} (hm : m ≠ 0)
    (B₀ B₁ y Px Py : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    Tendsto (fun Lx : ℝ ↦
      -magneticCouplingConst ℏ e m B₀ B₁ y *
        ∫ sx in (-(Lx / 2))..(Lx / 2), (2 * Real.pi * (ℏ : ℂ))⁻¹ *
          (∑' mx : ℤ, (Py : ℂ) * (sx : ℂ) *
            Complex.exp (-Complex.I * ((((mx : ℝ) * (2 * Real.pi * ℏ / Lx) * sx) / ℏ : ℝ) : ℂ)) *
            g (Px - (mx : ℝ) * (2 * Real.pi * ℏ / Lx)) *
            ((2 * Real.pi * ℏ / Lx : ℝ) : ℂ)))
      atTop
      (𝓝 (-(((linearMagneticScalar B₀ B₁ y * e / m : ℝ) : ℂ) * (Py : ℂ) * deriv g Px))) := by
  simpa [neg_mul] using (tendsto_firstMagneticI hℏ e hm B₀ B₁ y Py Px hg hsupp).neg

private lemma exists_radius_vanish_2d {F : Type*} [Zero F] {ψ : Vec2 → F}
    (hsupp : HasCompactSupport ψ) : ∃ R : ℝ, 0 < R ∧ ∀ q : Vec2, R ≤ ‖q‖ → ψ q = 0 := by
  obtain ⟨r, hr⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0 + 1, by positivity, fun q hq ↦ ?_⟩
  by_contra hψq
  have hmem := hr (subset_tsupport ψ hψq)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [le_max_left r 0]

/-- For a compactly supported `ψ : Vec2 → ℂ`, only finitely many modes inside a box `[-N, N]²`
contribute to `ψ (P - m ⊙ ΔP)`. -/
theorem exists_finset_mode2_vanish {ψ : Vec2 → ℂ} (hsupp : HasCompactSupport ψ)
    {ℏ : ℝ} (hℏ : 0 < ℏ) {L : Vec2} (hL : ∀ i, 0 < L i) (P : Vec2) :
    ∃ N : ℤ, ∀ m : Mode2,
      (m 0, m 1) ∉ Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N →
      ψ (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i) = 0 := by
  obtain ⟨R, _, hR⟩ := exists_radius_vanish_2d hsupp
  let h₀ := discreteMomentumStep2D ℏ L 0
  let h₁ := discreteMomentumStep2D ℏ L 1
  have hh₀ : 0 < h₀ := by
    dsimp [h₀]; rw [discreteMomentumStep2D_def]; exact div_pos (by positivity) (hL 0)
  have hh₁ : 0 < h₁ := by
    dsimp [h₁]; rw [discreteMomentumStep2D_def]; exact div_pos (by positivity) (hL 1)
  let N : ℤ := max (Nat.ceil ((R + |P 0|) / h₀)) (Nat.ceil ((R + |P 1|) / h₁)) + 1
  refine ⟨N, fun m hm ↦ hR _ ?_⟩
  rw [Finset.mem_product, not_and_or] at hm
  rcases hm with h0 | h1
  · simp only [Finset.mem_Icc, not_and, not_le] at h0
    have hm_abs : (Nat.ceil ((R + |P 0|) / h₀) : ℝ) ≤ |(m 0 : ℝ)| := by
      exact_mod_cast (show (Nat.ceil ((R + |P 0|) / h₀) : ℤ) ≤ |m 0| by
        have hN : (Nat.ceil ((R + |P 0|) / h₀) : ℤ) + 1 ≤ N := by dsimp [N]; omega
        by_cases hc : -N ≤ m 0
        · exact le_trans (by omega) (le_abs_self _)
        · push Not at hc; exact le_trans (by omega) (neg_le_abs _))
    have hmR : R + |P 0| ≤ |(m 0 : ℝ) * h₀| := by
      rw [abs_mul, abs_of_pos hh₀]; exact (div_le_iff₀ hh₀).1 ((Nat.le_ceil _).trans hm_abs)
    have habs := abs_sub_abs_le_abs_sub ((m 0 : ℝ) * h₀) (P 0)
    rw [abs_sub_comm ((m 0 : ℝ) * h₀) (P 0)] at habs
    exact (show R ≤ |P 0 - (m 0 : ℝ) * discreteMomentumStep2D ℏ L 0| by
      dsimp only [h₀] at hmR habs; linarith).trans
      (norm_le_pi_norm (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i) 0)
  · simp only [Finset.mem_Icc, not_and, not_le] at h1
    have hm_abs : (Nat.ceil ((R + |P 1|) / h₁) : ℝ) ≤ |(m 1 : ℝ)| := by
      exact_mod_cast (show (Nat.ceil ((R + |P 1|) / h₁) : ℤ) ≤ |m 1| by
        have hN : (Nat.ceil ((R + |P 1|) / h₁) : ℤ) + 1 ≤ N := by dsimp [N]; omega
        by_cases hc : -N ≤ m 1
        · exact le_trans (by omega) (le_abs_self _)
        · push Not at hc; exact le_trans (by omega) (neg_le_abs _))
    have hmR : R + |P 1| ≤ |(m 1 : ℝ) * h₁| := by
      rw [abs_mul, abs_of_pos hh₁]; exact (div_le_iff₀ hh₁).1 ((Nat.le_ceil _).trans hm_abs)
    have habs := abs_sub_abs_le_abs_sub ((m 1 : ℝ) * h₁) (P 1)
    rw [abs_sub_comm ((m 1 : ℝ) * h₁) (P 1)] at habs
    exact (show R ≤ |P 1 - (m 1 : ℝ) * discreteMomentumStep2D ℏ L 1| by
      dsimp only [h₁] at hmR habs; linarith).trans
      (norm_le_pi_norm (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i) 1)

private def pairModeEquiv : Mode2 ≃ ℤ × ℤ where
  toFun m := (m 0, m 1)
  invFun p := ![p.1, p.2]
  left_inv m := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Evaluates the normalized two-dimensional coherence-box moment integral of a compactly
supported discrete-momentum sum as a double sum over `Mode2` of products of 1D `Fourier.boxMoment`
factors. -/
theorem doubleIntervalIntegral_tsum_eq_boxMoment_prod_tsum {ψ : Vec2 → ℂ}
    (hsupp : HasCompactSupport ψ) {ℏ : ℝ} (hℏ : 0 < ℏ) {L : Vec2} (hL : ∀ i, 0 < L i)
    (k₀ k₁ : ℕ) (P : Vec2) :
    ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' m : Mode2,
            (sx : ℂ) ^ k₀ * (sy : ℂ) ^ k₁ *
              Complex.exp (-Complex.I *
                ((((m 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                  (m 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
              ψ (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i)) =
      ∑' m : Mode2,
        Fourier.boxMoment (L 0) k₀ (m 0) * Fourier.boxMoment (L 1) k₁ (m 1) *
          ψ (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i) := by
  obtain ⟨N, hvanN⟩ := exists_finset_mode2_vanish hsupp hℏ hL P
  let S : Finset Mode2 :=
    (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).map pairModeEquiv.symm.toEmbedding
  have hvan : ∀ m : Mode2, m ∉ S →
      ψ (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i) = 0 := fun m hm ↦
    hvanN m fun hmem ↦ hm (Finset.mem_map.2 ⟨(m 0, m 1), hmem, pairModeEquiv.symm_apply_apply m⟩)
  rw [tsum_eq_sum (s := S) (fun m hm ↦ by rw [hvan m hm, mul_zero])]
  have hinner (sx : ℝ) :
      (∫ sy in (-(L 1 / 2))..(L 1 / 2),
        ∑' m : Mode2,
          (sx : ℂ) ^ k₀ * (sy : ℂ) ^ k₁ *
            Complex.exp (-Complex.I *
              ((((m 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (m 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            ψ (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i)) =
        ∑ m ∈ S,
          ((sx : ℂ) ^ k₀ *
            Complex.exp (-Complex.I *
              ((((m 0 : ℝ) * (2 * Real.pi * ℏ / L 0) * sx) / ℏ : ℝ) : ℂ))) *
          ((L 1 : ℂ) * Fourier.boxMoment (L 1) k₁ (m 1) *
            ψ (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i)) := by
    have hts (sy : ℝ) :
        (∑' m : Mode2,
          (sx : ℂ) ^ k₀ * (sy : ℂ) ^ k₁ *
            Complex.exp (-Complex.I *
              ((((m 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (m 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            ψ (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i)) =
        ∑ m ∈ S,
          ((sx : ℂ) ^ k₀ *
            Complex.exp (-Complex.I *
              ((((m 0 : ℝ) * (2 * Real.pi * ℏ / L 0) * sx) / ℏ : ℝ) : ℂ))) *
          (((sy : ℂ) ^ k₁ *
            Complex.exp (-Complex.I *
              ((((m 1 : ℝ) * (2 * Real.pi * ℏ / L 1) * sy) / ℏ : ℝ) : ℂ))) *
            ψ (fun i ↦ P i - (m i : ℝ) * discreteMomentumStep2D ℏ L i)) := by
      rw [tsum_eq_sum (s := S) (fun m hm ↦ by rw [hvan m hm, mul_zero])]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hd0 := discreteMomentumStep2D_def ℏ L 0
      have hd1 := discreteMomentumStep2D_def ℏ L 1
      have hexp : Complex.exp (-Complex.I *
            ((((m 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
              (m 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) =
          Complex.exp (-Complex.I *
            ((((m 0 : ℝ) * (2 * Real.pi * ℏ / L 0) * sx) / ℏ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I *
            ((((m 1 : ℝ) * (2 * Real.pi * ℏ / L 1) * sy) / ℏ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, hd0, hd1]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [intervalIntegral.integral_congr fun sy _ ↦ hts sy, intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hL1C : (L 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hL 1).ne'
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      have hbm := physicalBoxMoment_eq_boxMoment hℏ.ne' (L 1) k₁ (m 1)
      have hbm' : (∫ sy in (-(L 1 / 2))..(L 1 / 2),
          (sy : ℂ) ^ k₁ *
            Complex.exp (-Complex.I *
              ((((m 1 : ℝ) * (2 * Real.pi * ℏ / L 1) * sy) / ℏ : ℝ) : ℂ))) =
          (L 1 : ℂ) * Fourier.boxMoment (L 1) k₁ (m 1) := by
        rw [← hbm, ← mul_assoc, mul_inv_cancel₀ hL1C, one_mul]
      rw [hbm', mul_assoc]
    · intro m _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_congr fun sx _ ↦ hinner sx, intervalIntegral_finset_sum]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hL0C : (L 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hL 0).ne'
    have hL1C : (L 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hL 1).ne'
    rw [intervalIntegral.integral_mul_const]
    have hbm := physicalBoxMoment_eq_boxMoment hℏ.ne' (L 0) k₀ (m 0)
    have hbm' : (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        (sx : ℂ) ^ k₀ *
          Complex.exp (-Complex.I *
            ((((m 0 : ℝ) * (2 * Real.pi * ℏ / L 0) * sx) / ℏ : ℝ) : ℂ))) =
        (L 0 : ℂ) * Fourier.boxMoment (L 0) k₀ (m 0) := by
      rw [← hbm, ← mul_assoc, mul_inv_cancel₀ hL0C, one_mul]
    rw [hbm']; push_cast; field_simp [hL0C, hL1C]
  · intro m _; exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma hasDerivAt_vec2_zero (c a x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (![c + s * a, x] : Vec2)) (a • Pi.single 0 1) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun s : ℝ ↦ (![c + s * a, x] : Vec2))
      (ContinuousLinearMap.pi fun j : Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (if j = 0 then a else 0)) t :=
    hasFDerivAt_pi.2 fun j : Fin 2 ↦ by
      fin_cases j
      · simpa using (((hasDerivAt_id t).mul_const a).const_add c).hasFDerivAt
      · simpa using (hasDerivAt_const t x).hasFDerivAt
  convert hcomp using 1
  ext v; simp [Pi.single_apply]

private lemma hasDerivAt_vec2_one (x c a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (![x, c + s * a] : Vec2)) (a • Pi.single 1 1) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun s : ℝ ↦ (![x, c + s * a] : Vec2))
      (ContinuousLinearMap.pi fun j : Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (if j = 1 then a else 0)) t :=
    hasFDerivAt_pi.2 fun j : Fin 2 ↦ by
      fin_cases j
      · simpa using (hasDerivAt_const t x).hasFDerivAt
      · simpa using (((hasDerivAt_id t).mul_const a).const_add c).hasFDerivAt
  convert hcomp using 1
  ext v; simp [Pi.single_apply]

/-- Derivative of the x-coordinate slice `u ↦ φ ![u, P 1]` equals
`fderiv ℝ φ P (Pi.single 0 1)`. -/
theorem deriv_slice_zero {φ : Vec2 → ℂ} {P : Vec2} (hφ : DifferentiableAt ℝ φ P) :
    deriv (fun u : ℝ ↦ φ ![u, P 1]) (P 0) = fderiv ℝ φ P (Pi.single 0 1) := by
  have hemb : HasDerivAt (fun u : ℝ ↦ (![u, P 1] : Vec2)) (Pi.single 0 1) (P 0) := by
    simpa [zero_add, mul_one, one_smul] using hasDerivAt_vec2_zero 0 1 (P 1) (P 0)
  have hP : (![P 0, P 1] : Vec2) = P := by ext i; fin_cases i <;> rfl
  have hφ' : DifferentiableAt ℝ φ ![P 0, P 1] := by rw [hP]; exact hφ
  have hc := (hφ'.hasFDerivAt.comp_hasDerivAt (P 0) hemb).deriv
  simpa [Function.comp_def, hP] using hc

/-- Derivative of the y-coordinate slice `u ↦ φ ![P 0, u]` equals
`fderiv ℝ φ P (Pi.single 1 1)`. -/
theorem deriv_slice_one {φ : Vec2 → ℂ} {P : Vec2} (hφ : DifferentiableAt ℝ φ P) :
    deriv (fun u : ℝ ↦ φ ![P 0, u]) (P 1) = fderiv ℝ φ P (Pi.single 1 1) := by
  have hemb : HasDerivAt (fun u : ℝ ↦ (![P 0, u] : Vec2)) (Pi.single 1 1) (P 1) := by
    simpa [zero_add, mul_one, one_smul] using hasDerivAt_vec2_one (P 0) 0 1 (P 1)
  have hP : (![P 0, P 1] : Vec2) = P := by ext i; fin_cases i <;> rfl
  have hφ' : DifferentiableAt ℝ φ ![P 0, P 1] := by rw [hP]; exact hφ
  have hc := (hφ'.hasFDerivAt.comp_hasDerivAt (P 1) hemb).deriv
  simpa [Function.comp_def, hP] using hc

/-- Smoothness restriction along the first coordinate of a `Vec2 → ℂ` map. -/
theorem contDiff_slice_zero {n : ℕ∞} {φ : Vec2 → ℂ} (hφ : ContDiff ℝ n φ) (c : ℝ) :
    ContDiff ℝ n (fun u : ℝ ↦ φ ![u, c]) :=
  hφ.comp (contDiff_pi.2 fun i ↦ by
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const)

/-- Smoothness restriction along the second coordinate of a `Vec2 → ℂ` map. -/
theorem contDiff_slice_one {n : ℕ∞} {φ : Vec2 → ℂ} (hφ : ContDiff ℝ n φ) (c : ℝ) :
    ContDiff ℝ n (fun u : ℝ ↦ φ ![c, u]) :=
  hφ.comp (contDiff_pi.2 fun i ↦ by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id)

/-- Compact support restriction along the first coordinate of a `Vec2 → ℂ` map. -/
theorem hasCompactSupport_slice_zero {φ : Vec2 → ℂ} (hsupp : HasCompactSupport φ) (c : ℝ) :
    HasCompactSupport (fun u : ℝ ↦ φ ![u, c]) := by
  obtain ⟨R, _, hR⟩ := exists_radius_vanish_2d hsupp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun u hu ↦ ?_
  rw [Function.mem_support] at hu; rw [Set.mem_Icc]; by_contra hnot
  have hbig : R ≤ |u| := by
    rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      by_contra hlt <;> exact hnot ⟨by linarith [abs_nonneg u], by linarith [abs_nonneg u]⟩
  exact hu (hR ![u, c] (hbig.trans (norm_le_pi_norm ![u, c] 0)))

/-- Compact support restriction along the second coordinate of a `Vec2 → ℂ` map. -/
theorem hasCompactSupport_slice_one {φ : Vec2 → ℂ} (hsupp : HasCompactSupport φ) (c : ℝ) :
    HasCompactSupport (fun u : ℝ ↦ φ ![c, u]) := by
  obtain ⟨R, _, hR⟩ := exists_radius_vanish_2d hsupp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun u hu ↦ ?_
  rw [Function.mem_support] at hu; rw [Set.mem_Icc]; by_contra hnot
  have hbig : R ≤ |u| := by
    rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      by_contra hlt <;> exact hnot ⟨by linarith [abs_nonneg u], by linarith [abs_nonneg u]⟩
  exact hu (hR ![c, u] (hbig.trans (norm_le_pi_norm ![c, u] 1)))

/-- Coordinate projection along `atTop : Filter Vec2` tends to `atTop : Filter ℝ`. -/
theorem tendsto_coord_atTop (i : Fin 2) : Tendsto (fun L : Vec2 ↦ L i) atTop atTop :=
  Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_atTop.2 ⟨fun _ ↦ b, fun _ hL ↦ hL i⟩

/-- Two-dimensional discrete first magnetic operator on `(-L_x/2, L_x/2) × (-L_y/2, L_y/2)` with
integrand factor `P_x s_y - P_y s_x`. -/
def discreteFirstMagneticTerm2D (ℏ e m B₀ B₁ : ℝ) (L P x : Vec2) (φ : Vec2 → ℂ) : ℂ :=
  magneticCouplingConst ℏ e m B₀ B₁ (x 1) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
    ∫ sx in (-(L 0 / 2))..(L 0 / 2),
      ∫ sy in (-(L 1 / 2))..(L 1 / 2),
        ∑' n : Mode2,
          ((P 0 : ℂ) * (sy : ℂ) - (P 1 : ℂ) * (sx : ℂ)) *
            Complex.exp (-Complex.I *
              ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            φ (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i)

/-- Defining formula for `discreteFirstMagneticTerm2D`. -/
theorem discreteFirstMagneticTerm2D_def (ℏ e m B₀ B₁ : ℝ) (L P x : Vec2) (φ : Vec2 → ℂ) :
    discreteFirstMagneticTerm2D ℏ e m B₀ B₁ L P x φ =
      magneticCouplingConst ℏ e m B₀ B₁ (x 1) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
        ∫ sx in (-(L 0 / 2))..(L 0 / 2),
          ∫ sy in (-(L 1 / 2))..(L 1 / 2),
            ∑' n : Mode2,
              ((P 0 : ℂ) * (sy : ℂ) - (P 1 : ℂ) * (sx : ℂ)) *
                Complex.exp (-Complex.I *
                  ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                    (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
                φ (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) := by
  rw [discreteFirstMagneticTerm2D]

/-- Splits a finitely supported `Mode2` sum `∑' m : Mode2, g m` into iterated `ℤ` sums. -/
theorem tsum_mode2_eq_prod {g : Mode2 → ℂ} {N : ℤ}
    (hvan : ∀ m : Mode2, (m 0, m 1) ∉ Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N → g m = 0) :
    (∑' m : Mode2, g m) = ∑' m₀ : ℤ, ∑' m₁ : ℤ, g ![m₀, m₁] := by
  have heq1 : (∑' m : Mode2, g m) = ∑' p : ℤ × ℤ, g ![p.1, p.2] := by
    simpa [pairModeEquiv] using (pairModeEquiv.symm.tsum_eq g).symm
  have hs_prod : Summable fun p : ℤ × ℤ ↦ g ![p.1, p.2] :=
    summable_of_ne_finset_zero (s := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N) fun p hp ↦
      hvan ![p.1, p.2] hp
  rw [heq1]
  exact hs_prod.tsum_prod' fun m₀ ↦
    summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun m₁ hm₁ ↦
      hvan ![m₀, m₁] fun hmem ↦ hm₁ (Finset.mem_product.1 hmem).2

/-- Collapses a double Fourier-moment sum `∑' n : Mode2, boxMoment L₀ 0 (n 0) * b (n 1) * Φ n`
to `∑' n₁ : ℤ, b n₁ * Φ ![0, n₁]` when `Φ` has finite rectangular support in `Mode2`. -/
theorem tsum_mode2_zero_first {L₀ : ℝ} (hL₀ : 0 < L₀) (b : ℤ → ℂ) {Φ : Mode2 → ℂ} {N : ℤ}
    (hvan : ∀ m : Mode2, (m 0, m 1) ∉ Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N → Φ m = 0) :
    (∑' n : Mode2, Fourier.boxMoment L₀ 0 (n 0) * b (n 1) * Φ n) =
      ∑' n₁ : ℤ, b n₁ * Φ ![0, n₁] := by
  rw [tsum_mode2_eq_prod (N := N) (fun m hm ↦ by rw [hvan m hm, mul_zero])]
  rw [tsum_eq_single (0 : ℤ)]
  · simp [Fourier.boxMoment_zero hL₀ 0]
  · intro m₀ hm₀
    simp [Fourier.boxMoment_zero hL₀ m₀, ite_eq_right_iff.mpr fun h ↦ absurd h hm₀]

/-- Collapses a double Fourier-moment sum `∑' n : Mode2, a (n 0) * boxMoment L₁ 0 (n 1) * Φ n`
to `∑' n₀ : ℤ, a n₀ * Φ ![n₀, 0]` when `Φ` has finite rectangular support in `Mode2`. -/
theorem tsum_mode2_zero_second {L₁ : ℝ} (hL₁ : 0 < L₁) (a : ℤ → ℂ) {Φ : Mode2 → ℂ} {N : ℤ}
    (hvan : ∀ m : Mode2, (m 0, m 1) ∉ Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N → Φ m = 0) :
    (∑' n : Mode2, a (n 0) * Fourier.boxMoment L₁ 0 (n 1) * Φ n) =
      ∑' n₀ : ℤ, a n₀ * Φ ![n₀, 0] := by
  rw [tsum_mode2_eq_prod (N := N) (fun m hm ↦ by rw [hvan m hm, mul_zero])]
  refine tsum_congr fun n₀ ↦ ?_
  rw [tsum_eq_single (0 : ℤ)]
  · simp [Fourier.boxMoment_zero hL₁ 0]
  · intro n₁ hn₁
    simp [Fourier.boxMoment_zero hL₁ n₁, ite_eq_right_iff.mpr fun h ↦ absurd h hn₁]

/-- Two-dimensional long-coherence-length limit (`L → ∞` in `Vec2`) of
`discreteFirstMagneticTerm2D`, recovering
`(B(y) e / m) (P_x ∂_{P_y} φ(P) - P_y ∂_{P_x} φ(P))`. -/
theorem tendsto_discreteFirstMagneticTerm2D {ℏ : ℝ} (hℏ : 0 < ℏ) (e : ℝ) {m : ℝ} (hm : m ≠ 0)
    (B₀ B₁ : ℝ) (P x : Vec2) {φ : Vec2 → ℂ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun L : Vec2 ↦ discreteFirstMagneticTerm2D ℏ e m B₀ B₁ L P x φ)
      atTop
      (𝓝 (((linearMagneticScalar B₀ B₁ (x 1) * e / m : ℝ) : ℂ) *
        ((P 0 : ℂ) * fderiv ℝ φ P (Pi.single 1 1) -
          (P 1 : ℂ) * fderiv ℝ φ P (Pi.single 0 1)))) := by
  let φ_y : ℝ → ℂ := fun u ↦ φ ![P 0, u]
  let φ_x : ℝ → ℂ := fun u ↦ φ ![u, P 1]
  have hlim_y := ((Fourier.tendsto_boxMoment_one_sum (contDiff_slice_one hφ (P 0))
    (hasCompactSupport_slice_one hsupp (P 0)) hℏ (P 1)).comp
    (tendsto_coord_atTop 1)).const_mul (P 0 : ℂ)
  have hlim_x := ((Fourier.tendsto_boxMoment_one_sum (contDiff_slice_zero hφ (P 1))
    (hasCompactSupport_slice_zero hsupp (P 1)) hℏ (P 0)).comp
    (tendsto_coord_atTop 0)).const_mul (P 1 : ℂ)
  have hcomb := (hlim_y.sub hlim_x).const_mul (magneticCouplingConst ℏ e m B₀ B₁ (x 1))
  have hφ_diff : DifferentiableAt ℝ φ P := (hφ.differentiable (by norm_num)) P
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  have htarget : magneticCouplingConst ℏ e m B₀ B₁ (x 1) *
      ((P 0 : ℂ) * (Complex.I * (ℏ : ℂ) * deriv φ_y (P 1)) -
        (P 1 : ℂ) * (Complex.I * (ℏ : ℂ) * deriv φ_x (P 0))) =
      ((linearMagneticScalar B₀ B₁ (x 1) * e / m : ℝ) : ℂ) *
        ((P 0 : ℂ) * fderiv ℝ φ P (Pi.single 1 1) -
          (P 1 : ℂ) * fderiv ℝ φ P (Pi.single 0 1)) := by
    rw [deriv_slice_one hφ_diff, deriv_slice_zero hφ_diff, magneticCouplingConst_def]
    push_cast; field_simp [hℏC, hmC, Complex.I_ne_zero]
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨fun _ ↦ (1 : ℝ), fun _ hL ↦ hL⟩] with L hL
  have hLpos : ∀ i, 0 < L i := fun i ↦ lt_of_lt_of_le zero_lt_one (hL i)
  obtain ⟨N, hvanN⟩ := exists_finset_mode2_vanish hsupp hℏ hLpos P
  let S : Finset Mode2 :=
    (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).map pairModeEquiv.symm.toEmbedding
  let Φ : Mode2 → ℂ := fun n ↦ φ (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i)
  have hvanS : ∀ n : Mode2, n ∉ S → Φ n = 0 := fun n hn ↦
    hvanN n fun hmem ↦ hn (Finset.mem_map.2 ⟨(n 0, n 1), hmem, pairModeEquiv.symm_apply_apply n⟩)
  have hbm01 := doubleIntervalIntegral_tsum_eq_boxMoment_prod_tsum hsupp hℏ hLpos 0 1 P
  have hbm10 := doubleIntervalIntegral_tsum_eq_boxMoment_prod_tsum hsupp hℏ hLpos 1 0 P
  simp only [pow_zero, pow_one, one_mul, mul_one] at hbm01 hbm10
  let expTerm (sx sy : ℝ) (n : Mode2) : ℂ :=
    Complex.exp (-Complex.I *
      ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
        (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ))
  have hsplit_int :
      (∫ sx in (-(L 0 / 2))..(L 0 / 2), ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, ((P 0 : ℂ) * (sy : ℂ) - (P 1 : ℂ) * (sx : ℂ)) * expTerm sx sy n * Φ n) =
      (P 0 : ℂ) * (∫ sx in (-(L 0 / 2))..(L 0 / 2), ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sy : ℂ) * expTerm sx sy n * Φ n) -
      (P 1 : ℂ) * (∫ sx in (-(L 0 / 2))..(L 0 / 2), ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sx : ℂ) * expTerm sx sy n * Φ n) := by
    have hts01 (sx sy : ℝ) : (∑' n : Mode2, (sy : ℂ) * expTerm sx sy n * Φ n) =
        ∑ n ∈ S, (sy : ℂ) * expTerm sx sy n * Φ n :=
      tsum_eq_sum fun n hn ↦ by rw [hvanS n hn, mul_zero]
    have hts10 (sx sy : ℝ) : (∑' n : Mode2, (sx : ℂ) * expTerm sx sy n * Φ n) =
        ∑ n ∈ S, (sx : ℂ) * expTerm sx sy n * Φ n :=
      tsum_eq_sum fun n hn ↦ by rw [hvanS n hn, mul_zero]
    have hexp_cont : Continuous fun p : ℝ × ℝ ↦
        ∑ n ∈ S, (p.2 : ℂ) * expTerm p.1 p.2 n * Φ n := by fun_prop
    have hexp_cont' : Continuous fun p : ℝ × ℝ ↦
        ∑ n ∈ S, (p.1 : ℂ) * expTerm p.1 p.2 n * Φ n := by fun_prop
    have hint_sy01 (sx : ℝ) : IntervalIntegrable
        (fun sy ↦ ∑' n : Mode2, (sy : ℂ) * expTerm sx sy n * Φ n)
        volume (-(L 1 / 2)) (L 1 / 2) := by
      simp_rw [hts01 sx]
      exact (hexp_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint_sy10 (sx : ℝ) : IntervalIntegrable
        (fun sy ↦ ∑' n : Mode2, (sx : ℂ) * expTerm sx sy n * Φ n)
        volume (-(L 1 / 2)) (L 1 / 2) := by
      simp_rw [hts10 sx]
      exact (hexp_cont'.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint_sx01 : IntervalIntegrable
        (fun sx ↦ ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sy : ℂ) * expTerm sx sy n * Φ n) volume (-(L 0 / 2)) (L 0 / 2) :=
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hexp_cont
        (-(L 1 / 2)) (L 1 / 2)).congr fun sx ↦
          intervalIntegral.integral_congr fun sy _ ↦ (hts01 sx sy).symm).intervalIntegrable _ _
    have hint_sx10 : IntervalIntegrable
        (fun sx ↦ ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sx : ℂ) * expTerm sx sy n * Φ n) volume (-(L 0 / 2)) (L 0 / 2) :=
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hexp_cont'
        (-(L 1 / 2)) (L 1 / 2)).congr fun sx ↦
          intervalIntegral.integral_congr fun sy _ ↦ (hts10 sx sy).symm).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_sx01.const_mul _) (hint_sx10.const_mul _)]
    refine intervalIntegral.integral_congr fun sx _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hint_sy01 sx).const_mul _) ((hint_sy10 sx).const_mul _)]
    refine intervalIntegral.integral_congr fun sy _ ↦ ?_
    change (∑' n : Mode2, ((P 0 : ℂ) * (sy : ℂ) - (P 1 : ℂ) * (sx : ℂ)) * expTerm sx sy n * Φ n) =
      (P 0 : ℂ) * (∑' n : Mode2, (sy : ℂ) * expTerm sx sy n * Φ n) -
        (P 1 : ℂ) * (∑' n : Mode2, (sx : ℂ) * expTerm sx sy n * Φ n)
    rw [tsum_eq_sum fun n hn ↦ by rw [hvanS n hn, mul_zero], hts01 sx sy, hts10 sx sy,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  change magneticCouplingConst ℏ e m B₀ B₁ (x 1) *
      ((P 0 : ℂ) * (∑' n₁ : ℤ, Fourier.boxMoment (L 1) 1 n₁ *
          φ_y (P 1 - (n₁ : ℝ) * (2 * Real.pi * ℏ / L 1))) -
        (P 1 : ℂ) * (∑' n₀ : ℤ, Fourier.boxMoment (L 0) 1 n₀ *
          φ_x (P 0 - (n₀ : ℝ) * (2 * Real.pi * ℏ / L 0)))) =
    discreteFirstMagneticTerm2D ℏ e m B₀ B₁ L P x φ
  rw [discreteFirstMagneticTerm2D_def]
  rw [mul_assoc (magneticCouplingConst ℏ e m B₀ B₁ (x 1))]
  congr 1
  change (P 0 : ℂ) * (∑' n₁ : ℤ, Fourier.boxMoment (L 1) 1 n₁ *
        φ_y (P 1 - (n₁ : ℝ) * (2 * Real.pi * ℏ / L 1))) -
      (P 1 : ℂ) * (∑' n₀ : ℤ, Fourier.boxMoment (L 0) 1 n₀ *
        φ_x (P 0 - (n₀ : ℝ) * (2 * Real.pi * ℏ / L 0))) =
    ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      ∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, ((P 0 : ℂ) * (sy : ℂ) - (P 1 : ℂ) * (sx : ℂ)) * expTerm sx sy n * Φ n
  rw [hsplit_int, mul_sub]
  rw [show ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      ((P 0 : ℂ) * ∫ sx in (-(L 0 / 2))..(L 0 / 2), ∫ sy in (-(L 1 / 2))..(L 1 / 2),
        ∑' n : Mode2, (sy : ℂ) * expTerm sx sy n * Φ n) =
      (P 0 : ℂ) * (((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
        ∫ sx in (-(L 0 / 2))..(L 0 / 2), ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sy : ℂ) * expTerm sx sy n * Φ n) by ring]
  rw [show ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      ((P 1 : ℂ) * ∫ sx in (-(L 0 / 2))..(L 0 / 2), ∫ sy in (-(L 1 / 2))..(L 1 / 2),
        ∑' n : Mode2, (sx : ℂ) * expTerm sx sy n * Φ n) =
      (P 1 : ℂ) * (((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
        ∫ sx in (-(L 0 / 2))..(L 0 / 2), ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sx : ℂ) * expTerm sx sy n * Φ n) by ring]
  rw [hbm01, hbm10,
    tsum_mode2_zero_first (hLpos 0) (Fourier.boxMoment (L 1) 1) hvanN,
    tsum_mode2_zero_second (hLpos 1) (Fourier.boxMoment (L 0) 1) hvanN]
  congr 2
  · refine tsum_congr fun n₁ ↦ congrArg (Fourier.boxMoment (L 1) 1 n₁ * ·) ?_
    dsimp only [φ_y, Φ]; congr 1; ext i; fin_cases i <;> simp [discreteMomentumStep2D_def]
  · refine tsum_congr fun n₀ ↦ congrArg (Fourier.boxMoment (L 0) 1 n₀ * ·) ?_
    dsimp only [φ_x, Φ]; congr 1; ext i; fin_cases i <;> simp [discreteMomentumStep2D_def]

private lemma two_mul_alt_sum_add_head_local {α : Type*} [CommRing α] (a : ℕ → α) (K : ℕ) :
    2 * (∑ m ∈ Finset.range (2 * K), (-1 : α) ^ (m + 1) * a m) + a 0 =
      a (2 * K) + ∑ k ∈ Finset.range K,
        ((a (2 * k + 1) - a (2 * k)) - (a (2 * k + 2) - a (2 * k + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have h2K : (-1 : α) ^ (2 * K + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have h2K1 : (-1 : α) ^ (2 * K + 1 + 1) = 1 := by
      rw [show 2 * K + 1 + 1 = 2 * (K + 1) by omega, pow_mul, neg_one_sq, one_pow]
    rw [h2K, h2K1]; linear_combination ih

private lemma grid_cutoff_bounds {R₀ h : ℝ} (hR₀ : 1 ≤ R₀) (hh : 0 < h) (hh_q : h < 1 / 4) :
    let K : ℕ := Nat.ceil (R₀ / (2 * h)) + 1
    R₀ ≤ (2 * K + 1 : ℝ) * h ∧ (K : ℝ) * h ≤ R₀ + 1 ∧
      ∀ k ∈ Finset.range K, ∀ t ∈ Set.Icc 0 (2 * h),
        (2 * k + 1 : ℝ) * h + t ∈ Set.Icc 0 (R₀ + 3) := by
  intro K
  have hK1 : R₀ / (2 * h) ≤ (Nat.ceil (R₀ / (2 * h)) : ℝ) := Nat.le_ceil _
  have hK2 : (Nat.ceil (R₀ / (2 * h)) : ℝ) < R₀ / (2 * h) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK_low : R₀ ≤ (2 * K + 1 : ℝ) * h := by
    have hK_real : (2 * K : ℝ) * h ≥ R₀ := by
      dsimp [K]; push_cast
      nlinarith [(div_le_iff₀ (by positivity : 0 < 2 * h)).1 hK1]
    linarith
  have hK_high : (K : ℝ) * h ≤ R₀ + 1 := by
    have : (Nat.ceil (R₀ / (2 * h)) : ℝ) * h < R₀ / 2 + h := by
      have h1 : (Nat.ceil (R₀ / (2 * h)) : ℝ) * (2 * h) < (R₀ / (2 * h) + 1) * (2 * h) :=
        mul_lt_mul_of_pos_right hK2 (by positivity)
      rw [add_mul, div_mul_cancel₀ _ (by positivity)] at h1
      linarith
    dsimp [K]; push_cast; linarith
  refine ⟨hK_low, hK_high, fun k hk t ht ↦ ?_⟩
  rw [Finset.mem_range] at hk
  have hk_le : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
  constructor
  · have : 0 ≤ (2 * k + 1 : ℝ) * h := by positivity
    linarith [ht.1]
  · have hstep : (2 * k + 1 : ℝ) * h + t ≤ 2 * ((K : ℝ) * h) + h := by nlinarith [ht.2]
    have h2Kh : 2 * ((K : ℝ) * h) ≤ R₀ + 2 := by
      have hK_bound : (Nat.ceil (R₀ / (2 * h)) : ℝ) * (2 * h) < R₀ + 2 * h := by
        have h1 : (Nat.ceil (R₀ / (2 * h)) : ℝ) * (2 * h) < (R₀ / (2 * h) + 1) * (2 * h) :=
          mul_lt_mul_of_pos_right hK2 (by positivity)
        have hmul : (R₀ / (2 * h) + 1) * (2 * h) = R₀ + 2 * h := by
          rw [add_mul, div_mul_cancel₀ _ (by positivity)]; ring
        exact hmul ▸ h1
      dsimp [K]; push_cast; linarith
    linarith

private lemma norm_second_diff_le_of_deriv_bound_local {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hfc : Continuous (deriv f)) {a h δ : ℝ} (hh : 0 ≤ h)
    (hbound : ∀ t ∈ Set.Icc 0 h, ‖deriv f (a + t) - deriv f (a + h + t)‖ ≤ δ) :
    ‖(f (a + h) - f a) - (f (a + 2 * h) - f (a + h))‖ ≤ δ * h := by
  have hint1 : IntervalIntegrable (fun t ↦ deriv f (a + t)) volume 0 h :=
    (hfc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  have hint2 : IntervalIntegrable (fun t ↦ deriv f (a + h + t)) volume 0 h :=
    (hfc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  have h1 : f (a + h) - f a = ∫ t in (0 : ℝ)..h, deriv f (a + t) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun t ↦ f (a + t)) (deriv f (a + t)) t :=
      fun t _ ↦ by
        simpa [Function.comp_def] using
          (hf (a + t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_add a)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1).symm
  have h2 : f (a + 2 * h) - f (a + h) = ∫ t in (0 : ℝ)..h, deriv f (a + h + t) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun t ↦ f (a + h + t)) (deriv f (a + h + t)) t :=
      fun t _ ↦ by
        simpa [Function.comp_def] using
          (hf (a + h + t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_add (a + h))
    simpa [add_assoc, two_mul] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2).symm
  rw [h1, h2, ← intervalIntegral.integral_sub hint1 hint2]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
    (f := fun t ↦ deriv f (a + t) - deriv f (a + h + t)) (C := δ) fun t ht ↦ by
      rw [uIoc_of_le hh] at ht; exact hbound t ⟨ht.1.le, ht.2⟩
  simpa [Real.norm_of_nonneg hh, abs_of_nonneg hh] using hnorm

private lemma twoD_alt_block_identity {α : Type*} [CommRing α] (b : ℕ → ℕ → α) (K₀ K₁ : ℕ)
    (hb0 : ∀ m₁, b (2 * K₀) m₁ = 0) (hb1 : ∀ m₀, b m₀ (2 * K₁) = 0) :
    let d0 : (ℕ → α) → ℕ → α :=
      fun u k₀ ↦ (u (2 * k₀ + 1) - u (2 * k₀)) - (u (2 * k₀ + 2) - u (2 * k₀ + 1))
    let S₂ : α := ∑ m₀ ∈ Finset.range (2 * K₀), ∑ m₁ ∈ Finset.range (2 * K₁),
      (-1 : α) ^ (m₀ + 1) * (-1 : α) ^ (m₁ + 1) * b m₀ m₁
    let T0 : α := ∑ m₁ ∈ Finset.range (2 * K₁), (-1 : α) ^ (m₁ + 1) * b 0 m₁
    let U0 : α := ∑ m₀ ∈ Finset.range (2 * K₀), (-1 : α) ^ (m₀ + 1) * b m₀ 0
    4 * S₂ + 2 * T0 + 2 * U0 + b 0 0 =
      ∑ k₀ ∈ Finset.range K₀, ∑ k₁ ∈ Finset.range K₁,
        d0 (fun m₁ ↦ d0 (fun m₀ ↦ b m₀ m₁) k₀) k₁ := by
  intro d0 S₂ T0 U0
  let rowAlt (m₀ : ℕ) : α := ∑ m₁ ∈ Finset.range (2 * K₁), (-1 : α) ^ (m₁ + 1) * b m₀ m₁
  have hrow_2K₀ : rowAlt (2 * K₀) = 0 := by
    simp [rowAlt, hb0]
  have h1 := two_mul_alt_sum_add_head_local rowAlt K₀
  rw [hrow_2K₀, zero_add] at h1
  have h2 := two_mul_alt_sum_add_head_local (fun m₀ ↦ b m₀ 0) K₀
  rw [hb0 0, zero_add] at h2
  have hinner (k₀ : ℕ) : 2 * d0 rowAlt k₀ + d0 (fun m₀ ↦ b m₀ 0) k₀ =
      ∑ k₁ ∈ Finset.range K₁, d0 (fun m₁ ↦ d0 (fun m₀ ↦ b m₀ m₁) k₀) k₁ := by
    have h1d := two_mul_alt_sum_add_head_local (fun m₁ ↦ d0 (fun m₀ ↦ b m₀ m₁) k₀) K₁
    have hz : d0 (fun m₀ ↦ b m₀ (2 * K₁)) k₀ = 0 := by simp [d0, hb1]
    have h_lhs : 2 * (∑ m₁ ∈ Finset.range (2 * K₁), (-1 : α) ^ (m₁ + 1) *
          d0 (fun m₀ ↦ b m₀ m₁) k₀) = 2 * d0 rowAlt k₀ := by
      congr 1
      dsimp only [d0, rowAlt]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1d' : 2 * d0 rowAlt k₀ + d0 (fun m₀ ↦ b m₀ 0) k₀ =
        0 + ∑ k₁ ∈ Finset.range K₁, d0 (fun m₁ ↦ d0 (fun m₀ ↦ b m₀ m₁) k₀) k₁ := by
      rw [← h_lhs, ← hz]; exact h1d
    simpa [zero_add] using h1d'
  have hS_eq : S₂ = ∑ m₀ ∈ Finset.range (2 * K₀), (-1 : α) ^ (m₀ + 1) * rowAlt m₀ := by
    dsimp only [S₂, rowAlt]
    refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ by ring
  have hT_eq : T0 = rowAlt 0 := rfl
  have hU_eq : U0 = ∑ m₀ ∈ Finset.range (2 * K₀), (-1 : α) ^ (m₀ + 1) * b m₀ 0 := rfl
  rw [hS_eq, hT_eq, hU_eq]
  have hsum_in : (∑ k₀ ∈ Finset.range K₀, ∑ k₁ ∈ Finset.range K₁,
        d0 (fun m₁ ↦ d0 (fun m₀ ↦ b m₀ m₁) k₀) k₁) =
      2 * (∑ k₀ ∈ Finset.range K₀, d0 rowAlt k₀) +
        (∑ k₀ ∈ Finset.range K₀, d0 (fun m₀ ↦ b m₀ 0) k₀) := by
    simp_rw [← hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_in, ← h1, ← h2]
  ring

private lemma uniform_1d_row_bound {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G) {R₀ : ℝ}
    (hR₀ : 1 ≤ R₀)
    (hvan : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → 0 < u₁ → (R₀ ≤ u₀ ∨ R₀ ≤ u₁) → G (u₀, u₁) = 0) :
    ∀ ε > 0, ∃ η > 0, ∀ u₀ : ℝ, 0 ≤ u₀ → u₀ ≤ R₀ + 1 → ∀ h₁ : ℝ, 0 < h₁ → h₁ < η →
      ‖2 * (∑' m₁ : ℕ, (-1 : ℂ) ^ (m₁ + 1) * G (u₀, (m₁ + 1 : ℝ) * h₁)) + G (u₀, h₁)‖ ≤ ε := by
  let G₁ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ G p (0, 1)
  have hG₁_cd : ContDiff ℝ 1 G₁ :=
    ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).contDiff).comp (hG.fderiv_right (by norm_num))
  let Q : Set (ℝ × ℝ) := Set.Icc 0 (R₀ + 1) ×ˢ Set.Icc 0 (R₀ + 3)
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have huc₁ := hQ_comp.uniformContinuousOn_of_continuous hG₁_cd.continuous.continuousOn
  have hderiv_G₁ (u₀ : ℝ) : deriv (fun v ↦ G (u₀, v)) = fun v ↦ G₁ (u₀, v) := funext fun v ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ (u₀, x)) (0, (1 : ℝ)) v :=
      (hasDerivAt_const v u₀).prodMk (hasDerivAt_id v)
    exact ((hG.differentiable (by norm_num) (u₀, v)).hasFDerivAt.comp_hasDerivAt v hp).deriv
  intro ε hε
  obtain ⟨η₁, hη₁, hη₁_uc⟩ := Metric.uniformContinuousOn_iff.1 huc₁ (ε / (R₀ + 1)) (by positivity)
  refine ⟨min (1 / 4) η₁, by positivity, fun u₀ hu₀ hu₀_le h₁ hh₁ hh₁_lt ↦ ?_⟩
  have hh₁_q : h₁ < 1 / 4 := lt_of_lt_of_le hh₁_lt (min_le_left _ _)
  have hh₁_1 : h₁ < η₁ := lt_of_lt_of_le hh₁_lt (min_le_right _ _)
  let K : ℕ := Nat.ceil (R₀ / (2 * h₁)) + 1
  obtain ⟨hK_low, hK_high, hmemQ⟩ := grid_cutoff_bounds hR₀ hh₁ hh₁_q
  have htail : ∀ m₁ ≥ 2 * K, G (u₀, (m₁ + 1 : ℝ) * h₁) = 0 := fun m₁ hm₁ ↦
    hvan u₀ _ hu₀ (mul_pos (by positivity) hh₁) <| Or.inr <|
      hK_low.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.add_le_add_right hm₁ 1 : 2 * K + 1 ≤ m₁ + 1)) hh₁.le)
  have hfin : (∑' m₁ : ℕ, (-1 : ℂ) ^ (m₁ + 1) * G (u₀, (m₁ + 1 : ℝ) * h₁)) =
      ∑ m₁ ∈ Finset.range (2 * K), (-1 : ℂ) ^ (m₁ + 1) * G (u₀, (m₁ + 1 : ℝ) * h₁) :=
    tsum_eq_sum fun m₁ hm₁ ↦ by rw [Finset.mem_range, not_lt] at hm₁; rw [htail m₁ hm₁, mul_zero]
  have hpair := two_mul_alt_sum_add_head_local (fun m₁ : ℕ ↦ G (u₀, (m₁ + 1 : ℝ) * h₁)) K
  simp only [Nat.cast_zero, zero_add, one_mul, htail (2 * K) le_rfl, zero_add] at hpair
  rw [hfin]
  have hrew : 2 * (∑ m₁ ∈ Finset.range (2 * K), (-1 : ℂ) ^ (m₁ + 1) * G (u₀, (m₁ + 1 : ℝ) * h₁)) +
        G (u₀, h₁) =
      ∑ k ∈ Finset.range K,
        ((G (u₀, (2 * k + 2 : ℝ) * h₁) - G (u₀, (2 * k + 1 : ℝ) * h₁)) -
          (G (u₀, (2 * k + 3 : ℝ) * h₁) - G (u₀, (2 * k + 2 : ℝ) * h₁))) := by
    convert hpair using 2 with k; push_cast; ring_nf
  rw [hrew]
  calc _ ≤ ∑ k ∈ Finset.range K,
          ‖(G (u₀, (2 * k + 2 : ℝ) * h₁) - G (u₀, (2 * k + 1 : ℝ) * h₁)) -
            (G (u₀, (2 * k + 3 : ℝ) * h₁) - G (u₀, (2 * k + 2 : ℝ) * h₁))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range K, (ε / (R₀ + 1)) * h₁ := Finset.sum_le_sum fun k hk ↦ by
        have hf_d : Differentiable ℝ (fun v ↦ G (u₀, v)) :=
          (hG.differentiable (by norm_num)).comp
            ((differentiable_const u₀).prodMk differentiable_id)
        have hfc : Continuous (deriv (fun v ↦ G (u₀, v))) := by
          rw [hderiv_G₁]; exact hG₁_cd.continuous.comp (continuous_const.prodMk continuous_id)
        have hc := norm_second_diff_le_of_deriv_bound_local hf_d hfc
          (a := (2 * k + 1 : ℝ) * h₁) (h := h₁) (δ := ε / (R₀ + 1)) hh₁.le fun t ht ↦ by
            rw [hderiv_G₁, ← Complex.dist_eq]
            have hs1 : t ∈ Set.Icc 0 (2 * h₁) := ⟨ht.1, by linarith [ht.2]⟩
            have hs2 : h₁ + t ∈ Set.Icc 0 (2 * h₁) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
            refine (hη₁_uc (u₀, (2 * k + 1 : ℝ) * h₁ + t) ⟨⟨hu₀, hu₀_le⟩, hmemQ k hk t hs1⟩
              (u₀, (2 * k + 1 : ℝ) * h₁ + h₁ + t)
              ⟨⟨hu₀, hu₀_le⟩, by simpa [add_assoc] using hmemQ k hk (h₁ + t) hs2⟩ ?_).le
            rw [Prod.dist_eq, dist_self, max_eq_right (by positivity), Real.dist_eq]
            simpa [abs_of_pos hh₁] using hh₁_1
        convert hc using 2; ring_nf
    _ = (ε / (R₀ + 1)) * ((K : ℝ) * h₁) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (ε / (R₀ + 1)) * (R₀ + 1) := mul_le_mul_of_nonneg_left hK_high (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Long-coherence limit of the two-dimensional alternating sample sum
`∑' m₀ m₁, (-1)^(m₀+1) (-1)^(m₁+1) G ((m₀+1) 2π / L₀, (m₁+1) 2π / L₁) → (1 / 4) G (0, 0)`
for `C²` functions vanishing outside `[0, R₀)²`. -/
theorem tendsto_double_alt_sample_sum {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G) {R₀ : ℝ}
    (hR₀ : 1 ≤ R₀)
    (hvan : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → 0 < u₁ → (R₀ ≤ u₀ ∨ R₀ ≤ u₁) → G (u₀, u₁) = 0) :
    Tendsto (fun L : Vec2 ↦
      ∑' m₀ : ℕ, ∑' m₁ : ℕ,
        (-1 : ℂ) ^ (m₀ + 1) * (-1 : ℂ) ^ (m₁ + 1) *
          G (((m₀ + 1 : ℝ) * (2 * Real.pi / L 0)), ((m₁ + 1 : ℝ) * (2 * Real.pi / L 1))))
      atTop (𝓝 ((1 / 4 : ℂ) * G (0, 0))) := by
  let G₀ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ G p (1, 0)
  let G₁₀ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ G₀ p (0, 1)
  have hG₀_cd : ContDiff ℝ 1 G₀ :=
    ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff).comp (hG.fderiv_right (by norm_num))
  have hG₁₀_cont : Continuous G₁₀ := by
    have h1 : Continuous (fun p ↦ fderiv ℝ G₀ p) :=
      hG₀_cd.continuous_fderiv (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).continuous.comp h1)
  have hderiv_G₀ (u₁ : ℝ) : deriv (fun u ↦ G (u, u₁)) = fun u ↦ G₀ (u, u₁) := funext fun u ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ (x, u₁)) ((1 : ℝ), 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u u₁)
    exact ((hG.differentiable (by norm_num) (u, u₁)).hasFDerivAt.comp_hasDerivAt u hp).deriv
  have hderiv_G₁₀ (u₀ : ℝ) : deriv (fun v ↦ G₀ (u₀, v)) = fun v ↦ G₁₀ (u₀, v) := funext fun v ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ (u₀, x)) (0, (1 : ℝ)) v :=
      (hasDerivAt_const v u₀).prodMk (hasDerivAt_id v)
    exact ((hG₀_cd.differentiable (by norm_num) (u₀, v)).hasFDerivAt.comp_hasDerivAt v hp).deriv
  let Q : Set (ℝ × ℝ) := Set.Icc 0 (R₀ + 3) ×ˢ Set.Icc 0 (R₀ + 3)
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hucG := hQ_comp.uniformContinuousOn_of_continuous hG.continuous.continuousOn
  have huc₁₀ := hQ_comp.uniformContinuousOn_of_continuous hG₁₀_cont.continuousOn
  have hcol_unif := uniform_1d_row_bound hG hR₀ hvan
  let Gswap : ℝ × ℝ → ℂ := fun p ↦ G (p.2, p.1)
  have hGswap : ContDiff ℝ 2 Gswap := hG.comp (contDiff_snd.prodMk contDiff_fst)
  have hvan_swap : ∀ u₁ u₀ : ℝ, 0 ≤ u₁ → 0 < u₀ → (R₀ ≤ u₁ ∨ R₀ ≤ u₀) → Gswap (u₁, u₀) = 0 :=
    fun u₁ u₀ hu₁ hu₀ hor ↦ by
      by_cases hu₁0 : u₁ = 0
      · subst hu₁0
        rcases hor with hR | hR
        · linarith
        · have hseq : Tendsto (fun n : ℕ ↦ G (u₀, 1 / ((n : ℝ) + 1))) atTop (𝓝 (G (u₀, 0))) :=
            ((hG.continuous.comp (continuous_const.prodMk continuous_id)).tendsto 0).comp
              tendsto_one_div_add_atTop_nhds_zero_nat
          have hz : (fun n : ℕ ↦ G (u₀, 1 / ((n : ℝ) + 1))) = fun _ ↦ 0 := funext fun n ↦
            hvan u₀ _ (le_of_lt hu₀) (by positivity) (Or.inl hR)
          rw [hz] at hseq
          exact tendsto_nhds_unique hseq tendsto_const_nhds
      · exact hvan u₀ u₁ (le_of_lt hu₀) (lt_of_le_of_ne hu₁ (Ne.symm hu₁0)) hor.symm
  have hrow_unif := uniform_1d_row_bound hGswap hR₀ hvan_swap
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ := ε / ((R₀ + 1) ^ 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨η_c, hη_c, hG_uc⟩ := Metric.uniformContinuousOn_iff.1 hucG (ε / 2) (half_pos hε)
  obtain ⟨η₁₀, hη₁₀, hη₁₀_uc⟩ := Metric.uniformContinuousOn_iff.1 huc₁₀ (δ / 2) (half_pos hδ)
  obtain ⟨η_r, hη_r, hrow_bd⟩ := hcol_unif ε hε
  obtain ⟨η_c', hη_c', hcol_bd⟩ := hrow_unif ε hε
  let Lmin : ℝ := max 1 (max (2 * Real.pi / η_c + 1) (max (2 * Real.pi / η₁₀ + 1)
    (max (2 * Real.pi / η_r + 1) (max (2 * Real.pi / η_c' + 1) (8 * Real.pi + 1)))))
  refine Filter.eventually_atTop.2 ⟨fun _ ↦ Lmin, fun L hL ↦ ?_⟩
  have hLpos : ∀ i, 0 < L i := fun i ↦ lt_of_lt_of_le (by dsimp [Lmin]; positivity) (hL i)
  let h₀ : ℝ := 2 * Real.pi / L 0
  let h₁ : ℝ := 2 * Real.pi / L 1
  have hh₀ : 0 < h₀ := div_pos (by positivity) (hLpos 0)
  have hh₁ : 0 < h₁ := div_pos (by positivity) (hLpos 1)
  have hh₀_bd : ∀ η : ℝ, 0 < η → 2 * Real.pi / η + 1 ≤ Lmin → h₀ < η := fun η hη hle ↦ by
    have h1 : 2 * Real.pi / η < L 0 := lt_of_lt_of_le (by linarith) (hle.trans (hL 0))
    exact (div_lt_iff₀ (hLpos 0)).2 ((div_lt_iff₀ hη).1 h1 |>.trans_eq (mul_comm _ _))
  have hh₁_bd : ∀ η : ℝ, 0 < η → 2 * Real.pi / η + 1 ≤ Lmin → h₁ < η := fun η hη hle ↦ by
    have h1 : 2 * Real.pi / η < L 1 := lt_of_lt_of_le (by linarith) (hle.trans (hL 1))
    exact (div_lt_iff₀ (hLpos 1)).2 ((div_lt_iff₀ hη).1 h1 |>.trans_eq (mul_comm _ _))
  have hh₀_q : h₀ < 1 / 4 := by
    have h1 : 8 * Real.pi + 1 ≤ Lmin := by
      dsimp [Lmin]
      exact le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right le_rfl))))
    have h2 : 2 * Real.pi / (1 / 4 : ℝ) + 1 ≤ Lmin := by linarith
    exact hh₀_bd (1 / 4) (by norm_num) h2
  have hh₁_q : h₁ < 1 / 4 := by
    have h1 : 8 * Real.pi + 1 ≤ Lmin := by
      dsimp [Lmin]
      exact le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right le_rfl))))
    have h2 : 2 * Real.pi / (1 / 4 : ℝ) + 1 ≤ Lmin := by linarith
    exact hh₁_bd (1 / 4) (by norm_num) h2
  have hh₀_c : h₀ < η_c :=
    hh₀_bd η_c hη_c (by dsimp [Lmin]; exact le_max_of_le_right (le_max_left _ _))
  have hh₁_c : h₁ < η_c :=
    hh₁_bd η_c hη_c (by dsimp [Lmin]; exact le_max_of_le_right (le_max_left _ _))
  have hh₀_10 : h₀ < η₁₀ := hh₀_bd η₁₀ hη₁₀ (by
    dsimp [Lmin]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hh₁_10 : h₁ < η₁₀ := hh₁_bd η₁₀ hη₁₀ (by
    dsimp [Lmin]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hh₁_r : h₁ < η_r := hh₁_bd η_r hη_r (by
    dsimp [Lmin]; exact le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  have hh₀_c' : h₀ < η_c' := hh₀_bd η_c' hη_c' (by
    dsimp [Lmin]; exact le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  let K₀ : ℕ := Nat.ceil (R₀ / (2 * h₀)) + 1
  let K₁ : ℕ := Nat.ceil (R₀ / (2 * h₁)) + 1
  obtain ⟨hK₀_low, hK₀_high, hmemQ₀⟩ := grid_cutoff_bounds hR₀ hh₀ hh₀_q
  obtain ⟨hK₁_low, hK₁_high, hmemQ₁⟩ := grid_cutoff_bounds hR₀ hh₁ hh₁_q
  let b : ℕ → ℕ → ℂ := fun m₀ m₁ ↦ G ((m₀ + 1 : ℝ) * h₀, (m₁ + 1 : ℝ) * h₁)
  have hb0 : ∀ m₀ ≥ 2 * K₀, ∀ m₁, b m₀ m₁ = 0 := fun m₀ hm₀ m₁ ↦
    hvan _ _ (mul_pos (by positivity) hh₀).le (mul_pos (by positivity) hh₁) <| Or.inl <|
      hK₀_low.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.add_le_add_right hm₀ 1 : 2 * K₀ + 1 ≤ m₀ + 1)) hh₀.le)
  have hb1 : ∀ m₁ ≥ 2 * K₁, ∀ m₀, b m₀ m₁ = 0 := fun m₁ hm₁ m₀ ↦
    hvan _ _ (mul_pos (by positivity) hh₀).le (mul_pos (by positivity) hh₁) <| Or.inr <|
      hK₁_low.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.add_le_add_right hm₁ 1 : 2 * K₁ + 1 ≤ m₁ + 1)) hh₁.le)
  have hsum_fin : (∑' m₀ : ℕ, ∑' m₁ : ℕ, (-1 : ℂ) ^ (m₀ + 1) * (-1 : ℂ) ^ (m₁ + 1) * b m₀ m₁) =
      ∑ m₀ ∈ Finset.range (2 * K₀), ∑ m₁ ∈ Finset.range (2 * K₁),
        (-1 : ℂ) ^ (m₀ + 1) * (-1 : ℂ) ^ (m₁ + 1) * b m₀ m₁ := by
    have h0 : ∀ m₀ ∉ Finset.range (2 * K₀),
        (∑' m₁ : ℕ, (-1 : ℂ) ^ (m₀ + 1) * (-1 : ℂ) ^ (m₁ + 1) * b m₀ m₁) = 0 := by
      intro m₀ hm₀
      rw [Finset.mem_range, not_lt] at hm₀
      simp [hb0 m₀ hm₀]
    rw [tsum_eq_sum (s := Finset.range (2 * K₀)) h0]
    refine Finset.sum_congr rfl fun m₀ _ ↦
      tsum_eq_sum (s := Finset.range (2 * K₁)) fun m₁ hm₁ ↦ by
        rw [Finset.mem_range, not_lt] at hm₁; rw [hb1 m₁ hm₁ m₀, mul_zero]
  have hid := twoD_alt_block_identity b K₀ K₁ (hb0 (2 * K₀) le_rfl) fun m₀ ↦ hb1 (2 * K₁) le_rfl m₀
  dsimp only at hid
  have hblock_norm : ∀ k₀ ∈ Finset.range K₀, ∀ k₁ ∈ Finset.range K₁,
      ‖((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
          (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1))) -
        ((b (2 * k₀ + 1) (2 * k₁) - b (2 * k₀) (2 * k₁)) -
          (b (2 * k₀ + 2) (2 * k₁) - b (2 * k₀ + 1) (2 * k₁))) -
        (((b (2 * k₀ + 1) (2 * k₁ + 2) - b (2 * k₀) (2 * k₁ + 2)) -
            (b (2 * k₀ + 2) (2 * k₁ + 2) - b (2 * k₀ + 1) (2 * k₁ + 2))) -
          ((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
            (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1))))‖ ≤
        δ * h₀ * h₁ := fun k₀ hk₀ k₁ hk₁ ↦ by
    let a₀ : ℝ := (2 * k₀ + 1 : ℝ) * h₀
    let a₁ : ℝ := (2 * k₁ + 1 : ℝ) * h₁
    let Φ : ℝ → ℂ := fun u₁ ↦
      (G (a₀ + h₀, u₁) - G (a₀, u₁)) - (G (a₀ + 2 * h₀, u₁) - G (a₀ + h₀, u₁))
    have hΦ_eq : ∀ u₁, Φ u₁ =
        ∫ t₀ in (0 : ℝ)..h₀, G₀ (a₀ + t₀, u₁) - G₀ (a₀ + h₀ + t₀, u₁) := fun u₁ ↦ by
      have hfd : Differentiable ℝ (fun u₀ ↦ G (u₀, u₁)) :=
        (hG.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const u₁))
      have hint1 : IntervalIntegrable (fun t₀ ↦ deriv (fun u₀ ↦ G (u₀, u₁)) (a₀ + t₀))
          volume 0 h₀ := by
        have hc : Continuous (fun t₀ ↦ deriv (fun u₀ ↦ G (u₀, u₁)) (a₀ + t₀)) := by
          simp_rw [hderiv_G₀]
          exact hG₀_cd.continuous.comp
            ((continuous_const.add continuous_id).prodMk continuous_const)
        exact hc.intervalIntegrable 0 h₀
      have hint2 : IntervalIntegrable (fun t₀ ↦ deriv (fun u₀ ↦ G (u₀, u₁)) (a₀ + h₀ + t₀))
          volume 0 h₀ := by
        have hc : Continuous (fun t₀ ↦ deriv (fun u₀ ↦ G (u₀, u₁)) (a₀ + h₀ + t₀)) := by
          simp_rw [hderiv_G₀]
          exact hG₀_cd.continuous.comp
            ((continuous_const.add continuous_id).prodMk continuous_const)
        exact hc.intervalIntegrable 0 h₀
      have hftc1 : G (a₀ + h₀, u₁) - G (a₀, u₁) =
          ∫ t₀ in (0 : ℝ)..h₀, deriv (fun u₀ ↦ G (u₀, u₁)) (a₀ + t₀) := by
        have hd : ∀ t₀ ∈ Set.uIcc (0 : ℝ) h₀, HasDerivAt (fun t₀ ↦ G (a₀ + t₀, u₁))
            (deriv (fun u₀ ↦ G (u₀, u₁)) (a₀ + t₀)) t₀ := fun t₀ _ ↦ by
          simpa [Function.comp_def] using
            (hfd (a₀ + t₀)).hasDerivAt.scomp t₀ ((hasDerivAt_id t₀).const_add a₀)
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1).symm
      have hftc2 : G (a₀ + 2 * h₀, u₁) - G (a₀ + h₀, u₁) =
          ∫ t₀ in (0 : ℝ)..h₀, deriv (fun u₀ ↦ G (u₀, u₁)) (a₀ + h₀ + t₀) := by
        have hd : ∀ t₀ ∈ Set.uIcc (0 : ℝ) h₀, HasDerivAt (fun t₀ ↦ G (a₀ + h₀ + t₀, u₁))
            (deriv (fun u₀ ↦ G (u₀, u₁)) (a₀ + h₀ + t₀)) t₀ := fun t₀ _ ↦ by
          simpa [Function.comp_def] using
            (hfd (a₀ + h₀ + t₀)).hasDerivAt.scomp t₀ ((hasDerivAt_id t₀).const_add (a₀ + h₀))
        simpa [add_assoc, two_mul] using
          (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2).symm
      dsimp only [Φ]
      rw [hftc1, hftc2, ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun t₀ _ ↦ ?_
      rw [hderiv_G₀]
    let ψ : ℝ → ℝ → ℂ := fun t₀ u₁ ↦ G₀ (a₀ + t₀, u₁) - G₀ (a₀ + h₀ + t₀, u₁)
    have hinner_diff : ∀ t₀ ∈ Set.Icc 0 h₀,
        ‖(ψ t₀ (a₁ + h₁) - ψ t₀ a₁) - (ψ t₀ (a₁ + 2 * h₁) - ψ t₀ (a₁ + h₁))‖ ≤ δ * h₁ :=
      fun t₀ ht₀ ↦ by
        have hf_d : Differentiable ℝ (ψ t₀) :=
          ((hG₀_cd.differentiable (by norm_num)).comp
            ((differentiable_const (a₀ + t₀)).prodMk differentiable_id)).sub
            ((hG₀_cd.differentiable (by norm_num)).comp
              ((differentiable_const (a₀ + h₀ + t₀)).prodMk differentiable_id))
        have hderiv_ψ : ∀ u₁, deriv (ψ t₀) u₁ =
            G₁₀ (a₀ + t₀, u₁) - G₁₀ (a₀ + h₀ + t₀, u₁) := fun u₁ ↦ by
          have hd1 : HasDerivAt (fun v ↦ G₀ (a₀ + t₀, v)) (G₁₀ (a₀ + t₀, u₁)) u₁ :=
            (hG₀_cd.differentiable (by norm_num) (a₀ + t₀, u₁)).hasFDerivAt.comp_hasDerivAt
              u₁ ((hasDerivAt_const u₁ (a₀ + t₀)).prodMk (hasDerivAt_id u₁))
          have hd2 : HasDerivAt (fun v ↦ G₀ (a₀ + h₀ + t₀, v)) (G₁₀ (a₀ + h₀ + t₀, u₁)) u₁ :=
            (hG₀_cd.differentiable (by norm_num) (a₀ + h₀ + t₀, u₁)).hasFDerivAt.comp_hasDerivAt
              u₁ ((hasDerivAt_const u₁ (a₀ + h₀ + t₀)).prodMk (hasDerivAt_id u₁))
          exact (hd1.sub hd2).deriv
        have hfc : Continuous (deriv (ψ t₀)) := by
          rw [funext hderiv_ψ]
          exact (hG₁₀_cont.comp (continuous_const.prodMk continuous_id)).sub
            (hG₁₀_cont.comp (continuous_const.prodMk continuous_id))
        refine norm_second_diff_le_of_deriv_bound_local hf_d hfc hh₁.le fun t₁ ht₁ ↦ ?_
        rw [hderiv_ψ, hderiv_ψ]
        have hrew : (G₁₀ (a₀ + t₀, a₁ + t₁) - G₁₀ (a₀ + h₀ + t₀, a₁ + t₁)) -
              (G₁₀ (a₀ + t₀, a₁ + h₁ + t₁) - G₁₀ (a₀ + h₀ + t₀, a₁ + h₁ + t₁)) =
            (G₁₀ (a₀ + t₀, a₁ + t₁) - G₁₀ (a₀ + t₀, a₁ + h₁ + t₁)) +
              (G₁₀ (a₀ + h₀ + t₀, a₁ + h₁ + t₁) - G₁₀ (a₀ + h₀ + t₀, a₁ + t₁)) := by ring
        rw [hrew]
        have hs01 : t₀ ∈ Set.Icc 0 (2 * h₀) := ⟨ht₀.1, by linarith [ht₀.2]⟩
        have hs02 : h₀ + t₀ ∈ Set.Icc 0 (2 * h₀) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
        have hs11 : t₁ ∈ Set.Icc 0 (2 * h₁) := ⟨ht₁.1, by linarith [ht₁.2]⟩
        have hs12 : h₁ + t₁ ∈ Set.Icc 0 (2 * h₁) := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
        have hdist1 : ‖G₁₀ (a₀ + t₀, a₁ + t₁) - G₁₀ (a₀ + t₀, a₁ + h₁ + t₁)‖ ≤ δ / 2 := by
          rw [← Complex.dist_eq]
          refine (hη₁₀_uc (a₀ + t₀, a₁ + t₁) ⟨hmemQ₀ k₀ hk₀ t₀ hs01, hmemQ₁ k₁ hk₁ t₁ hs11⟩
            (a₀ + t₀, a₁ + h₁ + t₁) ⟨hmemQ₀ k₀ hk₀ t₀ hs01, by
              simpa [add_assoc] using hmemQ₁ k₁ hk₁ (h₁ + t₁) hs12⟩ ?_).le
          rw [Prod.dist_eq, dist_self, max_eq_right (by positivity), Real.dist_eq]
          simpa [abs_of_pos hh₁] using hh₁_10
        have hdist2 :
            ‖G₁₀ (a₀ + h₀ + t₀, a₁ + h₁ + t₁) - G₁₀ (a₀ + h₀ + t₀, a₁ + t₁)‖ ≤ δ / 2 := by
          rw [← Complex.dist_eq]
          refine (hη₁₀_uc (a₀ + h₀ + t₀, a₁ + h₁ + t₁)
            ⟨by simpa [add_assoc] using hmemQ₀ k₀ hk₀ (h₀ + t₀) hs02,
              by simpa [add_assoc] using hmemQ₁ k₁ hk₁ (h₁ + t₁) hs12⟩
            (a₀ + h₀ + t₀, a₁ + t₁)
            ⟨by simpa [add_assoc] using hmemQ₀ k₀ hk₀ (h₀ + t₀) hs02,
              hmemQ₁ k₁ hk₁ t₁ hs11⟩ ?_).le
          rw [Prod.dist_eq, dist_self, max_eq_right (by positivity), Real.dist_eq]
          simpa [abs_of_pos hh₁] using hh₁_10
        linarith [norm_add_le (G₁₀ (a₀ + t₀, a₁ + t₁) - G₁₀ (a₀ + t₀, a₁ + h₁ + t₁))
          (G₁₀ (a₀ + h₀ + t₀, a₁ + h₁ + t₁) - G₁₀ (a₀ + h₀ + t₀, a₁ + t₁))]
    have hint (u₁ : ℝ) : IntervalIntegrable (fun t₀ ↦ ψ t₀ u₁) volume 0 h₀ :=
      ((hG₀_cd.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)).sub
        (hG₀_cd.continuous.comp
          ((continuous_const.add continuous_id).prodMk continuous_const))).intervalIntegrable 0 h₀
    have hΦ_diff : ((Φ (a₁ + h₁) - Φ a₁) - (Φ (a₁ + 2 * h₁) - Φ (a₁ + h₁))) =
        ∫ t₀ in (0 : ℝ)..h₀,
          (ψ t₀ (a₁ + h₁) - ψ t₀ a₁) - (ψ t₀ (a₁ + 2 * h₁) - ψ t₀ (a₁ + h₁)) := by
      have hint' (u₁ : ℝ) :
          IntervalIntegrable (fun t₀ ↦ G₀ (a₀ + t₀, u₁) - G₀ (a₀ + h₀ + t₀, u₁)) volume 0 h₀ :=
        hint u₁
      rw [hΦ_eq (a₁ + h₁), hΦ_eq a₁, hΦ_eq (a₁ + 2 * h₁),
        ← intervalIntegral.integral_sub (hint' (a₁ + h₁)) (hint' a₁),
        ← intervalIntegral.integral_sub (hint' (a₁ + 2 * h₁)) (hint' (a₁ + h₁)),
        ← intervalIntegral.integral_sub ((hint' (a₁ + h₁)).sub (hint' a₁))
          ((hint' (a₁ + 2 * h₁)).sub (hint' (a₁ + h₁)))]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h₀)
      (C := δ * h₁) fun t₀ ht₀ ↦ by
        rw [uIoc_of_le hh₀.le] at ht₀; exact hinner_diff t₀ ⟨ht₀.1.le, ht₀.2⟩
    have hnorm' : ‖(Φ (a₁ + h₁) - Φ a₁) - (Φ (a₁ + 2 * h₁) - Φ (a₁ + h₁))‖ ≤ δ * h₀ * h₁ := by
      rw [hΦ_diff]
      simpa [Real.norm_of_nonneg hh₀.le, abs_of_nonneg hh₀.le, mul_assoc, mul_comm h₁ h₀]
        using hnorm
    convert hnorm' using 2
    dsimp only [Φ, b, a₀, a₁]; push_cast; ring_nf
  have hsum_blk : ‖∑ k₀ ∈ Finset.range K₀, ∑ k₁ ∈ Finset.range K₁,
        (((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
            (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1))) -
          ((b (2 * k₀ + 1) (2 * k₁) - b (2 * k₀) (2 * k₁)) -
            (b (2 * k₀ + 2) (2 * k₁) - b (2 * k₀ + 1) (2 * k₁))) -
          (((b (2 * k₀ + 1) (2 * k₁ + 2) - b (2 * k₀) (2 * k₁ + 2)) -
              (b (2 * k₀ + 2) (2 * k₁ + 2) - b (2 * k₀ + 1) (2 * k₁ + 2))) -
            ((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
              (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1)))))‖ ≤ ε := by
    calc _ ≤ ∑ k₀ ∈ Finset.range K₀, ∑ k₁ ∈ Finset.range K₁, δ * h₀ * h₁ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₀ hk₀ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ ↦ hblock_norm k₀ hk₀ k₁ hk₁))
      _ = δ * ((K₀ : ℝ) * h₀) * ((K₁ : ℝ) * h₁) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ δ * (R₀ + 1) * (R₀ + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hK₀_high hδ.le) hK₁_high (by positivity)
            (by positivity)
      _ = ε := by dsimp [δ]; field_simp [(by positivity : 0 < R₀ + 1)]
  have hT_bd : ‖2 * (∑ m₁ ∈ Finset.range (2 * K₁), (-1 : ℂ) ^ (m₁ + 1) * b 0 m₁) + b 0 0‖ ≤ ε := by
    have hpt (m₁ : ℕ) : b 0 m₁ = G (h₀, ((m₁ : ℝ) + 1) * h₁) := by simp [b]
    have h00 : b 0 0 = G (h₀, h₁) := by simp [b]
    have hrew_sum : (∑ m₁ ∈ Finset.range (2 * K₁), (-1 : ℂ) ^ (m₁ + 1) * b 0 m₁) =
        ∑' m₁ : ℕ, (-1 : ℂ) ^ (m₁ + 1) * G (h₀, ((m₁ : ℝ) + 1) * h₁) := by
      rw [tsum_eq_sum (s := Finset.range (2 * K₁)) (fun m₁ hm₁ ↦ by
        rw [Finset.mem_range, not_lt] at hm₁; rw [← hpt m₁, hb1 m₁ hm₁ 0, mul_zero])]
      refine Finset.sum_congr rfl fun m₁ _ ↦ by rw [hpt m₁]
    rw [hrew_sum, h00]
    exact hrow_bd h₀ hh₀.le (by linarith) h₁ hh₁ hh₁_r
  have hU_bd : ‖2 * (∑ m₀ ∈ Finset.range (2 * K₀), (-1 : ℂ) ^ (m₀ + 1) * b m₀ 0) + b 0 0‖ ≤ ε := by
    have hpt (m₀ : ℕ) : b m₀ 0 = Gswap (h₁, ((m₀ : ℝ) + 1) * h₀) := by simp [Gswap, b]
    have h00 : b 0 0 = Gswap (h₁, h₀) := by simp [Gswap, b]
    have hrew_sum : (∑ m₀ ∈ Finset.range (2 * K₀), (-1 : ℂ) ^ (m₀ + 1) * b m₀ 0) =
        ∑' m₀ : ℕ, (-1 : ℂ) ^ (m₀ + 1) * Gswap (h₁, ((m₀ : ℝ) + 1) * h₀) := by
      rw [tsum_eq_sum (s := Finset.range (2 * K₀)) (fun m₀ hm₀ ↦ by
        rw [Finset.mem_range, not_lt] at hm₀; rw [← hpt m₀, hb0 m₀ hm₀ 0, mul_zero])]
      refine Finset.sum_congr rfl fun m₀ _ ↦ by rw [hpt m₀]
    rw [hrew_sum, h00]
    exact hcol_bd h₁ hh₁.le (by linarith) h₀ hh₀ hh₀_c'
  have hb00 : ‖b 0 0 - G (0, 0)‖ < ε / 2 := by
    rw [show b 0 0 = G (h₀, h₁) by simp [b], ← Complex.dist_eq]
    refine hG_uc (h₀, h₁) ⟨⟨hh₀.le, by linarith⟩, ⟨hh₁.le, by linarith⟩⟩ (0, 0)
      ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_pos hh₀, abs_of_pos hh₁]
    exact max_lt hh₀_c hh₁_c
  rw [Complex.dist_eq]
  change ‖(∑' m₀ : ℕ, ∑' m₁ : ℕ, (-1 : ℂ) ^ (m₀ + 1) * (-1 : ℂ) ^ (m₁ + 1) * b m₀ m₁) -
      (1 / 4 : ℂ) * G (0, 0)‖ < ε
  rw [hsum_fin]
  have hsplit4 : 4 * ((∑ m₀ ∈ Finset.range (2 * K₀), ∑ m₁ ∈ Finset.range (2 * K₁),
          (-1 : ℂ) ^ (m₀ + 1) * (-1 : ℂ) ^ (m₁ + 1) * b m₀ m₁) - (1 / 4 : ℂ) * G (0, 0)) =
      (∑ k₀ ∈ Finset.range K₀, ∑ k₁ ∈ Finset.range K₁,
        (((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
            (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1))) -
          ((b (2 * k₀ + 1) (2 * k₁) - b (2 * k₀) (2 * k₁)) -
            (b (2 * k₀ + 2) (2 * k₁) - b (2 * k₀ + 1) (2 * k₁))) -
          (((b (2 * k₀ + 1) (2 * k₁ + 2) - b (2 * k₀) (2 * k₁ + 2)) -
              (b (2 * k₀ + 2) (2 * k₁ + 2) - b (2 * k₀ + 1) (2 * k₁ + 2))) -
            ((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
              (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1)))))) -
        (2 * (∑ m₁ ∈ Finset.range (2 * K₁), (-1 : ℂ) ^ (m₁ + 1) * b 0 m₁) + b 0 0) -
        (2 * (∑ m₀ ∈ Finset.range (2 * K₀), (-1 : ℂ) ^ (m₀ + 1) * b m₀ 0) + b 0 0) +
        (b 0 0 - G (0, 0)) := by
    linear_combination hid
  have hnorm4 : ‖4 * ((∑ m₀ ∈ Finset.range (2 * K₀), ∑ m₁ ∈ Finset.range (2 * K₁),
        (-1 : ℂ) ^ (m₀ + 1) * (-1 : ℂ) ^ (m₁ + 1) * b m₀ m₁) - (1 / 4 : ℂ) * G (0, 0))‖ <
      4 * ε := by
    rw [hsplit4]
    have htri1 := norm_add_le
      ((∑ k₀ ∈ Finset.range K₀, ∑ k₁ ∈ Finset.range K₁,
        (((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
            (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1))) -
          ((b (2 * k₀ + 1) (2 * k₁) - b (2 * k₀) (2 * k₁)) -
            (b (2 * k₀ + 2) (2 * k₁) - b (2 * k₀ + 1) (2 * k₁))) -
          (((b (2 * k₀ + 1) (2 * k₁ + 2) - b (2 * k₀) (2 * k₁ + 2)) -
              (b (2 * k₀ + 2) (2 * k₁ + 2) - b (2 * k₀ + 1) (2 * k₁ + 2))) -
            ((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
              (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1)))))) -
        (2 * (∑ m₁ ∈ Finset.range (2 * K₁), (-1 : ℂ) ^ (m₁ + 1) * b 0 m₁) + b 0 0) -
        (2 * (∑ m₀ ∈ Finset.range (2 * K₀), (-1 : ℂ) ^ (m₀ + 1) * b m₀ 0) + b 0 0))
      (b 0 0 - G (0, 0))
    have htri2 := norm_sub_le
      ((∑ k₀ ∈ Finset.range K₀, ∑ k₁ ∈ Finset.range K₁,
        (((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
            (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1))) -
          ((b (2 * k₀ + 1) (2 * k₁) - b (2 * k₀) (2 * k₁)) -
            (b (2 * k₀ + 2) (2 * k₁) - b (2 * k₀ + 1) (2 * k₁))) -
          (((b (2 * k₀ + 1) (2 * k₁ + 2) - b (2 * k₀) (2 * k₁ + 2)) -
              (b (2 * k₀ + 2) (2 * k₁ + 2) - b (2 * k₀ + 1) (2 * k₁ + 2))) -
            ((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
              (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1)))))) -
        (2 * (∑ m₁ ∈ Finset.range (2 * K₁), (-1 : ℂ) ^ (m₁ + 1) * b 0 m₁) + b 0 0))
      (2 * (∑ m₀ ∈ Finset.range (2 * K₀), (-1 : ℂ) ^ (m₀ + 1) * b m₀ 0) + b 0 0)
    have htri3 := norm_sub_le
      (∑ k₀ ∈ Finset.range K₀, ∑ k₁ ∈ Finset.range K₁,
        (((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
            (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1))) -
          ((b (2 * k₀ + 1) (2 * k₁) - b (2 * k₀) (2 * k₁)) -
            (b (2 * k₀ + 2) (2 * k₁) - b (2 * k₀ + 1) (2 * k₁))) -
          (((b (2 * k₀ + 1) (2 * k₁ + 2) - b (2 * k₀) (2 * k₁ + 2)) -
              (b (2 * k₀ + 2) (2 * k₁ + 2) - b (2 * k₀ + 1) (2 * k₁ + 2))) -
            ((b (2 * k₀ + 1) (2 * k₁ + 1) - b (2 * k₀) (2 * k₁ + 1)) -
              (b (2 * k₀ + 2) (2 * k₁ + 1) - b (2 * k₀ + 1) (2 * k₁ + 1))))))
      (2 * (∑ m₁ ∈ Finset.range (2 * K₁), (-1 : ℂ) ^ (m₁ + 1) * b 0 m₁) + b 0 0)
    linarith [htri1, htri2, htri3, hsum_blk, hT_bd, hU_bd, hb00]
  rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hnorm4
  linarith

end DiscreteToContinuousLimits

end Papers.arxiv_2208_09208
