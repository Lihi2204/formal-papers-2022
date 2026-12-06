module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Pappalardi, Laura Foini, Jorge
   Kurchan, "Eigenstate Thermalization Hypothesis and Free Probability", arXiv:2204.11679 (v2),
   https://arxiv.org/abs/2204.11679, DOI: https://doi.org/10.1103/PhysRevLett.129.170603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11679.LaplaceSaddlePoint
public import Papers.arxiv_2204_11679.ETHAndSaddlePoint
public import Papers.arxiv_2204_11679.GeneralizedKMS
public import Papers.arxiv_2204_11679.ThermalCorrelators
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Analysis.Calculus.Taylor.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Free Cumulant Convergence and 4-Point Moment–Cumulant Factorization

This module formalizes the full continuum thermodynamic-limit ($N \to \infty$) derivations from
Pappalardi, Foini, and Kurchan (*Eigenstate Thermalization Hypothesis and Free Probability*,
`arXiv:2204.11679v2`) for concave $C^2$ entropy densities $s : \mathbb{R} \to \mathbb{R}$
(`s'' ≤ 0`, `s'(e_β) = β`, `s''(e_β) < 0`):

1. **Continuum $q$-Point Loop Cumulant Convergence (SM Sec. 3, Eq. (14), Eq. (17))**:
   Change of variables `energyToAvgFreq q`, entropy Taylor cancellation, dominated convergence on
   the frequency fiber, and outer saddle-point concentration showing that
   `continuumEthLoopCumulant` converges to `onShellThermalCumulant q (F_q e_β) β (tDiff q t)`
   and `continuumRegLoopCumulant` converges to `onShellRegCumulant q (F_q e_β) (tDiff q t)`.
2. **Continuum $q = 4$ Cactus Factorization & Eq. (12) (SM Sec. 5, `eq_mom4`)**:
   Factorization of `continuumFin4Pair02` and `continuumFin4Pair13` via concavity at the
   midpoint energy density $E_{ij}/N \in [e_{\min}, e_{\max}]$, combined with
   `tendsto_continuumNonCactusCross` to recover the 4-point thermal moment–cumulant formula at
   `t = ![t₁, t₂, t₃, 0]`.
3. **Joint Non-Vacuity Witness**: Explicit concave quadratic entropy and compactly supported
   Gaussian kernels satisfying all hypotheses of the $q$-point loop and 4-point correlator limits
   with strictly nonzero limiting cumulants.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11679

open MeasureTheory Filter
open scoped BigOperators Topology

/-! ### Concavity, Laplace Integrability, and Ratio Helpers -/

section Helpers

private lemma continuous_finset_sum' {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma deriv_antitone_concave {s : ℝ → ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0) :
    Antitone (deriv s) := by
  have hs1 : ContDiff ℝ 1 (deriv s) := (contDiff_succ_iff_deriv.mp hs).2.2
  exact antitone_of_deriv_nonpos (hs1.differentiable (by decide)) fun x ↦ by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ']; exact hconc x

private lemma concave_tangent_bound {s : ℝ → ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0) (x₀ x : ℝ) :
    s x ≤ s x₀ + deriv s x₀ * (x - x₀) := by
  have hanti := deriv_antitone_concave hs hconc
  have hdiff := hs.differentiable (by decide)
  rcases lt_trichotomy x₀ x with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope s hlt
      hs.continuous.continuousOn hdiff.differentiableOn
    have hder : deriv s ξ ≤ deriv s x₀ := hanti hξ.1.le
    have hdiv := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
    nlinarith
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope s hgt
      hs.continuous.continuousOn hdiff.differentiableOn
    have hder : deriv s x₀ ≤ deriv s ξ := hanti hξ.2.le
    have hdiv := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hslope.symm
    nlinarith

private lemma deriv2_neg_nbhd_loc {s : ℝ → ℝ} {e_β : ℝ}
    (hs : ContDiff ℝ 2 s) (hs'' : iteratedDeriv 2 s e_β < 0) :
    ∃ δ > 0, ∃ α > 0, ∀ x, |x - e_β| ≤ δ → iteratedDeriv 2 s x ≤ -α := by
  let α : ℝ := -iteratedDeriv 2 s e_β / 2
  have hα : 0 < α := by dsimp only [α]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (hs.continuous_iteratedDeriv 2 le_rfl).continuousAt α hα
  refine ⟨δ / 2, half_pos hδ, α, hα, fun x hx ↦ ?_⟩
  have h2 := hball (by rw [Real.dist_eq]; exact lt_of_le_of_lt hx (half_lt_self hδ))
  rw [Real.dist_eq, abs_lt] at h2; dsimp only [α] at h2 ⊢; linarith

private lemma integrable_laplace_weight {s : ℝ → ℝ} {e_β β N : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0) (hN : 0 < N) :
    Integrable (fun E_plus : ℝ ↦ Real.exp (-β * E_plus + N * s (E_plus / N))) := by
  obtain ⟨δ, hδ, α, hα, hloc⟩ := deriv2_neg_nbhd_loc hs hs''
  have hanti := deriv_antitone_concave hs hconc
  have hdiff_s := hs.differentiable (by decide)
  let f : ℝ → ℝ := fun x ↦ (s x - β * x) - (s e_β - β * e_β)
  have hf_le0 : ∀ x, f x ≤ 0 := fun x ↦ by
    have ht := concave_tangent_bound hs hconc e_β x; rw [hbeta] at ht; dsimp only [f]; linarith
  have hdiff_f : Differentiable ℝ f :=
    (hdiff_s.sub (differentiable_id.const_mul β)).sub_const (s e_β - β * e_β)
  have hderiv_f : ∀ x, deriv f x = deriv s x - β := fun x ↦
    (((hdiff_s x).hasDerivAt.sub
      (by simpa using (hasDerivAt_id x).const_mul β)).sub_const _).deriv
  have hs1 : ContDiff ℝ 1 (deriv s) := (contDiff_succ_iff_deriv.mp hs).2.2
  have hder_side : ∀ {u v : ℝ}, u < v → (∀ ξ ∈ Set.Ioo u v, |ξ - e_β| ≤ δ) →
      deriv s v - deriv s u ≤ -α * (v - u) := fun {u v} huv hmem ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv s) huv
      hs1.continuous.continuousOn (hs1.differentiable (by decide)).differentiableOn
    have h2 : deriv (deriv s) ξ ≤ -α := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']; exact hloc ξ (hmem ξ hξ)
    have hdiv := (div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hslope.symm
    nlinarith
  have hder_pos : deriv f (e_β + δ) ≤ -α * δ := by
    have h := hder_side (by linarith : e_β < e_β + δ)
      fun ξ hξ ↦ abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [hbeta] at h; rw [hderiv_f]; linarith
  have hder_neg : α * δ ≤ deriv f (e_β - δ) := by
    have h := hder_side (by linarith : e_β - δ < e_β)
      fun ξ hξ ↦ abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [hbeta] at h; rw [hderiv_f]; linarith
  let C : ℝ := Real.exp (N * (s e_β - β * e_β) + N * α * δ ^ 2)
  have hint_abs : Integrable (fun E_plus : ℝ ↦
      C * Real.exp (-(α * δ * |E_plus - N * e_β|))) := by
    simpa [mul_assoc] using ((TauCeti.integrable_exp_neg_mul_abs
      (mul_pos hα hδ)).comp_sub_right (N * e_β)).const_mul C
  have hs_c : Continuous s := hs.continuous
  refine hint_abs.mono' (by fun_prop : Continuous fun E_plus : ℝ ↦
      Real.exp (-β * E_plus + N * s (E_plus / N))).aestronglyMeasurable
      (.of_forall fun E_plus ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  let x : ℝ := E_plus / N
  have hexp_eq : -β * E_plus + N * s (E_plus / N) = N * (s e_β - β * e_β) + N * f x := by
    dsimp only [f, x]; field_simp [hN.ne']; ring
  have hE_abs : |E_plus - N * e_β| = N * |x - e_β| := by
    rw [show E_plus - N * e_β = N * (x - e_β) from by dsimp only [x]; field_simp [hN.ne'],
      abs_mul, abs_of_pos hN]
  have htail : f x ≤ α * δ ^ 2 - α * δ * |x - e_β| := by
    by_cases hnear : |x - e_β| ≤ δ
    · have := mul_le_mul_of_nonneg_left hnear (mul_pos hα hδ).le; nlinarith [hf_le0 x]
    · rw [not_le] at hnear
      rcases le_or_gt e_β x with hxle | hxgt
      · have hx' : e_β + δ < x := by rw [abs_of_nonneg (sub_nonneg.mpr hxle)] at hnear; linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hxle)]
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hx'
          hdiff_f.continuous.continuousOn hdiff_f.differentiableOn
        have hder : deriv f ξ ≤ deriv f (e_β + δ) := by
          rw [hderiv_f, hderiv_f]; exact sub_le_sub_right (hanti hξ.1.le) β
        have hdiv := (div_eq_iff (by linarith : x - (e_β + δ) ≠ 0)).mp hslope.symm
        nlinarith [hf_le0 (e_β + δ), mul_le_mul_of_nonneg_right (hder.trans hder_pos)
          (by linarith : 0 ≤ x - (e_β + δ))]
      · have hx' : x < e_β - δ := by rw [abs_of_neg (sub_neg.mpr hxgt)] at hnear; linarith
        rw [abs_of_neg (sub_neg.mpr hxgt)]
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hx'
          hdiff_f.continuous.continuousOn hdiff_f.differentiableOn
        have hder : deriv f (e_β - δ) ≤ deriv f ξ := by
          rw [hderiv_f, hderiv_f]; exact sub_le_sub_right (hanti hξ.2.le) β
        have hdiv := (div_eq_iff (by linarith : (e_β - δ) - x ≠ 0)).mp hslope.symm
        nlinarith [hf_le0 (e_β - δ), mul_le_mul_of_nonneg_right (hder_neg.trans hder)
          (by linarith : 0 ≤ (e_β - δ) - x)]
  have hNf : N * f x ≤ N * α * δ ^ 2 - α * δ * |E_plus - N * e_β| := by
    have hmul := mul_le_mul_of_nonneg_left htail hN.le; rw [hE_abs]; linarith
  rw [hexp_eq]; dsimp only [C]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

private lemma tendsto_laplace_ratio {s : ℝ → ℝ} {e_β β C : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    {h : ℝ → ℝ → ℂ} {L : ℂ} (hh_meas : ∀ᶠ N in atTop, Measurable (h N))
    (hh_bdd : ∀ᶠ N in atTop, ∀ x, ‖h N x‖ ≤ C)
    (hh_lim : ∀ y : ℝ, Tendsto (fun N : ℝ ↦ h N (e_β + y / Real.sqrt N)) atTop (𝓝 L))
    {F : ℝ → ℂ}
    (hF_eq : ∀ᶠ N : ℝ in atTop, F N = (laplacePartitionFunction s N β : ℂ)⁻¹ *
      ∫ E : ℝ, (Real.exp (-β * E + N * s (E / N)) : ℂ) * h N (E / N)) :
    Tendsto F atTop (𝓝 L) := by
  have hden : Tendsto (fun N : ℝ ↦
      ((Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N : ℝ) : ℂ) *
        (laplacePartitionFunction s N β : ℂ))
      atTop (𝓝 (Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_laplacePartitionFunction_rescaled hs hconc hbeta hs'')).congr'
      (.of_forall fun N ↦ by simp [Complex.ofReal_mul])
  have hne : (Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (div_pos Real.two_pi_pos (neg_pos.mpr hs''))).ne'
  have hdiv := (tendsto_laplace_param_rescaled hs hconc hbeta hs'' hh_meas hh_bdd hh_lim).div
    hden hne
  rw [mul_div_cancel_left₀ _ hne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hF_eq] with N hN1 hFN
  have hsc : ((Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _)
      (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hN1))).ne'
  dsimp only [Pi.div_apply]; rw [hFN, mul_div_mul_left _ _ hsc, div_eq_inv_mul]

end Helpers

/-! ### 1. Continuum $q$-Point ETH Loop and Regularized Loop Cumulants -/

section ContinuumLoopLimits

/-- Continuum $q$-point ETH loop cumulant `k_q^β(t)`. -/
noncomputable def continuumEthLoopCumulant (q : ℕ) [NeZero q] (s : ℝ → ℝ)
    (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) (N β : ℝ) (t : Fin q → ℝ) : ℂ :=
  (1 / (laplacePartitionFunction s N β : ℂ)) *
    ∫ E : Fin q → ℝ,
      (Real.exp (-β * E 0 + (∑ r : Fin q, N * s (E r / N)) -
        ((q - 1 : ℕ) : ℝ) * (N * s (((∑ r : Fin q, E r) / q) / N))) : ℂ) *
      Complex.exp (Complex.I * ((∑ r : Fin q, (E r - E (r + 1)) * t r : ℝ) : ℂ)) *
      F_q (((∑ r : Fin q, E r) / q) / N)
        (fun m ↦ E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
          E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)

theorem continuumEthLoopCumulant_def (q : ℕ) [NeZero q] (s : ℝ → ℝ)
    (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) :
    continuumEthLoopCumulant q s F_q = fun N β t ↦
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin q → ℝ,
          (Real.exp (-β * E 0 + (∑ r : Fin q, N * s (E r / N)) -
            ((q - 1 : ℕ) : ℝ) * (N * s (((∑ r : Fin q, E r) / q) / N))) : ℂ) *
          Complex.exp (Complex.I * ((∑ r : Fin q, (E r - E (r + 1)) * t r : ℝ) : ℂ)) *
          F_q (((∑ r : Fin q, E r) / q) / N)
            (fun m ↦ E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
              E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := by
  ext N β t; rw [continuumEthLoopCumulant]

@[simp]
theorem continuumEthLoopCumulant_apply (q : ℕ) [NeZero q] (s : ℝ → ℝ)
    (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) (N β : ℝ) (t : Fin q → ℝ) :
    continuumEthLoopCumulant q s F_q N β t =
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin q → ℝ,
          (Real.exp (-β * E 0 + (∑ r : Fin q, N * s (E r / N)) -
            ((q - 1 : ℕ) : ℝ) * (N * s (((∑ r : Fin q, E r) / q) / N))) : ℂ) *
          Complex.exp (Complex.I * ((∑ r : Fin q, (E r - E (r + 1)) * t r : ℝ) : ℂ)) *
          F_q (((∑ r : Fin q, E r) / q) / N)
            (fun m ↦ E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
              E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := by
  rw [continuumEthLoopCumulant]

/-- Continuum symmetrically regularized $q$-point ETH loop cumulant `\bar{k}_q^β(t)`. -/
noncomputable def continuumRegLoopCumulant (q : ℕ) [NeZero q] (s : ℝ → ℝ)
    (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) (N β : ℝ) (t : Fin q → ℝ) : ℂ :=
  (1 / (laplacePartitionFunction s N β : ℂ)) *
    ∫ E : Fin q → ℝ,
      (Real.exp (-β * ((∑ r : Fin q, E r) / q) + (∑ r : Fin q, N * s (E r / N)) -
        ((q - 1 : ℕ) : ℝ) * (N * s (((∑ r : Fin q, E r) / q) / N))) : ℂ) *
      Complex.exp (Complex.I * ((∑ r : Fin q, (E r - E (r + 1)) * t r : ℝ) : ℂ)) *
      F_q (((∑ r : Fin q, E r) / q) / N)
        (fun m ↦ E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
          E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)

theorem continuumRegLoopCumulant_def (q : ℕ) [NeZero q] (s : ℝ → ℝ)
    (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) :
    continuumRegLoopCumulant q s F_q = fun N β t ↦
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin q → ℝ,
          (Real.exp (-β * ((∑ r : Fin q, E r) / q) + (∑ r : Fin q, N * s (E r / N)) -
            ((q - 1 : ℕ) : ℝ) * (N * s (((∑ r : Fin q, E r) / q) / N))) : ℂ) *
          Complex.exp (Complex.I * ((∑ r : Fin q, (E r - E (r + 1)) * t r : ℝ) : ℂ)) *
          F_q (((∑ r : Fin q, E r) / q) / N)
            (fun m ↦ E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
              E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := by
  ext N β t; rw [continuumRegLoopCumulant]

@[simp]
theorem continuumRegLoopCumulant_apply (q : ℕ) [NeZero q] (s : ℝ → ℝ)
    (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) (N β : ℝ) (t : Fin q → ℝ) :
    continuumRegLoopCumulant q s F_q N β t =
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin q → ℝ,
          (Real.exp (-β * ((∑ r : Fin q, E r) / q) + (∑ r : Fin q, N * s (E r / N)) -
            ((q - 1 : ℕ) : ℝ) * (N * s (((∑ r : Fin q, E r) / q) / N))) : ℂ) *
          Complex.exp (Complex.I * ((∑ r : Fin q, (E r - E (r + 1)) * t r : ℝ) : ℂ)) *
          F_q (((∑ r : Fin q, E r) / q) / N)
            (fun m ↦ E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
              E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := by
  rw [continuumRegLoopCumulant]

/-- Exact algebraic relation between `continuumEthLoopCumulant` and `continuumRegLoopCumulant`
via `E_0 = E^+ + \vec{\ell}_q \cdot \vec{\omega}`. -/
theorem continuumEthLoopCumulant_eq_continuumRegLoopCumulant (q : ℕ) [NeZero q] (s : ℝ → ℝ)
    (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) (N β : ℝ) (t : Fin q → ℝ) :
    continuumEthLoopCumulant q s F_q N β t =
      continuumRegLoopCumulant q s (fun x ω ↦ thermalSpectrum q (F_q x) β ω) N β t := by
  rw [continuumEthLoopCumulant_apply, continuumRegLoopCumulant_apply]; congr 1
  refine integral_congr_ae (.of_forall fun E ↦ ?_); dsimp only
  have hmul : ∑ m : Fin (q - 1), ladderShift q m *
      (E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ - E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) =
      ∑ m : Fin (q - 1), (E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
        E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) * ladderShift q m :=
    Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [show -β * E 0 + (∑ r : Fin q, N * s (E r / N)) -
      ((q - 1 : ℕ) : ℝ) * (N * s (((∑ r : Fin q, E r) / q) / N)) =
      (-β * ((∑ r : Fin q, E r) / q) + (∑ r : Fin q, N * s (E r / N)) -
        ((q - 1 : ℕ) : ℝ) * (N * s (((∑ r : Fin q, E r) / q) / N))) +
      (-β * ∑ m : Fin (q - 1), (E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
        E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) * ladderShift q m) by
      rw [energy_zero_eq_avg_add_ladderShift E, hmul]; ring,
    Real.exp_add, Complex.ofReal_mul, thermalSpectrum_apply]
  ring

private lemma energyToAvgFreq_symm_fst (q : ℕ) [NeZero q] (p : ℝ × (Fin (q - 1) → ℝ)) :
    (∑ r : Fin q, (energyToAvgFreq q).symm p r) / q = p.1 := by
  have h := congrArg Prod.fst ((energyToAvgFreq q).apply_symm_apply p)
  rw [energyToAvgFreq_apply_fst] at h; exact h

private lemma regLoop_integrand_eq {q : ℕ} [NeZero q] (s : ℝ → ℝ)
    (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) (N β : ℝ) (t : Fin q → ℝ)
    (p : ℝ × (Fin (q - 1) → ℝ)) :
    (let E := (energyToAvgFreq q).symm p;
      (Real.exp (-β * ((∑ r : Fin q, E r) / q) + (∑ r : Fin q, N * s (E r / N)) -
        ((q - 1 : ℕ) : ℝ) * (N * s (((∑ r : Fin q, E r) / q) / N))) : ℂ) *
      Complex.exp (Complex.I * ((∑ r : Fin q, (E r - E (r + 1)) * t r : ℝ) : ℂ)) *
      F_q (((∑ r : Fin q, E r) / q) / N)
        (fun m ↦ E ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
          E ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) =
      (Real.exp (-β * p.1 + N * s (p.1 / N)) : ℂ) *
        ((Real.exp (∑ r : Fin q, N * s ((energyToAvgFreq q).symm p r / N) -
          (q : ℝ) * (N * s (p.1 / N))) : ℂ) *
        F_q (p.1 / N) p.2 *
        Complex.exp (Complex.I * ((∑ m, p.2 m * tDiff q t m : ℝ) : ℂ))) := by
  dsimp only
  have hsnd : (fun m ↦ (energyToAvgFreq q).symm p ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
      (energyToAvgFreq q).symm p ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) = p.2 := by
    ext m; exact (energyToAvgFreq_apply_snd q _ m).symm.trans
      (congrFun (congrArg Prod.snd ((energyToAvgFreq q).apply_symm_apply p)) m)
  have hphase : ∑ r : Fin q, ((energyToAvgFreq q).symm p r -
      (energyToAvgFreq q).symm p (r + 1)) * t r = ∑ m : Fin (q - 1), p.2 m * tDiff q t m := by
    rw [sum_omega_mul_eq_sum_tDiff]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (· * tDiff q t m) (congrFun hsnd m)
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne q)), Nat.cast_one]
  rw [energyToAvgFreq_symm_fst, hsnd, hphase, show -β * p.1 +
      (∑ r : Fin q, N * s ((energyToAvgFreq q).symm p r / N)) -
      ((q - 1 : ℕ) : ℝ) * (N * s (p.1 / N)) = (-β * p.1 + N * s (p.1 / N)) +
      (∑ r : Fin q, N * s ((energyToAvgFreq q).symm p r / N) - (q : ℝ) * (N * s (p.1 / N))) by
      rw [hq1]; ring, Real.exp_add, Complex.ofReal_mul]
  ring

private lemma regLoop_fiber_sm {q : ℕ} [NeZero q] {s : ℝ → ℝ} (hs : ContDiff ℝ 2 s)
    {F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ} (hF_meas : Measurable (Function.uncurry F_q))
    (N : ℝ) (t : Fin q → ℝ) :
    StronglyMeasurable (Function.uncurry fun x ω ↦
      (Real.exp (∑ r : Fin q, N * s ((energyToAvgFreq q).symm (N * x, ω) r / N) -
        (q : ℝ) * (N * s x)) : ℂ) * F_q x ω *
      Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ))) := by
  have hE : Continuous (fun p : ℝ × (Fin (q - 1) → ℝ) ↦
      (energyToAvgFreq q).symm (N * p.1, p.2)) :=
    (energyToAvgFreq q).symm.toLinearMap.continuous_of_finiteDimensional.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hc1 : Continuous (fun p : ℝ × (Fin (q - 1) → ℝ) ↦
      ∑ r : Fin q, N * s ((energyToAvgFreq q).symm (N * p.1, p.2) r / N) -
        (q : ℝ) * (N * s p.1)) :=
    (continuous_finset_sum' Finset.univ fun r _ ↦ continuous_const.mul
      (hs.continuous.comp (((continuous_apply r).comp hE).div_const N))).sub
      (continuous_const.mul (continuous_const.mul (hs.continuous.comp continuous_fst)))
  have hc2 : Continuous (fun p : ℝ × (Fin (q - 1) → ℝ) ↦ ∑ m, p.2 m * tDiff q t m) :=
    continuous_finset_sum' Finset.univ fun m _ ↦
      ((continuous_apply m).comp continuous_snd).mul continuous_const
  exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp hc1)).measurable.mul
    hF_meas).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hc2))).measurable).stronglyMeasurable

/-- Energy-frequency change of variables for `continuumRegLoopCumulant`. -/
theorem continuumRegLoopCumulant_eq_change_vars {q : ℕ} [NeZero q]
    {s : ℝ → ℝ} {e_β β N : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0) (hN : 0 < N)
    {F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ} (hF_meas : Measurable (Function.uncurry F_q))
    {G : (Fin (q - 1) → ℝ) → ℝ} (hF_bound : ∀ x ω, ‖F_q x ω‖ ≤ G ω)
    (hG_int : Integrable G) (t : Fin q → ℝ) :
    continuumRegLoopCumulant q s F_q N β t =
      (laplacePartitionFunction s N β : ℂ)⁻¹ *
        ∫ E_plus : ℝ, (Real.exp (-β * E_plus + N * s (E_plus / N)) : ℂ) *
          ∫ ω : Fin (q - 1) → ℝ,
            (Real.exp (∑ r : Fin q,
              N * s ((energyToAvgFreq q).symm (E_plus, ω) r / N) -
              (q : ℝ) * (N * s (E_plus / N))) : ℂ) *
            F_q (E_plus / N) ω *
            Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ)) := by
  rw [continuumRegLoopCumulant_apply, one_div, integral_energyToAvgFreq_symm q]; congr 1
  let f : ℝ × (Fin (q - 1) → ℝ) → ℂ := fun p ↦
    (Real.exp (-β * p.1 + N * s (p.1 / N)) : ℂ) *
      ((Real.exp (∑ r : Fin q, N * s ((energyToAvgFreq q).symm p r / N) -
        (q : ℝ) * (N * s (p.1 / N))) : ℂ) *
      F_q (p.1 / N) p.2 * Complex.exp (Complex.I * ((∑ m, p.2 m * tDiff q t m : ℝ) : ℂ)))
  have hv := MeasureTheory.Measure.volume_eq_prod ℝ (Fin (q - 1) → ℝ)
  have hint : Integrable f := by
    have hs_c : Continuous s := hs.continuous
    have hc1 : Continuous (fun p : ℝ × (Fin (q - 1) → ℝ) ↦
        (Real.exp (-β * p.1 + N * s (p.1 / N)) : ℂ)) := by fun_prop
    have hsm' : AEStronglyMeasurable f volume :=
      (hc1.stronglyMeasurable.mul ((regLoop_fiber_sm hs hF_meas N t).comp_measurable
        ((continuous_fst.div_const N).measurable.prodMk measurable_snd))).aestronglyMeasurable
        |>.congr (.of_forall fun p ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry_def, f]
        rw [mul_div_cancel₀ _ hN.ne'])
    have hdom : Integrable (fun p : ℝ × (Fin (q - 1) → ℝ) ↦
        Real.exp (-β * p.1 + N * s (p.1 / N)) * G p.2) := by
      rw [hv]
      exact (integrable_laplace_weight hs hconc hbeta hs'' hN).mul_prod hG_int
    refine hdom.mono' hsm' (.of_forall fun p ↦ ?_)
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm Complex.I _,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hconc_le : ∑ r : Fin q, N * s ((energyToAvgFreq q).symm p r / N) -
        (q : ℝ) * (N * s (p.1 / N)) ≤ 0 := by
      have hs2 := sum_entropy_sub_mul_nonpos (q := q) hs hconc hN ((energyToAvgFreq q).symm p)
      rwa [energyToAvgFreq_symm_fst q p] at hs2
    calc Real.exp (-β * p.1 + N * s (p.1 / N)) * (Real.exp _ * ‖F_q (p.1 / N) p.2‖)
        ≤ Real.exp (-β * p.1 + N * s (p.1 / N)) * (1 * G p.2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_one_iff.mpr hconc_le)
            (hF_bound _ _) (norm_nonneg _) zero_le_one) (Real.exp_pos _).le
      _ = Real.exp (-β * p.1 + N * s (p.1 / N)) * G p.2 := by ring
  refine (integral_congr_ae (.of_forall fun p ↦ regLoop_integrand_eq s F_q N β t p)).trans ?_
  rw [hv, MeasureTheory.integral_prod _ (hv ▸ hint)]
  refine integral_congr_ae (.of_forall fun E_plus ↦ ?_); dsimp only; exact integral_const_mul _ _

private lemma thermalSpectrum_meas_bound {q : ℕ} {β : ℝ}
    {F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ} (hF_meas : Measurable (Function.uncurry F_q))
    {G : (Fin (q - 1) → ℝ) → ℝ}
    (hF_bound : ∀ x ω, ‖F_q x ω‖ * Real.exp (-β * ∑ m, ω m * ladderShift q m) ≤ G ω) :
    Measurable (Function.uncurry fun x ω ↦ thermalSpectrum q (F_q x) β ω) ∧
      (∀ x ω, ‖thermalSpectrum q (F_q x) β ω‖ ≤ G ω) := by
  refine ⟨?_, fun x ω ↦ ?_⟩
  · have heq : Function.uncurry (fun x ω ↦ thermalSpectrum q (F_q x) β ω) =
        fun p : ℝ × (Fin (q - 1) → ℝ) ↦
          F_q p.1 p.2 * (Real.exp (-β * ∑ m, p.2 m * ladderShift q m) : ℂ) := by
      ext p; dsimp only [Function.uncurry_def]; rw [thermalSpectrum_apply]
    have hcont : Continuous (fun p : ℝ × (Fin (q - 1) → ℝ) ↦
        (Real.exp (-β * ∑ m, p.2 m * ladderShift q m) : ℂ)) := by fun_prop
    rw [heq]; exact hF_meas.mul hcont.measurable
  · rw [thermalSpectrum_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]; exact hF_bound x ω

/-- Energy-frequency change of variables for `continuumEthLoopCumulant`. -/
theorem continuumEthLoopCumulant_eq_change_vars {q : ℕ} [NeZero q]
    {s : ℝ → ℝ} {e_β β N : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0) (hN : 0 < N)
    {F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ} (hF_meas : Measurable (Function.uncurry F_q))
    {G : (Fin (q - 1) → ℝ) → ℝ}
    (hF_bound : ∀ x ω, ‖F_q x ω‖ * Real.exp (-β * ∑ m, ω m * ladderShift q m) ≤ G ω)
    (hG_int : Integrable G) (t : Fin q → ℝ) :
    continuumEthLoopCumulant q s F_q N β t =
      (laplacePartitionFunction s N β : ℂ)⁻¹ *
        ∫ E_plus : ℝ, (Real.exp (-β * E_plus + N * s (E_plus / N)) : ℂ) *
          ∫ ω : Fin (q - 1) → ℝ,
            (Real.exp (∑ r : Fin q,
              N * s ((energyToAvgFreq q).symm (E_plus, ω) r / N) -
              (q : ℝ) * (N * s (E_plus / N))) : ℂ) *
            F_q (E_plus / N) ω *
            Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ) -
              ((β * ∑ m, ω m * ladderShift q m : ℝ) : ℂ)) := by
  obtain ⟨hF_reg_meas, hF_reg_bound⟩ := thermalSpectrum_meas_bound hF_meas hF_bound
  rw [continuumEthLoopCumulant_eq_continuumRegLoopCumulant, continuumRegLoopCumulant_eq_change_vars
    hs hconc hbeta hs'' hN hF_reg_meas hF_reg_bound hG_int t]
  congr 1; refine integral_congr_ae (.of_forall fun E_plus ↦ ?_); dsimp only
  refine congrArg _ (integral_congr_ae (.of_forall fun ω ↦ ?_))
  dsimp only; rw [thermalSpectrum_apply]
  have hexp : (Real.exp (-β * ∑ m, ω m * ladderShift q m) : ℂ) *
      Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ) -
        ((β * ∑ m, ω m * ladderShift q m : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  calc _ * (F_q (E_plus / N) ω * _) * _
      = _ * F_q (E_plus / N) ω *
          ((Real.exp (-β * ∑ m, ω m * ladderShift q m) : ℂ) *
            Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hexp]

private lemma tendsto_sum_entropy_sub_mul_rescaled {q : ℕ} [NeZero q] {s : ℝ → ℝ}
    (hs : ContDiff ℝ 2 s) (e_β y : ℝ) (ω : Fin (q - 1) → ℝ) :
    Tendsto (fun N : ℝ ↦
      ∑ r : Fin q,
        N * s ((energyToAvgFreq q).symm (N * (e_β + y / Real.sqrt N), ω) r / N) -
      (q : ℝ) * (N * s (e_β + y / Real.sqrt N))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hs.continuous_iteratedDeriv 2 le_rfl).continuousOn :
      ContinuousOn (iteratedDeriv 2 s) (Set.Icc (e_β - 1) (e_β + 1)))
  let δ : Fin q → ℝ := fun r ↦
    (∑ m : Fin (q - 1), ladderShift q m * ω m) -
      ∑ k : Fin (q - 1), if k.val < r.val then ω k else 0
  have hδ_sum : ∑ r : Fin q, δ r = 0 := by
    have h0 : ∑ r : Fin q, (energyToAvgFreq q).symm (0, ω) r = 0 :=
      (div_eq_zero_iff.mp (energyToAvgFreq_symm_fst q (0, ω))).resolve_right
        (Nat.cast_ne_zero.mpr (NeZero.ne q))
    exact (Finset.sum_congr rfl fun r _ ↦ by simp [δ, energyToAvgFreq_symm_apply]).trans h0
  have hy_lim : Tendsto (fun N : ℝ ↦ y / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hδ_ev : ∀ᶠ N : ℝ in atTop, ∀ r : Fin q, |δ r / N| ≤ 1 / 2 :=
    eventually_all.mpr fun r ↦ by
      filter_upwards [(tendsto_const_nhds.div_atTop (tendsto_id : Tendsto id atTop atTop) :
          Tendsto (fun N : ℝ ↦ δ r / N) atTop (𝓝 0)).eventually
        (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
      rw [Real.dist_eq, sub_zero] at hN; exact hN.le
  have hbound_ev : ∀ᶠ N : ℝ in atTop,
      ‖∑ r : Fin q,
        N * s ((energyToAvgFreq q).symm (N * (e_β + y / Real.sqrt N), ω) r / N) -
        (q : ℝ) * (N * s (e_β + y / Real.sqrt N))‖ ≤
      M / (2 * N) * ∑ r : Fin q, (δ r) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hy_lim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)), hδ_ev]
      with N hN1 hy_half hδ_half
    have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    rw [Real.dist_eq, sub_zero] at hy_half
    let x_N : ℝ := e_β + y / Real.sqrt N
    have hx_mem : x_N ∈ Set.Icc (e_β - 1) (e_β + 1) := by
      rcases abs_lt.mp hy_half with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have harg : ∀ r : Fin q,
        (energyToAvgFreq q).symm (N * x_N, ω) r / N = x_N + δ r / N := fun r ↦ by
      rw [energyToAvgFreq_symm_apply]; dsimp only [δ]; field_simp [hN.ne']; ring
    have hlin : ∑ r : Fin q, N * (deriv s x_N * (δ r / N)) = 0 := by
      simp_rw [show ∀ r : Fin q, N * (deriv s x_N * (δ r / N)) = deriv s x_N * δ r from
        fun r ↦ by field_simp [hN.ne'], ← Finset.mul_sum, hδ_sum, mul_zero]
    have hrewrite :
        ∑ r : Fin q, N * s ((energyToAvgFreq q).symm (N * x_N, ω) r / N) -
          (q : ℝ) * (N * s x_N) =
        ∑ r : Fin q, N * (s (x_N + δ r / N) -
          (s x_N + deriv s x_N * ((x_N + δ r / N) - x_N))) := by
      simp_rw [harg, add_sub_cancel_left, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hlin, add_zero]
    rw [Real.norm_eq_abs, hrewrite, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have hr_mem : x_N + δ r / N ∈ Set.Icc (e_β - 1) (e_β + 1) := by
      rcases abs_lt.mp hy_half with ⟨h1, h2⟩
      rcases abs_le.mp (hδ_half r) with ⟨h3, h4⟩; exact ⟨by linarith, by linarith⟩
    have htay := TauCeti.abs_sub_taylorWithinEval_le (f := s) (n := 1) (M := M)
      (x₀ := x_N) (x := x_N + δ r / N) (fun _ _ ↦ hs.contDiffAt) fun z hz ↦ by
        simpa [Real.norm_eq_abs] using
          hM z (Set.uIcc_subset_Icc hx_mem hr_mem (Set.uIoo_subset_uIcc_self hz))
    simp only [taylorWithinEval_succ, taylor_within_zero_eval] at htay
    rw [abs_mul, abs_of_pos hN]
    refine (mul_le_mul_of_nonneg_left (by simpa [mul_comm] using htay) hN.le).trans_eq ?_
    field_simp [hN.ne']
  have hM_lim : Tendsto (fun N : ℝ ↦ M / (2 * N) * ∑ r : Fin q, (δ r) ^ 2) atTop (𝓝 0) := by
    simpa [div_div] using ((tendsto_const_nhds (x := M / 2)).div_atTop tendsto_id).mul_const
      (∑ r : Fin q, (δ r) ^ 2)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_lim
      (.of_forall fun _ ↦ norm_nonneg _) hbound_ev)

/-- **Continuum regularized loop cumulant limit**: as $N \to \infty$,
`continuumRegLoopCumulant q s F_q N β t` converges to
`onShellRegCumulant q (F_q e_β) (tDiff q t)`. -/
theorem tendsto_continuumRegLoopCumulant_eq_onShellRegCumulant {q : ℕ} [NeZero q]
    {s : ℝ → ℝ} {e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    {F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ} (hF_meas : Measurable (Function.uncurry F_q))
    (hF_cont : ∀ ω, ContinuousAt (fun x ↦ F_q x ω) e_β)
    {G : (Fin (q - 1) → ℝ) → ℝ} (hF_bound : ∀ x ω, ‖F_q x ω‖ ≤ G ω)
    (hG_int : Integrable G) (t : Fin q → ℝ) :
    Tendsto (fun N : ℝ ↦ continuumRegLoopCumulant q s F_q N β t)
      atTop (𝓝 (onShellRegCumulant q (F_q e_β) (tDiff q t))) := by
  let h : ℝ → ℝ → ℂ := fun N x ↦
    ∫ ω : Fin (q - 1) → ℝ,
      (Real.exp (∑ r : Fin q, N * s ((energyToAvgFreq q).symm (N * x, ω) r / N) -
        (q : ℝ) * (N * s x)) : ℂ) *
      F_q x ω * Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ))
  have hh_meas : ∀ᶠ N in atTop, Measurable (h N) := .of_forall fun N ↦
    (MeasureTheory.StronglyMeasurable.integral_prod_right
      (regLoop_fiber_sm hs hF_meas N t)).measurable
  have hconc_le : ∀ {N : ℝ}, 0 < N → ∀ x ω,
      ∑ r : Fin q, N * s ((energyToAvgFreq q).symm (N * x, ω) r / N) -
        (q : ℝ) * (N * s x) ≤ 0 := fun {N} hN x ω ↦ by
    have hs2 :=
      sum_entropy_sub_mul_nonpos (q := q) hs hconc hN ((energyToAvgFreq q).symm (N * x, ω))
    rwa [energyToAvgFreq_symm_fst q (N * x, ω), mul_div_cancel_left₀ _ hN.ne'] at hs2
  have hnorm_ω : ∀ {N : ℝ}, 0 < N → ∀ x ω,
      ‖(Real.exp (∑ r : Fin q, N * s ((energyToAvgFreq q).symm (N * x, ω) r / N) -
          (q : ℝ) * (N * s x)) : ℂ) *
        F_q x ω * Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ))‖ ≤ G ω :=
    fun {N} hN x ω ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc Real.exp _ * ‖F_q x ω‖
          ≤ 1 * G ω := mul_le_mul (Real.exp_le_one_iff.mpr (hconc_le hN x ω)) (hF_bound x ω)
            (norm_nonneg _) zero_le_one
        _ = G ω := one_mul _
  have hmeas_ω : ∀ N x, AEStronglyMeasurable (fun ω : Fin (q - 1) → ℝ ↦
      (Real.exp (∑ r : Fin q, N * s ((energyToAvgFreq q).symm (N * x, ω) r / N) -
        (q : ℝ) * (N * s x)) : ℂ) *
      F_q x ω * Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ))) volume :=
    fun N x ↦ ((regLoop_fiber_sm hs hF_meas N t).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hh_bdd : ∀ᶠ N in atTop, ∀ x, ‖h N x‖ ≤ ∫ ω : Fin (q - 1) → ℝ, G ω := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN1 x
    have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    exact (norm_integral_le_integral_norm _).trans (integral_mono
      (hG_int.mono' (hmeas_ω N x) (.of_forall (hnorm_ω hN x))).norm hG_int (hnorm_ω hN x))
  have hh_lim : ∀ y : ℝ, Tendsto (fun N : ℝ ↦ h N (e_β + y / Real.sqrt N)) atTop
      (𝓝 (onShellRegCumulant q (F_q e_β) (tDiff q t))) := fun y ↦ by
    rw [onShellRegCumulant_apply]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence G
      (eventually_ge_atTop (1 : ℝ) |>.mono fun N _ ↦ hmeas_ω N _)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun N hN1 ↦
        .of_forall (hnorm_ω (lt_of_lt_of_le zero_lt_one hN1) _)) hG_int ?_
    filter_upwards with ω
    have hx_lim : Tendsto (fun N : ℝ ↦ e_β + y / Real.sqrt N) atTop (𝓝 e_β) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
    have hexp_lim : Tendsto (fun N : ℝ ↦ (Real.exp (∑ r : Fin q,
        N * s ((energyToAvgFreq q).symm (N * (e_β + y / Real.sqrt N), ω) r / N) -
        (q : ℝ) * (N * s (e_β + y / Real.sqrt N))) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      rw [← Complex.ofReal_one, ← Real.exp_zero]
      exact (Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (tendsto_sum_entropy_sub_mul_rescaled hs e_β y ω))
    have hFc : Tendsto (fun N : ℝ ↦ F_q (e_β + y / Real.sqrt N) ω) atTop (𝓝 (F_q e_β ω)) :=
      (hF_cont ω).tendsto.comp hx_lim
    have hprod := (hexp_lim.mul hFc).mul_const
      (Complex.exp (Complex.I * ((∑ m, ω m * tDiff q t m : ℝ) : ℂ)))
    rwa [one_mul] at hprod
  refine tendsto_laplace_ratio hs hconc hbeta hs'' hh_meas hh_bdd hh_lim ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN1
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  rw [continuumRegLoopCumulant_eq_change_vars hs hconc hbeta hs'' hN hF_meas hF_bound hG_int t]
  congr 1; refine integral_congr_ae (.of_forall fun E_plus ↦ ?_)
  dsimp only [h]; rw [mul_div_cancel₀ E_plus hN.ne']

/-- **Continuum $q$-point ETH loop cumulant limit**: as $N \to \infty$,
`continuumEthLoopCumulant q s F_q N β t` converges to
`onShellThermalCumulant q (F_q e_β) β (tDiff q t)`. -/
theorem tendsto_continuumEthLoopCumulant_eq_onShellThermalCumulant {q : ℕ} [NeZero q]
    {s : ℝ → ℝ} {e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    {F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ} (hF_meas : Measurable (Function.uncurry F_q))
    (hF_cont : ∀ ω, ContinuousAt (fun x ↦ F_q x ω) e_β)
    {G : (Fin (q - 1) → ℝ) → ℝ}
    (hF_bound : ∀ x ω, ‖F_q x ω‖ * Real.exp (-β * ∑ m, ω m * ladderShift q m) ≤ G ω)
    (hG_int : Integrable G) (t : Fin q → ℝ) :
    Tendsto (fun N : ℝ ↦ continuumEthLoopCumulant q s F_q N β t)
      atTop (𝓝 (onShellThermalCumulant q (F_q e_β) β (tDiff q t))) := by
  obtain ⟨hF_reg_meas, hF_reg_bound⟩ := thermalSpectrum_meas_bound hF_meas hF_bound
  have hF_reg_cont : ∀ ω, ContinuousAt (fun x ↦ thermalSpectrum q (F_q x) β ω) e_β := fun ω ↦ by
    have heq : (fun x ↦ thermalSpectrum q (F_q x) β ω) = fun x ↦
        F_q x ω * (Real.exp (-β * ∑ m, ω m * ladderShift q m) : ℂ) := by
      ext x; rw [thermalSpectrum_apply]
    rw [heq]; exact (hF_cont ω).mul_const _
  have ht := tendsto_continuumRegLoopCumulant_eq_onShellRegCumulant hs hconc hbeta hs''
    hF_reg_meas hF_reg_cont hF_reg_bound hG_int t
  rw [← onShellThermalCumulant_eq_onShellRegCumulant] at ht
  exact ht.congr fun N ↦ (continuumEthLoopCumulant_eq_continuumRegLoopCumulant q s F_q N β t).symm

end ContinuumLoopLimits

/-! ### 2. Continuum $q = 4$ Cactus Factorization and Eq. (12) (`eq_mom4`) -/

section ContinuumFin4Cactus

/-- Continuum integral corresponding to the cactus pairing `fin4Pair02`. -/
noncomputable def continuumFin4Pair02 (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ)
    (N β : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  (1 / (laplacePartitionFunction s N β : ℂ)) *
    ∫ E : Fin 3 → ℝ,
      (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) + N * s (E 2 / N) -
        N * s (((E 0 + E 1) / 2) / N) - N * s (((E 0 + E 2) / 2) / N)) : ℂ) *
      Complex.exp (Complex.I *
        (((E 0 - E 1) * (t 0 - t 1) + (E 0 - E 2) * (t 2 - t 3) : ℝ) : ℂ)) *
      (F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) * F₂ (((E 0 + E 2) / 2) / N) (E 0 - E 2))

theorem continuumFin4Pair02_def (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ) :
    continuumFin4Pair02 s F₂ = fun N β t ↦
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin 3 → ℝ,
          (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) + N * s (E 2 / N) -
            N * s (((E 0 + E 1) / 2) / N) - N * s (((E 0 + E 2) / 2) / N)) : ℂ) *
          Complex.exp (Complex.I *
            (((E 0 - E 1) * (t 0 - t 1) + (E 0 - E 2) * (t 2 - t 3) : ℝ) : ℂ)) *
          (F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) * F₂ (((E 0 + E 2) / 2) / N) (E 0 - E 2)) := by
  ext N β t; rw [continuumFin4Pair02]

@[simp]
theorem continuumFin4Pair02_apply (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ) (N β : ℝ) (t : Fin 4 → ℝ) :
    continuumFin4Pair02 s F₂ N β t =
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin 3 → ℝ,
          (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) + N * s (E 2 / N) -
            N * s (((E 0 + E 1) / 2) / N) - N * s (((E 0 + E 2) / 2) / N)) : ℂ) *
          Complex.exp (Complex.I *
            (((E 0 - E 1) * (t 0 - t 1) + (E 0 - E 2) * (t 2 - t 3) : ℝ) : ℂ)) *
          (F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) * F₂ (((E 0 + E 2) / 2) / N) (E 0 - E 2)) := by
  rw [continuumFin4Pair02]

/-- Continuum integral corresponding to the cactus pairing `fin4Pair13`. -/
noncomputable def continuumFin4Pair13 (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ)
    (N β : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  (1 / (laplacePartitionFunction s N β : ℂ)) *
    ∫ E : Fin 3 → ℝ,
      (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) + N * s (E 2 / N) -
        N * s (((E 0 + E 1) / 2) / N) - N * s (((E 1 + E 2) / 2) / N)) : ℂ) *
      Complex.exp (Complex.I *
        (((E 0 - E 1) * (t 0 - t 3) + (E 1 - E 2) * (t 1 - t 2) : ℝ) : ℂ)) *
      (F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) * F₂ (((E 1 + E 2) / 2) / N) (E 1 - E 2))

theorem continuumFin4Pair13_def (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ) :
    continuumFin4Pair13 s F₂ = fun N β t ↦
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin 3 → ℝ,
          (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) + N * s (E 2 / N) -
            N * s (((E 0 + E 1) / 2) / N) - N * s (((E 1 + E 2) / 2) / N)) : ℂ) *
          Complex.exp (Complex.I *
            (((E 0 - E 1) * (t 0 - t 3) + (E 1 - E 2) * (t 1 - t 2) : ℝ) : ℂ)) *
          (F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) * F₂ (((E 1 + E 2) / 2) / N) (E 1 - E 2)) := by
  ext N β t; rw [continuumFin4Pair13]

@[simp]
theorem continuumFin4Pair13_apply (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ) (N β : ℝ) (t : Fin 4 → ℝ) :
    continuumFin4Pair13 s F₂ N β t =
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin 3 → ℝ,
          (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) + N * s (E 2 / N) -
            N * s (((E 0 + E 1) / 2) / N) - N * s (((E 1 + E 2) / 2) / N)) : ℂ) *
          Complex.exp (Complex.I *
            (((E 0 - E 1) * (t 0 - t 3) + (E 1 - E 2) * (t 1 - t 2) : ℝ) : ℂ)) *
          (F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) * F₂ (((E 1 + E 2) / 2) / N) (E 1 - E 2)) := by
  rw [continuumFin4Pair13]

/-- Continuum 4-point thermal correlator decomposition over the 4 surviving index-kernel
partitions (`⊥`, `fin4Pair02`, `fin4Pair13`, `fin4Cross0213`). -/
noncomputable def continuumFin4Correlator (s : ℝ → ℝ) (F₄ : ℝ → (Fin 3 → ℝ) → ℂ)
    (F₂ : ℝ → ℝ → ℂ) (N β : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  continuumEthLoopCumulant 4 s F₄ N β t + continuumFin4Pair02 s F₂ N β t +
    continuumFin4Pair13 s F₂ N β t + continuumCross0213 s F₂ N β t

theorem continuumFin4Correlator_def (s : ℝ → ℝ) (F₄ : ℝ → (Fin 3 → ℝ) → ℂ)
    (F₂ : ℝ → ℝ → ℂ) :
    continuumFin4Correlator s F₄ F₂ = fun N β t ↦
      continuumEthLoopCumulant 4 s F₄ N β t + continuumFin4Pair02 s F₂ N β t +
        continuumFin4Pair13 s F₂ N β t + continuumCross0213 s F₂ N β t := by
  ext N β t; rw [continuumFin4Correlator]

@[simp]
theorem continuumFin4Correlator_apply (s : ℝ → ℝ) (F₄ : ℝ → (Fin 3 → ℝ) → ℂ)
    (F₂ : ℝ → ℝ → ℂ) (N β : ℝ) (t : Fin 4 → ℝ) :
    continuumFin4Correlator s F₄ F₂ N β t =
      continuumEthLoopCumulant 4 s F₄ N β t + continuumFin4Pair02 s F₂ N β t +
        continuumFin4Pair13 s F₂ N β t + continuumCross0213 s F₂ N β t := by
  rw [continuumFin4Correlator]

private noncomputable def fin3SplitEquiv (k : Fin 3) : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))))

private lemma volume_preserving_fin3SplitEquiv (k : Fin 3) :
    MeasurePreserving (fin3SplitEquiv k) volume volume := by
  have h2b : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))
      volume volume := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (Fin 1 → ℝ),
      MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    exact (MeasurePreserving.id _).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))))
      volume volume := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (Fin 2 → ℝ),
      MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    exact (MeasurePreserving.id _).prod
      (h2b.comp (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0))
  exact h3.comp (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k)

private lemma integral_fin3_split0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) :
    ∫ E : Fin 3 → ℝ, f E = ∫ p : ℝ × ℝ × ℝ, f ![p.1, p.2.1, p.2.2] := by
  rw [← (volume_preserving_fin3SplitEquiv 0).symm.integral_comp'
    (f := (fin3SplitEquiv 0).symm) f]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only; congr 1; ext r; fin_cases r <;> rfl

private lemma integral_fin3_split1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) :
    ∫ E : Fin 3 → ℝ, f E = ∫ p : ℝ × ℝ × ℝ, f ![p.2.1, p.1, p.2.2] := by
  rw [← (volume_preserving_fin3SplitEquiv 1).symm.integral_comp'
    (f := (fin3SplitEquiv 1).symm) f]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only; congr 1; ext r; fin_cases r <;> rfl

private lemma integrable_affine_unit {E : Type*} [NormedAddCommGroup E]
    {σ : ℝ} (hσ : |σ| = 1) (x : ℝ) {g : ℝ → E} (hg : Integrable g) :
    Integrable (fun y : ℝ ↦ g (σ * (y - x))) := by
  rcases abs_eq zero_le_one |>.mp hσ with rfl | rfl
  · simpa [one_mul] using hg.comp_sub_right x
  · simpa [show ∀ y, (-1 : ℝ) * (y - x) = x - y from fun y ↦ by ring] using hg.comp_sub_left x

private lemma integral_affine_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : |σ| = 1) (x : ℝ) (g : ℝ → E) :
    ∫ y : ℝ, g (σ * (y - x)) = ∫ ω : ℝ, g ω := by
  rcases abs_eq zero_le_one |>.mp hσ with rfl | rfl
  · simp_rw [one_mul]; exact MeasureTheory.integral_sub_right_eq_self g x
  · simp_rw [show ∀ y, (-1 : ℝ) * (y - x) = x - y from fun y ↦ by ring]
    exact MeasureTheory.integral_sub_left_eq_self g volume x

private noncomputable def pairAux (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ)
    (σ c_β N x Δt ω : ℝ) : ℂ :=
  (Real.exp (c_β * ω + N * s (x + σ * ω / N) - N * s (x + σ * ω / (2 * N))) : ℂ) *
    Complex.exp (Complex.I * ((ω * Δt : ℝ) : ℂ)) * F₂ (x + σ * ω / (2 * N)) ω

private lemma pairAux_stronglyMeasurable {s : ℝ → ℝ} (hs : ContDiff ℝ 2 s)
    {F₂ : ℝ → ℝ → ℂ} (hF₂_meas : Measurable (Function.uncurry F₂)) (σ c_β N Δt : ℝ) :
    StronglyMeasurable (Function.uncurry fun x ω ↦ pairAux s F₂ σ c_β N x Δt ω) := by
  have hs_c : Continuous s := hs.continuous
  have hm1 : Continuous (fun p : ℝ × ℝ ↦
      (Real.exp (c_β * p.2 + N * s (p.1 + σ * p.2 / N) -
        N * s (p.1 + σ * p.2 / (2 * N))) : ℂ) *
      Complex.exp (Complex.I * ((p.2 * Δt : ℝ) : ℂ))) := by fun_prop
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ F₂ (p.1 + σ * p.2 / (2 * N)) p.2) :=
    hF₂_meas.comp ((continuous_fst.add ((continuous_const.mul continuous_snd).div_const
      (2 * N))).measurable.prodMk measurable_snd)
  dsimp only [Function.uncurry_def, pairAux]
  exact (hm1.measurable.mul hm2).stronglyMeasurable

private lemma pairAux_norm_le {s : ℝ → ℝ} {e_min e_max e_β σ c_β N : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (he_min : e_min ≤ e_β) (he_max : e_β ≤ e_max) (hσ : |σ| = 1) (hN : 0 < N)
    {F₂ : ℝ → ℝ → ℂ} (hF₂_supp : ∀ x ω, x ∉ Set.Icc e_min e_max → F₂ x ω = 0)
    {G : ℝ → ℝ} (hF₂_bound : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|c_β| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω)
    (x Δt ω : ℝ) :
    ‖pairAux s F₂ σ c_β N x Δt ω‖ ≤ G ω := by
  let z : ℝ := x + σ * ω / (2 * N)
  by_cases hz : z ∈ Set.Icc e_min e_max
  · have hanti := deriv_antitone_concave hs hconc
    have hder_z : |deriv s z| ≤ max |deriv s e_min| |deriv s e_max| := abs_le.mpr
      ⟨by linarith [hanti hz.2, neg_le_abs (deriv s e_max),
          le_max_right |deriv s e_min| |deriv s e_max|],
       by linarith [hanti hz.1, le_abs_self (deriv s e_min),
          le_max_left |deriv s e_min| |deriv s e_max|]⟩
    have htang := concave_tangent_bound hs hconc z (x + σ * ω / N)
    rw [show (x + σ * ω / N) - z = σ * ω / (2 * N) by dsimp only [z]; ring] at htang
    have hN_tang : N * s (x + σ * ω / N) - N * s z ≤ deriv s z * (σ * ω / 2) := by
      have hm := mul_le_mul_of_nonneg_left htang hN.le
      rw [mul_add, mul_left_comm N,
        show N * (σ * ω / (2 * N)) = σ * ω / 2 by field_simp [hN.ne']] at hm
      linarith
    have h2 : deriv s z * (σ * ω / 2) ≤ (max |deriv s e_min| |deriv s e_max| / 2) * |ω| := by
      have h3 := le_abs_self (deriv s z * (σ * ω / 2))
      rw [abs_mul, abs_div, abs_mul, hσ, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
      exact (h3.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hder_z (by norm_num)) (abs_nonneg ω))
    have h3 : c_β * ω ≤ |c_β| * |ω| := by simpa [abs_mul] using le_abs_self (c_β * ω)
    have h4 : c_β * ω + N * s (x + σ * ω / N) - N * s z ≤
        (|c_β| + max |deriv s e_min| |deriv s e_max| / 2) * |ω| := by
      calc c_β * ω + N * s (x + σ * ω / N) - N * s z
          = c_β * ω + (N * s (x + σ * ω / N) - N * s z) := by ring
        _ ≤ |c_β| * |ω| + (max |deriv s e_min| |deriv s e_max| / 2) * |ω| :=
            add_le_add h3 (hN_tang.trans h2)
        _ = (|c_β| + max |deriv s e_min| |deriv s e_max| / 2) * |ω| := by ring
    dsimp only [pairAux]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h4)
      (norm_nonneg _)).trans ?_
    rw [mul_comm]; exact hF₂_bound z hz ω
  · dsimp only [pairAux]; rw [hF₂_supp z ω hz, mul_zero, norm_zero]
    exact (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hF₂_bound e_β ⟨he_min, he_max⟩ ω)

private lemma pairAux_integrable {s : ℝ → ℝ} {e_min e_max e_β σ c_β N : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (he_min : e_min ≤ e_β) (he_max : e_β ≤ e_max) (hσ : |σ| = 1) (hN : 0 < N)
    {F₂ : ℝ → ℝ → ℂ} (hF₂_meas : Measurable (Function.uncurry F₂))
    (hF₂_supp : ∀ x ω, x ∉ Set.Icc e_min e_max → F₂ x ω = 0)
    {G : ℝ → ℝ} (hF₂_bound : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|c_β| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω)
    (hG_int : Integrable G) (x Δt : ℝ) :
    Integrable (fun ω ↦ pairAux s F₂ σ c_β N x Δt ω) :=
  hG_int.mono' ((pairAux_stronglyMeasurable hs hF₂_meas σ c_β N Δt).comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (.of_forall fun ω ↦ pairAux_norm_le hs hconc he_min he_max hσ hN hF₂_supp hF₂_bound x Δt ω)

private lemma tendsto_pairAux_pointwise {s : ℝ → ℝ} {F₂ : ℝ → ℝ → ℂ} {e_β β σ c_β : ℝ}
    (hs : ContDiff ℝ 2 s) (hbeta : deriv s e_β = β) (hσ : |σ| = 1)
    (hc_β : c_β + σ * β / 2 = -β / 2)
    (hF₂_cont : ∀ ω, ContinuousAt (fun x ↦ F₂ x ω) e_β) (y Δt ω : ℝ) :
    Tendsto (fun N : ℝ ↦ pairAux s F₂ σ c_β N (e_β + y / Real.sqrt N) Δt ω) atTop
      (𝓝 ((Real.exp (-β * ω / 2) : ℂ) * Complex.exp (Complex.I * ((ω * Δt : ℝ) : ℂ)) *
        F₂ e_β ω)) := by
  have hs1 : ContDiff ℝ 1 (deriv s) := (contDiff_succ_iff_deriv.mp hs).2.2
  have hdiff_s := hs.differentiable (by decide)
  have hx_lim : Tendsto (fun N : ℝ ↦ e_β + y / Real.sqrt N) atTop (𝓝 e_β) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
  have ha_lim : Tendsto (fun N : ℝ ↦ e_β + y / Real.sqrt N + σ * ω / N) atTop (𝓝 e_β) := by
    simpa using hx_lim.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hb_lim :
      Tendsto (fun N : ℝ ↦ e_β + y / Real.sqrt N + σ * ω / (2 * N)) atTop (𝓝 e_β) := by
    simpa using hx_lim.add
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num)))
  have hexp_lim : Tendsto (fun N : ℝ ↦
      c_β * ω + N * s (e_β + y / Real.sqrt N + σ * ω / N) -
        N * s (e_β + y / Real.sqrt N + σ * ω / (2 * N))) atTop (𝓝 (-β * ω / 2)) := by
    by_cases hω : ω = 0
    · subst hω; exact tendsto_const_nhds.congr' (.of_forall fun _ ↦ by simp)
    · have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hσ; norm_num at hσ
      rw [Metric.tendsto_atTop]; intro ε hε
      let δ₀ : ℝ := ε / (|ω| / 2 + 1)
      obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp
        (hs1.continuous.continuousAt (x := e_β)) δ₀ (div_pos hε (by positivity))
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp ha_lim η hη
      obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hb_lim η hη
      refine ⟨max 1 (max M₁ M₂), fun N hN ↦ ?_⟩
      have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN)
      let a := e_β + y / Real.sqrt N + σ * ω / N
      let b := e_β + y / Real.sqrt N + σ * ω / (2 * N)
      have hab : b ≠ a := fun h ↦ mul_ne_zero hσ_ne hω <| (div_eq_zero_iff.mp <| by
        have h2 : a - b = σ * ω / (2 * N) := by dsimp only [a, b]; ring
        rw [← h2, h, sub_self]).resolve_right (by positivity)
      have hslope : ∃ ξ, min a b ≤ ξ ∧ ξ ≤ max a b ∧
          deriv s ξ * (σ * ω / 2) = N * s a - N * s b := by
        rcases lt_or_gt_of_ne hab with hba | hab'
        · obtain ⟨ξ, hξ, hs_eq⟩ := exists_deriv_eq_slope s hba
            hs.continuous.continuousOn hdiff_s.differentiableOn
          have h1 := ((div_eq_iff (sub_ne_zero.mpr hba.ne')).mp hs_eq.symm).symm
          rw [show a - b = σ * ω / (2 * N) by dsimp only [a, b]; ring] at h1
          have h2 := congrArg (N * ·) h1
          rw [mul_left_comm, mul_sub,
            show N * (σ * ω / (2 * N)) = σ * ω / 2 by field_simp [hNpos.ne']] at h2
          exact ⟨ξ, (min_le_right _ _).trans hξ.1.le, hξ.2.le.trans (le_max_left _ _), h2⟩
        · obtain ⟨ξ, hξ, hs_eq⟩ := exists_deriv_eq_slope s hab'
            hs.continuous.continuousOn hdiff_s.differentiableOn
          have h1 := ((div_eq_iff (sub_ne_zero.mpr hab'.ne')).mp hs_eq.symm).symm
          rw [show b - a = -(σ * ω / (2 * N)) by dsimp only [a, b]; ring] at h1
          have h2 := congrArg (N * ·) h1
          rw [mul_left_comm, mul_neg, mul_sub,
            show N * (σ * ω / (2 * N)) = σ * ω / 2 by field_simp [hNpos.ne']] at h2
          exact ⟨ξ, (min_le_left _ _).trans hξ.1.le, hξ.2.le.trans (le_max_right _ _),
            by linarith⟩
      obtain ⟨ξ, hξ1, hξ2, hder_eq⟩ := hslope
      have hMa : |a - e_β| < η := by
        simpa [Real.dist_eq, a] using
          hM₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
      have hMb : |b - e_β| < η := by
        simpa [Real.dist_eq, b] using
          hM₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
      have hξ_dist : dist ξ e_β < η := by
        rcases abs_lt.mp hMa with ⟨ha1, ha2⟩; rcases abs_lt.mp hMb with ⟨hb1, hb2⟩
        rw [Real.dist_eq]
        rcases min_le_iff.mp hξ1 with hlo | hlo <;> rcases le_max_iff.mp hξ2 with hhi | hhi <;>
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hder_diff : |deriv s ξ - β| < δ₀ := by simpa [Real.dist_eq, hbeta] using hball hξ_dist
      have hdiff_eq : (c_β * ω + N * s a - N * s b) - (-β * ω / 2) =
          (deriv s ξ - β) * (σ * ω / 2) := by
        have h2 : -β * ω / 2 = (c_β + σ * β / 2) * ω := by rw [hc_β]; ring
        rw [add_sub_assoc, ← hder_eq, h2]; ring
      rw [Real.dist_eq, hdiff_eq, abs_mul, abs_div, abs_mul, hσ, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |deriv s ξ - β| * (|ω| / 2)
          ≤ |deriv s ξ - β| * (|ω| / 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < δ₀ * (|ω| / 2 + 1) := mul_lt_mul_of_pos_right hder_diff (by positivity)
        _ = ε := by dsimp only [δ₀]; field_simp [(by positivity : |ω| / 2 + 1 ≠ 0)]
  have h1 := (Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp hexp_lim)
  exact ((h1.mul_const _).mul ((hF₂_cont ω).tendsto.comp hb_lim)).congr
    fun N ↦ by dsimp only [Function.comp_apply, pairAux]

private lemma onShellThermalCumulant_two_eq_integral (F₂_eb : ℝ → ℂ) (β Δt : ℝ) :
    onShellThermalCumulant 2 (fun ω ↦ F₂_eb (ω 0)) β (fun _ ↦ Δt) =
      ∫ ω : ℝ, (Real.exp (-β * ω / 2) : ℂ) *
        Complex.exp (Complex.I * ((ω * Δt : ℝ) : ℂ)) * F₂_eb ω := by
  rw [onShellThermalCumulant_apply,
    ← (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
      (g := fun ω : ℝ ↦ (Real.exp (-β * ω / 2) : ℂ) *
        Complex.exp (Complex.I * ((ω * Δt : ℝ) : ℂ)) * F₂_eb ω)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hsum1 : ∑ m : Fin (2 - 1), ω m * Δt = ω 0 * Δt :=
    Fin.sum_univ_one (f := fun m ↦ ω m * Δt)
  have hsum2 : ∑ m : Fin (2 - 1), ω m * ladderShift 2 m = ω 0 * (1 / 2) := by
    rw [Fin.sum_univ_one (f := fun m ↦ ω m * ladderShift 2 m), ladderShift_two]
  dsimp only [Function.comp_apply]
  simp only [MeasurableEquiv.funUnique_apply, show ω default = ω 0 from rfl, hsum1, hsum2]
  rw [show ((β * (ω 0 * (1 / 2)) : ℝ) : ℂ) = ((β * ω 0 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg,
    show -((β * ω 0 / 2 : ℝ) : ℂ) = ((-β * ω 0 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  ring

private lemma tendsto_pairAux_prod_laplace {s : ℝ → ℝ} {e_min e_max e_β β σ₁ c₁ σ₂ c₂ : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    (he_min : e_min ≤ e_β) (he_max : e_β ≤ e_max)
    (hσ₁ : |σ₁| = 1) (hc₁ : c₁ + σ₁ * β / 2 = -β / 2)
    (hσ₂ : |σ₂| = 1) (hc₂ : c₂ + σ₂ * β / 2 = -β / 2)
    {F₂ : ℝ → ℝ → ℂ} (hF₂_meas : Measurable (Function.uncurry F₂))
    (hF₂_cont : ∀ ω, ContinuousAt (fun x ↦ F₂ x ω) e_β)
    (hF₂_supp : ∀ x ω, x ∉ Set.Icc e_min e_max → F₂ x ω = 0)
    {G : ℝ → ℝ}
    (hF₂_b1 : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|c₁| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω)
    (hF₂_b2 : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|c₂| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω)
    (hG_int : Integrable G) (Δt₁ Δt₂ : ℝ) {F : ℝ → ℂ}
    (hF_eq : ∀ {N : ℝ}, 0 < N → F N = (1 / (laplacePartitionFunction s N β : ℂ)) *
      ∫ p : ℝ × ℝ × ℝ, (Real.exp (-β * p.1 + N * s (p.1 / N)) : ℂ) *
        (pairAux s F₂ σ₁ c₁ N (p.1 / N) Δt₁ (σ₁ * (p.2.1 - p.1)) *
          pairAux s F₂ σ₂ c₂ N (p.1 / N) Δt₂ (σ₂ * (p.2.2 - p.1)))) :
    Tendsto F atTop
      (𝓝 (onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ Δt₁) *
        onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ Δt₂))) := by
  let I₁ : ℝ → ℝ → ℂ := fun N x ↦ ∫ ω : ℝ, pairAux s F₂ σ₁ c₁ N x Δt₁ ω
  let I₂ : ℝ → ℝ → ℂ := fun N x ↦ ∫ ω : ℝ, pairAux s F₂ σ₂ c₂ N x Δt₂ ω
  have hI_lim : ∀ {σ c : ℝ} (hσ : |σ| = 1) (hc : c + σ * β / 2 = -β / 2)
      (hb : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
        ‖F₂ x ω‖ * Real.exp ((|c| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω)
      (y Δt : ℝ),
      Tendsto (fun N : ℝ ↦ ∫ ω : ℝ, pairAux s F₂ σ c N (e_β + y / Real.sqrt N) Δt ω) atTop
        (𝓝 (onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ Δt))) :=
    fun {σ c} hσ hc hb y Δt ↦ by
      rw [onShellThermalCumulant_two_eq_integral]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence G
        (eventually_ge_atTop (1 : ℝ) |>.mono fun N _ ↦
          ((pairAux_stronglyMeasurable hs hF₂_meas σ c N Δt).comp_measurable
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (eventually_ge_atTop (1 : ℝ) |>.mono fun N hN1 ↦ .of_forall fun ω ↦
          pairAux_norm_le hs hconc he_min he_max hσ (lt_of_lt_of_le zero_lt_one hN1)
            hF₂_supp hb (e_β + y / Real.sqrt N) Δt ω)
        hG_int (.of_forall fun ω ↦ tendsto_pairAux_pointwise hs hbeta hσ hc hF₂_cont y Δt ω)
  have hh_meas : ∀ᶠ N in atTop, Measurable (fun x ↦ I₁ N x * I₂ N x) := .of_forall fun N ↦
    (MeasureTheory.StronglyMeasurable.integral_prod_right
      (pairAux_stronglyMeasurable hs hF₂_meas σ₁ c₁ N Δt₁)).measurable.mul
    (MeasureTheory.StronglyMeasurable.integral_prod_right
      (pairAux_stronglyMeasurable hs hF₂_meas σ₂ c₂ N Δt₂)).measurable
  have hIb : ∀ {σ c : ℝ}, |σ| = 1 → (∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|c| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω) →
      ∀ {N : ℝ}, 0 < N → ∀ x Δt : ℝ, ‖∫ ω : ℝ, pairAux s F₂ σ c N x Δt ω‖ ≤ ∫ ω : ℝ, G ω :=
    fun {σ c} hσ hb {N} hN x Δt ↦ (norm_integral_le_integral_norm _).trans (integral_mono
      (pairAux_integrable hs hconc he_min he_max hσ hN hF₂_meas hF₂_supp hb hG_int x Δt).norm
      hG_int (pairAux_norm_le hs hconc he_min he_max hσ hN hF₂_supp hb x Δt))
  have hh_bdd : ∀ᶠ N in atTop, ∀ x, ‖I₁ N x * I₂ N x‖ ≤ (∫ ω : ℝ, G ω) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN1 x
    have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    rw [norm_mul, sq]
    exact mul_le_mul (hIb hσ₁ hF₂_b1 hN x Δt₁) (hIb hσ₂ hF₂_b2 hN x Δt₂)
      (norm_nonneg _) ((norm_nonneg _).trans (hIb hσ₁ hF₂_b1 hN x Δt₁))
  refine tendsto_laplace_ratio hs hconc hbeta hs'' hh_meas hh_bdd
    (fun y ↦ (hI_lim hσ₁ hc₁ hF₂_b1 y Δt₁).mul (hI_lim hσ₂ hc₂ hF₂_b2 y Δt₂)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN1
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  rw [hF_eq hN, one_div]; congr 1
  let f : ℝ × ℝ × ℝ → ℂ := fun p ↦
    (Real.exp (-β * p.1 + N * s (p.1 / N)) : ℂ) *
      (pairAux s F₂ σ₁ c₁ N (p.1 / N) Δt₁ (σ₁ * (p.2.1 - p.1)) *
        pairAux s F₂ σ₂ c₂ N (p.1 / N) Δt₂ (σ₂ * (p.2.2 - p.1)))
  have hf_sm : StronglyMeasurable f := by
    have hs_c : Continuous s := hs.continuous
    exact (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦
        (Real.exp (-β * p.1 + N * s (p.1 / N)) : ℂ)).stronglyMeasurable.mul
      (((pairAux_stronglyMeasurable hs hF₂_meas σ₁ c₁ N Δt₁).comp_measurable
        (by fun_prop : Measurable (fun p : ℝ × ℝ × ℝ ↦ (p.1 / N, σ₁ * (p.2.1 - p.1))))).mul
       ((pairAux_stronglyMeasurable hs hF₂_meas σ₂ c₂ N Δt₂).comp_measurable
        (by fun_prop : Measurable (fun p : ℝ × ℝ × ℝ ↦ (p.1 / N, σ₂ * (p.2.2 - p.1))))))
  have hv3 := MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ)
  have hv2 := MeasureTheory.Measure.volume_eq_prod ℝ ℝ
  have hf_int : Integrable f := by
    rw [hv3, MeasureTheory.integrable_prod_iff (hv3 ▸ hf_sm.aestronglyMeasurable)]
    have h_inner : ∀ x : ℝ, Integrable (fun q : ℝ × ℝ ↦ f (x, q)) := fun x ↦ by
      have ha := integrable_affine_unit hσ₁ x
        (pairAux_integrable hs hconc he_min he_max hσ₁ hN hF₂_meas hF₂_supp hF₂_b1 hG_int
          (x / N) Δt₁)
      have hb := integrable_affine_unit hσ₂ x
        (pairAux_integrable hs hconc he_min he_max hσ₂ hN hF₂_meas hF₂_supp hF₂_b2 hG_int
          (x / N) Δt₂)
      change Integrable (fun q : ℝ × ℝ ↦ (Real.exp (-β * x + N * s (x / N)) : ℂ) *
        (pairAux s F₂ σ₁ c₁ N (x / N) Δt₁ (σ₁ * (q.1 - x)) *
          pairAux s F₂ σ₂ c₂ N (x / N) Δt₂ (σ₂ * (q.2 - x)))) volume
      rw [hv2]; exact (ha.mul_prod hb).const_mul _
    refine ⟨.of_forall h_inner, ((integrable_laplace_weight hs hconc hbeta hs'' hN).mul_const
      ((∫ ω : ℝ, G ω) ^ 2)).mono' hf_sm.norm.integral_prod_right.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hGb : Integrable (fun q : ℝ × ℝ ↦
        Real.exp (-β * x + N * s (x / N)) * (G (σ₁ * (q.1 - x)) * G (σ₂ * (q.2 - x)))) := by
      rw [hv2]; exact ((integrable_affine_unit hσ₁ x hG_int).mul_prod
        (integrable_affine_unit hσ₂ x hG_int)).const_mul _
    refine (integral_mono (h_inner x).norm hGb fun q ↦ ?_).trans_eq ?_
    · have h1 := pairAux_norm_le hs hconc he_min he_max hσ₁ hN hF₂_supp hF₂_b1
        (x / N) Δt₁ (σ₁ * (q.1 - x))
      have h2 := pairAux_norm_le hs hconc he_min he_max hσ₂ hN hF₂_supp hF₂_b2
        (x / N) Δt₂ (σ₂ * (q.2 - x))
      dsimp only [f]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) (Real.exp_pos _).le
    · rw [integral_const_mul, hv2, MeasureTheory.integral_prod_mul (fun y₁ ↦ G (σ₁ * (y₁ - x)))
        (fun y₂ ↦ G (σ₂ * (y₂ - x))), integral_affine_unit hσ₁ x G,
        integral_affine_unit hσ₂ x G, sq]
  change ∫ p, f p = _
  rw [hv3, MeasureTheory.integral_prod _ (hv3 ▸ hf_int)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [f, I₁, I₂]
  rw [integral_const_mul, hv2, MeasureTheory.integral_prod_mul
    (fun y₁ ↦ pairAux s F₂ σ₁ c₁ N (x / N) Δt₁ (σ₁ * (y₁ - x)))
    (fun y₂ ↦ pairAux s F₂ σ₂ c₂ N (x / N) Δt₂ (σ₂ * (y₂ - x))),
    integral_affine_unit hσ₁ x _, integral_affine_unit hσ₂ x _]

/-- **Continuum `fin4Pair02` cactus factorization limit**: under a concave $C^2$ entropy $s$
and $F_2(\cdot, \omega)$ supported on $[e_{\min}, e_{\max}]$ with integrable envelope against
$\exp(\frac{1}{2}\max(|s'(e_{\min})|, |s'(e_{\max})|) |\omega|)$, `continuumFin4Pair02`
converges to `k_2^β(t_0 - t_1) k_2^β(t_2 - t_3)`. -/
theorem tendsto_continuumFin4Pair02 {s : ℝ → ℝ} {e_min e_max e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    (he_min : e_min ≤ e_β) (he_max : e_β ≤ e_max)
    {F₂ : ℝ → ℝ → ℂ} (hF₂_meas : Measurable (Function.uncurry F₂))
    (hF₂_cont : ∀ ω, ContinuousAt (fun x ↦ F₂ x ω) e_β)
    (hF₂_supp : ∀ x ω, x ∉ Set.Icc e_min e_max → F₂ x ω = 0)
    {G : ℝ → ℝ} (hF₂_bound : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω)
    (hG_int : Integrable G) (t : Fin 4 → ℝ) :
    Tendsto (fun N : ℝ ↦ continuumFin4Pair02 s F₂ N β t) atTop
      (𝓝 (onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t 0 - t 1) *
        onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t 2 - t 3))) := by
  have hb0 : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|(0 : ℝ)| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω := by
    simpa [abs_zero, zero_add] using hF₂_bound
  refine tendsto_pairAux_prod_laplace hs hconc hbeta hs'' he_min he_max
    (by norm_num : |(-1 : ℝ)| = 1) (by ring) (by norm_num : |(-1 : ℝ)| = 1) (by ring)
    hF₂_meas hF₂_cont hF₂_supp hb0 hb0 hG_int (t 0 - t 1) (t 2 - t 3) ?_
  intro N hN
  rw [continuumFin4Pair02_apply, integral_fin3_split0]
  congr 1; refine integral_congr_ae (.of_forall fun ⟨E₀, E₁, E₂⟩ ↦ ?_)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, pairAux]
  have h1 (x y : ℝ) : x / N + (-1) * ((-1) * (y - x)) / N = y / N := by field_simp [hN.ne']; ring
  have h2 (x y : ℝ) : x / N + (-1) * ((-1) * (y - x)) / (2 * N) = ((x + y) / 2) / N := by
    field_simp [hN.ne']; ring
  have hs1 : (-1 : ℝ) * (E₁ - E₀) = E₀ - E₁ := by ring
  have hs2 : (-1 : ℝ) * (E₂ - E₀) = E₀ - E₂ := by ring
  rw [h1 E₀ E₁, h2 E₀ E₁, h1 E₀ E₂, h2 E₀ E₂, hs1, hs2]; simp only [zero_mul, zero_add]
  rw [show -β * E₀ + N * s (E₀ / N) + N * s (E₁ / N) + N * s (E₂ / N) -
      N * s (((E₀ + E₁) / 2) / N) - N * s (((E₀ + E₂) / 2) / N) =
      (-β * E₀ + N * s (E₀ / N)) + (N * s (E₁ / N) - N * s (((E₀ + E₁) / 2) / N)) +
        (N * s (E₂ / N) - N * s (((E₀ + E₂) / 2) / N)) by ring,
    Real.exp_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_mul,
    show Complex.exp (Complex.I * (((E₀ - E₁) * (t 0 - t 1) +
        (E₀ - E₂) * (t 2 - t 3) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((E₀ - E₁) * (t 0 - t 1) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((E₀ - E₂) * (t 2 - t 3) : ℝ) : ℂ)) from by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

/-- **Continuum `fin4Pair13` cactus factorization limit**: under a concave $C^2$ entropy $s$
and $F_2(\cdot, \omega)$ supported on $[e_{\min}, e_{\max}]$ with integrable envelope against
$\exp((|\beta| + \frac{1}{2}\max(|s'(e_{\min})|, |s'(e_{\max})|)) |\omega|)$,
`continuumFin4Pair13` converges to `k_2^β(t_0 - t_3) k_2^β(t_1 - t_2)`. -/
theorem tendsto_continuumFin4Pair13 {s : ℝ → ℝ} {e_min e_max e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    (he_min : e_min ≤ e_β) (he_max : e_β ≤ e_max)
    {F₂ : ℝ → ℝ → ℂ} (hF₂_meas : Measurable (Function.uncurry F₂))
    (hF₂_cont : ∀ ω, ContinuousAt (fun x ↦ F₂ x ω) e_β)
    (hF₂_supp : ∀ x ω, x ∉ Set.Icc e_min e_max → F₂ x ω = 0)
    {G : ℝ → ℝ} (hF₂_bound : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|β| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω)
    (hG_int : Integrable G) (t : Fin 4 → ℝ) :
    Tendsto (fun N : ℝ ↦ continuumFin4Pair13 s F₂ N β t) atTop
      (𝓝 (onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t 0 - t 3) *
        onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t 1 - t 2))) := by
  have hbL : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|-β| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω := by
    simpa [abs_neg] using hF₂_bound
  have hbR : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|(0 : ℝ)| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G ω :=
    fun x hx ω ↦ le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      rw [abs_zero, zero_add]; nlinarith [abs_nonneg β, abs_nonneg ω])) (norm_nonneg _))
      (hF₂_bound x hx ω)
  refine tendsto_pairAux_prod_laplace hs hconc hbeta hs'' he_min he_max
    (by norm_num : |(1 : ℝ)| = 1) (by ring) (by norm_num : |(-1 : ℝ)| = 1) (by ring)
    hF₂_meas hF₂_cont hF₂_supp hbL hbR hG_int (t 0 - t 3) (t 1 - t 2) ?_
  intro N hN
  rw [continuumFin4Pair13_apply, integral_fin3_split1]
  congr 1; refine integral_congr_ae (.of_forall fun ⟨E₁, E₀, E₂⟩ ↦ ?_)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, pairAux]
  have h1 : E₁ / N + 1 * (1 * (E₀ - E₁)) / N = E₀ / N := by field_simp [hN.ne']; ring
  have h2 : E₁ / N + 1 * (1 * (E₀ - E₁)) / (2 * N) = ((E₀ + E₁) / 2) / N := by
    field_simp [hN.ne']; ring
  have h3 : E₁ / N + (-1) * ((-1) * (E₂ - E₁)) / N = E₂ / N := by field_simp [hN.ne']; ring
  have h4 : E₁ / N + (-1) * ((-1) * (E₂ - E₁)) / (2 * N) = ((E₁ + E₂) / 2) / N := by
    field_simp [hN.ne']; ring
  have hs1 : (1 : ℝ) * (E₀ - E₁) = E₀ - E₁ := by ring
  have hs2 : (-1 : ℝ) * (E₂ - E₁) = E₁ - E₂ := by ring
  rw [h1, h2, h3, h4, hs1, hs2]; simp only [zero_mul, zero_add]
  rw [show -β * E₀ + N * s (E₀ / N) + N * s (E₁ / N) + N * s (E₂ / N) -
      N * s (((E₀ + E₁) / 2) / N) - N * s (((E₁ + E₂) / 2) / N) =
      (-β * E₁ + N * s (E₁ / N)) +
        (-β * (E₀ - E₁) + N * s (E₀ / N) - N * s (((E₀ + E₁) / 2) / N)) +
        (N * s (E₂ / N) - N * s (((E₁ + E₂) / 2) / N)) by ring,
    Real.exp_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_mul,
    show Complex.exp (Complex.I * (((E₀ - E₁) * (t 0 - t 3) +
        (E₁ - E₂) * (t 1 - t 2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((E₀ - E₁) * (t 0 - t 3) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((E₁ - E₂) * (t 1 - t 2) : ℝ) : ℂ)) from by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

/-- **Continuum $q = 4$ thermal moment–cumulant formula**: combining
`continuumEthLoopCumulant 4`, `continuumFin4Pair02`, `continuumFin4Pair13`, and the
exponentially suppressed `continuumCross0213` at `t = ![t₁, t₂, t₃, 0]`,
`continuumFin4Correlator s F₄ F₂ N β ![t₁, t₂, t₃, 0]` converges to
`k_4^β(t₁, t₂, t₃) + k_2^β(t₁ - t₂) k_2^β(t₃) + k_2^β(t₁) k_2^β(t₂ - t₃)`. -/
theorem tendsto_continuumFin4Correlator_eq_mom4 {s : ℝ → ℝ} {e_min e_max e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    (he_min : e_min < e_β) (he_max : e_β < e_max)
    (hs_min : 0 ≤ s e_min) (hs_max : 0 ≤ s e_max)
    {F₄ : ℝ → (Fin 3 → ℝ) → ℂ} (hF₄_meas : Measurable (Function.uncurry F₄))
    (hF₄_cont : ∀ ω, ContinuousAt (fun x ↦ F₄ x ω) e_β)
    {G₄ : (Fin 3 → ℝ) → ℝ}
    (hF₄_bound : ∀ x ω, ‖F₄ x ω‖ * Real.exp (-β * ∑ m, ω m * ladderShift 4 m) ≤ G₄ ω)
    (hG₄_int : Integrable G₄)
    {F₂ : ℝ → ℝ → ℂ} (hF₂_meas : Measurable (Function.uncurry F₂))
    (hF₂_cont : ∀ ω, ContinuousAt (fun x ↦ F₂ x ω) e_β)
    (hF₂_supp : ∀ x ω, x ∉ Set.Icc e_min e_max → F₂ x ω = 0)
    {G₂ G_cross : ℝ → ℝ}
    (hF₂_bound : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((|β| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G₂ ω)
    (hG₂_int : Integrable G₂)
    (hF₂_cross : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ ^ 2 * Real.exp (-β * ω / 2) ≤ G_cross ω)
    (hG_cross_int : Integrable G_cross) (t₁ t₂ t₃ : ℝ) :
    Tendsto (fun N : ℝ ↦ continuumFin4Correlator s F₄ F₂ N β ![t₁, t₂, t₃, 0]) atTop
      (𝓝 (onShellThermalCumulant 4 (F₄ e_β) β ![t₁, t₂, t₃] +
        onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t₁ - t₂) *
          onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t₃) +
        onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t₁) *
          onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t₂ - t₃))) := by
  let t : Fin 4 → ℝ := ![t₁, t₂, t₃, 0]
  have htDiff4 : tDiff 4 t = ![t₁, t₂, t₃] := by
    ext m; fin_cases m <;> simp [t, tDiff_apply]
  have hk4 := tendsto_continuumEthLoopCumulant_eq_onShellThermalCumulant
    hs hconc hbeta hs'' hF₄_meas hF₄_cont hF₄_bound hG₄_int t
  rw [htDiff4] at hk4
  have hF₂_b0 : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ * Real.exp ((max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G₂ ω :=
    fun x hx ω ↦ le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [abs_nonneg β, abs_nonneg ω])) (norm_nonneg _)) (hF₂_bound x hx ω)
  have h02 := tendsto_continuumFin4Pair02 hs hconc hbeta hs'' he_min.le he_max.le
    hF₂_meas hF₂_cont hF₂_supp hF₂_b0 hG₂_int t
  have h13 := tendsto_continuumFin4Pair13 hs hconc hbeta hs'' he_min.le he_max.le
    hF₂_meas hF₂_cont hF₂_supp hF₂_bound hG₂_int t
  have hcross := (tendsto_continuumNonCactusCross hs hconc hbeta hs'' he_min he_max
    hs_min hs_max hF₂_meas hF₂_supp hF₂_cross hG_cross_int t).2
  have hsum := ((hk4.add h02).add h13).add hcross
  rwa [show t 0 - t 1 = t₁ - t₂ from rfl, show t 2 - t 3 = t₃ by simp [t],
    show t 0 - t 3 = t₁ by simp [t], show t 1 - t 2 = t₂ - t₃ from rfl, add_zero] at hsum

end ContinuumFin4Cactus

/-! ### 3. Joint Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessEntropy (x : ℝ) : ℝ := 1 - x ^ 2
private noncomputable def witnessF₂ (x ω : ℝ) : ℂ :=
  if x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then Complex.exp (-((ω ^ 2 : ℝ) : ℂ)) else 0
private noncomputable def witnessFq (q : ℕ) (x : ℝ) (ω : Fin (q - 1) → ℝ) : ℂ :=
  if x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then
    Complex.exp (-((∑ m : Fin (q - 1), (ω m) ^ 2 : ℝ) : ℂ))
  else 0
private noncomputable def witnessG₂ (ω : ℝ) : ℝ := Real.exp (-ω ^ 2 + |ω|)
private noncomputable def witnessGcross (ω : ℝ) : ℝ := Real.exp (-ω ^ 2 + 1 / 64)
private noncomputable def witnessGq (q : ℕ) (β : ℝ) (ω : Fin (q - 1) → ℝ) : ℝ :=
  Real.exp (-(∑ m : Fin (q - 1), (ω m) ^ 2) - β * ∑ m, ω m * ladderShift q m)

private lemma witnessEntropy_deriv (x : ℝ) : deriv witnessEntropy x = -2 * x :=
  (by simpa [show -(2 * x ^ (2 - 1)) = -2 * x by ring] using
    (hasDerivAt_pow 2 x).const_sub (1 : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x).deriv

private lemma witnessEntropy_iteratedDeriv2 (x : ℝ) :
    iteratedDeriv 2 witnessEntropy x = -2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (funext witnessEntropy_deriv : deriv witnessEntropy = fun t : ℝ ↦ -2 * t)]
  exact (by simpa using (hasDerivAt_id x).const_mul (-2 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x).deriv

private lemma witnessGq_integrable (q : ℕ) [NeZero q] (β : ℝ) :
    Integrable (witnessGq q β) := by
  have hint_norm : Integrable (fun ω : Fin (q - 1) → ℝ ↦
      Real.exp (((q - 1 : ℕ) : ℝ) * ((1 + |β|) ^ 2 / 4)) * Real.exp (-(1 * ‖ω‖))) :=
    (TauCeti.integrable_exp_neg_mul_norm volume one_pos).const_mul _
  have hcont : Continuous (witnessGq q β) := by
    change Continuous (fun ω : Fin (q - 1) → ℝ ↦
      Real.exp (-(∑ m : Fin (q - 1), (ω m) ^ 2) - β * ∑ m, ω m * ladderShift q m))
    fun_prop
  refine hint_norm.mono' hcont.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  dsimp only [witnessGq]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hterm : ∀ m : Fin (q - 1),
      -(ω m) ^ 2 - β * (ω m * ladderShift q m) ≤ -|ω m| + (1 + |β|) ^ 2 / 4 := fun m ↦ by
    have hl0 : 0 ≤ ladderShift q m := by rw [ladderShift_apply]; positivity
    have hl1 : ladderShift q m ≤ 1 := by
      rw [ladderShift_apply, div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))]
      exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le q 1)
    have hlin : -β * (ω m * ladderShift q m) ≤ |β| * |ω m| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hl0, ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg β) (abs_nonneg (ω m))) hl1
    have hsq : 0 ≤ (|ω m| - (1 + |β|) / 2) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at hsq; linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hterm m
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hnorm_sum : ‖ω‖ ≤ ∑ m : Fin (q - 1), |ω m| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr
      fun m ↦ Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω j)) (Finset.mem_univ m)
  linarith

/-- **Joint non-vacuity witness**: the quadratic concave entropy $s(x) = 1 - x^2$ on
$[e_{\min}, e_{\max}] = [-1/2, 1/2]$ with $e_\beta = -1/4$, $\beta = 1/2$, and compactly supported
Gaussian ETH kernels jointly satisfy every hypothesis of
`tendsto_continuumEthLoopCumulant_eq_onShellThermalCumulant` (for all $q \ge 1$) and
`tendsto_continuumFin4Correlator_eq_mom4`, with strictly nonzero limiting cumulants and valid
four-point convergence at all times `(t₁, t₂, t₃)`. -/
theorem continuumFreeCumulants_nonvacuous :
    ∃ (s : ℝ → ℝ) (e_min e_max e_β β : ℝ)
      (Fq : ∀ q : ℕ, ℝ → (Fin (q - 1) → ℝ) → ℂ) (F₂ : ℝ → ℝ → ℂ)
      (Gq : ∀ q : ℕ, (Fin (q - 1) → ℝ) → ℝ) (G₂ G_cross : ℝ → ℝ),
      ContDiff ℝ 2 s ∧ (∀ x, iteratedDeriv 2 s x ≤ 0) ∧
      deriv s e_β = β ∧ iteratedDeriv 2 s e_β < 0 ∧
      e_min < e_β ∧ e_β < e_max ∧ 0 ≤ s e_min ∧ 0 ≤ s e_max ∧
      (∀ (q : ℕ) [NeZero q], Measurable (Function.uncurry (Fq q)) ∧
        (∀ ω, ContinuousAt (fun x ↦ Fq q x ω) e_β) ∧
        (∀ x ω, ‖Fq q x ω‖ * Real.exp (-β * ∑ m, ω m * ladderShift q m) ≤ Gq q ω) ∧
        Integrable (Gq q) ∧ onShellThermalCumulant q (Fq q e_β) β 0 ≠ 0) ∧
      Measurable (Function.uncurry F₂) ∧
      (∀ ω, ContinuousAt (fun x ↦ F₂ x ω) e_β) ∧
      (∀ x ω, x ∉ Set.Icc e_min e_max → F₂ x ω = 0) ∧
      (∀ x ∈ Set.Icc e_min e_max, ∀ ω,
        ‖F₂ x ω‖ * Real.exp ((|β| + max |deriv s e_min| |deriv s e_max| / 2) * |ω|) ≤ G₂ ω) ∧
      Integrable G₂ ∧
      (∀ x ∈ Set.Icc e_min e_max, ∀ ω,
        ‖F₂ x ω‖ ^ 2 * Real.exp (-β * ω / 2) ≤ G_cross ω) ∧
      Integrable G_cross ∧
      onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β 0 ≠ 0 ∧
      (∀ (q : ℕ) [NeZero q] (t : Fin q → ℝ),
        Tendsto (fun N : ℝ ↦ continuumEthLoopCumulant q s (Fq q) N β t) atTop
          (𝓝 (onShellThermalCumulant q (Fq q e_β) β (tDiff q t)))) ∧
      (∀ t₁ t₂ t₃ : ℝ,
        Tendsto (fun N : ℝ ↦ continuumFin4Correlator s (Fq 4) F₂ N β ![t₁, t₂, t₃, 0]) atTop
          (𝓝 (onShellThermalCumulant 4 (Fq 4 e_β) β ![t₁, t₂, t₃] +
            onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t₁ - t₂) *
              onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t₃) +
            onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t₁) *
              onShellThermalCumulant 2 (fun ω ↦ F₂ e_β (ω 0)) β (fun _ ↦ t₂ - t₃)))) := by
  have hs : ContDiff ℝ 2 witnessEntropy := by
    change ContDiff ℝ 2 (fun x : ℝ ↦ 1 - x ^ 2); fun_prop
  have hconc : ∀ x, iteratedDeriv 2 witnessEntropy x ≤ 0 := fun _ ↦ by
    rw [witnessEntropy_iteratedDeriv2]; norm_num
  have hbeta : deriv witnessEntropy (-1 / 4) = 1 / 2 := by rw [witnessEntropy_deriv]; norm_num
  have hs'' : iteratedDeriv 2 witnessEntropy (-1 / 4) < 0 := by
    rw [witnessEntropy_iteratedDeriv2]; norm_num
  have hIcc_ev : ∀ᶠ x in 𝓝 (-1 / 4 : ℝ), x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds
      (by norm_num : (-1 / 4 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2)))
      fun _ hx ↦ Set.Ioo_subset_Icc_self hx
  have hFq_meas : ∀ q : ℕ, Measurable (Function.uncurry (witnessFq q)) := fun q ↦
    Measurable.ite (measurableSet_Icc.preimage measurable_fst)
      (by fun_prop : Continuous fun p : ℝ × (Fin (q - 1) → ℝ) ↦
        Complex.exp (-((∑ m : Fin (q - 1), (p.2 m) ^ 2 : ℝ) : ℂ))).measurable measurable_const
  have hFq_cont : ∀ (q : ℕ) (ω : Fin (q - 1) → ℝ),
      ContinuousAt (fun x ↦ witnessFq q x ω) (-1 / 4) := fun q ω ↦
    ContinuousAt.congr
      (continuousAt_const (y := Complex.exp (-((∑ m : Fin (q - 1), (ω m) ^ 2 : ℝ) : ℂ))))
      (hIcc_ev.mono fun x hx ↦ (ite_eq_left_iff.mpr (absurd hx)).symm)
  have hFq_bound : ∀ (q : ℕ) (x : ℝ) (ω : Fin (q - 1) → ℝ),
      ‖witnessFq q x ω‖ * Real.exp (-(1 / 2 : ℝ) * ∑ m, ω m * ladderShift q m) ≤
        witnessGq q (1 / 2) ω := fun q x ω ↦ by
    dsimp only [witnessFq, witnessGq]; split_ifs
    · rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (le_of_eq (by ring))
    · rw [norm_zero, zero_mul]; exact (Real.exp_pos _).le
  have hk_ne : ∀ (q : ℕ) [NeZero q],
      onShellThermalCumulant q (witnessFq q (-1 / 4)) (1 / 2) 0 ≠ 0 := fun q _ ↦ by
    have hreal : witnessFq q (-1 / 4) =
        fun ω ↦ ((Real.exp (-(∑ m : Fin (q - 1), (ω m) ^ 2)) : ℝ) : ℂ) := by
      ext ω; dsimp only [witnessFq]
      rw [ite_eq_left_iff.mpr (absurd (by norm_num : (-1 / 4 : ℝ) ∈ Set.Icc (-1 / 2) (1 / 2))),
        Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hreal, onShellThermalCumulant_zero_time_real, Complex.ofReal_ne_zero]
    let w : (Fin (q - 1) → ℝ) → ℝ := fun ω ↦ Real.exp (-(∑ m : Fin (q - 1), (ω m) ^ 2)) *
      Real.exp (-(1 / 2 : ℝ) * ∑ m, ω m * ladderShift q m)
    have hint_w : Integrable w := (witnessGq_integrable q (1 / 2)).congr (.of_forall fun ω ↦ by
      dsimp only [witnessGq, w]; rw [← Real.exp_add]; congr 1; ring)
    have hpos : 0 < ∫ ω, w ω := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg
        (fun ω ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hint_w,
        show Function.support w = Set.univ from by ext ω; simp [w]]
      exact isOpen_univ.measure_pos _ Set.univ_nonempty
    exact hpos.ne'
  have hF₂_meas : Measurable (Function.uncurry witnessF₂) :=
    Measurable.ite (measurableSet_Icc.preimage measurable_fst)
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-((p.2 ^ 2 : ℝ) : ℂ))).measurable measurable_const
  have hF₂_cont : ∀ ω, ContinuousAt (fun x ↦ witnessF₂ x ω) (-1 / 4) := fun ω ↦
    ContinuousAt.congr (continuousAt_const (y := Complex.exp (-((ω ^ 2 : ℝ) : ℂ))))
      (hIcc_ev.mono fun x hx ↦ (ite_eq_left_iff.mpr (absurd hx)).symm)
  have hF₂_supp : ∀ x ω, x ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) → witnessF₂ x ω = 0 :=
    fun _ _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hD : |(1 / 2 : ℝ)| + max |deriv witnessEntropy (-1 / 2)|
      |deriv witnessEntropy (1 / 2)| / 2 = 1 := by
    rw [witnessEntropy_deriv, witnessEntropy_deriv]; norm_num
  have hF₂_bound : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ ω,
      ‖witnessF₂ x ω‖ * Real.exp ((|(1 / 2 : ℝ)| + max |deriv witnessEntropy (-1 / 2)|
        |deriv witnessEntropy (1 / 2)| / 2) * |ω|) ≤ witnessG₂ ω := fun x hx ω ↦ by
    rw [hD, one_mul]; dsimp only [witnessF₂, witnessG₂]
    rw [ite_eq_left_iff.mpr (absurd hx), ← Complex.ofReal_neg, Complex.norm_exp_ofReal,
      ← Real.exp_add]
  have hG₂_cont : Continuous witnessG₂ := by
    change Continuous (fun ω : ℝ ↦ Real.exp (-ω ^ 2 + |ω|)); fun_prop
  have hG₂_int : Integrable witnessG₂ := ((integrable_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp (1 / 2))).mono'
    hG₂_cont.aestronglyMeasurable (.of_forall fun ω ↦ by
      dsimp only [witnessG₂]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|ω| - 1), sq_abs ω]))
  have hF₂_cross : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ ω,
      ‖witnessF₂ x ω‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ω / 2) ≤ witnessGcross ω := fun x hx ω ↦ by
    dsimp only [witnessF₂, witnessGcross]
    rw [ite_eq_left_iff.mpr (absurd hx), ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (ω + 1 / 8)])
  have hGcross_int : Integrable witnessGcross :=
    ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp (1 / 64))).congr
      (.of_forall fun ω ↦ by dsimp only [witnessGcross]; rw [← Real.exp_add]; congr 1; ring)
  have hk2_ne : onShellThermalCumulant 2 (fun ω ↦ witnessF₂ (-1 / 4) (ω 0)) (1 / 2) 0 ≠ 0 := by
    rw [show (fun ω : Fin 1 → ℝ ↦ witnessF₂ (-1 / 4) (ω 0)) = witnessFq 2 (-1 / 4) from by
      ext ω; simp [witnessF₂, witnessFq]]
    exact hk_ne 2
  exact ⟨witnessEntropy, -1 / 2, 1 / 2, -1 / 4, 1 / 2, witnessFq, witnessF₂,
    fun q ↦ witnessGq q (1 / 2), witnessG₂, witnessGcross, hs, hconc, hbeta, hs'',
    by norm_num, by norm_num, by norm_num [witnessEntropy], by norm_num [witnessEntropy],
    fun q _ ↦ ⟨hFq_meas q, hFq_cont q, hFq_bound q, witnessGq_integrable q (1 / 2), hk_ne q⟩,
    hF₂_meas, hF₂_cont, hF₂_supp, hF₂_bound, hG₂_int, hF₂_cross, hGcross_int, hk2_ne,
    fun q _ t ↦ tendsto_continuumEthLoopCumulant_eq_onShellThermalCumulant hs hconc hbeta hs''
      (hFq_meas q) (hFq_cont q) (hFq_bound q) (witnessGq_integrable q (1 / 2)) t,
    fun t₁ t₂ t₃ ↦ tendsto_continuumFin4Correlator_eq_mom4 hs hconc hbeta hs'' (by norm_num)
      (by norm_num) (by norm_num [witnessEntropy]) (by norm_num [witnessEntropy])
      (hFq_meas 4) (hFq_cont 4) (hFq_bound 4) (witnessGq_integrable 4 (1 / 2))
      hF₂_meas hF₂_cont hF₂_supp hF₂_bound hG₂_int hF₂_cross hGcross_int t₁ t₂ t₃⟩

end NonVacuityWitness

end Papers.arxiv_2204_11679

end
