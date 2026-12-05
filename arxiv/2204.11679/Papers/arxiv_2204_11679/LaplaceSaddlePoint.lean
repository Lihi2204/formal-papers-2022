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

public import Papers.arxiv_2204_11679.ETHAndSaddlePoint
public import Papers.arxiv_2204_11679.GeneralizedKMS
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
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Laplace Saddle-Point Method, Non-Cactus Suppression, and 4-Point Factorization

This module formalizes the rigorous continuum thermodynamic-limit ($N \to \infty$) saddle-point
arguments from Pappalardi, Foini, and Kurchan (*Eigenstate Thermalization Hypothesis and Free
Probability*, `arXiv:2204.11679v2`) under globally concave $C^2$ entropy densities $s : \mathbb{R}
\to \mathbb{R}$ (`s'' ≤ 0`, `s'(e_β) = β`, `s''(e_β) < 0`):

1. **Concave Laplace Saddle-Point Asymptotics**: Uniform dominated convergence on all
   $\mathbb{R}$ for $Z_N(\beta) = \int e^{-\beta E + N s(E/N)}\,dE$, expectations of observables
   (`eq:saddleA4` for $\mathcal{A}(E)^4 = (S_\beta^{(1)})^4$, Eq. (5)), and vanishing diagonal
   thermal variance (Eq. (10)).
2. **Non-Cactus `fin4Cross0213` Suppression**: Exponential $\mathcal{O}(e^{-c N})$ suppression of
   the continuum crossing diagram (unlabelled Eq. (6) in `main_arxiv.tex`) using the Legendre gap
   at the saddle energy density.
3. **Relative Time Coordinates (`tDiff`)**: Time-difference coordinate transformation
   `sum_omega_mul_eq_sum_tDiff` preparing the continuum $q$-point loop limit.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11679

open MeasureTheory Filter
open scoped BigOperators Topology

/-! ### 1. Concave Laplace Saddle-Point Method and Partition Function Asymptotics -/

section LaplaceSaddlePoint

/-- Continuum microcanonical-to-canonical partition function
$Z_N(\beta) = \int_{\mathbb{R}} e^{-\beta E + N s(E/N)}\, dE$. -/
noncomputable def laplacePartitionFunction (s : ℝ → ℝ) (N β : ℝ) : ℝ :=
  ∫ E : ℝ, Real.exp (-β * E + N * s (E / N))

theorem laplacePartitionFunction_def (s : ℝ → ℝ) :
    laplacePartitionFunction s = fun N β ↦ ∫ E : ℝ, Real.exp (-β * E + N * s (E / N)) := by
  ext N β; rw [laplacePartitionFunction]

@[simp]
theorem laplacePartitionFunction_apply (s : ℝ → ℝ) (N β : ℝ) :
    laplacePartitionFunction s N β = ∫ E : ℝ, Real.exp (-β * E + N * s (E / N)) := by
  rw [laplacePartitionFunction]

/-- Continuum Boltzmann-weighted expectation numerator
$\int_{\mathbb{R}} e^{-\beta E + N s(E/N)} g(E/N)\, dE$. -/
noncomputable def laplaceIntegral (s : ℝ → ℝ) (g : ℝ → ℂ) (N β : ℝ) : ℂ :=
  ∫ E : ℝ, (Real.exp (-β * E + N * s (E / N)) : ℂ) * g (E / N)

theorem laplaceIntegral_def (s : ℝ → ℝ) (g : ℝ → ℂ) :
    laplaceIntegral s g = fun N β ↦
      ∫ E : ℝ, (Real.exp (-β * E + N * s (E / N)) : ℂ) * g (E / N) := by
  ext N β; rw [laplaceIntegral]

@[simp]
theorem laplaceIntegral_apply (s : ℝ → ℝ) (g : ℝ → ℂ) (N β : ℝ) :
    laplaceIntegral s g N β =
      ∫ E : ℝ, (Real.exp (-β * E + N * s (E / N)) : ℂ) * g (E / N) := by
  rw [laplaceIntegral]

private lemma deriv_antitone_of_concave {s : ℝ → ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0) :
    Antitone (deriv s) := by
  have hs1 : ContDiff ℝ 1 (deriv s) := (contDiff_succ_iff_deriv.mp hs).2.2
  exact antitone_of_deriv_nonpos (hs1.differentiable (by decide)) fun x ↦ by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ']; exact hconc x

private lemma concave_sub_tangent_le {s : ℝ → ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0) (x₀ x : ℝ) :
    s x ≤ s x₀ + deriv s x₀ * (x - x₀) := by
  have hanti := deriv_antitone_of_concave hs hconc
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

private lemma saddle_exponent_eq_rescaled {s : ℝ → ℝ} {N β e_β y : ℝ} (hN : 0 < N) :
    -β * (N * e_β + Real.sqrt N * y) + N * s ((N * e_β + Real.sqrt N * y) / N) -
        N * (s e_β - β * e_β) =
      N * ((s (e_β + y / Real.sqrt N) - β * (e_β + y / Real.sqrt N)) -
        (s e_β - β * e_β)) := by
  have hsqrt : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  have hsne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have harg : (N * e_β + Real.sqrt N * y) / N = e_β + y / Real.sqrt N := by
    field_simp [hN.ne', hsne]
    rw [mul_add, ← mul_assoc (Real.sqrt N) (Real.sqrt N) y, hsqrt]; ring
  rw [harg]
  calc -β * (N * e_β + Real.sqrt N * y) + N * s (e_β + y / Real.sqrt N) -
        N * (s e_β - β * e_β)
      = N * s (e_β + y / Real.sqrt N) - N * s e_β - β * Real.sqrt N * y := by ring
    _ = N * s (e_β + y / Real.sqrt N) - N * s e_β - β * (N / Real.sqrt N) * y := by
          have hdiv : N / Real.sqrt N = Real.sqrt N := div_eq_of_eq_mul hsne hsqrt.symm
          rw [hdiv]
    _ = N * ((s (e_β + y / Real.sqrt N) - β * (e_β + y / Real.sqrt N)) -
          (s e_β - β * e_β)) := by ring

private lemma taylor_order1_eval (s : ℝ → ℝ) (x₀ x : ℝ) :
    taylorWithinEval s 1 Set.univ x₀ x = s x₀ + deriv s x₀ * (x - x₀) := by
  simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDeriv_one, mul_comm]

private lemma deriv2_neg_nbhd {s : ℝ → ℝ} {e_β : ℝ}
    (hs : ContDiff ℝ 2 s) (hs'' : iteratedDeriv 2 s e_β < 0) :
    ∃ δ > 0, ∃ α > 0, ∀ x, |x - e_β| ≤ δ → iteratedDeriv 2 s x ≤ -α := by
  let α : ℝ := -iteratedDeriv 2 s e_β / 2
  have hα : 0 < α := by dsimp only [α]; linarith
  have hc : Continuous (iteratedDeriv 2 s) := hs.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt α hα
  refine ⟨δ / 2, half_pos hδ, α, hα, fun x hx ↦ ?_⟩
  have hdist : dist x e_β < δ := by
    rw [Real.dist_eq]; exact lt_of_le_of_lt hx (half_lt_self hδ)
  have h2 := hball hdist
  rw [Real.dist_eq, abs_lt] at h2
  dsimp only [α] at h2 ⊢; linarith

private lemma local_taylor_f_bound {s : ℝ → ℝ} {e_β β δ α x : ℝ}
    (hs : ContDiff ℝ 2 s) (hbeta : deriv s e_β = β)
    (hloc : ∀ z, |z - e_β| ≤ δ → iteratedDeriv 2 s z ≤ -α) (hx : |x - e_β| ≤ δ) :
    (s x - β * x) - (s e_β - β * e_β) ≤ -(α / 2) * (x - e_β) ^ 2 := by
  rcases eq_or_ne e_β x with rfl | hne
  · simp
  · obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
      (hs.contDiffOn : ContDiffOn ℝ 2 s (Set.uIcc e_β x))
    rw [TauCeti.taylorWithinEval_uIcc_eq_univ (n := 1) hne (hs.contDiffAt.of_le (by norm_num)),
      taylor_order1_eval, hbeta] at hlag
    have hξabs : |ξ - e_β| ≤ δ := by
      have hlo : e_β - δ ≤ min e_β x := le_min (by linarith [abs_nonneg (x - e_β)])
        (by linarith [(abs_le.mp hx).1])
      have hhi : max e_β x ≤ e_β + δ := max_le (by linarith [abs_nonneg (x - e_β)])
        (by linarith [(abs_le.mp hx).2])
      rcases hξ with ⟨h1, h2⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hder := hloc ξ hξabs
    have hs2 : s x - (s e_β + β * (x - e_β)) = iteratedDeriv 2 s ξ * (x - e_β) ^ 2 / 2 := by
      simpa [Nat.factorial] using hlag
    have hsq : 0 ≤ (x - e_β) ^ 2 := sq_nonneg _
    nlinarith

private lemma saddle_domination_exists {s : ℝ → ℝ} {e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0) :
    ∃ (δ α : ℝ) (_ : 0 < δ) (_ : 0 < α),
      Integrable (fun y : ℝ ↦
        Real.exp (-(α / 2) * y ^ 2) +
          Real.exp (α / 2 * δ ^ 2) * Real.exp (-(α * δ * |y|))) ∧
      ∀ {N : ℝ}, 1 ≤ N → ∀ y : ℝ,
        Real.exp (-β * (N * e_β + Real.sqrt N * y) +
          N * s ((N * e_β + Real.sqrt N * y) / N) - N * (s e_β - β * e_β)) ≤
          Real.exp (-(α / 2) * y ^ 2) +
            Real.exp (α / 2 * δ ^ 2) * Real.exp (-(α * δ * |y|)) := by
  obtain ⟨δ, hδ, α, hα, hloc⟩ := deriv2_neg_nbhd hs hs''
  have hint_g : Integrable (fun y : ℝ ↦ Real.exp (-(α / 2) * y ^ 2)) := by
    simpa [neg_div] using integrable_exp_neg_mul_sq (half_pos hα)
  have hint_e : Integrable (fun y : ℝ ↦
      Real.exp (α / 2 * δ ^ 2) * Real.exp (-(α * δ * |y|))) :=
    (TauCeti.integrable_exp_neg_mul_abs (mul_pos hα hδ)).const_mul _
  refine ⟨δ, α, hδ, hα, hint_g.add hint_e, fun {N} hN y ↦ ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  rw [saddle_exponent_eq_rescaled hNpos]
  let f : ℝ → ℝ := fun x ↦ (s x - β * x) - (s e_β - β * e_β)
  have hanti := deriv_antitone_of_concave hs hconc
  have hdiff_s := hs.differentiable (by decide)
  have hdiff_f : Differentiable ℝ f :=
    (hdiff_s.sub (differentiable_id.const_mul β)).sub_const _
  have hderiv_f : ∀ x, deriv f x = deriv s x - β := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ s t - β * t - (s e_β - β * e_β)) (deriv s x - β) x := by
      simpa using ((hdiff_s x).hasDerivAt.sub ((hasDerivAt_id x).const_mul β)).sub_const
        (s e_β - β * e_β)
    exact h1.deriv
  have hs1 : ContDiff ℝ 1 (deriv s) := (contDiff_succ_iff_deriv.mp hs).2.2
  have hderiv_pos_bound : deriv f (e_β + δ) ≤ -α * δ := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv s) (by linarith : e_β < e_β + δ)
      hs1.continuous.continuousOn (hs1.differentiable (by decide)).differentiableOn
    have hξabs : |ξ - e_β| ≤ δ := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have h2 : deriv (deriv s) ξ ≤ -α := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']; exact hloc ξ hξabs
    have hdiv := (div_eq_iff (by linarith : (e_β + δ) - e_β ≠ 0)).mp hslope.symm
    rw [hderiv_f]; rw [hbeta] at hdiv; nlinarith
  have hderiv_neg_bound : α * δ ≤ deriv f (e_β - δ) := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv s) (by linarith : e_β - δ < e_β)
      hs1.continuous.continuousOn (hs1.differentiable (by decide)).differentiableOn
    have hξabs : |ξ - e_β| ≤ δ := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have h2 : deriv (deriv s) ξ ≤ -α := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']; exact hloc ξ hξabs
    have hdiv := (div_eq_iff (by linarith : e_β - (e_β - δ) ≠ 0)).mp hslope.symm
    rw [hderiv_f]; rw [hbeta] at hdiv; nlinarith
  have hf_pos : f (e_β + δ) ≤ -(α / 2) * δ ^ 2 := by
    have hb := local_taylor_f_bound hs hbeta hloc (x := e_β + δ)
      (by rw [add_sub_cancel_left, abs_of_pos hδ])
    simpa [f] using hb
  have hf_neg : f (e_β - δ) ≤ -(α / 2) * δ ^ 2 := by
    have hb := local_taylor_f_bound hs hbeta hloc (x := e_β - δ)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
    simpa [f] using hb
  set r : ℝ := y / Real.sqrt N
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsqrtN_ge : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN
  have hy_eq : |y| = Real.sqrt N * |r| := by
    rw [abs_div, abs_of_pos hsqrtN_pos, mul_div_cancel₀ _ hsqrtN_pos.ne']
  by_cases hloc_y : |r| ≤ δ
  · have hstep := local_taylor_f_bound hs hbeta hloc (x := e_β + r) (by simpa using hloc_y)
    have hNsq : N * (-(α / 2) * ((e_β + r - e_β) ^ 2)) = -(α / 2) * y ^ 2 := by
      rw [add_sub_cancel_left]
      dsimp only [r]
      rw [div_pow, Real.sq_sqrt hNpos.le]
      field_simp [hNpos.ne']
    have hle1 : Real.exp (N * f (e_β + r)) ≤ Real.exp (-(α / 2) * y ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left hstep hNpos.le
      change N * f (e_β + r) ≤ N * (-(α / 2) * ((e_β + r - e_β) ^ 2)) at h1
      exact h1.trans_eq hNsq
    exact le_add_of_le_of_nonneg hle1 (by positivity)
  · rw [not_le] at hloc_y
    have htail_f : f (e_β + r) ≤ α / 2 * δ ^ 2 - α * δ * |r| := by
      rcases le_or_gt 0 r with hr | hr
      · rw [abs_of_nonneg hr] at hloc_y ⊢
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f (by linarith : e_β + δ < e_β + r)
          hdiff_f.continuous.continuousOn hdiff_f.differentiableOn
        have hder_xi : deriv f ξ ≤ deriv f (e_β + δ) := by
          rw [hderiv_f, hderiv_f]; exact sub_le_sub_right (hanti hξ.1.le) β
        have hdiv := (div_eq_iff (by linarith : (e_β + r) - (e_β + δ) ≠ 0)).mp hslope.symm
        nlinarith [mul_le_mul_of_nonneg_right (hder_xi.trans hderiv_pos_bound)
          (by linarith : 0 ≤ (e_β + r) - (e_β + δ))]
      · rw [abs_of_neg hr] at hloc_y ⊢
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f (by linarith : e_β + r < e_β - δ)
          hdiff_f.continuous.continuousOn hdiff_f.differentiableOn
        have hder_xi : deriv f (e_β - δ) ≤ deriv f ξ := by
          rw [hderiv_f, hderiv_f]; exact sub_le_sub_right (hanti hξ.2.le) β
        have hdiv := (div_eq_iff (by linarith : (e_β - δ) - (e_β + r) ≠ 0)).mp hslope.symm
        nlinarith [mul_le_mul_of_nonneg_right (hderiv_neg_bound.trans hder_xi)
          (by linarith : 0 ≤ (e_β - δ) - (e_β + r))]
    have hN_lin : N * (α / 2 * δ ^ 2 - α * δ * |r|) ≤ α / 2 * δ ^ 2 - α * δ * |y| := by
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
      rw [hy_eq]
      have h1 : (α / 2 * δ ^ 2 - α * δ * (Real.sqrt N * |r|)) -
          (N * (α / 2 * δ ^ 2 - α * δ * |r|)) =
          α * δ * (Real.sqrt N - 1) * (Real.sqrt N * |r| - (Real.sqrt N + 1) / 2 * δ) := by
        calc (α / 2 * δ ^ 2 - α * δ * (Real.sqrt N * |r|)) -
              (N * (α / 2 * δ ^ 2 - α * δ * |r|))
            = (α / 2 * δ ^ 2 - α * δ * (Real.sqrt N * |r|)) -
                ((Real.sqrt N * Real.sqrt N) * (α / 2 * δ ^ 2 - α * δ * |r|)) := by rw [hsq]
          _ = α * δ * (Real.sqrt N - 1) * (Real.sqrt N * |r| - (Real.sqrt N + 1) / 2 * δ) := by
              ring
      have hy_ge : Real.sqrt N * δ ≤ Real.sqrt N * |r| :=
        mul_le_mul_of_nonneg_left hloc_y.le hsqrtN_pos.le
      have hhalf : (Real.sqrt N + 1) / 2 * δ ≤ Real.sqrt N * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ.le
      have hprod : 0 ≤ α * δ * (Real.sqrt N - 1) *
          (Real.sqrt N * |r| - (Real.sqrt N + 1) / 2 * δ) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
      linarith
    have hle2 : Real.exp (N * f (e_β + r)) ≤
        Real.exp (α / 2 * δ ^ 2) * Real.exp (-(α * δ * |y|)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left htail_f hNpos.le
      linarith
    exact le_add_of_nonneg_of_le (Real.exp_pos _).le hle2

private lemma tendsto_saddle_exponent_pointwise {s : ℝ → ℝ} {e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hbeta : deriv s e_β = β) (y : ℝ) :
    Tendsto (fun N : ℝ ↦
      Real.exp (-β * (N * e_β + Real.sqrt N * y) + N * s ((N * e_β + Real.sqrt N * y) / N) -
        N * (s e_β - β * e_β)))
      atTop (𝓝 (Real.exp (iteratedDeriv 2 s e_β / 2 * y ^ 2))) := by
  by_cases hy : y = 0
  · subst hy
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
    rw [saddle_exponent_eq_rescaled hNpos]
    simp
  · have htend_div : Tendsto (fun N : ℝ ↦ y / Real.sqrt N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop)
    have hc2 : Continuous (iteratedDeriv 2 s) := hs.continuous_iteratedDeriv 2 le_rfl
    have hlim_exp : Tendsto (fun N : ℝ ↦
        -β * (N * e_β + Real.sqrt N * y) + N * s ((N * e_β + Real.sqrt N * y) / N) -
          N * (s e_β - β * e_β))
        atTop (𝓝 (iteratedDeriv 2 s e_β / 2 * y ^ 2)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ₀ : ℝ := ε / (y ^ 2 + 1)
      have hδ₀ : 0 < δ₀ := div_pos hε (by positivity)
      obtain ⟨η, hη, hball⟩ :=
        Metric.continuousAt_iff.mp (hc2.continuousAt (x := e_β)) δ₀ hδ₀
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_div η hη
      refine ⟨max 1 M, fun N hN ↦ ?_⟩
      have hN1 : 1 ≤ N := (le_max_left 1 M).trans hN
      have hNM : M ≤ N := (le_max_right 1 M).trans hN
      have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
      have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
      have hrne : e_β ≠ e_β + y / Real.sqrt N := by
        intro h; apply hy
        have h0 : y / Real.sqrt N = 0 := by linarith
        exact (div_eq_zero_iff.mp h0).resolve_right hsqrtN_pos.ne'
      obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hrne
        (hs.contDiffOn : ContDiffOn ℝ 2 s (Set.uIcc e_β (e_β + y / Real.sqrt N)))
      rw [TauCeti.taylorWithinEval_uIcc_eq_univ (n := 1) hrne (hs.contDiffAt.of_le (by norm_num)),
        taylor_order1_eval, hbeta] at hlag
      have hdist_r : |y / Real.sqrt N| < η := by
        simpa only [Real.dist_eq, sub_zero] using hM N hNM
      have hξ_dist : dist ξ e_β < η := by
        rw [Real.dist_eq]
        have hlo : e_β - |y / Real.sqrt N| ≤ min e_β (e_β + y / Real.sqrt N) :=
          le_min (by linarith [abs_nonneg (y / Real.sqrt N)])
            (by linarith [neg_abs_le (y / Real.sqrt N)])
        have hhi : max e_β (e_β + y / Real.sqrt N) ≤ e_β + |y / Real.sqrt N| :=
          max_le (by linarith [abs_nonneg (y / Real.sqrt N)])
            (by linarith [le_abs_self (y / Real.sqrt N)])
        rcases hξ with ⟨h1, h2⟩
        have hle : |ξ - e_β| ≤ |y / Real.sqrt N| := abs_le.mpr ⟨by linarith, by linarith⟩
        exact lt_of_le_of_lt hle hdist_r
      have h2diff : dist (iteratedDeriv 2 s ξ) (iteratedDeriv 2 s e_β) < δ₀ := hball hξ_dist
      rw [Real.dist_eq] at h2diff
      have hsq_r : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
      have hexp_eq :
          -β * (N * e_β + Real.sqrt N * y) + N * s ((N * e_β + Real.sqrt N * y) / N) -
            N * (s e_β - β * e_β) = iteratedDeriv 2 s ξ / 2 * y ^ 2 := by
        rw [saddle_exponent_eq_rescaled hNpos]
        have hs2 : s (e_β + y / Real.sqrt N) - (s e_β + β * (e_β + y / Real.sqrt N - e_β)) =
            iteratedDeriv 2 s ξ * (e_β + y / Real.sqrt N - e_β) ^ 2 / 2 := by
          simpa [Nat.factorial] using hlag
        have hs3 : (s (e_β + y / Real.sqrt N) - β * (e_β + y / Real.sqrt N)) -
            (s e_β - β * e_β) =
            iteratedDeriv 2 s ξ * (y / Real.sqrt N) ^ 2 / 2 := by
          linear_combination hs2
        rw [hs3, div_pow, hsq_r]; field_simp [hNpos.ne']
      rw [Real.dist_eq, hexp_eq, show iteratedDeriv 2 s ξ / 2 * y ^ 2 -
          iteratedDeriv 2 s e_β / 2 * y ^ 2 =
          (iteratedDeriv 2 s ξ - iteratedDeriv 2 s e_β) * (y ^ 2 / 2) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2)]
      have hbound : |iteratedDeriv 2 s ξ - iteratedDeriv 2 s e_β| * (y ^ 2 / 2) <
          δ₀ * (y ^ 2 + 1) := by
        have h1 : |iteratedDeriv 2 s ξ - iteratedDeriv 2 s e_β| * (y ^ 2 / 2) ≤
            |iteratedDeriv 2 s ξ - iteratedDeriv 2 s e_β| * (y ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y]) (abs_nonneg _)
        have h2 : |iteratedDeriv 2 s ξ - iteratedDeriv 2 s e_β| * (y ^ 2 + 1) <
            δ₀ * (y ^ 2 + 1) :=
          mul_lt_mul_of_pos_right h2diff (by positivity)
        exact lt_of_le_of_lt h1 h2
      have hε_eq : δ₀ * (y ^ 2 + 1) = ε := by
        dsimp only [δ₀]; field_simp [(by positivity : y ^ 2 + 1 ≠ 0)]
      rwa [hε_eq] at hbound
    exact (Real.continuous_exp.tendsto _).comp hlim_exp

private lemma integral_add_mul_left_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (c a : ℝ) (ha : 0 < a) :
    ∫ u : ℝ, φ u = a • ∫ y : ℝ, φ (c + a * y) := by
  have h1 : ∫ u : ℝ, φ u = ∫ x : ℝ, φ (x + c) := (integral_add_right_eq_self φ c).symm
  have h2 : ∫ x : ℝ, φ (a * x + c) = a⁻¹ • ∫ u : ℝ, φ (u + c) := by
    simpa [abs_of_pos (inv_pos.mpr ha)] using
      MeasureTheory.Measure.integral_comp_mul_left (fun u ↦ φ (u + c)) a
  have h3 : ∫ u : ℝ, φ (u + c) = a • ∫ x : ℝ, φ (a * x + c) := by
    rw [h2, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [h1, h3]
  congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [add_comm c (a * y)]

private lemma integral_gaussian_half (a : ℝ) :
    ∫ y : ℝ, Real.exp (-(a / 2) * y ^ 2) = Real.sqrt (2 * Real.pi / a) := by
  rw [integral_gaussian (a / 2)]
  congr 1; ring

/-- Rescaled 1D saddle-point limit for a parameter-dependent energy-density integrand
`h : ℝ → ℝ → ℂ`. -/
theorem tendsto_laplace_param_rescaled {s : ℝ → ℝ} {e_β β C : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    {h : ℝ → ℝ → ℂ} {L : ℂ}
    (h_meas : ∀ᶠ N in atTop, Measurable (h N))
    (h_bdd : ∀ᶠ N in atTop, ∀ x, ‖h N x‖ ≤ C)
    (h_lim : ∀ y : ℝ, Tendsto (fun N : ℝ ↦ h N (e_β + y / Real.sqrt N)) atTop (𝓝 L)) :
    Tendsto (fun N : ℝ ↦
      ((Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N : ℝ) : ℂ) *
        ∫ E : ℝ, (Real.exp (-β * E + N * s (E / N)) : ℂ) * h N (E / N))
      atTop (𝓝 ((Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)) : ℂ) * L)) := by
  obtain ⟨δ, α, _, _, hB_int, hB_bound⟩ := saddle_domination_exists hs hconc hbeta hs''
  let B : ℝ → ℝ := fun y ↦
    Real.exp (-(α / 2) * y ^ 2) + Real.exp (α / 2 * δ ^ 2) * Real.exp (-(α * δ * |y|))
  let F : ℝ → ℝ → ℂ := fun N y ↦
    (Real.exp (-β * (N * e_β + Real.sqrt N * y) + N * s ((N * e_β + Real.sqrt N * y) / N) -
      N * (s e_β - β * e_β)) : ℂ) * h N (e_β + y / Real.sqrt N)
  let f₀ : ℝ → ℂ := fun y ↦ (Real.exp (iteratedDeriv 2 s e_β / 2 * y ^ 2) : ℂ) * L
  have hC0 : 0 ≤ C := by
    obtain ⟨N, hN⟩ := h_bdd.exists
    exact (norm_nonneg _).trans (hN 0)
  have hF_meas : ∀ᶠ N in atTop, AEStronglyMeasurable (F N) volume := by
    filter_upwards [h_meas] with N hNm
    have hcont : Continuous (fun y : ℝ ↦ (Real.exp (-β * (N * e_β + Real.sqrt N * y) +
        N * s ((N * e_β + Real.sqrt N * y) / N) - N * (s e_β - β * e_β)) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).add
          (continuous_const.mul (hs.continuous.comp
            ((continuous_const.add (continuous_const.mul continuous_id)).div_const N)))).sub
          continuous_const))
    have h2 : Measurable (fun y : ℝ ↦ h N (e_β + y / Real.sqrt N)) :=
      hNm.comp (continuous_const.add (continuous_id.div_const _)).measurable
    exact (hcont.measurable.mul h2).aestronglyMeasurable
  have hF_bound : ∀ᶠ N in atTop, ∀ᵐ y ∂volume, ‖F N y‖ ≤ C * B y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), h_bdd] with N hN hNbdd
    filter_upwards with y
    dsimp only [F, B]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle := mul_le_mul (hB_bound hN y) (hNbdd (e_β + y / Real.sqrt N))
      (norm_nonneg _) (by positivity)
    linarith [hle]
  have hF_lim : ∀ᵐ y ∂volume, Tendsto (fun N : ℝ ↦ F N y) atTop (𝓝 (f₀ y)) := by
    filter_upwards with y
    have h1 := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_saddle_exponent_pointwise hs hbeta y)
    exact h1.mul (h_lim y)
  have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ C * B y) hF_meas hF_bound (hB_int.const_mul C) hF_lim
  have hf₀_int : ∫ y : ℝ, f₀ y =
      (Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)) : ℂ) * L := by
    have heq : (∫ y : ℝ, f₀ y) =
        ((∫ y : ℝ, Real.exp (iteratedDeriv 2 s e_β / 2 * y ^ 2) : ℝ) : ℂ) * L := by
      dsimp only [f₀]
      rw [integral_mul_const, integral_complex_ofReal]
    rw [heq]
    have hgauss := integral_gaussian_half (-iteratedDeriv 2 s e_β)
    rw [show -(-iteratedDeriv 2 s e_β / 2) = iteratedDeriv 2 s e_β / 2 by ring] at hgauss
    rw [hgauss]
  rw [hf₀_int] at hdom
  refine Tendsto.congr' ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hchg := integral_add_mul_left_eq
    (fun E : ℝ ↦ (Real.exp (-β * E + N * s (E / N)) : ℂ) * h N (E / N))
    (N * e_β) (Real.sqrt N) hsqrtN_pos
  rw [hchg, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  rw [show (Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N) * Real.sqrt N =
      Real.exp (-N * (s e_β - β * e_β)) by field_simp [hsqrtN_pos.ne'],
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [F]
  have harg : (N * e_β + Real.sqrt N * y) / N = e_β + y / Real.sqrt N := by
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    field_simp [hNpos.ne', hsqrtN_pos.ne']
    rw [mul_add, ← mul_assoc (Real.sqrt N) (Real.sqrt N) y, hsq]; ring
  rw [harg, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring_nf

/-- Rescaled partition function limit:
$e^{-N(s(e_\beta) - \beta e_\beta)} N^{-1/2} Z_N(\beta) \to \sqrt{2\pi / (-s''(e_\beta))}$. -/
theorem tendsto_laplacePartitionFunction_rescaled {s : ℝ → ℝ} {e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0) :
    Tendsto (fun N : ℝ ↦
      Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N * laplacePartitionFunction s N β)
      atTop (𝓝 (Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)))) := by
  have hc := tendsto_laplace_param_rescaled hs hconc hbeta hs''
    (h := fun _ _ ↦ (1 : ℂ)) (L := (1 : ℂ)) (C := 1)
    (.of_forall fun _ ↦ measurable_const) (.of_forall fun _ _ ↦ by norm_num)
    (fun _ ↦ tendsto_const_nhds)
  have hre := (Complex.continuous_re.tendsto _).comp hc
  refine Tendsto.congr' ?_ (by simpa only [mul_one, Complex.ofReal_re] using hre)
  filter_upwards with N
  dsimp only [Function.comp_apply]
  rw [laplacePartitionFunction_apply]
  have heq : (∫ E : ℝ, (Real.exp (-β * E + N * s (E / N)) : ℂ)) =
      ((∫ E : ℝ, Real.exp (-β * E + N * s (E / N)) : ℝ) : ℂ) :=
    integral_complex_ofReal
  rw [heq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Eventually for large $N$, the continuum partition function $Z_N(\beta)$ is strictly positive. -/
theorem eventually_laplacePartitionFunction_pos {s : ℝ → ℝ} {e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0) :
    ∀ᶠ N : ℝ in atTop, 0 < laplacePartitionFunction s N β := by
  have ht := tendsto_laplacePartitionFunction_rescaled hs hconc hbeta hs''
  have hlim_pos : 0 < Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)) :=
    Real.sqrt_pos.mpr (div_pos Real.two_pi_pos (neg_pos.mpr hs''))
  filter_upwards [ht.eventually (lt_mem_nhds hlim_pos), eventually_ge_atTop (1 : ℝ)] with N hN hN1
  have hc_pos : 0 < Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hN1))
  exact pos_of_mul_pos_right hN hc_pos.le

/-- Saddle-point expectation limit for bounded observable functions:
$Z_N(\beta)^{-1} \int e^{-\beta E + N s(E/N)} g(E/N)\, dE \to g(e_\beta)$. -/
theorem tendsto_laplace_expectation {s : ℝ → ℝ} {e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    {g : ℝ → ℂ} (hg_meas : Measurable g) (hg_cont : ContinuousAt g e_β)
    (hg_bdd : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun N : ℝ ↦ laplaceIntegral s g N β / (laplacePartitionFunction s N β : ℂ))
      atTop (𝓝 (g e_β)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hnum := tendsto_laplace_param_rescaled hs hconc hbeta hs''
    (h := fun _ x ↦ g x) (L := g e_β) (C := C)
    (.of_forall fun _ ↦ hg_meas) (.of_forall fun _ x ↦ hC x) fun y ↦ by
      have h0 : Tendsto (fun N : ℝ ↦ e_β + y / Real.sqrt N) atTop (𝓝 (e_β + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
      rw [add_zero] at h0
      exact hg_cont.tendsto.comp h0
  have hden : Tendsto (fun N : ℝ ↦
      ((Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N : ℝ) : ℂ) *
        (laplacePartitionFunction s N β : ℂ))
      atTop (𝓝 (Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)) : ℂ)) := by
    have ht := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_laplacePartitionFunction_rescaled hs hconc hbeta hs'')
    refine ht.congr' (.of_forall fun N ↦ ?_)
    simp [Complex.ofReal_mul]
  have hne : (Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (div_pos Real.two_pi_pos (neg_pos.mpr hs''))).ne'
  have hdiv := hnum.div hden hne
  rw [mul_div_cancel_left₀ _ hne] at hdiv
  refine Tendsto.congr' ?_ hdiv
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hsc : ((Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hNpos)).ne'
  dsimp only [Pi.div_apply]
  rw [laplaceIntegral_apply, mul_div_mul_left _ _ hsc]

/-- Continuum saddle-point fourth-power identity:
$Z_N(\beta)^{-1} \int e^{-\beta E + N s(E/N)} \mathcal{A}(E/N)^4\, dE \to
\mathcal{A}(e_\beta)^4$ and $\langle \mathcal{A}^4 \rangle_\beta - (S_\beta^{(1)})^4 \to 0$. -/
theorem tendsto_laplace_fourth_power_eq {s : ℝ → ℝ} {e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    {A_diag : ℝ → ℂ} (hA_meas : Measurable A_diag) (hA_cont : ContinuousAt A_diag e_β)
    (hA_bdd : ∃ C, ∀ x, ‖A_diag x‖ ≤ C) :
    Tendsto (fun N : ℝ ↦
      laplaceIntegral s (fun x ↦ A_diag x ^ 4) N β / (laplacePartitionFunction s N β : ℂ))
      atTop (𝓝 (A_diag e_β ^ 4)) ∧
    Tendsto (fun N : ℝ ↦
      laplaceIntegral s (fun x ↦ A_diag x ^ 4) N β / (laplacePartitionFunction s N β : ℂ) -
        (laplaceIntegral s A_diag N β / (laplacePartitionFunction s N β : ℂ)) ^ 4)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hA_bdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h4 := tendsto_laplace_expectation hs hconc hbeta hs''
    (g := fun x ↦ A_diag x ^ 4) (hA_meas.pow_const 4) (hA_cont.pow 4)
    ⟨C ^ 4, fun x ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 4⟩
  have h1 := tendsto_laplace_expectation hs hconc hbeta hs'' hA_meas hA_cont ⟨C, hC⟩
  refine ⟨h4, ?_⟩
  simpa [sub_self] using h4.sub (h1.pow 4)

/-- Diagonal thermal variance suppression:
$Z_N(\beta)^{-1} \int e^{-\beta E + N s(E/N)} \mathcal{A}(E/N)^2\, dE -
(S_\beta^{(1)})^2 \to 0$. -/
theorem tendsto_laplace_diag_variance_zero {s : ℝ → ℝ} {e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    {A_diag : ℝ → ℂ} (hA_meas : Measurable A_diag) (hA_cont : ContinuousAt A_diag e_β)
    (hA_bdd : ∃ C, ∀ x, ‖A_diag x‖ ≤ C) :
    Tendsto (fun N : ℝ ↦
      laplaceIntegral s (fun x ↦ A_diag x ^ 2) N β / (laplacePartitionFunction s N β : ℂ) -
        (laplaceIntegral s A_diag N β / (laplacePartitionFunction s N β : ℂ)) ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hA_bdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h2 := tendsto_laplace_expectation hs hconc hbeta hs''
    (g := fun x ↦ A_diag x ^ 2) (hA_meas.pow_const 2) (hA_cont.pow 2)
    ⟨C ^ 2, fun x ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩
  have h1 := tendsto_laplace_expectation hs hconc hbeta hs'' hA_meas hA_cont ⟨C, hC⟩
  simpa [sub_self] using h2.sub (h1.pow 2)

end LaplaceSaddlePoint

/-! ### 2. Non-Cactus `fin4Cross0213` Exponential Suppression (Unlabelled Eq. (6)) -/

section NonCactusSuppression

/-- Continuum integral corresponding to the non-cactus diagram `fin4Cross0213`. -/
noncomputable def continuumCross0213 (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ)
    (N β : ℝ) (t : Fin 4 → ℝ) : ℂ :=
  (1 / (laplacePartitionFunction s N β : ℂ)) *
    ∫ E : Fin 2 → ℝ,
      (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) -
        2 * N * s (((E 0 + E 1) / 2) / N)) : ℂ) *
      Complex.exp (Complex.I * (((E 0 - E 1) * (t 0 - t 1 + t 2 - t 3) : ℝ) : ℂ)) *
      F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) ^ 2

theorem continuumCross0213_def (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ) :
    continuumCross0213 s F₂ = fun N β t ↦
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin 2 → ℝ,
          (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) -
            2 * N * s (((E 0 + E 1) / 2) / N)) : ℂ) *
          Complex.exp (Complex.I * (((E 0 - E 1) * (t 0 - t 1 + t 2 - t 3) : ℝ) : ℂ)) *
          F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) ^ 2 := by
  ext N β t; rw [continuumCross0213]

@[simp]
theorem continuumCross0213_apply (s : ℝ → ℝ) (F₂ : ℝ → ℝ → ℂ) (N β : ℝ) (t : Fin 4 → ℝ) :
    continuumCross0213 s F₂ N β t =
      (1 / (laplacePartitionFunction s N β : ℂ)) *
        ∫ E : Fin 2 → ℝ,
          (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) -
            2 * N * s (((E 0 + E 1) / 2) / N)) : ℂ) *
          Complex.exp (Complex.I * (((E 0 - E 1) * (t 0 - t 1 + t 2 - t 3) : ℝ) : ℂ)) *
          F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) ^ 2 := by
  rw [continuumCross0213]

private lemma saddle_free_energy_strict_max {s : ℝ → ℝ} {e_β β x : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ z, iteratedDeriv 2 s z ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0) (hx : x ≠ e_β) :
    s x - β * x < s e_β - β * e_β := by
  obtain ⟨δ, hδ, α, hα, hloc⟩ := deriv2_neg_nbhd hs hs''
  let f : ℝ → ℝ := fun z ↦ (s z - β * z) - (s e_β - β * e_β)
  have hanti := deriv_antitone_of_concave hs hconc
  have hdiff_s := hs.differentiable (by decide)
  have hdiff_f : Differentiable ℝ f :=
    (hdiff_s.sub (differentiable_id.const_mul β)).sub_const _
  have hderiv_f : ∀ z, deriv f z = deriv s z - β := fun z ↦ by
    have h1 : HasDerivAt (fun t ↦ s t - β * t - (s e_β - β * e_β)) (deriv s z - β) z := by
      simpa using ((hdiff_s z).hasDerivAt.sub ((hasDerivAt_id z).const_mul β)).sub_const
        (s e_β - β * e_β)
    exact h1.deriv
  have hlt0 : f x < 0 := by
    by_cases hnear : |x - e_β| ≤ δ
    · have hb := local_taylor_f_bound hs hbeta hloc hnear
      have hsq : 0 < (x - e_β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
      have hmul : -(α / 2) * (x - e_β) ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) hsq
      exact lt_of_le_of_lt hb hmul
    · rw [not_le] at hnear
      rcases lt_or_gt_of_ne hx with hxl | hxg
      · have hδx : x < e_β - δ := by rw [abs_of_neg (by linarith)] at hnear; linarith
        have hf_neg : f (e_β - δ) ≤ -(α / 2) * δ ^ 2 := by
          have hb := local_taylor_f_bound hs hbeta hloc (x := e_β - δ)
            (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
          simpa [f] using hb
        have hderiv_neg : 0 ≤ deriv f (e_β - δ) := by
          rw [hderiv_f, ← hbeta]; exact sub_nonneg.mpr (hanti (by linarith))
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hδx
          hdiff_f.continuous.continuousOn hdiff_f.differentiableOn
        have hder_xi : deriv f (e_β - δ) ≤ deriv f ξ := by
          rw [hderiv_f, hderiv_f]; exact sub_le_sub_right (hanti hξ.2.le) β
        have hdiv := (div_eq_iff (sub_ne_zero.mpr hδx.ne')).mp hslope.symm
        nlinarith [mul_nonneg (hderiv_neg.trans hder_xi) (by linarith : 0 ≤ e_β - δ - x),
          sq_pos_of_pos hδ]
      · have hδx : e_β + δ < x := by rw [abs_of_pos (by linarith)] at hnear; linarith
        have hf_pos : f (e_β + δ) ≤ -(α / 2) * δ ^ 2 := by
          have hb := local_taylor_f_bound hs hbeta hloc (x := e_β + δ)
            (by rw [add_sub_cancel_left, abs_of_pos hδ])
          simpa [f] using hb
        have hderiv_pos : deriv f (e_β + δ) ≤ 0 := by
          rw [hderiv_f, ← hbeta]; exact sub_nonpos.mpr (hanti (by linarith))
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hδx
          hdiff_f.continuous.continuousOn hdiff_f.differentiableOn
        have hder_xi : deriv f ξ ≤ deriv f (e_β + δ) := by
          rw [hderiv_f, hderiv_f]; exact sub_le_sub_right (hanti hξ.1.le) β
        have hdiv := (div_eq_iff (sub_ne_zero.mpr hδx.ne')).mp hslope.symm
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (hder_xi.trans hderiv_pos)
          (by linarith : 0 ≤ x - (e_β + δ)), sq_pos_of_pos hδ]
  dsimp only [f] at hlt0; linarith

private lemma energyToAvgFreq_symm_fin2 (Eplus : ℝ) (ω : Fin 1 → ℝ) :
    (energyToAvgFreq 2).symm (Eplus, ω) 0 = Eplus + ω 0 / 2 ∧
      (energyToAvgFreq 2).symm (Eplus, ω) 1 = Eplus - ω 0 / 2 := by
  have hl0 : ladderShift 2 0 = 1 / 2 := by norm_num [ladderShift_apply]
  refine ⟨?_, ?_⟩
  · rw [energyToAvgFreq_symm_apply, Fin.sum_univ_one, Fin.sum_univ_one, hl0]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte]
    ring
  · rw [energyToAvgFreq_symm_apply, Fin.sum_univ_one, Fin.sum_univ_one, hl0]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_lt_one, ↓reduceIte]
    ring

/-- **Exponential suppression of the non-cactus diagram `fin4Cross0213`**: under a concave
$C^2$ entropy $s$ with $e_{\min} < e_\beta < e_{\max}$, `continuumCross0213` decays as
$\mathcal{O}(e^{-c N})$ and converges to `0`. -/
theorem tendsto_continuumNonCactusCross {s : ℝ → ℝ} {e_min e_max e_β β : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0)
    (hbeta : deriv s e_β = β) (hs'' : iteratedDeriv 2 s e_β < 0)
    (he_min : e_min < e_β) (he_max : e_β < e_max)
    (hs_min : 0 ≤ s e_min) (hs_max : 0 ≤ s e_max)
    {F₂ : ℝ → ℝ → ℂ} (hF₂_meas : Measurable (Function.uncurry F₂))
    (hF₂_supp : ∀ x ω, x ∉ Set.Icc e_min e_max → F₂ x ω = 0)
    {G : ℝ → ℝ} (hF₂_bound : ∀ x ∈ Set.Icc e_min e_max, ∀ ω,
      ‖F₂ x ω‖ ^ 2 * Real.exp (-β * ω / 2) ≤ G ω)
    (hG_int : Integrable G) (t : Fin 4 → ℝ) :
    (∃ C > 0, ∃ c > 0, ∀ᶠ N : ℝ in atTop,
      ‖continuumCross0213 s F₂ N β t‖ ≤ C * Real.exp (-c * N)) ∧
    Tendsto (fun N : ℝ ↦ continuumCross0213 s F₂ N β t) atTop (𝓝 0) := by
  let c_gap : ℝ := (s e_β - β * e_β) - max (-β * e_min) (-β * e_max)
  have hgap_min : -β * e_min < s e_β - β * e_β := by
    have hlt := saddle_free_energy_strict_max hs hconc hbeta hs'' he_min.ne
    linarith
  have hgap_max : -β * e_max < s e_β - β * e_β := by
    have hlt := saddle_free_energy_strict_max hs hconc hbeta hs'' he_max.ne'
    linarith
  have hc_gap : 0 < c_gap := by
    dsimp only [c_gap]; exact sub_pos.mpr (max_lt hgap_min hgap_max)
  have h_num_bound : ∀ N : ℝ, 0 < N →
      ‖∫ E : Fin 2 → ℝ,
        (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) -
          2 * N * s (((E 0 + E 1) / 2) / N)) : ℂ) *
        Complex.exp (Complex.I * (((E 0 - E 1) * (t 0 - t 1 + t 2 - t 3) : ℝ) : ℂ)) *
        F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) ^ 2‖ ≤
      N * (e_max - e_min) * (∫ ω : ℝ, G ω) * Real.exp (N * (s e_β - β * e_β - c_gap)) := by
    intro N hN
    rw [integral_energyToAvgFreq_symm 2]
    let f : ℝ × (Fin 1 → ℝ) → ℂ := fun p ↦
      let E := (energyToAvgFreq 2).symm p
      (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) -
        2 * N * s (((E 0 + E 1) / 2) / N)) : ℂ) *
      Complex.exp (Complex.I * (((E 0 - E 1) * (t 0 - t 1 + t 2 - t 3) : ℝ) : ℂ)) *
      F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) ^ 2
    let b₁ : ℝ → ℝ :=
      (Set.Icc (N * e_min) (N * e_max)).indicator
        (fun _ ↦ Real.exp (N * (s e_β - β * e_β - c_gap)))
    let b₂ : (Fin 1 → ℝ) → ℝ := fun ω ↦ G (ω 0)
    let bound : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ b₁ p.1 * b₂ p.2
    have hb₁_int : Integrable b₁ := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by simp)
    have hb₂_int : Integrable b₂ := by
      have mp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      rw [show b₂ = G ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ) from rfl]
      exact mp.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
        |>.mpr hG_int
    have hbound_int : Integrable bound := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      exact hb₁_int.mul_prod hb₂_int
    have hnorm_le : ∀ p : ℝ × (Fin 1 → ℝ), ‖f p‖ ≤ bound p := by
      rintro ⟨E_plus, ω⟩
      rcases energyToAvgFreq_symm_fin2 E_plus ω with ⟨h0, h1⟩
      dsimp only [f]
      rw [h0, h1]
      have havg : (E_plus + ω 0 / 2 + (E_plus - ω 0 / 2)) / 2 = E_plus := by ring
      have hdiff : E_plus + ω 0 / 2 - (E_plus - ω 0 / 2) = ω 0 := by ring
      rw [havg, hdiff]
      by_cases hx : E_plus / N ∈ Set.Icc e_min e_max
      · have hE_mem : E_plus ∈ Set.Icc (N * e_min) (N * e_max) := by
          rcases hx with ⟨hlo, hhi⟩
          exact ⟨by rw [mul_comm]; exact (le_div_iff₀ hN).mp hlo,
            by rw [mul_comm]; exact (div_le_iff₀ hN).mp hhi⟩
        have hb₁_eq : b₁ E_plus = Real.exp (N * (s e_β - β * e_β - c_gap)) := by
          simp [b₁, hE_mem]
        have hconc2 : N * s ((E_plus + ω 0 / 2) / N) + N * s ((E_plus - ω 0 / 2) / N) -
            2 * N * s (E_plus / N) ≤ 0 := by
          have hs2 := sum_entropy_sub_mul_nonpos (q := 2) hs hconc hN
            ((energyToAvgFreq 2).symm (E_plus, ω))
          simp only [Fin.sum_univ_two, h0, h1] at hs2
          have hsum2 : (E_plus + ω 0 / 2 + (E_plus - ω 0 / 2)) / (2 : ℕ) = E_plus := by
            norm_num
          rw [hsum2] at hs2; linarith [hs2]
        have hlin : -β * (E_plus / N) ≤ s e_β - β * e_β - c_gap := by
          rcases hx with ⟨hlo, hhi⟩
          have hlin1 : -β * (E_plus / N) ≤ max (-β * e_min) (-β * e_max) := by
            rcases le_or_gt 0 β with hβ0 | hβ0
            · exact le_max_of_le_left (by nlinarith)
            · exact le_max_of_le_right (by nlinarith)
          dsimp only [c_gap]; linarith
        have hexp_E : -β * (E_plus + ω 0 / 2) + N * s ((E_plus + ω 0 / 2) / N) +
            N * s ((E_plus - ω 0 / 2) / N) - 2 * N * s (E_plus / N) ≤
            N * (s e_β - β * e_β - c_gap) + (-β * ω 0 / 2) := by
          have h1 : -β * (E_plus + ω 0 / 2) = N * (-β * (E_plus / N)) + (-β * ω 0 / 2) := by
            field_simp [hN.ne']; ring
          have h2 : N * (-β * (E_plus / N)) ≤ N * (s e_β - β * e_β - c_gap) :=
            mul_le_mul_of_nonneg_left hlin hN.le
          linarith
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow]
        have hF_bd := hF₂_bound (E_plus / N) hx (ω 0)
        have hexp_le : Real.exp (-β * (E_plus + ω 0 / 2) + N * s ((E_plus + ω 0 / 2) / N) +
            N * s ((E_plus - ω 0 / 2) / N) - 2 * N * s (E_plus / N)) ≤
            Real.exp (N * (s e_β - β * e_β - c_gap)) * Real.exp (-β * ω 0 / 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_E
        have hmul := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg ‖F₂ (E_plus / N) (ω 0)‖)
        calc Real.exp (-β * (E_plus + ω 0 / 2) + N * s ((E_plus + ω 0 / 2) / N) +
              N * s ((E_plus - ω 0 / 2) / N) - 2 * N * s (E_plus / N)) *
                ‖F₂ (E_plus / N) (ω 0)‖ ^ 2
            ≤ (Real.exp (N * (s e_β - β * e_β - c_gap)) * Real.exp (-β * ω 0 / 2)) *
                ‖F₂ (E_plus / N) (ω 0)‖ ^ 2 := hmul
          _ = Real.exp (N * (s e_β - β * e_β - c_gap)) *
                (‖F₂ (E_plus / N) (ω 0)‖ ^ 2 * Real.exp (-β * ω 0 / 2)) := by ring
          _ ≤ Real.exp (N * (s e_β - β * e_β - c_gap)) * G (ω 0) :=
                mul_le_mul_of_nonneg_left hF_bd (Real.exp_pos _).le
          _ = bound (E_plus, ω) := by simp [bound, b₂, hb₁_eq]
      · rw [hF₂_supp (E_plus / N) (ω 0) hx]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, norm_zero]
        have h0_le : 0 ≤ G (ω 0) :=
          (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le).trans
            (hF₂_bound e_β ⟨he_min.le, he_max.le⟩ (ω 0))
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _) h0_le
    have hnorm_int : ‖∫ p, f p‖ ≤ ∫ p, bound p := by
      have hf_meas : AEStronglyMeasurable f volume := by
        have hmE : Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ (energyToAvgFreq 2).symm p) :=
          (energyToAvgFreq 2).symm.toLinearMap.continuous_of_finiteDimensional
        have hm1 : Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦
            let E := (energyToAvgFreq 2).symm p
            (Real.exp (-β * E 0 + N * s (E 0 / N) + N * s (E 1 / N) -
              2 * N * s (((E 0 + E 1) / 2) / N)) : ℂ) *
            Complex.exp (Complex.I * (((E 0 - E 1) * (t 0 - t 1 + t 2 - t 3) : ℝ) : ℂ))) := by
          refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_)).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_)))
          · exact (((continuous_const.mul ((continuous_apply 0).comp hmE)).add
              (continuous_const.mul (hs.continuous.comp
                (((continuous_apply 0).comp hmE).div_const N)))).add
              (continuous_const.mul (hs.continuous.comp
                (((continuous_apply 1).comp hmE).div_const N)))).sub
              (continuous_const.mul (hs.continuous.comp
                (((((continuous_apply 0).comp hmE).add
                  ((continuous_apply 1).comp hmE)).div_const 2).div_const N)))
          · exact (((continuous_apply 0).comp hmE).sub
              ((continuous_apply 1).comp hmE)).mul continuous_const
        have hm2 : Measurable (fun p : ℝ × (Fin 1 → ℝ) ↦
            let E := (energyToAvgFreq 2).symm p
            F₂ (((E 0 + E 1) / 2) / N) (E 0 - E 1) ^ 2) :=
          (hF₂_meas.comp (((((continuous_apply 0).comp hmE).add
            ((continuous_apply 1).comp hmE)).div_const 2).div_const N |>.measurable.prodMk
            (((continuous_apply 0).comp hmE).sub
              ((continuous_apply 1).comp hmE)).measurable)).pow_const 2
        exact (hm1.measurable.mul hm2).aestronglyMeasurable
      have hf_int : Integrable f := hbound_int.mono' hf_meas (.of_forall hnorm_le)
      exact (norm_integral_le_integral_norm f).trans
        (integral_mono hf_int.norm hbound_int hnorm_le)
    have hbound_val : ∫ p, bound p =
        N * (e_max - e_min) * (∫ ω : ℝ, G ω) * Real.exp (N * (s e_β - β * e_β - c_gap)) := by
      rw [MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul b₁ b₂]
      have hb₁_val : ∫ x : ℝ, b₁ x =
          (N * (e_max - e_min)) * Real.exp (N * (s e_β - β * e_β - c_gap)) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by nlinarith)]
        ring
      have hb₂_val : ∫ ω : Fin 1 → ℝ, b₂ ω = ∫ ω : ℝ, G ω := by
        have mp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
        exact mp.integral_comp' G
      rw [hb₁_val, hb₂_val]; ring
    exact hnorm_int.trans_eq hbound_val
  have hZ_lim := tendsto_laplacePartitionFunction_rescaled hs hconc hbeta hs''
  let cZ : ℝ := Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)) / 2
  have hcZ : 0 < cZ := by
    dsimp only [cZ]; positivity [div_pos Real.two_pi_pos (neg_pos.mpr hs'')]
  have hZ_lower : ∀ᶠ N : ℝ in atTop,
      cZ * Real.sqrt N * Real.exp (N * (s e_β - β * e_β)) ≤ laplacePartitionFunction s N β := by
    have hhalf : cZ < Real.sqrt (2 * Real.pi / (-iteratedDeriv 2 s e_β)) := by
      dsimp only [cZ]
      exact half_lt_self (Real.sqrt_pos.mpr (div_pos Real.two_pi_pos (neg_pos.mpr hs'')))
    filter_upwards [hZ_lim.eventually (lt_mem_nhds hhalf), eventually_ge_atTop (1 : ℝ)]
      with N hN hN1
    have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hdiv : cZ < Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N *
        laplacePartitionFunction s N β := hN
    have h1 := mul_lt_mul_of_pos_right hdiv
      (mul_pos hsqrt_pos (Real.exp_pos (N * (s e_β - β * e_β))))
    have heq : Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N *
        laplacePartitionFunction s N β * (Real.sqrt N * Real.exp (N * (s e_β - β * e_β))) =
        laplacePartitionFunction s N β := by
      have hexp : Real.exp (-N * (s e_β - β * e_β)) * Real.exp (N * (s e_β - β * e_β)) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (-N * (s e_β - β * e_β)) / Real.sqrt N * laplacePartitionFunction s N β *
            (Real.sqrt N * Real.exp (N * (s e_β - β * e_β)))
          = (Real.sqrt N / Real.sqrt N) *
              (Real.exp (-N * (s e_β - β * e_β)) * Real.exp (N * (s e_β - β * e_β))) *
              laplacePartitionFunction s N β := by ring
        _ = laplacePartitionFunction s N β := by rw [div_self hsqrt_pos.ne', hexp]; ring
    rw [heq] at h1; linarith [h1]
  have hsqrt_decay : Tendsto (fun N : ℝ ↦ Real.sqrt N * Real.exp (-(c_gap / 2) * N))
      atTop (𝓝 0) := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hscale : Tendsto (fun N : ℝ ↦ ((c_gap / 2) * N) ^ 1 * Real.exp (-((c_gap / 2) * N)))
        atTop (𝓝 0) :=
      hpow.comp (tendsto_id.const_mul_atTop (half_pos hc_gap))
    have hN_exp : Tendsto (fun N : ℝ ↦ N * Real.exp (-(c_gap / 2) * N)) atTop (𝓝 0) := by
      have hmul := (tendsto_const_nhds (x := (c_gap / 2)⁻¹)).mul hscale
      rw [mul_zero] at hmul
      refine Tendsto.congr' ?_ hmul
      filter_upwards with N
      rw [pow_one, show -(c_gap / 2 * N) = -(c_gap / 2) * N by ring]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (half_pos hc_gap).ne', one_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN_exp ?_ ?_
    · filter_upwards with N; positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
      have hsqrt_le : Real.sqrt N ≤ N := by
        calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = N := Real.sqrt_sq (by linarith)
      exact mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
  let I_G : ℝ := ∫ ω : ℝ, G ω
  have hI_G_nonneg : 0 ≤ I_G := integral_nonneg fun ω ↦
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le).trans
      (hF₂_bound e_β ⟨he_min.le, he_max.le⟩ ω)
  let C₀ : ℝ := max 1 ((e_max - e_min) * I_G / cZ)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound_ev : ∀ᶠ N : ℝ in atTop,
      ‖continuumCross0213 s F₂ N β t‖ ≤ C₀ * Real.exp (-(c_gap / 2) * N) := by
    filter_upwards [hZ_lower, eventually_ge_atTop (1 : ℝ),
      hsqrt_decay.eventually (gt_mem_nhds zero_lt_one)] with N hZN hN1 hsqd
    have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hZ_pos : 0 < laplacePartitionFunction s N β :=
      lt_of_lt_of_le (mul_pos (mul_pos hcZ hsqrt_pos) (Real.exp_pos _)) hZN
    rw [continuumCross0213_apply, norm_mul, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg hZ_pos.le, one_div]
    have hnum := h_num_bound N hNpos
    have hden_inv : (laplacePartitionFunction s N β)⁻¹ ≤
        (cZ * Real.sqrt N * Real.exp (N * (s e_β - β * e_β)))⁻¹ :=
      inv_anti₀ (mul_pos (mul_pos hcZ hsqrt_pos) (Real.exp_pos _)) hZN
    have hmul := mul_le_mul hden_inv hnum (norm_nonneg _) (by positivity)
    have hratio : (cZ * Real.sqrt N * Real.exp (N * (s e_β - β * e_β)))⁻¹ *
        (N * (e_max - e_min) * I_G * Real.exp (N * (s e_β - β * e_β - c_gap))) =
        ((e_max - e_min) * I_G / cZ) * (Real.sqrt N * Real.exp (-(c_gap / 2) * N)) *
          Real.exp (-(c_gap / 2) * N) := by
      have hexp1 : Real.exp (N * (s e_β - β * e_β - c_gap)) =
          Real.exp (N * (s e_β - β * e_β)) * Real.exp (-(c_gap / 2) * N) *
            Real.exp (-(c_gap / 2) * N) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hNsq : N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hNpos.le).symm
      calc (cZ * Real.sqrt N * Real.exp (N * (s e_β - β * e_β)))⁻¹ *
            (N * (e_max - e_min) * I_G * Real.exp (N * (s e_β - β * e_β - c_gap)))
          = (cZ * Real.sqrt N * Real.exp (N * (s e_β - β * e_β)))⁻¹ *
              ((Real.sqrt N * Real.sqrt N) * (e_max - e_min) * I_G *
                (Real.exp (N * (s e_β - β * e_β)) * Real.exp (-(c_gap / 2) * N) *
                  Real.exp (-(c_gap / 2) * N))) := by rw [← hNsq, ← hexp1]
        _ = ((e_max - e_min) * I_G / cZ) * (Real.sqrt N * Real.exp (-(c_gap / 2) * N)) *
              Real.exp (-(c_gap / 2) * N) := by
            field_simp [hcZ.ne', hsqrt_pos.ne', (Real.exp_pos (N * (s e_β - β * e_β))).ne']
    rw [hratio] at hmul
    have hC_step : ((e_max - e_min) * I_G / cZ) *
        (Real.sqrt N * Real.exp (-(c_gap / 2) * N)) ≤ C₀ := by
      have h1 : (e_max - e_min) * I_G / cZ ≤ C₀ := le_max_right _ _
      have h2 : ((e_max - e_min) * I_G / cZ) * (Real.sqrt N * Real.exp (-(c_gap / 2) * N)) ≤
          ((e_max - e_min) * I_G / cZ) * 1 :=
        mul_le_mul_of_nonneg_left hsqd.le (div_nonneg (mul_nonneg (by linarith) hI_G_nonneg) hcZ.le)
      linarith
    exact hmul.trans (mul_le_mul_of_nonneg_right hC_step (Real.exp_pos _).le)
  refine ⟨⟨C₀, hC₀, c_gap / 2, half_pos hc_gap, hbound_ev⟩, ?_⟩
  have hexp_zero : Tendsto (fun N : ℝ ↦ C₀ * Real.exp (-(c_gap / 2) * N)) atTop (𝓝 0) := by
    have hm : Tendsto (fun N : ℝ ↦ (c_gap / 2) * N) atTop atTop :=
      tendsto_id.const_mul_atTop (half_pos hc_gap)
    have ht' : Tendsto (fun N : ℝ ↦ Real.exp (-(c_gap / 2) * N)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).congr fun N ↦
        congrArg Real.exp (neg_mul _ _).symm
    simpa only [mul_zero] using ht'.const_mul C₀
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (.of_forall fun _ ↦ norm_nonneg _) hbound_ev)

end NonCactusSuppression

/-! ### 3. Relative Time Coordinates (`tDiff`, Eq. (13) & SM Sec. 3) -/

section ContinuumLoopCumulant

/-- Relative time coordinates $\Delta t_m = t_m - t_{q-1}$ for $m \in \{0, \dots, q-2\}$. -/
def tDiff (q : ℕ) (t : Fin q → ℝ) (m : Fin (q - 1)) : ℝ :=
  t ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ - t ⟨q - 1, by have := m.isLt; omega⟩

theorem tDiff_def (q : ℕ) (t : Fin q → ℝ) :
    tDiff q t = fun m ↦ t ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
      t ⟨q - 1, by have := m.isLt; omega⟩ := by
  ext m; rw [tDiff]

@[simp]
theorem tDiff_apply (q : ℕ) (t : Fin q → ℝ) (m : Fin (q - 1)) :
    tDiff q t m = t ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
      t ⟨q - 1, by have := m.isLt; omega⟩ := by
  rw [tDiff]

theorem tDiff_of_last_eq_zero {q : ℕ} [NeZero q] (t : Fin q → ℝ)
    (hlast : t ⟨q - 1, Nat.sub_lt (NeZero.pos q) zero_lt_one⟩ = 0) (m : Fin (q - 1)) :
    tDiff q t m = t ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ := by
  simp [hlast]

theorem tDiff_two (t : Fin 2 → ℝ) (m : Fin 1) :
    tDiff 2 t m = t 0 - t 1 := by
  fin_cases m; simp [tDiff]

private lemma nat_sum_sub_succ : ∀ (k : ℕ) (f : ℕ → ℝ),
    (∑ m ∈ Finset.range k, (f m - f (m + 1))) = f 0 - f k
  | 0, _ => by simp
  | k + 1, f => by
    rw [Finset.sum_range_succ, nat_sum_sub_succ k f]
    ring

theorem sum_omega_mul_eq_sum_tDiff {q : ℕ} [NeZero q] (e t : Fin q → ℝ) :
    ∑ r : Fin q, (e r - e (r + 1)) * t r =
      ∑ m : Fin (q - 1),
        (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ - e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) *
          tDiff q t m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have htele : ∑ m : Fin k, (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
      e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) = e 0 - e (Fin.last k) := by
    let f : ℕ → ℝ := fun n ↦ if h : n < k + 1 then e ⟨n, h⟩ else 0
    have hsum : (∑ m : Fin k, (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
        e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) =
        ∑ m ∈ Finset.range k, (f m - f (m + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm1 : m.val < k + 1 := Nat.lt_of_lt_pred m.isLt
      have hm2 : m.val + 1 < k + 1 := Nat.add_lt_of_lt_sub m.isLt
      simp only [f, hm1, hm2, ↓reduceDIte]
    rw [hsum, nat_sum_sub_succ]
    simp only [f, Nat.zero_lt_succ, ↓reduceDIte, Nat.lt_add_one]
    rfl
  rw [Fin.sum_univ_castSucc]
  have hlast : e (Fin.last k + 1) = e 0 := congrArg e (Fin.ext (by simp))
  have hm_eq : ∑ m : Fin k, (e m.castSucc - e (m.castSucc + 1)) * t m.castSucc =
      ∑ m : Fin k, (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
        e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) * t ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm1 : m.castSucc + 1 = ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ :=
      Fin.ext (by rw [Fin.val_add_one, ite_eq_right m.castSucc_lt_last.ne]; rfl)
    rw [hm1]; rfl
  have hrhs : ∑ m : Fin k, (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
      e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) * tDiff k.succ t m =
      (∑ m : Fin k, (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
        e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) * t ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩) -
      (∑ m : Fin k, (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
        e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) * t (Fin.last k) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have htlast : t ⟨k.succ - 1, by have := m.isLt; omega⟩ = t (Fin.last k) :=
      congrArg t (Fin.ext (by simp))
    rw [tDiff_apply, htlast, mul_sub]
  rw [hm_eq, hlast]
  change _ = ∑ m : Fin k,
      (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ - e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) *
        tDiff k.succ t m
  rw [hrhs, htele]; ring

end ContinuumLoopCumulant

end Papers.arxiv_2204_11679

end
