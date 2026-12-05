module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00336.Defs
public import Papers.arxiv_2205_00336.ExtendedStein
public import Papers.arxiv_2205_00336.OracleAndRisk
public import Papers.arxiv_2205_00336.PwlImplementation
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Compiled-Source Discrepancy Counterexamples for `arXiv:2205.00336`

Formalizes eight counterexamples on canonical carriers witnessing subtle discrepancies in the
compiled statements of `arXiv:2205.00336` (`paper.tex`) under standard Lean axioms:

1. `erratum_extendedSL_shift_mismatch`: argument-shift discrepancy `g(Z - μ)` vs `g(Z)` in
   Proposition `\ref{prop-extendedSL}` (`paper.tex:261-267`).
2. `erratum_extendedSL_cantor_singular`: singular continuous component (`TauCeti.cantorFunction`)
   omitted in Proposition `\ref{prop-extendedSL}` (`paper.tex:261-267`).
3. `erratum_biasedRiskRaw_cantor_strictly_beats_pwc`: the literal deriv-plus-jump objective
   `biasedRiskRaw` (`paper.tex:277-284`, `\eqref{risk-biasedEstimate}`) assigns zero penalty to the
   Cantor function, strictly undercutting every monotone piecewise-constant rule in `n = 2`.
4. `erratum_pwl_implementation_knot_lower_bound`: `sawtoothOverfit` at `n = 6` lies in
   `classD1` and requires at least `10 > 6 + 3` knots for any continuous piecewise-linear surrogate
   matching sample values and total right-derivative penalty (`\ref{thrm-pwl-implementation}`).
5. `erratum_penaltyAbsorption_wrong_sign`: using `- n σ² w_h` instead of `+ n σ² w_h` in
   `\eqref{eq-penaltyabsorption}` (`paper.tex:314-321`) produces a PAVA target exiting
   `[min x, max x]` and strictly worse `biasedRisk` than the constant rule `1 / 2`.
6. `erratum_pwc_implementation_classC0`: a three-piece step function in `classC0` strictly improves
   on `pwcApproximant` for every knot `t 0 ∈ [0, 1]` (`paper.tex:337`, Corollary
   `\ref{corollary-pwc-rate}`).
7. `erratum_pwl_implementation_right_endpoint_slope`: for `n = 1` and `x = ![0]`, `g(t) =
   max (-1) (min 1 t)` lies in `classD1` with `rightDeriv g (x 0) = 1` and `deriv g (x 0) = 1`,
   whereas any piecewise-linear surrogate constant above `sampleMax hn x` has
   `rightDeriv g_tilde (x 0) = 0` and `deriv g_tilde (x 0) = 0` (`paper.tex:184-187`).
8. `erratum_pwc_knot_at_boundary`: for `n = 3`, `x = ![0, 1, 2]`, and `h = 2`, `kdeEst 2 x` is
   strictly increasing on `[0, 1]`, placing its unique minimizer on `[x 0, x 1]` at `x 0 = 0`,
   where the closed-halfline formula `\mathbf{1}(u \ge t_k)` (`paper.tex:307`) shifts the value
   at `x 0` to `d_vec 1` (`paper.tex:297-313`).
-/

@[expose] public section

namespace Papers.arxiv_2205_00336

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### Helper Lemmas -/

section Helpers

private lemma eVariationOn_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun ⟨p, u, hu, hus⟩ ↦ ?_
  have hstep : ∀ k ∈ Finset.range p,
      edist ((f + g) (u (k + 1))) ((f + g) (u k)) ≤
        edist (f (u (k + 1))) (f (u k)) + edist (g (u (k + 1))) (g (u k)) := fun k _ ↦ by
    simp only [Pi.add_apply, edist_dist, Real.dist_eq]
    rw [show (f (u (k + 1)) + g (u (k + 1))) - (f (u k) + g (u k)) =
      (f (u (k + 1)) - f (u k)) + (g (u (k + 1)) - g (u k)) by ring]
    exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
  calc ∑ k ∈ Finset.range p, edist ((f + g) (u (k + 1))) ((f + g) (u k))
      ≤ ∑ k ∈ Finset.range p,
          (edist (f (u (k + 1))) (f (u k)) + edist (g (u (k + 1))) (g (u k))) :=
        Finset.sum_le_sum hstep
    _ = (∑ k ∈ Finset.range p, edist (f (u (k + 1))) (f (u k))) +
          (∑ k ∈ Finset.range p, edist (g (u (k + 1))) (g (u k))) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma eVariationOn_sub_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (f - g) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun ⟨p, u, hu, hus⟩ ↦ ?_
  have hstep : ∀ k ∈ Finset.range p,
      edist ((f - g) (u (k + 1))) ((f - g) (u k)) ≤
        edist (f (u (k + 1))) (f (u k)) + edist (g (u (k + 1))) (g (u k)) := fun k _ ↦ by
    simp only [Pi.sub_apply, edist_dist, Real.dist_eq]
    rw [show (f (u (k + 1)) - g (u (k + 1))) - (f (u k) - g (u k)) =
      (f (u (k + 1)) - f (u k)) - (g (u (k + 1)) - g (u k)) by ring]
    exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans_eq
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
  calc ∑ k ∈ Finset.range p, edist ((f - g) (u (k + 1))) ((f - g) (u k))
      ≤ ∑ k ∈ Finset.range p,
          (edist (f (u (k + 1))) (f (u k)) + edist (g (u (k + 1))) (g (u k))) :=
        Finset.sum_le_sum hstep
    _ = (∑ k ∈ Finset.range p, edist (f (u (k + 1))) (f (u k))) +
          (∑ k ∈ Finset.range p, edist (g (u (k + 1))) (g (u k))) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma eVariationOn_sum_le {ι : Type*} (t : Finset ι) (f : ι → ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (∑ i ∈ t, f i) s ≤ ∑ i ∈ t, eVariationOn (f i) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
      (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self (0 : ℝ)]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (eVariationOn_add_le (f a) (∑ i ∈ t, f i) s).trans (add_le_add le_rfl ih)

private lemma eVariationOn_const_add (c : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t ↦ c + f t) s = eVariationOn f s := by
  refine le_antisymm (iSup_le fun ⟨p, u, hu, hus⟩ ↦ ?_) (iSup_le fun ⟨p, u, hu, hus⟩ ↦ ?_)
  · calc ∑ k ∈ Finset.range p, edist (c + f (u (k + 1))) (c + f (u k))
        = ∑ k ∈ Finset.range p, edist (f (u (k + 1))) (f (u k)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [edist_dist, Real.dist_eq, add_sub_add_left_eq_sub]
      _ ≤ eVariationOn f s := eVariationOn.sum_le hu hus
  · calc ∑ k ∈ Finset.range p, edist (f (u (k + 1))) (f (u k))
        = ∑ k ∈ Finset.range p, edist ((fun t ↦ c + f t) (u (k + 1)))
            ((fun t ↦ c + f t) (u k)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [edist_dist, Real.dist_eq, add_sub_add_left_eq_sub]
      _ ≤ eVariationOn (fun t ↦ c + f t) s :=
          eVariationOn.sum_le (f := fun t ↦ c + f t) hu hus

private lemma eVariationOn_monotone_le {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ}
    (hbd : ∀ t, f t ∈ Icc a b) : eVariationOn f univ ≤ ENNReal.ofReal (b - a) := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p hp ↦ ?_
  rw [univ_inter, show eVariationOn f (Icc p.1 p.2) = ENNReal.ofReal (f p.2 - f p.1) from by
    simpa [dist_eq_norm, Real.norm_of_nonneg (sub_nonneg.mpr (hf hp.2.2))] using
      (hf.monotoneOn univ).eVariationOn_eq (mem_univ p.1) (mem_univ p.2)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(hbd p.1).1, (hbd p.2).2])

private lemma boundedVariationOn_indicator_Ici (t₀ c : ℝ) (hc : 0 ≤ c) :
    BoundedVariationOn (Set.indicator (Ici t₀) (fun _ ↦ c)) univ := by
  have hm : Monotone (Set.indicator (Ici t₀) (fun _ ↦ c)) := fun x y hxy ↦ by
    simp only [indicator_apply, mem_Ici]; split_ifs with h1 h2 h2 <;> linarith
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (eVariationOn_monotone_le hm (a := 0) (b := c) fun t ↦ by
      simp only [indicator_apply, mem_Ici, mem_Icc]
      split_ifs <;> exact ⟨by linarith, by linarith⟩)

private lemma eVariationOn_indicator_Ici_le (t₀ c : ℝ) (hc : 0 ≤ c) :
    eVariationOn (Set.indicator (Ici t₀) (fun _ ↦ c)) univ ≤ ENNReal.ofReal c := by
  have hm : Monotone (Set.indicator (Ici t₀) (fun _ ↦ c)) := fun x y hxy ↦ by
    simp only [indicator_apply, mem_Ici]; split_ifs with h1 h2 h2 <;> linarith
  simpa using eVariationOn_monotone_le hm (a := 0) (b := c) fun t ↦ by
    simp only [indicator_apply, mem_Ici, mem_Icc]
    split_ifs <;> exact ⟨by linarith, by linarith⟩

private lemma rightLim_indicator_Ici (t₀ x : ℝ) :
    Function.rightLim (Set.indicator (Ici t₀) (fun _ : ℝ ↦ (1 : ℝ))) x =
      if t₀ ≤ x then 1 else 0 := by
  have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨x + 1, lt_add_one x⟩
  by_cases hx : t₀ ≤ x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    exact rightLim_eq_of_tendsto (Tendsto.congr' (Eventually.mono self_mem_nhdsWithin fun u hu ↦
      (indicator_of_mem (hx.trans hu.le) _).symm) tendsto_const_nhds)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    exact rightLim_eq_of_tendsto (Tendsto.congr' (Eventually.mono
      (nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hx))) fun u hu ↦
      (indicator_of_notMem (not_le.mpr hu) _).symm) tendsto_const_nhds)

private lemma leftLim_indicator_Ici (t₀ x : ℝ) :
    Function.leftLim (Set.indicator (Ici t₀) (fun _ : ℝ ↦ (1 : ℝ))) x =
      if t₀ < x then 1 else 0 := by
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨x - 1, sub_one_lt x⟩
  by_cases hx : t₀ < x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    exact leftLim_eq_of_tendsto (Tendsto.congr' (Eventually.mono
      (nhdsWithin_le_nhds (Ioi_mem_nhds hx)) fun u hu ↦
      (indicator_of_mem hu.le _).symm) tendsto_const_nhds)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    exact leftLim_eq_of_tendsto (Tendsto.congr' (Eventually.mono self_mem_nhdsWithin fun u hu ↦
      (indicator_of_notMem (not_le.mpr (hu.trans_le (not_lt.mp hx))) _).symm) tendsto_const_nhds)

private lemma deriv_indicator_Ici_zero_ae (t₀ : ℝ) :
    deriv (Set.indicator (Ici t₀) (fun _ : ℝ ↦ (1 : ℝ))) =ᵐ[volume] 0 := by
  refine (measure_eq_zero_iff_ae_notMem.mp
    ((Set.finite_singleton t₀).countable.measure_zero volume)).mono fun u hu ↦ ?_
  have hne : u ≠ t₀ := by simpa using hu
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : Set.indicator (Ici t₀) (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 u] fun _ ↦ 0 :=
      Eventually.mono (Iio_mem_nhds hlt) fun v hv ↦ indicator_of_notMem (not_le.mpr hv) _
    exact ((hasDerivAt_const u 0).congr_of_eventuallyEq hev).deriv
  · have hev : Set.indicator (Ici t₀) (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 u] fun _ ↦ 1 :=
      Eventually.mono (Ioi_mem_nhds hgt) fun v hv ↦ indicator_of_mem hv.le _
    exact ((hasDerivAt_const u 1).congr_of_eventuallyEq hev).deriv

private lemma gaussianReal_absolutelyContinuous (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianReal μ (sigmaSq σ) ≪ volume := by
  rw [gaussianReal_of_var_ne_zero μ (sigmaSq_ne_zero_iff.mpr hσ.ne')]
  exact withDensity_absolutelyContinuous _ _

private lemma rightDeriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) :
    0 ≤ rightDeriv f x := by
  rw [rightDeriv_def]
  by_cases hd : DifferentiableWithinAt ℝ f (Ici x) x
  · have htend := hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
    rw [show Ici x \ {x} = Ioi x by ext t; simp [lt_iff_le_and_ne]] at htend
    have hnn : ∀ᶠ t in 𝓝[>] x, 0 ≤ slope f x t :=
      Eventually.mono self_mem_nhdsWithin fun t ht ↦ by
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hf ht.le)) (sub_pos.mpr ht).le
    have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨x + 1, lt_add_one x⟩
    exact ge_of_tendsto htend hnn
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd]

end Helpers

/-! ### 1. Extended Stein's Lemma Counterexamples (`prop-extendedSL`) -/

section ExtendedSteinErrata

/-- Argument-shift discrepancy in Proposition `\ref{prop-extendedSL}` (`paper.tex:261-267`): for
`Z ~ N(1, 1)` and the unit step `g = 1_{[0, ∞)}`, the left-hand side
`(σ ^ 2)⁻¹ * E[(Z - 1) * g (Z - 1)]` evaluates `phiSigma 1 0`, whereas the right-hand jump sum
`E[g'(Z - 1)] + ∑' t, phiSigma 1 (t - 1) * (g(t+) - g(t-))` evaluates `phiSigma 1 (-1)`. -/
theorem erratum_extendedSL_shift_mismatch :
    let Z : ℝ → ℝ := id
    let μ : ℝ := 1
    let σ : ℝ := 1
    let P : Measure ℝ := gaussianReal μ (sigmaSq σ)
    let g : ℝ → ℝ := Set.indicator (Ici 0) (fun _ ↦ 1)
    HasLaw Z (gaussianReal μ (sigmaSq σ)) P ∧
      BoundedVariationOn g univ ∧
      Integrable (deriv g) P ∧
      σ ^ (-2 : ℤ) * ∫ ω, (Z ω - μ) * g (Z ω - μ) ∂P ≠
        (∫ ω, deriv g (Z ω - μ) ∂P) +
          ∑' t : ℝ, phiSigma σ (t - μ) * (Function.rightLim g t - Function.leftLim g t) := by
  intro Z μ σ P g
  have hlaw : HasLaw Z (gaussianReal μ (sigmaSq σ)) P := ⟨aemeasurable_id, Measure.map_id⟩
  have hbv : BoundedVariationOn g univ := boundedVariationOn_indicator_Ici 0 1 zero_le_one
  have hac : P ≪ volume := gaussianReal_absolutelyContinuous μ zero_lt_one
  have hderiv_ae : deriv g =ᵐ[P] 0 := hac (deriv_indicator_Ici_zero_ae 0)
  have hint : Integrable (deriv g) P := (integrable_zero ℝ ℝ P).congr hderiv_ae.symm
  refine ⟨hlaw, hbv, hint, ?_⟩
  have hlaw_shift : HasLaw (fun ω ↦ ω - 1) (gaussianReal 0 (sigmaSq 1)) P := by
    refine ⟨(measurable_id.sub_const 1).aemeasurable, ?_⟩
    simpa [P, μ, σ] using gaussianReal_map_sub_const (μ := (1 : ℝ)) (v := sigmaSq 1) 1
  have hlhs : σ ^ (-2 : ℤ) * ∫ ω, (Z ω - μ) * g (Z ω - μ) ∂P = phiSigma 1 0 := by
    have hstein := extended_stein_lemma_stieltjes zero_lt_one hlaw_shift hbv
    simpa [Z, μ, σ, g] using hstein
  have hderiv_shift : (fun ω ↦ deriv g (Z ω - μ)) =ᵐ[P] 0 := by
    have hmp : MeasurePreserving (fun ω ↦ ω - (1 : ℝ)) P (gaussianReal 0 (sigmaSq 1)) :=
      ⟨measurable_id.sub_const 1, hlaw_shift.map_eq⟩
    have h0 : deriv g =ᵐ[gaussianReal 0 (sigmaSq 1)] 0 :=
      (gaussianReal_absolutelyContinuous 0 zero_lt_one) (deriv_indicator_Ici_zero_ae 0)
    exact hmp.quasiMeasurePreserving.ae_eq_comp h0
  have hint_shift : ∫ ω, deriv g (Z ω - μ) ∂P = 0 := by
    rw [integral_congr_ae hderiv_shift]; simp
  have hjump_sum :
      ∑' t : ℝ, phiSigma σ (t - μ) * (Function.rightLim g t - Function.leftLim g t) =
        phiSigma 1 (-1) := by
    have hpt : (fun t : ℝ ↦ phiSigma σ (t - μ) * (Function.rightLim g t - Function.leftLim g t)) =
        fun t ↦ if t = 0 then phiSigma 1 (-1) else 0 := funext fun t ↦ by
      rw [rightLim_indicator_Ici 0 t, leftLim_indicator_Ici 0 t]
      by_cases ht : t = 0
      · subst ht; simp [σ, μ]
      · rcases lt_or_gt_of_ne ht with hlt | hgt
        · simp [not_le.mpr hlt, not_lt.mpr hlt.le, ht]
        · simp [hgt.le, hgt, ht]
    rw [hpt, tsum_ite_eq]
  rw [hlhs, hint_shift, zero_add, hjump_sum, phiSigma_eq, phiSigma_eq]
  have hpos : 0 < (√(2 * π * 1 ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  intro heq
  have hexp : Real.exp (-(0 : ℝ) ^ 2 / (2 * 1 ^ 2)) = Real.exp (-(-1 : ℝ) ^ 2 / (2 * 1 ^ 2)) :=
    mul_left_cancel₀ hpos.ne' heq
  rw [Real.exp_eq_exp] at hexp
  norm_num at hexp

/-- Singular continuous omission in Proposition `\ref{prop-extendedSL}` (`paper.tex:261-267`):
for `Z ~ N(0, 1)` and `g = TauCeti.cantorFunction`, `g` is continuous of bounded variation with
`deriv g = 0` a.e., so the derivative and jump terms both vanish while `E[Z * g(Z)] > 0`. -/
theorem erratum_extendedSL_cantor_singular :
    let Z : ℝ → ℝ := id
    let μ : ℝ := 0
    let σ : ℝ := 1
    let P : Measure ℝ := gaussianReal μ (sigmaSq σ)
    let g : ℝ → ℝ := TauCeti.cantorFunction
    HasLaw Z (gaussianReal μ (sigmaSq σ)) P ∧
      BoundedVariationOn g univ ∧
      Continuous g ∧
      deriv g =ᵐ[volume] 0 ∧
      Integrable (deriv g) P ∧
      σ ^ (-2 : ℤ) * ∫ ω, (Z ω - μ) * g (Z ω - μ) ∂P ≠
        (∫ ω, deriv g (Z ω - μ) ∂P) +
          ∑' t : ℝ, phiSigma σ (t - μ) * (Function.rightLim g t - Function.leftLim g t) := by
  intro Z μ σ P g
  have hlaw : HasLaw Z (gaussianReal μ (sigmaSq σ)) P := ⟨aemeasurable_id, Measure.map_id⟩
  have hbv : BoundedVariationOn g univ := TauCeti.boundedVariationOn_cantorFunction
  have hcont : Continuous g := TauCeti.continuous_cantorFunction
  have hderiv_ae_vol : deriv g =ᵐ[volume] 0 :=
    TauCeti.ae_hasDerivAt_cantorFunction.mono fun _ h ↦ h.deriv
  have hac : P ≪ volume := gaussianReal_absolutelyContinuous μ zero_lt_one
  have hderiv_ae_P : deriv g =ᵐ[P] 0 := hac hderiv_ae_vol
  have hint : Integrable (deriv g) P := (integrable_zero ℝ ℝ P).congr hderiv_ae_P.symm
  refine ⟨hlaw, hbv, hcont, hderiv_ae_vol, hint, ?_⟩
  have hrhs_deriv : ∫ ω, deriv g (Z ω - μ) ∂P = 0 := by
    have h0 : (fun ω ↦ deriv g (Z ω - μ)) =ᵐ[P] 0 := by simpa [Z, μ] using hderiv_ae_P
    rw [integral_congr_ae h0]; simp
  have hrhs_jump :
      ∑' t : ℝ, phiSigma σ (t - μ) * (Function.rightLim g t - Function.leftLim g t) = 0 := by
    have h0 : ∀ t : ℝ, phiSigma σ (t - μ) * (Function.rightLim g t - Function.leftLim g t) = 0 :=
      fun t ↦ by
        rw [hcont.continuousAt.continuousWithinAt.rightLim_eq,
          hcont.continuousAt.continuousWithinAt.leftLim_eq, sub_self, mul_zero]
    simp [h0]
  have hint_prod : Integrable (fun ω ↦ ω * g ω) P := by
    refine (TauCeti.Probability.integrable_abs_gaussianReal μ (sigmaSq σ)).mono'
      (continuous_id.mul hcont).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.cantorFunction_nonneg ω)]
    exact mul_le_of_le_one_right (abs_nonneg ω) (TauCeti.cantorFunction_le_one ω)
  have hnn : ∀ ω : ℝ, 0 ≤ ω * g ω := fun ω ↦ by
    rcases le_or_gt ω 0 with hω | hω
    · dsimp only [g]; rw [TauCeti.cantorFunction_of_nonpos hω, mul_zero]
    · exact mul_nonneg hω.le (TauCeti.cantorFunction_nonneg ω)
  have hP_pos : 0 < ∫ ω in Icc (1 : ℝ) 2, (1 : ℝ) ∂P := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top P _⟩
    have hP_eq : P = volume.withDensity (gaussianPDF 0 (sigmaSq 1)) :=
      gaussianReal_of_var_ne_zero 0 (sigmaSq_ne_zero_iff.mpr one_ne_zero)
    rw [hP_eq, withDensity_apply _ measurableSet_Icc]
    have hlow : ENNReal.ofReal (gaussianPDFReal 0 (sigmaSq 1) 2) * volume (Icc (1 : ℝ) 2) ≤
        ∫⁻ x in Icc (1 : ℝ) 2, gaussianPDF 0 (sigmaSq 1) x := by
      rw [← setLIntegral_const (Icc (1 : ℝ) 2) (ENNReal.ofReal (gaussianPDFReal 0 (sigmaSq 1) 2))]
      refine setLIntegral_mono (measurable_gaussianPDF _ _) fun x hx ↦ ?_
      rw [gaussianPDF_def]
      exact ENNReal.ofReal_le_ofReal
        (TauCeti.Probability.antitoneOn_gaussianPDFReal 0 (sigmaSq 1)
          (mem_Ici.mpr (le_trans zero_le_one hx.1)) (by norm_num) hx.2)
    have hpos1 : (0 : ℝ≥0∞) < ENNReal.ofReal (gaussianPDFReal 0 (sigmaSq 1) 2) :=
      ENNReal.ofReal_pos.mpr
        (gaussianPDFReal_pos 0 (sigmaSq 1) 2 (sigmaSq_ne_zero_iff.mpr one_ne_zero))
    have hpos2 : (0 : ℝ≥0∞) < volume (Icc (1 : ℝ) 2) := by simp [Real.volume_Icc]
    exact lt_of_lt_of_le (ENNReal.mul_pos hpos1.ne' hpos2.ne') hlow
  have hge_one : ∫ ω in Icc (1 : ℝ) 2, (1 : ℝ) ∂P ≤ ∫ ω in Icc (1 : ℝ) 2, ω * g ω ∂P :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) hint_prod.integrableOn
      measurableSet_Icc fun ω hω ↦ by
        dsimp only [g]; rw [TauCeti.cantorFunction_of_one_le hω.1, mul_one]; exact hω.1
  have hle_full : ∫ ω in Icc (1 : ℝ) 2, ω * g ω ∂P ≤ ∫ ω, ω * g ω ∂P :=
    setIntegral_le_integral hint_prod (ae_of_all _ hnn)
  have hlhs_pos : 0 < σ ^ (-2 : ℤ) * ∫ ω, (Z ω - μ) * g (Z ω - μ) ∂P := by
    simpa [Z, μ, σ] using hP_pos.trans_le (hge_one.trans hle_full)
  rw [hrhs_deriv, hrhs_jump, add_zero]
  exact hlhs_pos.ne'

end ExtendedSteinErrata

/-! ### 2. `biasedRiskRaw` vs `biasedRisk` on Cantor Function -/

section BiasedRiskRawCantor

/-- For `n = 2`, `x = ![0, 1]`, `σ = 1`, `h = 1`, `b = 1`, `TauCeti.cantorFunction` belongs to
`classD0` and achieves `biasedRiskRaw 1 1 cantorFunction x = -1`, strictly below `biasedRisk 1 1`
(and `biasedRiskRaw 1 1`) of every monotone piecewise-constant function with knot in `[0, 1]`. -/
theorem erratum_biasedRiskRaw_cantor_strictly_beats_pwc :
    let hn : 0 < 2 := by norm_num
    let x : Fin 2 → ℝ := ![0, 1]
    let g : ℝ → ℝ := TauCeti.cantorFunction
    g ∈ classD0 hn 1 x ∧
      biasedRiskRaw 1 1 g x = -1 ∧
      ∀ (d_vec : Fin 2 → ℝ), Monotone d_vec →
        ∀ (t : Fin 1 → ℝ), t 0 ∈ Icc (0 : ℝ) 1 →
          (-1 : ℝ) < biasedRisk 1 1 (pwcFromVec hn x t d_vec) x ∧
            biasedRisk 1 1 (pwcFromVec hn x t d_vec) x =
              biasedRiskRaw 1 1 (pwcFromVec hn x t d_vec) x := by
  intro hn x g
  have hmin : sampleMin hn x = 0 := by
    refine le_antisymm (sampleMin_le hn x 0) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    fin_cases i <;> norm_num [x]
  have hmax : sampleMax hn x = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (le_sampleMax hn x 1)
    fin_cases i <;> norm_num [x]
  have hg_mem : g ∈ classD0 hn 1 x := by
    rw [mem_classD0_iff]
    refine ⟨fun u ↦ ⟨by linarith [TauCeti.cantorFunction_nonneg u],
        by linarith [TauCeti.cantorFunction_le_one u]⟩, TauCeti.monotone_cantorFunction⟩
  have hg_raw : biasedRiskRaw 1 1 g x = -1 := by
    rw [biasedRiskRaw_def]
    have hfit : ∑ i : Fin 2, (x i - g (x i)) ^ 2 = 0 := by
      rw [Fin.sum_univ_two]
      simp [x, g]
    have hderiv_ae : (fun u ↦ deriv g u * kdeEst 1 x u) =ᵐ[volume] 0 :=
      TauCeti.ae_hasDerivAt_cantorFunction.mono fun u hu ↦ by
        dsimp only [g]; rw [hu.deriv, zero_mul]; rfl
    have hint_zero : ∫ u, deriv g u * kdeEst 1 x u = 0 := by
      rw [integral_congr_ae hderiv_ae]; simp
    have hjump_zero :
        ∑' u : ℝ, kdeEst 1 x u * (Function.rightLim g u - Function.leftLim g u) = 0 := by
      have h0 : ∀ u : ℝ, kdeEst 1 x u * (Function.rightLim g u - Function.leftLim g u) = 0 :=
        fun u ↦ by
          rw [TauCeti.continuous_cantorFunction.continuousAt.continuousWithinAt.rightLim_eq,
            TauCeti.continuous_cantorFunction.continuousAt.continuousWithinAt.leftLim_eq,
            sub_self, mul_zero]
      simp [h0]
    rw [hfit, hint_zero, hjump_zero]
    norm_num
  refine ⟨hg_mem, hg_raw, fun d_vec hd_mono t ht ↦ ?_⟩
  have hx : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [x]
  have ht' : ∀ k : Fin 1, t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩) := fun k ↦ by
    fin_cases k; simpa [x] using ht
  have heq_raw := biasedRisk_pwcFromVec_eq_biasedRiskRaw 1 1 hn x t d_vec
  refine ⟨?_, heq_raw⟩
  rw [biasedRisk_def, stieltjesPenalty_pwcFromVec]
  simp_rw [fun i ↦ pwcFromVec_apply_sample hn hx ht' d_vec i]
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  rw [show (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 from rfl,
    show (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl]
  have hkde : 0 < kdeEst 1 x (t 0) := kdeEst_pos hn zero_lt_one x (t 0)
  have hd_diff : 0 ≤ d_vec 1 - d_vec 0 := sub_nonneg.mpr (hd_mono (by decide : (0 : Fin 2) ≤ 1))
  have hstrict : 0 < (2 : ℝ)⁻¹ * ((x 0 - d_vec 0) ^ 2 + (x 1 - d_vec 1) ^ 2) +
      2 * 1 ^ 2 * ((d_vec 1 - d_vec 0) * kdeEst 1 x (t 0)) := by
    by_cases h0 : d_vec 0 = 0
    · by_cases h1 : d_vec 1 = 1
      · simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, sub_zero, sub_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
          one_pow, mul_one, one_mul]
        linarith
      · have hpos : 0 < (x 1 - d_vec 1) ^ 2 :=
          sq_pos_of_ne_zero (by simp [x, sub_ne_zero, Ne.symm h1])
        nlinarith [mul_nonneg hd_diff hkde.le]
    · have hpos : 0 < (x 0 - d_vec 0) ^ 2 := by
        simp only [x, Matrix.cons_val_zero]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h0))
      nlinarith [mul_nonneg hd_diff hkde.le]
  linarith

end BiasedRiskRawCantor

/-! ### 3. Knot Lower Bound for Piecewise-Linear Surrogates (`thrm-pwl-implementation`) -/

section PwlKnotLowerBound

private lemma rightDeriv_eq_slope_of_affine_Icc {f : ℝ → ℝ} {a b m c : ℝ} (hab : a < b)
    (haff : ∀ t ∈ Icc a b, f t = m * t + c) : rightDeriv f a = m := by
  have hev : f =ᶠ[𝓝[Ici a] a] fun t ↦ m * t + c := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab), self_mem_nhdsWithin] with t htb hta
    exact haff t ⟨hta, htb.le⟩
  have hd : HasDerivWithinAt (fun t ↦ m * t + c) m (Ici a) a := by
    simpa using (((hasDerivAt_id a).const_mul m).add_const c).hasDerivWithinAt
  rw [rightDeriv_def]
  exact (hd.congr_of_eventuallyEq hev (haff a (left_mem_Icc.mpr hab.le))).derivWithin
    (uniqueDiffWithinAt_Ici a)

private lemma sawtoothRamp_formula (u v t : ℝ) (huv : u < v) :
    max (0 : ℝ) (min 1 ((t - u) / (v - u))) =
      if t ≤ u then 0 else if t < v then (t - u) / (v - u) else 1 := by
  split_ifs with h1 h2
  · exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_pos.mpr huv).le))
  · have hpos : 0 ≤ (t - u) / (v - u) :=
      div_nonneg (sub_nonneg.mpr (lt_of_not_ge h1).le) (sub_pos.mpr huv).le
    have hle1 : (t - u) / (v - u) ≤ 1 := (div_le_one (sub_pos.mpr huv)).mpr (by linarith)
    rw [min_eq_right hle1, max_eq_right hpos]
  · have hge1 : 1 ≤ (t - u) / (v - u) := (one_le_div (sub_pos.mpr huv)).mpr (by linarith)
    rw [min_eq_left hge1, max_eq_right zero_le_one]

private lemma sawtoothRamp_hasDerivWithinAt (u v t : ℝ) (huv : u < v) :
    HasDerivWithinAt (fun s ↦ max (0 : ℝ) (min 1 ((s - u) / (v - u))))
      (Set.indicator (Ico u v) (fun _ ↦ (v - u)⁻¹) t) (Ici t) t := by
  by_cases htu : t < u
  · have hev : (fun s ↦ max (0 : ℝ) (min 1 ((s - u) / (v - u)))) =ᶠ[𝓝[Ici t] t] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htu)] with s hs
      rw [sawtoothRamp_formula u v s huv, ite_eq_left_iff.mpr fun h ↦ absurd hs.le h]
    rw [indicator_of_notMem (show t ∉ Ico u v from fun h ↦ htu.not_ge h.1)]
    exact (hasDerivWithinAt_const t (Ici t) 0).congr_of_eventuallyEq hev
      (by rw [sawtoothRamp_formula u v t huv, ite_eq_left_iff.mpr fun h ↦ absurd htu.le h])
  · by_cases htv : t < v
    · have hu_le : u ≤ t := not_lt.mp htu
      have hev : (fun s ↦ max (0 : ℝ) (min 1 ((s - u) / (v - u)))) =ᶠ[𝓝[Ici t] t]
          fun s ↦ (s - u) / (v - u) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htv), self_mem_nhdsWithin] with s hsv hst
        have hsu : u ≤ s := hu_le.trans hst
        rw [sawtoothRamp_formula u v s huv]
        by_cases h1 : s ≤ u
        · have : s = u := le_antisymm h1 hsu; subst this; simp
        · simp [h1, mem_Iio.mp hsv]
      have hd : HasDerivWithinAt (fun s ↦ (s - u) / (v - u)) (v - u)⁻¹ (Ici t) t := by
        simpa [div_eq_mul_inv] using
          (((hasDerivAt_id t).sub_const u).div_const (v - u)).hasDerivWithinAt
      have ht_val : max (0 : ℝ) (min 1 ((t - u) / (v - u))) = (t - u) / (v - u) := by
        rw [sawtoothRamp_formula u v t huv]
        by_cases h1 : t ≤ u
        · have : t = u := le_antisymm h1 hu_le; subst this; simp
        · simp [h1, htv]
      rw [indicator_of_mem (show t ∈ Ico u v from ⟨hu_le, htv⟩)]
      exact hd.congr_of_eventuallyEq hev ht_val
    · have hv_le : v ≤ t := not_lt.mp htv
      have hev : (fun s ↦ max (0 : ℝ) (min 1 ((s - u) / (v - u)))) =ᶠ[𝓝[Ici t] t] fun _ ↦ 1 := by
        filter_upwards [self_mem_nhdsWithin] with s hst
        have hsv : v ≤ s := hv_le.trans hst
        rw [sawtoothRamp_formula u v s huv]
        simp [not_le.mpr (huv.trans_le hsv), not_lt.mpr hsv]
      have ht_val : max (0 : ℝ) (min 1 ((t - u) / (v - u))) = 1 := by
        rw [sawtoothRamp_formula u v t huv]
        simp [not_le.mpr (huv.trans_le hv_le), not_lt.mpr hv_le]
      rw [indicator_of_notMem (show t ∉ Ico u v from fun h ↦ htv h.2)]
      exact (hasDerivWithinAt_const t (Ici t) 1).congr_of_eventuallyEq hev ht_val

private lemma sawtoothOverfit_zero_mem_classD1_n6 :
    sawtoothOverfit (by norm_num : 0 < 6) (fun i : Fin 6 ↦ (i : ℝ)) 0 ∈
      classD1 1 (by norm_num : 0 < 6) 1 (fun i : Fin 6 ↦ (i : ℝ)) := by
  let hn : 0 < 6 := by norm_num
  let x : Fin 6 → ℝ := fun i ↦ (i : ℝ)
  let g := sawtoothOverfit hn x 0
  have hx : StrictMono x := fun i j hij ↦ by simpa [x] using Fin.lt_def.mp hij
  have hmin : sampleMin hn x = 0 := by
    refine le_antisymm (by simpa [x] using sampleMin_le hn x 0)
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    simp [x]
  have hmax : sampleMax hn x = 5 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (by simpa [x] using le_sampleMax hn x 5)
    simp only [x]; exact Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
  have hmono : Monotone g := sawtoothOverfit_monotone_zero hn hx
  have hac : ∀ a c, AbsolutelyContinuousOnInterval g a c := sawtoothOverfit_absCont hn hx 0
  have hg_expr : ∀ t : ℝ, g t = ∑ j : Fin 5,
      max (0 : ℝ) (min 1 ((t - ((j : ℝ) + 1 / 3)) / (((j : ℝ) + 2 / 3) - ((j : ℝ) + 1 / 3)))) :=
    fun t ↦ by
      change x ⟨0, hn⟩ + 0 * (t - x ⟨0, hn⟩) + ∑ j : Fin 5,
        (1 - 0) * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) *
          max 0 (min 1 ((t - (x ⟨j.1, by omega⟩ +
              (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) / 3)) /
            (x ⟨j.1, by omega⟩ + 2 * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) / 3 -
              (x ⟨j.1, by omega⟩ + (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) / 3)))) = _
      simp only [x, Nat.cast_zero, sub_zero, zero_mul, add_zero, zero_add,
        one_mul, Nat.cast_add, Nat.cast_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring_nf
  have hbd : ∀ t : ℝ, g t ∈ Icc (sampleMin hn x - 1) (sampleMax hn x + 1) := fun t ↦ by
    rw [hmin, hmax, hg_expr t]
    have hnn : 0 ≤ ∑ j : Fin 5,
        max (0 : ℝ) (min 1 ((t - ((j : ℝ) + 1 / 3)) / (((j : ℝ) + 2 / 3) - ((j : ℝ) + 1 / 3)))) :=
      Finset.sum_nonneg fun j _ ↦ le_max_left _ _
    have hle5 : ∑ j : Fin 5,
        max (0 : ℝ) (min 1 ((t - ((j : ℝ) + 1 / 3)) / (((j : ℝ) + 2 / 3) - ((j : ℝ) + 1 / 3)))) ≤
        5 := by
      calc ∑ j : Fin 5, max (0 : ℝ) (min 1 ((t - ((j : ℝ) + 1 / 3)) /
              (((j : ℝ) + 2 / 3) - ((j : ℝ) + 1 / 3))))
          ≤ ∑ _j : Fin 5, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
            max_le zero_le_one (min_le_left _ _)
        _ = 5 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have hrightDeriv_eq : rightDeriv g =
      ∑ j : Fin 5, fun t ↦ Set.indicator (Ico ((j : ℝ) + 1 / 3) ((j : ℝ) + 2 / 3))
        (fun _ ↦ (3 : ℝ)) t := by
    ext t
    rw [Finset.sum_apply, rightDeriv_def]
    have hsum_hd : HasDerivWithinAt (fun s ↦ ∑ j : Fin 5,
        max (0 : ℝ) (min 1 ((s - ((j : ℝ) + 1 / 3)) / (((j : ℝ) + 2 / 3) - ((j : ℝ) + 1 / 3)))))
        (∑ j : Fin 5, Set.indicator (Ico ((j : ℝ) + 1 / 3) ((j : ℝ) + 2 / 3)) (fun _ ↦ (3 : ℝ)) t)
        (Ici t) t := by
      refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
      have hj := sawtoothRamp_hasDerivWithinAt ((j : ℝ) + 1 / 3) ((j : ℝ) + 2 / 3) t (by linarith)
      rwa [show (((j : ℝ) + 2 / 3) - ((j : ℝ) + 1 / 3))⁻¹ = (3 : ℝ) by norm_num] at hj
    rw [show g = fun s ↦ ∑ j : Fin 5, max (0 : ℝ) (min 1 ((s - ((j : ℝ) + 1 / 3)) /
        (((j : ℝ) + 2 / 3) - ((j : ℝ) + 1 / 3)))) from funext hg_expr]
    exact hsum_hd.derivWithin (uniqueDiffWithinAt_Ici t)
  have htv_le : eVariationOn (rightDeriv g) univ ≤ ENNReal.ofReal (tauBound 1 hn 1 x) := by
    rw [hrightDeriv_eq]
    have hpiece_le : ∀ j : Fin 5,
        eVariationOn (fun t ↦ Set.indicator (Ico ((j : ℝ) + 1 / 3) ((j : ℝ) + 2 / 3))
          (fun _ ↦ (3 : ℝ)) t) univ ≤ ENNReal.ofReal 6 := fun j ↦ by
      have hsub : (fun t ↦ Set.indicator (Ico ((j : ℝ) + 1 / 3) ((j : ℝ) + 2 / 3))
            (fun _ ↦ (3 : ℝ)) t) =
          Set.indicator (Ici ((j : ℝ) + 1 / 3)) (fun _ ↦ (3 : ℝ)) -
            Set.indicator (Ici ((j : ℝ) + 2 / 3)) (fun _ ↦ (3 : ℝ)) := by
        ext t
        by_cases h1 : (j : ℝ) + 1 / 3 ≤ t <;> by_cases h2 : (j : ℝ) + 2 / 3 ≤ t
        · rw [indicator_of_notMem (fun h : t ∈ Ico _ _ ↦ h2.not_gt h.2), Pi.sub_apply,
            indicator_of_mem (mem_Ici.mpr h1), indicator_of_mem (mem_Ici.mpr h2), sub_self]
        · rw [indicator_of_mem (show t ∈ Ico _ _ from ⟨h1, lt_of_not_ge h2⟩), Pi.sub_apply,
            indicator_of_mem (mem_Ici.mpr h1),
            indicator_of_notMem (fun h : t ∈ Ici _ ↦ h2 h), sub_zero]
        · exact absurd (le_trans (by linarith) h2) h1
        · rw [indicator_of_notMem (fun h : t ∈ Ico _ _ ↦ h1 h.1), Pi.sub_apply,
            indicator_of_notMem (fun h : t ∈ Ici _ ↦ h1 h),
            indicator_of_notMem (fun h : t ∈ Ici _ ↦ h2 h), sub_self]
      rw [hsub]
      calc eVariationOn (Set.indicator (Ici ((j : ℝ) + 1 / 3)) (fun _ ↦ (3 : ℝ)) -
              Set.indicator (Ici ((j : ℝ) + 2 / 3)) (fun _ ↦ (3 : ℝ))) univ
          ≤ eVariationOn (Set.indicator (Ici ((j : ℝ) + 1 / 3)) (fun _ ↦ (3 : ℝ))) univ +
              eVariationOn (Set.indicator (Ici ((j : ℝ) + 2 / 3)) (fun _ ↦ (3 : ℝ))) univ :=
            eVariationOn_sub_le _ _ _
        _ ≤ ENNReal.ofReal 3 + ENNReal.ofReal 3 :=
            add_le_add (eVariationOn_indicator_Ici_le _ 3 (by norm_num))
              (eVariationOn_indicator_Ici_le _ 3 (by norm_num))
        _ = ENNReal.ofReal 6 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    calc eVariationOn (∑ j : Fin 5, fun t ↦
            Set.indicator (Ico ((j : ℝ) + 1 / 3) ((j : ℝ) + 2 / 3)) (fun _ ↦ (3 : ℝ)) t) univ
        ≤ ∑ j : Fin 5, eVariationOn (fun t ↦
            Set.indicator (Ico ((j : ℝ) + 1 / 3) ((j : ℝ) + 2 / 3)) (fun _ ↦ (3 : ℝ)) t) univ :=
          eVariationOn_sum_le Finset.univ _ univ
      _ ≤ ∑ _j : Fin 5, ENNReal.ofReal 6 := Finset.sum_le_sum fun j _ ↦ hpiece_le j
      _ = ENNReal.ofReal 30 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ ENNReal.ofReal (tauBound 1 hn 1 x) := by
          rw [tauBound_def, hmin, hmax]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact (mem_classD1_iff).mpr ⟨hbd, hmono, hac, htv_le⟩

/-- Failure of the `n + 3` knot bound in Theorem `\ref{thrm-pwl-implementation}`
(`paper.tex:184-187`): for `n = 6` and `x i = i`, `sawtoothOverfit _ x 0` belongs to `classD1`,
and any continuous piecewise-linear function `g_tilde ∈ classD1` with knot set `S` matching sample
values and total right-derivative penalty must satisfy `10 ≤ S.card`. -/
theorem erratum_pwl_implementation_knot_lower_bound :
    let hn : 0 < 6 := by norm_num
    let x : Fin 6 → ℝ := fun i ↦ (i : ℝ)
    let g := sawtoothOverfit hn x 0
    g ∈ classD1 1 hn 1 x ∧
      ∀ (g_tilde : ℝ → ℝ) (S : Finset ℝ),
        g_tilde ∈ classD1 1 hn 1 x →
        Continuous g_tilde →
        (∀ a b : ℝ, (∀ t ∈ Ioo a b, t ∉ S) →
          ∃ m c : ℝ, ∀ t ∈ Icc a b, g_tilde t = m * t + c) →
        (∀ i : Fin 6, g_tilde (x i) = g (x i)) →
        (∑ i : Fin 6, rightDeriv g_tilde (x i) = ∑ i : Fin 6, rightDeriv g (x i)) →
        10 ≤ S.card := by
  intro hn x g
  have hx : StrictMono x := fun i j hij ↦ by simpa [x] using Fin.lt_def.mp hij
  have hg_mem : g ∈ classD1 1 hn 1 x := sawtoothOverfit_zero_mem_classD1_n6
  refine ⟨hg_mem, fun g_tilde S hgt_mem _ hpwl hmatch hsum ↦ ?_⟩
  have hgt_mono : Monotone g_tilde := (mem_classD1_iff.mp hgt_mem).2.1
  have hg_rd : ∀ i : Fin 6, rightDeriv g (x i) = 0 := sawtoothOverfit_rightDeriv hn hx 0
  have hgt_rd_zero : ∀ i : Fin 6, rightDeriv g_tilde (x i) = 0 := by
    have hsum0 : ∑ i : Fin 6, rightDeriv g_tilde (x i) = 0 := by simpa [hg_rd] using hsum
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ rightDeriv g_tilde (x i) :=
      fun i _ ↦ rightDeriv_nonneg_of_monotone hgt_mono (x i)
    exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
  have hgt_val : ∀ i : Fin 6, g_tilde (x i) = x i := fun i ↦
    (hmatch i).trans (sawtoothOverfit_apply_eq hn hx 0 i)
  let bucket : Fin 5 → Finset ℝ := fun j ↦ S.filter fun s ↦ (j : ℝ) < s ∧ s ≤ (j : ℝ) + 1
  have hbucket_ge : ∀ j : Fin 5, 2 ≤ (bucket j).card := fun j ↦ by
    let j0 : Fin 6 := ⟨j.1, by omega⟩
    let j1 : Fin 6 := ⟨j.1 + 1, by omega⟩
    have hj0_val : x j0 = (j : ℝ) := rfl
    have hj1_val : x j1 = (j : ℝ) + 1 := by simp [j1, x]
    have hlt_j : (j : ℝ) < (j : ℝ) + 1 := lt_add_one _
    have no_empty : bucket j ≠ ∅ := by
      intro hemp
      have hno : ∀ t ∈ Ioo (j : ℝ) ((j : ℝ) + 1), t ∉ S := fun t ht htS ↦ by
        have hmem : t ∈ bucket j := Finset.mem_filter.mpr ⟨htS, ht.1, ht.2.le⟩
        rw [hemp] at hmem; simp at hmem
      obtain ⟨m, c, haff⟩ := hpwl (j : ℝ) ((j : ℝ) + 1) hno
      have hm1 : m = 1 := by
        have h0 := haff (j : ℝ) (left_mem_Icc.mpr hlt_j.le)
        have h1 := haff ((j : ℝ) + 1) (right_mem_Icc.mpr hlt_j.le)
        have hv0 : g_tilde (j : ℝ) = (j : ℝ) := by simpa [hj0_val] using hgt_val j0
        have hv1 : g_tilde ((j : ℝ) + 1) = (j : ℝ) + 1 := by simpa [hj1_val] using hgt_val j1
        linarith
      have hrd1 : rightDeriv g_tilde (x j0) = 1 := by
        rw [hj0_val, rightDeriv_eq_slope_of_affine_Icc hlt_j haff, hm1]
      linarith [hgt_rd_zero j0]
    by_contra hlt2
    have hcard1 : (bucket j).card = 1 := by
      have hpos : 0 < (bucket j).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr no_empty)
      omega
    obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hcard1
    have hs_mem : s ∈ bucket j := by rw [hs_eq]; exact Finset.mem_singleton_self s
    rcases Finset.mem_filter.mp hs_mem with ⟨hsS, hjs, hsj1⟩
    rcases hsj1.eq_or_lt with rfl | hs_lt
    · have hno : ∀ t ∈ Ioo (j : ℝ) ((j : ℝ) + 1), t ∉ S := fun t ht htS ↦ by
        have hmem : t ∈ bucket j := Finset.mem_filter.mpr ⟨htS, ht.1, ht.2.le⟩
        rw [hs_eq, Finset.mem_singleton] at hmem
        linarith [ht.2]
      obtain ⟨m, c, haff⟩ := hpwl (j : ℝ) ((j : ℝ) + 1) hno
      have hm1 : m = 1 := by
        have h0 := haff (j : ℝ) (left_mem_Icc.mpr hlt_j.le)
        have h1 := haff ((j : ℝ) + 1) (right_mem_Icc.mpr hlt_j.le)
        have hv0 : g_tilde (j : ℝ) = (j : ℝ) := by simpa [hj0_val] using hgt_val j0
        have hv1 : g_tilde ((j : ℝ) + 1) = (j : ℝ) + 1 := by simpa [hj1_val] using hgt_val j1
        linarith
      have hrd1 : rightDeriv g_tilde (x j0) = 1 := by
        rw [hj0_val, rightDeriv_eq_slope_of_affine_Icc hlt_j haff, hm1]
      linarith [hgt_rd_zero j0]
    · have hj1_notS : (j : ℝ) + 1 ∉ S := fun hj1S ↦ by
        have hmem : (j : ℝ) + 1 ∈ bucket j := Finset.mem_filter.mpr ⟨hj1S, hlt_j, le_rfl⟩
        rw [hs_eq, Finset.mem_singleton] at hmem
        linarith
      let Sgt := S.filter fun u ↦ (j : ℝ) + 1 < u
      have hb_ex : ∃ b : ℝ, (j : ℝ) + 1 < b ∧ ∀ t ∈ Ioo ((j : ℝ) + 1) b, t ∉ S := by
        by_cases hne : Sgt.Nonempty
        · refine ⟨Sgt.min' hne, (Finset.mem_filter.mp (Sgt.min'_mem hne)).2, fun t ht htS ↦ ?_⟩
          have hle := Finset.min'_le Sgt t (Finset.mem_filter.mpr ⟨htS, ht.1⟩)
          linarith [ht.2]
        · refine ⟨(j : ℝ) + 2, by linarith,
            fun t ht htS ↦ hne ⟨t, Finset.mem_filter.mpr ⟨htS, ht.1⟩⟩⟩
      obtain ⟨b, hb_gt, hb_no⟩ := hb_ex
      have hno_left : ∀ t ∈ Ioo (j : ℝ) s, t ∉ S := fun t ht htS ↦ by
        have hmem : t ∈ bucket j := Finset.mem_filter.mpr ⟨htS, ht.1, ht.2.le.trans hs_lt.le⟩
        rw [hs_eq, Finset.mem_singleton] at hmem
        linarith [ht.2]
      obtain ⟨m₁, c₁, haff₁⟩ := hpwl (j : ℝ) s hno_left
      have hm₁ : m₁ = 0 := by
        have h := rightDeriv_eq_slope_of_affine_Icc hjs haff₁
        rw [← hj0_val, hgt_rd_zero j0] at h
        exact h.symm
      have hgs_left : g_tilde s = (j : ℝ) := by
        have h0 := haff₁ (j : ℝ) (left_mem_Icc.mpr hjs.le)
        have hs' := haff₁ s (right_mem_Icc.mpr hjs.le)
        have hv0 : g_tilde (j : ℝ) = (j : ℝ) := by simpa [hj0_val] using hgt_val j0
        rw [hm₁, zero_mul, zero_add] at h0 hs'
        exact hs'.trans (h0.symm.trans hv0)
      have hno_right : ∀ t ∈ Ioo s b, t ∉ S := fun t ht htS ↦ by
        rcases lt_trichotomy t ((j : ℝ) + 1) with hlt | heq | hgt
        · have hmem : t ∈ bucket j := Finset.mem_filter.mpr ⟨htS, hjs.trans ht.1, hlt.le⟩
          rw [hs_eq, Finset.mem_singleton] at hmem
          linarith [ht.1]
        · exact hj1_notS (heq ▸ htS)
        · exact hb_no t ⟨hgt, ht.2⟩ htS
      obtain ⟨m₂, c₂, haff₂⟩ := hpwl s b hno_right
      have haff₂_tail : ∀ t ∈ Icc ((j : ℝ) + 1) b, g_tilde t = m₂ * t + c₂ := fun t ht ↦
        haff₂ t ⟨hs_lt.le.trans ht.1, ht.2⟩
      have hm₂ : m₂ = 0 := by
        have h := rightDeriv_eq_slope_of_affine_Icc hb_gt haff₂_tail
        rw [← hj1_val, hgt_rd_zero j1] at h
        exact h.symm
      have hgs_right : g_tilde ((j : ℝ) + 1) = g_tilde s := by
        have hs' := haff₂ s (left_mem_Icc.mpr (hs_lt.le.trans hb_gt.le))
        have h1 := haff₂ ((j : ℝ) + 1) ⟨hs_lt.le, hb_gt.le⟩
        rw [hm₂, zero_mul, zero_add] at hs' h1
        exact h1.trans hs'.symm
      have hv1 : g_tilde ((j : ℝ) + 1) = (j : ℝ) + 1 := by simpa [hj1_val] using hgt_val j1
      linarith
  have hdisj : Pairwise (Function.onFun Disjoint bucket) :=
    fun i j hij ↦ Finset.disjoint_left.mpr fun s hsi hsj ↦ by
      have hi := (Finset.mem_filter.mp hsi).2
      have hj := (Finset.mem_filter.mp hsj).2
      rcases lt_or_gt_of_ne hij with h | h
      · have hij_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Fin.lt_def.mp h
        linarith
      · have hji_le : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Fin.lt_def.mp h
        linarith
  have hsub : Finset.biUnion Finset.univ bucket ⊆ S := Finset.biUnion_subset.mpr fun j _ ↦
    Finset.filter_subset _ S
  have hcard : 10 ≤ (Finset.biUnion Finset.univ bucket).card := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    calc 10 = ∑ _j : Fin 5, 2 := by norm_num
      _ ≤ ∑ j : Fin 5, (bucket j).card := Finset.sum_le_sum fun j _ ↦ hbucket_ge j
  exact hcard.trans (Finset.card_le_card hsub)

end PwlKnotLowerBound

/-! ### 4. Sign Error in Penalty Absorption (`eq-penaltyabsorption`) -/

section PenaltyAbsorptionErratum

/-- Sign discrepancy in `\eqref{eq-penaltyabsorption}` (`paper.tex:314-321`): for `n = 2`,
`x = ![0, 1]`, `σ = 1`, `h = 1`, `t = ![1 / 2]`, subtracting `n σ² w_h` instead of adding it
yields an already monotone target `z_wrong` whose PAVA projection exits `[min x, max x]` (`z_wrong 0
< 0 = x 0`) and has strictly higher `biasedRisk` than the constant rule `1 / 2`. -/
theorem erratum_penaltyAbsorption_wrong_sign :
    let hn : 0 < 2 := by norm_num
    let x : Fin 2 → ℝ := ![0, 1]
    let t : Fin 1 → ℝ := ![1 / 2]
    let z_wrong : Fin 2 → ℝ := fun i ↦
      x i - (2 : ℝ) * 1 ^ 2 *
        ((if h₁ : i.1 < 1 then kdeEst 1 x (t ⟨i.1, h₁⟩) else 0) -
          (if h₀ : 0 < i.1 then kdeEst 1 x (t ⟨i.1 - 1, by omega⟩) else 0))
    let d_wrong := isotoneStandardPava (fun _ ↦ (1 : ℝ)) z_wrong
    d_wrong 0 < 0 ∧ 0 = x 0 ∧
      biasedRisk 1 1 (fun _ : ℝ ↦ 1 / 2) x < biasedRisk 1 1 (pwcFromVec hn x t d_wrong) x := by
  intro hn x t z_wrong d_wrong
  let f : ℝ := kdeEst 1 x (1 / 2)
  have hf_pos : 0 < f := kdeEst_pos hn zero_lt_one x (1 / 2)
  have hz0 : z_wrong 0 = -2 * f := by simp [z_wrong, x, t, f]
  have hz1 : z_wrong 1 = 1 + 2 * f := by simp [z_wrong, x, t, f]
  have hz_mono : Monotone z_wrong := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · change z_wrong 0 ≤ z_wrong 1; rw [hz0, hz1]; linarith
    · exact absurd hij (by decide)
    · exact le_rfl
  have hd_eq : d_wrong = z_wrong := by
    have hw : ∀ i : Fin 2, (0 : ℝ) < (fun _ ↦ 1) i := fun _ ↦ one_pos
    have hlse := isMinOn_weightedSqLoss_isotoneLSE hw z_wrong
      (mem_isotoneCone_iff_monotone.mpr hz_mono)
    rw [← isotoneStandardPava_eq_isotoneLSE hw] at hlse
    change weightedSqLoss (fun _ ↦ (1 : ℝ)) z_wrong d_wrong ≤
      weightedSqLoss (fun _ ↦ (1 : ℝ)) z_wrong z_wrong at hlse
    have hzero : weightedSqLoss (fun _ ↦ (1 : ℝ)) z_wrong d_wrong = 0 := by
      have hnn : 0 ≤ weightedSqLoss (fun _ ↦ (1 : ℝ)) z_wrong d_wrong := by
        rw [weightedSqLoss_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      have hzz : weightedSqLoss (fun _ ↦ (1 : ℝ)) z_wrong z_wrong = 0 := by
        rw [weightedSqLoss_def]; simp
      linarith
    rw [weightedSqLoss_def, Fin.sum_univ_two] at hzero
    simp only [one_mul] at hzero
    have hsq0 : (d_wrong 0 - z_wrong 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (d_wrong 1 - z_wrong 1)]
    have hsq1 : (d_wrong 1 - z_wrong 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (d_wrong 0 - z_wrong 0)]
    ext i
    fin_cases i
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1)
  have hd0_neg : d_wrong 0 < 0 := by rw [hd_eq, hz0]; linarith
  have hx0 : (0 : ℝ) = x 0 := by simp [x]
  refine ⟨hd0_neg, hx0, ?_⟩
  have hconst_risk : biasedRisk 1 1 (fun _ : ℝ ↦ 1 / 2) x = -3 / 4 := by
    rw [biasedRisk_def, stieltjesPenalty_const, Fin.sum_univ_two]
    simp [x]; norm_num
  have hx : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [x]
  have ht' : ∀ k : Fin 1, t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩) := fun k ↦ by
    fin_cases k; simp [x, t]; norm_num
  have hwrong_risk : biasedRisk 1 1 (pwcFromVec hn x t d_wrong) x = 12 * f ^ 2 + 2 * f - 1 := by
    rw [biasedRisk_def, stieltjesPenalty_pwcFromVec]
    simp_rw [fun i ↦ pwcFromVec_apply_sample hn hx ht' d_wrong i]
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    rw [show (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 from rfl,
      show (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl, hd_eq, hz0, hz1]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show t 0 = (1 / 2 : ℝ) from rfl, show kdeEst 1 ![0, 1] (1 / 2) = f from rfl]
    ring
  have hf_val : f = (√(2 * π))⁻¹ * Real.exp (-1 / 8) := by
    simp only [f, kdeEst_eq_sum_phiSigma zero_lt_one, Fin.sum_univ_two, phiSigma_eq, x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    have hpow2 : (1 / 2 - 1 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [show (1 / 2 - (0 : ℝ)) ^ 2 = 1 / 4 by norm_num, hpow2]
    ring_nf
  have hpi : √(2 * π) < 3 := by
    have hlt9 : 2 * π < 9 := by linarith [Real.pi_lt_four]
    calc √(2 * π) < √9 := Real.sqrt_lt_sqrt (by positivity) hlt9
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp : 7 / 8 < Real.exp (-1 / 8) := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 8 : ℝ) ≠ 0)
    linarith
  have hf_lb : 1 / 12 < f := by
    rw [hf_val]
    have hinv : (1 / 3 : ℝ) < (√(2 * π))⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hpi
    calc (1 / 12 : ℝ) < (1 / 3) * (7 / 8) := by norm_num
      _ < (√(2 * π))⁻¹ * Real.exp (-1 / 8) :=
          mul_lt_mul' hinv.le hexp (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  rw [hconst_risk, hwrong_risk]
  nlinarith

end PenaltyAbsorptionErratum

/-! ### 5. Failure of `thrm-pwc-implementation` over `classC0` (`paper.tex:337`) -/

section PwcClassC0Erratum

private lemma kdeEst_unit2_strictMonoOn :
    StrictMonoOn (kdeEst 1 (![0, 1] : Fin 2 → ℝ)) (Icc 0 (1 / 2)) := by
  let x : Fin 2 → ℝ := ![0, 1]
  have hslope_mono : StrictMonoOn (fun s : ℝ ↦ s * Real.exp (-s ^ 2 / 2)) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hd : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u ^ 2 / 2))
        ((1 - s ^ 2) * Real.exp (-s ^ 2 / 2)) s := by
      have harg : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-s) s := by
        convert (((hasDerivAt_id s).pow 2).neg.div_const 2) using 1
        · ext u; simp
        · simp [id_eq]; ring
      convert (hasDerivAt_id s).mul harg.exp using 1
      · ext u; simp
      · simp [id_eq]; ring
    rw [hd.deriv]
    exact mul_pos (by nlinarith [hs.1, hs.2]) (Real.exp_pos _)
  have hk_deriv : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt (kdeEst 1 x)
      ((2 * √(2 * π))⁻¹ * ((1 - u) * Real.exp (-(1 - u) ^ 2 / 2) - u * Real.exp (-u ^ 2 / 2)))
      u := fun u _ ↦ by
    have hfun : kdeEst 1 x = fun t ↦
        (2 * √(2 * π))⁻¹ * (Real.exp (-t ^ 2 / 2) + Real.exp (-(1 - t) ^ 2 / 2)) := by
      ext t
      rw [kdeEst_eq_sum_phiSigma zero_lt_one, Fin.sum_univ_two, phiSigma_eq, phiSigma_eq]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_pow, mul_one]
      rw [show (t - 1) ^ 2 = (1 - t) ^ 2 by ring]
      ring
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-u * Real.exp (-u ^ 2 / 2)) u := by
      have ha : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-u) u := by
        convert (((hasDerivAt_id u).pow 2).neg.div_const 2) using 1
        · ext t; simp
        · simp [id_eq]; ring
      convert ha.exp using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 - t) ^ 2 / 2))
        ((1 - u) * Real.exp (-(1 - u) ^ 2 / 2)) u := by
      have ha : HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ 2 / 2) (1 - u) u := by
        convert ((((hasDerivAt_id u).const_sub 1).pow 2).neg.div_const 2) using 1
        · ext t; simp
        · simp [id_eq]
      convert ha.exp using 1; ring
    convert (h1.add h2).const_mul (2 * √(2 * π))⁻¹ using 1; ring
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (continuous_kdeEst 1 x).continuousOn fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hk_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]
  refine mul_pos (inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))) ?_
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, by linarith [hu.2]⟩
  have hu2 : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact sub_pos.mpr (hslope_mono hu1 hu2 (by linarith [hu.2]))

private lemma kdeEst_unit2_le_half {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    kdeEst 1 (![0, 1] : Fin 2 → ℝ) u ≤ kdeEst 1 (![0, 1] : Fin 2 → ℝ) (1 / 2) := by
  let x : Fin 2 → ℝ := ![0, 1]
  have hsym : ∀ t : ℝ, kdeEst 1 x (1 - t) = kdeEst 1 x t := fun t ↦ by
    rw [kdeEst_eq_sum_phiSigma zero_lt_one, kdeEst_eq_sum_phiSigma zero_lt_one,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [show (1 - t) - 1 = -t by ring, phiSigma_neg, ← phiSigma_neg 1 (t - 1), neg_sub, add_comm]
  rcases le_total u (1 / 2) with hle | hge
  · exact kdeEst_unit2_strictMonoOn.monotoneOn ⟨hu.1, hle⟩ ⟨by norm_num, le_rfl⟩ hle
  · rw [← hsym u]
    exact kdeEst_unit2_strictMonoOn.monotoneOn ⟨by linarith [hu.2], by linarith [hge]⟩
      ⟨by norm_num, le_rfl⟩ (by linarith [hge])

/-- Failure of Theorem `\ref{thrm-pwc-implementation}` on `classC0` (`paper.tex:337`, Corollary
`\ref{corollary-pwc-rate}`): for `n = 2`, `x = ![0, 1]`, `σ = 1`, `h = 1`, `b = 1`, the
three-piece step function taking values `1` on `(-∞, 1 / 4)`, `2` on `[1 / 4, 1 / 2)`, and `0` on
`[1 / 2, ∞)` belongs to `classC0`, matches `g 0 = 1` and `g 1 = 0`, and has strictly lower
`biasedRisk` than `pwcApproximant` for every knot `t 0 ∈ [0, 1]`. -/
theorem erratum_pwc_implementation_classC0 :
    let hn : 0 < 2 := by norm_num
    let x : Fin 2 → ℝ := ![0, 1]
    let g : ℝ → ℝ := fun u ↦
      1 + Set.indicator (Ici (1 / 4 : ℝ)) (fun _ ↦ 1) u -
        (2 : ℝ) * Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ 1) u
    g ∈ classC0 hn 1 x ∧ g (x 0) = 1 ∧ g (x 1) = 0 ∧
      ∀ (t : Fin 1 → ℝ), t 0 ∈ Icc (0 : ℝ) 1 →
        biasedRisk 1 1 g x < biasedRisk 1 1 (pwcApproximant hn x t g) x := by
  intro hn x g
  have hx : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [x]
  have hmin : sampleMin hn x = 0 := by
    refine le_antisymm (sampleMin_le hn x 0) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    fin_cases i <;> norm_num [x]
  have hmax : sampleMax hn x = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (le_sampleMax hn x 1)
    fin_cases i <;> norm_num [x]
  let g₁ : ℝ → ℝ := Set.indicator (Ici (1 / 4 : ℝ)) (fun _ ↦ 1)
  let g₂ : ℝ → ℝ := Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ 1)
  have hg_eq : g = fun u ↦ 1 + (g₁ - (2 : ℝ) • g₂) u := funext fun u ↦ by
    simp [g, g₁, g₂, smul_eq_mul]; ring
  have hg_bd : ∀ u : ℝ, g u ∈ Icc (sampleMin hn x - 1) (sampleMax hn x + 1) := fun u ↦ by
    rw [hmin, hmax]
    simp only [g, indicator_apply, mem_Ici, mem_Icc]
    split_ifs <;> constructor <;> linarith
  have h2g₂_eq : (2 : ℝ) • g₂ = Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ 2) := funext fun u ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, g₂, indicator_apply, mem_Ici]; split_ifs <;> ring
  have hg_tv : eVariationOn g univ ≤ ENNReal.ofReal (lambdaBound hn 1 x) := by
    rw [hg_eq, eVariationOn_const_add]
    calc eVariationOn (g₁ - (2 : ℝ) • g₂) univ
        ≤ eVariationOn g₁ univ + eVariationOn ((2 : ℝ) • g₂) univ := eVariationOn_sub_le _ _ _
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal 2 := by
          rw [h2g₂_eq]
          exact add_le_add (eVariationOn_indicator_Ici_le _ 1 zero_le_one)
            (eVariationOn_indicator_Ici_le _ 2 (by norm_num))
      _ = ENNReal.ofReal (lambdaBound hn 1 x) := by
          rw [← ENNReal.ofReal_add zero_le_one (by norm_num), lambdaBound_def, hmin, hmax]
          norm_num
  have hg_mem : g ∈ classC0 hn 1 x := (mem_classC0_iff).mpr ⟨hg_bd, hg_tv⟩
  have hg0 : g (x 0) = 1 := by
    simp [g, x, indicator_apply, mem_Ici]; norm_num
  have hg1 : g (x 1) = 0 := by
    simp [g, x, indicator_apply, mem_Ici]; norm_num
  refine ⟨hg_mem, hg0, hg1, fun t ht ↦ ?_⟩
  have ht' : ∀ k : Fin 1, t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩) := fun k ↦ by
    fin_cases k; simpa [x] using ht
  have hbv1 : BoundedVariationOn g₁ univ := boundedVariationOn_indicator_Ici (1 / 4) 1 zero_le_one
  have hbv2 : BoundedVariationOn ((2 : ℝ) • g₂) univ := by
    rw [h2g₂_eq]; exact boundedVariationOn_indicator_Ici (1 / 2) 2 (by norm_num)
  have hbv_diff : BoundedVariationOn (g₁ - (2 : ℝ) • g₂) univ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbv1, hbv2⟩) (eVariationOn_sub_le _ _ _)
  have hkde_bd : ∀ u, |kdeEst 1 x u| ≤ (√(2 * π * 1 ^ 2))⁻¹ := fun u ↦ by
    rw [abs_of_nonneg (kdeEst_pos hn zero_lt_one x u).le, kdeEst_eq_sum_phiSigma zero_lt_one]
    calc (2 : ℝ)⁻¹ * ∑ i : Fin 2, phiSigma 1 (u - x i)
        ≤ (2 : ℝ)⁻¹ * ∑ _i : Fin 2, (√(2 * π * 1 ^ 2))⁻¹ := by
          gcongr with i _; exact phiSigma_le_inv_sqrt zero_lt_one _
      _ = (√(2 * π * 1 ^ 2))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hint1 : hbv1.vectorMeasure.Integrable (kdeEst 1 x) :=
    Integrable.of_bound (continuous_kdeEst 1 x).aestronglyMeasurable _
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hkde_bd u)
  have hint2 : hbv2.vectorMeasure.Integrable (kdeEst 1 x) :=
    Integrable.of_bound (continuous_kdeEst 1 x).aestronglyMeasurable _
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hkde_bd u)
  have hbv_const : BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) univ := by
    rw [BoundedVariationOn, (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self 1]
    exact ENNReal.zero_ne_top
  have hint_const : hbv_const.vectorMeasure.Integrable (kdeEst 1 x) :=
    Integrable.of_bound (continuous_kdeEst 1 x).aestronglyMeasurable _
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hkde_bd u)
  have hint_diff : hbv_diff.vectorMeasure.Integrable (kdeEst 1 x) :=
    Integrable.of_bound (continuous_kdeEst 1 x).aestronglyMeasurable _
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hkde_bd u)
  have hpen_g : stieltjesPenalty (kdeEst 1 x) g =
      kdeEst 1 x (1 / 4) - 2 * kdeEst 1 x (1 / 2) := by
    have hg_add : g = (fun _ : ℝ ↦ (1 : ℝ)) + (g₁ - (2 : ℝ) • g₂) := hg_eq
    rw [hg_add, stieltjesPenalty_add hbv_const hbv_diff hint_const hint_diff,
      stieltjesPenalty_const, zero_add, stieltjesPenalty_sub hbv1 hbv2 hint1 hint2,
      stieltjesPenalty_smul (kdeEst 1 x) 2 (boundedVariationOn_indicator_Ici (1 / 2) 1 zero_le_one)]
    simp only [g₁, stieltjesPenalty_indicator_Ici]
  have hpen_pwc : stieltjesPenalty (kdeEst 1 x) (pwcApproximant hn x t g) =
      -kdeEst 1 x (t 0) := by
    rw [pwcApproximant_def, stieltjesPenalty_pwcFromVec, Fin.sum_univ_one]
    simp only [Function.comp_apply]
    rw [show (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 from rfl,
      show (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl, hg0, hg1]
    ring
  have hlt_kde : kdeEst 1 x (1 / 4) < kdeEst 1 x (1 / 2) :=
    kdeEst_unit2_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hle_kde : kdeEst 1 x (t 0) ≤ kdeEst 1 x (1 / 2) := kdeEst_unit2_le_half ht
  rw [biasedRisk_def, biasedRisk_def, hpen_g, hpen_pwc]
  simp_rw [fun i ↦ pwcApproximant_apply_sample hn hx.monotone ht' g i]
  linarith

end PwcClassC0Erratum

/-! ### 6. Right-Endpoint Slope Discrepancy in `thrm-pwl-implementation` (`paper.tex:184-187`) -/

section PwlRightEndpointSlopeErratum

/-- Right-endpoint slope discrepancy in Theorem `\ref{thrm-pwl-implementation}`
(`paper.tex:184-187`): for `n = 1`, `x = ![0]`, and `g(t) = max (-1) (min 1 t)`, `g` belongs to
`classD1 1 hn 1 x` with `rightDeriv g (x 0) = 1` and `deriv g (x 0) = 1`, whereas any
piecewise-linear function `g_tilde` with vanishing right derivative above `sampleMax hn x` has
`rightDeriv g_tilde (x 0) = 0` and `deriv g_tilde (x 0) = 0`. -/
theorem erratum_pwl_implementation_right_endpoint_slope :
    let hn : 0 < 1 := by norm_num
    let x : Fin 1 → ℝ := ![0]
    let g : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
    g ∈ classD1 1 hn 1 x ∧
      rightDeriv g (x 0) = 1 ∧
      deriv g (x 0) = 1 ∧
      ∀ g_tilde : ℝ → ℝ,
        IsPiecewiseLinearWithKnots g_tilde 4 →
        (∀ t > sampleMax hn x, rightDeriv g_tilde t = 0) →
        rightDeriv g_tilde (x 0) ≠ rightDeriv g (x 0) ∧
          deriv g_tilde (x 0) ≠ deriv g (x 0) := by
  intro hn x g
  have hmin : sampleMin hn x = 0 := by
    refine le_antisymm (by simpa [x] using sampleMin_le hn x 0) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    fin_cases i; norm_num [x]
  have hmax : sampleMax hn x = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (by simpa [x] using le_sampleMax hn x 0)
    fin_cases i; norm_num [x]
  have hg_ramp : g = fun s ↦ -1 + 2 * max 0 (min 1 ((s - (-1)) / (1 - (-1)))) := funext fun s ↦ by
    rw [sawtoothRamp_formula (-1) 1 s (by norm_num)]
    simp only [g, max_def, min_def]; split_ifs <;> linarith
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    simp only [g, max_def, min_def]
    split_ifs <;> constructor <;> linarith [neg_abs_le (t₁ - t₂), le_abs_self (t₁ - t₂)]
  have hg_rd : rightDeriv g = Set.indicator (Ico (-1 : ℝ) 1) (fun _ ↦ 1) := funext fun t ↦ by
    have hd := ((sawtoothRamp_hasDerivWithinAt (-1) 1 t (by norm_num)).const_mul 2).const_add (-1)
    rw [← hg_ramp] at hd
    rw [rightDeriv_def, hd.derivWithin (uniqueDiffWithinAt_Ici t)]
    by_cases ht : t ∈ Ico (-1 : ℝ) 1
    · rw [indicator_of_mem ht, indicator_of_mem ht]; norm_num
    · rw [indicator_of_notMem ht, indicator_of_notMem ht]; norm_num
  have hg_tv : eVariationOn (rightDeriv g) univ ≤ ENNReal.ofReal (tauBound 1 hn 1 x) := by
    have hsub : Set.indicator (Ico (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ)) =
        Set.indicator (Ici (-1 : ℝ)) (fun _ ↦ 1) - Set.indicator (Ici (1 : ℝ)) (fun _ ↦ 1) := by
      ext t
      by_cases h1 : (-1 : ℝ) ≤ t <;> by_cases h2 : (1 : ℝ) ≤ t
      · rw [indicator_of_notMem (fun h : t ∈ Ico _ _ ↦ h2.not_gt h.2), Pi.sub_apply,
          indicator_of_mem (mem_Ici.mpr h1), indicator_of_mem (mem_Ici.mpr h2), sub_self]
      · rw [indicator_of_mem (show t ∈ Ico _ _ from ⟨h1, lt_of_not_ge h2⟩), Pi.sub_apply,
          indicator_of_mem (mem_Ici.mpr h1), indicator_of_notMem (fun h : t ∈ Ici _ ↦ h2 h),
          sub_zero]
      · exact absurd (le_trans (by norm_num) h2) h1
      · rw [indicator_of_notMem (fun h : t ∈ Ico _ _ ↦ h1 h.1), Pi.sub_apply,
          indicator_of_notMem (fun h : t ∈ Ici _ ↦ h1 h),
          indicator_of_notMem (fun h : t ∈ Ici _ ↦ h2 h), sub_self]
    rw [hg_rd, hsub, tauBound_def, hmin, hmax]
    calc eVariationOn (Set.indicator (Ici (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) -
            Set.indicator (Ici (1 : ℝ)) (fun _ ↦ (1 : ℝ))) univ
        ≤ eVariationOn (Set.indicator (Ici (-1 : ℝ)) (fun _ ↦ (1 : ℝ))) univ +
            eVariationOn (Set.indicator (Ici (1 : ℝ)) (fun _ ↦ (1 : ℝ))) univ :=
          eVariationOn_sub_le _ _ _
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal 1 :=
          add_le_add (eVariationOn_indicator_Ici_le _ 1 zero_le_one)
            (eVariationOn_indicator_Ici_le _ 1 zero_le_one)
      _ ≤ ENNReal.ofReal (1⁻¹ ^ 2 * (0 - 0 + 2 * 1) ^ 2) := by
          rw [← ENNReal.ofReal_add zero_le_one zero_le_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hg_mem : g ∈ classD1 1 hn 1 x := by
    rw [mem_classD1_iff]
    refine ⟨fun t ↦ ⟨by rw [hmin]; linarith [le_max_left (-1) (min 1 t)],
        by rw [hmax]; linarith [max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 t)]⟩,
      fun a b hab ↦ max_le_max_left (-1) (min_le_min_left 1 hab),
      fun a c ↦ hg_lip.lipschitzOnWith.absolutelyContinuousOnInterval, hg_tv⟩
  have hg_rd0 : rightDeriv g (x 0) = 1 := by
    rw [hg_rd, show x 0 = 0 from rfl, indicator_of_mem (by norm_num : (0 : ℝ) ∈ Ico (-1) 1)]
  have hg_d0 : deriv g (x 0) = 1 := by
    have hev : g =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with t ht
      simp only [g, id_eq, min_eq_right ht.2.le, max_eq_right ht.1.le]
    rw [show x 0 = 0 from rfl, ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev).deriv]
  refine ⟨hg_mem, hg_rd0, hg_d0, fun g_tilde hpwl htail ↦ ?_⟩
  rcases (isPiecewiseLinearWithKnots_def g_tilde 4).mp hpwl with ⟨_, S, _, haff_S⟩
  let Sgt := S.filter fun u ↦ 0 < u
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ, t ∉ S := by
    by_cases hne : Sgt.Nonempty
    · refine ⟨Sgt.min' hne, (Finset.mem_filter.mp (Sgt.min'_mem hne)).2, fun t ht htS ↦ ?_⟩
      linarith [Finset.min'_le Sgt t (Finset.mem_filter.mpr ⟨htS, ht.1⟩), ht.2]
    · exact ⟨1, zero_lt_one, fun t ht htS ↦ hne ⟨t, Finset.mem_filter.mpr ⟨htS, ht.1⟩⟩⟩
  obtain ⟨δ, hδ_pos, hno⟩ := hδ
  obtain ⟨m, c, haff⟩ := haff_S 0 δ hno
  have hm0 : rightDeriv g_tilde 0 = m := rightDeriv_eq_slope_of_affine_Icc hδ_pos haff
  have hm_half : rightDeriv g_tilde (δ / 2) = m :=
    rightDeriv_eq_slope_of_affine_Icc (by linarith : δ / 2 < δ) fun t ht ↦
      haff t ⟨by linarith [ht.1], ht.2⟩
  have hzero : rightDeriv g_tilde (δ / 2) = 0 := htail (δ / 2) (by rw [hmax]; linarith)
  have hgt_rd0 : rightDeriv g_tilde (x 0) = 0 := by
    rw [show x 0 = 0 from rfl, hm0, ← hm_half, hzero]
  have hgt_d0 : deriv g_tilde (x 0) = 0 := by
    by_cases hdiff : DifferentiableAt ℝ g_tilde (x 0)
    · rw [← rightDeriv_eq_deriv_of_differentiableAt hdiff, hgt_rd0]
    · exact deriv_zero_of_not_differentiableAt hdiff
  exact ⟨by rw [hgt_rd0, hg_rd0]; exact zero_ne_one, by rw [hgt_d0, hg_d0]; exact zero_ne_one⟩

end PwlRightEndpointSlopeErratum

/-! ### 7. Boundary Knot Minimizer and Closed-Halfline Shift (`paper.tex:297-313`) -/

section PwcBoundaryKnotErratum

/-- Boundary knot phenomenon in Theorem `\ref{thrm-pwc-implementation}` (`paper.tex:297-300`)
and its interaction with the closed-halfline parameterization `\mathbf{1}(x \ge x_i)`
(`paper.tex:307`): for `n = 3`, `x = ![0, 1, 2]`, and bandwidth `h = 2`, `kdeEst 2 x` is strictly
increasing on `[0, 1]`, so no minimizer exists in `(x 0, x 1)` and the unique minimizer on
`[x 0, x 1]` is `t 0 = x 0 = 0`; evaluating `\beta_0 + \sum_k \beta_{k+1} \mathbf{1}(u \ge t_k)`
at `u = x 0` then yields `d_vec 1 ≠ d_vec 0`. -/
theorem erratum_pwc_knot_at_boundary :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    StrictMono x ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, kdeEst 2 x 0 < kdeEst 2 x u) ∧
      ∀ (t : Fin 2 → ℝ), t 0 = 0 → 1 ≤ t 1 →
        ∀ (d_vec : Fin 3 → ℝ), d_vec 0 ≠ d_vec 1 →
          d_vec 0 + ∑ k : Fin 2,
            (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) *
              (if t k ≤ x 0 then (1 : ℝ) else 0) ≠ d_vec 0 := by
  intro x
  have hx : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [x]
  refine ⟨hx, ?_, fun t ht0 ht1 d_vec hne ↦ ?_⟩
  · have hslope_mono : StrictMonoOn (fun s : ℝ ↦ s * Real.exp (-s ^ 2 / 8)) (Icc 0 2) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 2) (by fun_prop) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun v : ℝ ↦ v * Real.exp (-v ^ 2 / 8))
          ((1 - s ^ 2 / 4) * Real.exp (-s ^ 2 / 8)) s := by
        have ha : HasDerivAt (fun v : ℝ ↦ -v ^ 2 / 8) (-s / 4) s := by
          convert (((hasDerivAt_id s).pow 2).neg.div_const 8) using 1
          · ext v; simp
          · simp [id_eq]; ring
        convert (hasDerivAt_id s).mul ha.exp using 1
        · ext v; simp
        · simp [id_eq]; ring
      rw [hd.deriv]
      exact mul_pos (by nlinarith [hs.1, hs.2]) (Real.exp_pos _)
    have hk_fun : kdeEst 2 x = fun t ↦ (3 * √(2 * π * 2 ^ 2))⁻¹ *
        (Real.exp (-t ^ 2 / 8) + Real.exp (-(1 - t) ^ 2 / 8) + Real.exp (-(2 - t) ^ 2 / 8)) := by
      ext t
      rw [kdeEst_eq_sum_phiSigma (by norm_num : (0 : ℝ) < 2), Fin.sum_univ_three, phiSigma_eq,
        phiSigma_eq, phiSigma_eq]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, sub_zero]
      rw [show (t - 1) ^ 2 = (1 - t) ^ 2 by ring, show (t - 2) ^ 2 = (2 - t) ^ 2 by ring,
        show (2 : ℝ) * 2 ^ 2 = 8 by norm_num]
      ring
    have hk_mono : StrictMonoOn (kdeEst 2 x) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (continuous_kdeEst 2 x).continuousOn fun u hu ↦ ?_
      rw [interior_Icc] at hu
      have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 8))
          ((-u / 4) * Real.exp (-u ^ 2 / 8)) u := by
        have ha : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 8) (-u / 4) u := by
          convert (((hasDerivAt_id u).pow 2).neg.div_const 8) using 1
          · ext t; simp
          · simp [id_eq]; ring
        convert ha.exp using 1; ring
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 - t) ^ 2 / 8))
          (((1 - u) / 4) * Real.exp (-(1 - u) ^ 2 / 8)) u := by
        have ha : HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ 2 / 8) ((1 - u) / 4) u := by
          convert ((((hasDerivAt_id u).const_sub 1).pow 2).neg.div_const 8) using 1
          · ext t; simp
          · simp [id_eq]; ring
        convert ha.exp using 1; ring
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(2 - t) ^ 2 / 8))
          (((2 - u) / 4) * Real.exp (-(2 - u) ^ 2 / 8)) u := by
        have ha : HasDerivAt (fun t : ℝ ↦ -(2 - t) ^ 2 / 8) ((2 - u) / 4) u := by
          convert ((((hasDerivAt_id u).const_sub 2).pow 2).neg.div_const 8) using 1
          · ext t; simp
          · simp [id_eq]; ring
        convert ha.exp using 1; ring
      have hd : HasDerivAt (kdeEst 2 x) ((3 * √(2 * π * 2 ^ 2))⁻¹ * (1 / 4) *
          (((2 - u) * Real.exp (-(2 - u) ^ 2 / 8) - u * Real.exp (-u ^ 2 / 8)) +
            (1 - u) * Real.exp (-(1 - u) ^ 2 / 8))) u := by
        rw [hk_fun]
        convert ((h0.add h1).add h2).const_mul (3 * √(2 * π * 2 ^ 2))⁻¹ using 1; ring
      rw [hd.deriv]
      have hpref : 0 < (3 * √(2 * π * 2 ^ 2))⁻¹ * (1 / 4) := by positivity
      have hdiff : 0 < (2 - u) * Real.exp (-(2 - u) ^ 2 / 8) - u * Real.exp (-u ^ 2 / 8) :=
        sub_pos.mpr (hslope_mono ⟨hu.1.le, by linarith [hu.2]⟩
          ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith [hu.2]))
      have hmid : 0 < (1 - u) * Real.exp (-(1 - u) ^ 2 / 8) :=
        mul_pos (by linarith [hu.2]) (Real.exp_pos _)
      exact mul_pos hpref (add_pos hdiff hmid)
    exact fun u hu ↦ hk_mono ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2⟩ hu.1
  · rw [Fin.sum_univ_two]
    have hx0 : x 0 = 0 := by simp [x]
    have hnot1 : ¬ t 1 ≤ 0 := by linarith
    simp only [ht0, hx0, le_rfl, ↓reduceIte, hnot1]
    rw [show (⟨(0 : Fin 2).1 + 1, by omega⟩ : Fin 3) = 1 from rfl,
      show (⟨(0 : Fin 2).1, by omega⟩ : Fin 3) = 0 from rfl]
    intro heq
    apply hne
    linarith

end PwcBoundaryKnotErratum

end

end Papers.arxiv_2205_00336
