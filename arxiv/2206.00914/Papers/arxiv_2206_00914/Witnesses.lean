module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felisia Angela Chiarello, Andrea Tosin,
   "Macroscopic limits of non-local kinetic descriptions of vehicular traffic", arXiv:2206.00914
   (v1), https://arxiv.org/abs/2206.00914, DOI: https://doi.org/10.3934/krm.2022038. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00914.Defs
public import Papers.arxiv_2206_00914.OptimalSpeed
public import Papers.arxiv_2206_00914.FollowTheLeader
public import Papers.arxiv_2206_00914.FollowTheLeaderARZ
public import Papers.arxiv_2206_00914.GeneralisedFTLCutoff
public import Papers.arxiv_2206_00914.GeneralisedFTL
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint Non-Vacuity Witnesses for Non-Local Kinetic Traffic Models

This module constructs unconditional, non-degenerate joint non-vacuity witnesses instantiating
every hypothesis of the main Section 2–4 PDE and hydrodynamic-limit theorems of Chiarello and
Tosin under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ovScaledConservationLaw_witness`: Joint witness for `ovScaledConservationLaw` (`a = 1/2`,
  `ε = 1`, forward-looking kernel `1_{[0,1]}`, non-monokinetic cosine-linear distribution).
- `ovHydrodynamicLimit_conservationLaw_witness`: Joint witness for
  `ovHydrodynamicLimit_conservationLaw` verifying `velDensity ≠ 0`, `Q(f⁰, f⁰)[id] = 0`, the
  limit continuity equation, and `nonLocalFluxModelOne ... 0 = 3/2`.
- `ftlScaledBalanceLaws_witness`: Joint witness for `ftlScaledBalanceLaws` (`λ = 1/2`, `ε = 1`).
- `arzMacroscopicSystem_of_balanceLaws_witness`: Joint witness for
  `arzMacroscopicSystem_of_balanceLaws` with non-zero `(ρ, u)` and `∂_x u(0, 0) = 1`.
- `genFTLScaledBalanceLaws_witness`: Joint witness for `genFTLScaledBalanceLaws` with an
  exponential headway distribution on `(0, ∞)` and non-zero advection and source terms.
- `generalisedARZ_of_balanceLaws_witness`: Joint witness for `generalisedARZ_of_balanceLaws` with
  `V(s) = s / (1 + s)` and `ℬ₁ = 2`.
- `genFTLLimitWeak_taylorApproximation_bound_of_contDiff_witness`: Joint witness for
  `genFTLLimitWeak_taylorApproximation_bound_of_contDiff` with `φ = sin`, verifying
  `headwayDensity f 0 = 3` and `headwayFirstMoment f 0 = 3`.
- `genFTLCutoffWeakOperator_tendsto_limit_witness`: Joint witness for
  `genFTLCutoffWeakOperator_tendsto_limit` with `Ψ_λ(s) = λ s / (1 + λ s)` and `φ = sin`.

## Source correspondence

- `CfTa-kinetic_nonlocal.tex` (`arXiv:2206.00914v2`),
  Sections 2–4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_00914

open MeasureTheory Set Filter
open scoped Topology

/-! ### Shared Kernel, Calculus, and Exponential Helpers -/

private lemma isForwardLookingKernel_Icc01 :
    IsForwardLookingKernel (fun y : ℝ ↦ if y ∈ Icc (0 : ℝ) 1 then 1 else 0) 1 1 := by
  refine ⟨zero_lt_one, zero_le_one,
    Measurable.ite measurableSet_Icc measurable_const measurable_const, ?_, ?_, ?_⟩
  · intro y; dsimp only; split_ifs <;> norm_num
  · intro y hy; simp [hy]
  · intro y; dsimp only; split_ifs <;> norm_num

private lemma integral_two_mul_zero_one : (∫ v in (0 : ℝ)..1, (2 : ℝ) * v) = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; norm_num

private lemma integral_indicator_Icc_quarter :
    (∫ v in (0 : ℝ)..1, (if v ∈ Icc (1 / 4 : ℝ) (3 / 4) then (2 : ℝ) else 0)) = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hrew : (fun v : ℝ ↦ if v ∈ Icc (1 / 4 : ℝ) (3 / 4) then (2 : ℝ) else 0) =
      (Icc (1 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ (2 : ℝ)) := by
    ext v; simp [Set.indicator_apply]
  rw [hrew, setIntegral_indicator measurableSet_Icc]
  have hinter : (Ioc (0 : ℝ) 1 ∩ Icc (1 / 4 : ℝ) (3 / 4)) = Icc (1 / 4 : ℝ) (3 / 4) := by
    ext v; exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
  rw [hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private lemma integral_mul_indicator_Icc_quarter :
    (∫ v in (0 : ℝ)..1, v * (if v ∈ Icc (1 / 4 : ℝ) (3 / 4) then (2 : ℝ) else 0)) = 1 / 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hrew : (fun v : ℝ ↦ v * (if v ∈ Icc (1 / 4 : ℝ) (3 / 4) then (2 : ℝ) else 0)) =
      (Icc (1 / 4 : ℝ) (3 / 4)).indicator (fun v ↦ 2 * v) := by
    ext v; by_cases hv : v ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, Set.indicator_of_mem hv]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, Set.indicator_of_notMem hv, mul_zero]
  rw [hrew, setIntegral_indicator measurableSet_Icc]
  have hinter : (Ioc (0 : ℝ) 1 ∩ Icc (1 / 4 : ℝ) (3 / 4)) = Icc (1 / 4 : ℝ) (3 / 4) := by
    ext v; exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
  rw [hinter, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4),
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

private lemma integrableOn_and_integral_Ioi_of_hasDerivAt {F F' : ℝ → ℝ} {l : ℝ}
    (hcont : Continuous F') (hderiv : ∀ s : ℝ, HasDerivAt F (F' s) s)
    (hnn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ F' s) (hlim : Tendsto F atTop (𝓝 l)) :
    IntegrableOn F' (Ioi (0 : ℝ)) volume ∧ (∫ s in Ioi (0 : ℝ), F' s) = l - F 0 := by
  have hint_ioc : ∀ b : ℝ, IntegrableOn F' (Ioc (0 : ℝ) b) volume := fun _ ↦
    hcont.integrableOn_Ioc
  have hnorm_lim : Tendsto (fun b : ℝ ↦ ∫ s in (0 : ℝ)..b, ‖F' s‖) atTop (𝓝 (l - F 0)) := by
    refine (hlim.sub tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hpos : (∫ s in (0 : ℝ)..b, ‖F' s‖) = ∫ s in (0 : ℝ)..b, F' s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hb] at hs
      rw [Real.norm_of_nonneg (hnn s hs.1)]
    rw [hpos, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable 0 b)]
  exact ⟨integrableOn_Ioi_of_intervalIntegral_norm_tendsto (l - F 0) 0 hint_ioc
    tendsto_id hnorm_lim,
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ ↦ hderiv s) (fun s hs ↦ hnn s hs.le) hlim⟩

private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
  ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)

private lemma tendsto_exp_neg_atTop : Tendsto (fun r : ℝ ↦ Real.exp (-r)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).congr fun _ ↦ rfl

private lemma integrableOn_id_mul_exp_neg :
    IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s)) (Ioi (0 : ℝ)) volume ∧
      (∫ s in Ioi (0 : ℝ), s * Real.exp (-s)) = 1 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -(r + 1) * Real.exp (-r))
      (s * Real.exp (-s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(r + 1)) (-1) s :=
      ((hasDerivAt_id s).add_const 1).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    convert h1.mul (hasDerivAt_exp_neg s) using 1; ring
  have hlim : Tendsto (fun r : ℝ ↦ -(r + 1) * Real.exp (-r)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
    have h2 := tendsto_exp_neg_atTop.neg
    convert h1.add h2 using 1
    · ext r; simp only [pow_one]; ring
    · simp
  have hres := integrableOn_and_integral_Ioi_of_hasDerivAt
    (F' := fun s : ℝ ↦ s * Real.exp (-s))
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg))
    hderiv (fun s hs ↦ mul_nonneg hs (Real.exp_pos _).le) hlim
  simpa using hres

private lemma integrableOn_sq_mul_exp_neg :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.exp (-s)) (Ioi (0 : ℝ)) volume ∧
      (∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-s)) = 2 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -(r ^ 2 + 2 * r + 2) * Real.exp (-r))
      (s ^ 2 * Real.exp (-s)) s := fun s ↦ by
    have hpoly : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 + 2 * r + 2)) (-(2 * s + 2)) s := by
      have hp := (((hasDerivAt_pow 2 s).add ((hasDerivAt_id s).const_mul 2)).add_const 2).neg
      exact (hp.congr_deriv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp)
    convert hpoly.mul (hasDerivAt_exp_neg s) using 1; ring
  have hlim : Tendsto (fun r : ℝ ↦ -(r ^ 2 + 2 * r + 2) * Real.exp (-r)) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).neg
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2).neg
    have h0 := (tendsto_exp_neg_atTop.const_mul 2).neg
    convert h2.add (h1.add h0) using 1
    · ext r; simp only [pow_one]; ring
    · simp
  have hres := integrableOn_and_integral_Ioi_of_hasDerivAt
    (F' := fun s : ℝ ↦ s ^ 2 * Real.exp (-s))
    ((continuous_pow 2).mul (Real.continuous_exp.comp continuous_neg))
    hderiv (fun s _ ↦ mul_nonneg (sq_nonneg s) (Real.exp_pos _).le) hlim
  exact ⟨hres.1, by rw [hres.2]; norm_num⟩

private lemma linearExpNeg_integrableOn (a b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ a * Real.exp (-s) + b * (s * Real.exp (-s)))
      (Ioi (0 : ℝ)) volume :=
  ((integrableOn_exp_neg_Ioi 0).const_mul a).add (integrableOn_id_mul_exp_neg.1.const_mul b)

private lemma mul_linearExpNeg_integrableOn (a b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s * (a * Real.exp (-s) + b * (s * Real.exp (-s))))
      (Ioi (0 : ℝ)) volume := by
  have heq : (fun s : ℝ ↦ s * (a * Real.exp (-s) + b * (s * Real.exp (-s)))) =
      fun s ↦ a * (s * Real.exp (-s)) + b * (s ^ 2 * Real.exp (-s)) := by ext s; ring
  rw [heq]
  exact (integrableOn_id_mul_exp_neg.1.const_mul a).add (integrableOn_sq_mul_exp_neg.1.const_mul b)

private lemma hasDerivAt_two_add_cos (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 2 + Real.cos z) (-Real.sin x) x :=
  ((hasDerivAt_const x (2 : ℝ)).add (Real.hasDerivAt_cos x)).congr_deriv (by ring)

private lemma hasDerivAt_linear_t (a b t : ℝ) : HasDerivAt (fun τ : ℝ ↦ a + τ * b) b t :=
  ((hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const b)).congr_deriv (by ring)

private lemma hasDerivAt_affine_x (a b x : ℝ) : HasDerivAt (fun z : ℝ ↦ a + b * z) b x :=
  ((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).congr_deriv (by ring)

private lemma abs_two_add_cos_le (x : ℝ) : |2 + Real.cos x| ≤ 3 := by
  have hc := Real.abs_cos_le_one x; rw [abs_le] at hc ⊢; constructor <;> linarith [hc.1, hc.2]

private lemma integrable_B01_mul {h : ℝ → ℝ} {y M : ℝ}
    (hm : Measurable (fun xStar ↦ (if xStar - y ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 0) * h xStar))
    (hbnd : ∀ xStar ∈ Icc y (y + 1), |h xStar| ≤ M) :
    Integrable (fun xStar ↦ (if xStar - y ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 0) * h xStar)
      volume := by
  have hsupp : (fun xStar ↦ (if xStar - y ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 0) * h xStar) =
      (Icc y (y + 1)).indicator
        (fun xStar ↦ (if xStar - y ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 0) * h xStar) := by
    ext xStar; by_cases hx : xStar ∈ Icc y (y + 1)
    · rw [Set.indicator_of_mem hx]
    · have hnot : xStar - y ∉ Icc (0 : ℝ) 1 := fun h1 ↦ hx ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [Set.indicator_of_notMem hx, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hnot, zero_mul]
  rw [hsupp]
  refine (Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hm.aestronglyMeasurable
    (M := M) ?_).integrable_indicator measurableSet_Icc
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards with xStar hx
  rw [Real.norm_eq_abs, abs_mul]
  have hB : |if xStar - y ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbnd xStar hx)
  exact (mul_le_mul hB (hbnd xStar hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)

private lemma isFiniteMeasure_restrict_Ioc01 :
    IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩

private lemma integrable_Ioc01_prod_of_bound {F : ℝ × ℝ → ℝ} {M : ℝ}
    (_hM : 0 ≤ M) (hmeas : Measurable F)
    (hbnd : ∀ p : ℝ × ℝ, p.1 ∈ Ioc (0 : ℝ) 1 → p.2 ∈ Ioc (0 : ℝ) 1 → |F p| ≤ M) :
    Integrable F ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Ioc01
  refine (integrable_const M).mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Ioc (0 : ℝ) 1))), p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
  filter_upwards [hae] with p hp
  simpa [Real.norm_eq_abs] using hbnd p hp.1 hp.2

private lemma g0_velDensity (xStar : ℝ) :
    velDensity (fun x v ↦ (2 + Real.cos x) * (2 * v)) xStar = 2 + Real.cos xStar := by
  rw [velDensity_def, intervalIntegral.integral_const_mul, integral_two_mul_zero_one, mul_one]

private lemma g0_deriv_x (y v : ℝ) :
    deriv (fun z ↦ (2 + Real.cos z) * (2 * v)) y = -Real.sin y * (2 * v) :=
  ((hasDerivAt_two_add_cos y).mul_const (2 * v)).deriv

private lemma g0_abs_le (x : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    |(2 + Real.cos x) * (2 * v)| ≤ 6 := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hv.1]
  have h2v : 2 * v ≤ 2 := by linarith [hv.2]
  exact (mul_le_mul (abs_two_add_cos_le x) h2v (mul_nonneg (by norm_num) hv.1)
    (by norm_num)).trans (by norm_num)

/-! ### Witness 1: `ovScaledConservationLaw_witness` -/

/-- Joint non-vacuity witness instantiating `ovScaledConservationLaw` with `a = 1 / 2`, `ε = 1`,
`B = 1_{[0,1]}`, `V(ρ) = 1 / (1 + ρ)`, and `g(x, v) = (2 + cos x) (2 v)` at `(0, 0)`. -/
theorem ovScaledConservationLaw_witness :
    let B : ℝ → ℝ := fun y ↦ if y ∈ Icc (0 : ℝ) 1 then 1 else 0
    let V : ℝ → ℝ := fun ρ ↦ 1 / (1 + ρ)
    let g : ℝ → ℝ → ℝ := fun x v ↦ (2 + Real.cos x) * (2 * v)
    let fEps : ℝ → ℝ → ℝ → ℝ := fun x v t ↦
      g x v + t * (ovKineticOperator B V (1 / 2) g x v - v * deriv (fun z ↦ g z v) x)
    (deriv (fun τ ↦ velDensity (fun y v ↦ fEps y v τ) 0) 0 +
        deriv (fun y ↦ velMomentum (fun z v ↦ fEps z v 0) y) 0 = 0) ∧
      velDensity (fun y v ↦ fEps y v 0) 0 = 3 := by
  intro B V g fEps
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Ioc01
  have hfEps0 : ∀ y w, fEps y w 0 = g y w := fun y w ↦ by simp [fEps]
  have hvel0 : velDensity (fun y v ↦ fEps y v 0) 0 = 3 := by
    have hfun : (fun y v ↦ fEps y v 0) = g := by ext y v; exact hfEps0 y v
    rw [hfun, g0_velDensity 0, Real.cos_zero]; norm_num
  have hV : IsOptimalSpeed V := fun ρ hρ ↦
    ⟨div_nonneg zero_le_one (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have hρ_nn : ∀ xStar : ℝ, 0 ≤ velDensity (fun y w ↦ fEps y w 0) xStar := fun xStar ↦ by
    have hfun : (fun y w ↦ fEps y w 0) = g := by ext y w; exact hfEps0 y w
    rw [hfun, g0_velDensity xStar]; linarith [Real.neg_one_le_cos xStar]
  let df_t : ℝ → ℝ → ℝ → ℝ := fun x v _ ↦
    ovKineticOperator B V (1 / 2) g x v - v * deriv (fun z ↦ g z v) x
  let df_x : ℝ → ℝ → ℝ → ℝ := fun y v _ ↦ -Real.sin y * (2 * v)
  have hht_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ τ ∈ (univ : Set ℝ),
      HasDerivAt (fun q ↦ fEps 0 v q) (df_t 0 v τ) τ :=
    ae_of_all _ fun v τ _ ↦ hasDerivAt_linear_t (g 0 v) (df_t 0 v τ) τ
  have hhx_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ y ∈ (univ : Set ℝ),
      HasDerivAt (fun z ↦ fEps z v 0) (df_x y v 0) y :=
    ae_of_all _ fun v y _ ↦ by
      simpa only [fEps, zero_mul, add_zero] using (hasDerivAt_two_add_cos y).mul_const (2 * v)
  have hV_val : ∀ xStar, V (velDensity (fun y w ↦ fEps y w 0) xStar) =
      1 / (3 + Real.cos xStar) := fun xStar ↦ by
    have hfun : (fun y w ↦ fEps y w 0) = g := by ext y w; exact hfEps0 y w
    rw [hfun, g0_velDensity xStar]; simp only [V]; ring_nf
  have hswap1_rew :
      (Function.uncurry fun v xStar : ℝ ↦
        ∫ vStar in (0 : ℝ)..1,
          B (xStar - 0) * ((1 / (1 - (1 / 2 : ℝ))) *
            (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
              (ovInverseVel (1 / 2) (V (velDensity (fun y w ↦ fEps y w 0) xStar)) v) *
            fEps xStar vStar 0 - fEps 0 v 0 * fEps xStar vStar 0)) =
      fun p : ℝ × ℝ ↦
        B p.2 * (2 * (Icc (0 : ℝ) 1).indicator (fun w : ℝ ↦ 6 * w)
            (2 * p.1 - 1 / (3 + Real.cos p.2)) - 6 * p.1) * (2 + Real.cos p.2) := by
    ext ⟨v, xStar⟩
    dsimp only [Function.uncurry_apply_pair]
    simp_rw [sub_zero, hV_val xStar, hfEps0]
    have h12 : (1 / (1 - (1 / 2 : ℝ))) = 2 := by norm_num
    have hinv : ovInverseVel (1 / 2) (1 / (3 + Real.cos xStar)) v =
        2 * v - 1 / (3 + Real.cos xStar) := by simp only [ovInverseVel_apply]; ring
    have hg0 : ∀ w, g 0 w = 6 * w := fun w ↦ by simp only [g, Real.cos_zero]; ring
    simp_rw [h12, hinv, hg0]
    have hfact :
        (fun vStar ↦
          B xStar * (2 * (Icc (0 : ℝ) 1).indicator (fun w ↦ 6 * w)
              (2 * v - 1 / (3 + Real.cos xStar)) * g xStar vStar -
            6 * v * g xStar vStar)) =
        fun vStar ↦
          (B xStar * (2 * (Icc (0 : ℝ) 1).indicator (fun w ↦ 6 * w)
              (2 * v - 1 / (3 + Real.cos xStar)) - 6 * v) * (2 + Real.cos xStar)) *
            (2 * vStar) := by
      ext vStar; simp only [g]; ring
    rw [hfact, intervalIntegral.integral_const_mul, integral_two_mul_zero_one, mul_one]
  let K1 : ℝ × ℝ → ℝ := fun p ↦
    B p.2 * (2 * (Icc (0 : ℝ) 1).indicator (fun w : ℝ ↦ 6 * w)
        (2 * p.1 - 1 / (3 + Real.cos p.2)) - 6 * p.1) * (2 + Real.cos p.2)
  have hK1_meas : Measurable K1 :=
    (((Measurable.ite measurableSet_Icc measurable_const measurable_const).comp measurable_snd).mul
      ((measurable_const.mul
        (((measurable_const.mul measurable_id).indicator measurableSet_Icc).comp
          ((measurable_const.mul measurable_fst).sub (measurable_const.div
            (measurable_const.add (Real.continuous_cos.measurable.comp measurable_snd)))))).sub
        (measurable_const.mul measurable_fst))).mul
      (measurable_const.add (Real.continuous_cos.measurable.comp measurable_snd))
  let S1 : Set (ℝ × ℝ) := (Ioc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)
  have hS1_meas : MeasurableSet S1 := measurableSet_Ioc.prod measurableSet_Icc
  have hK1_ind : K1 =ᵐ[(volume.restrict (uIoc (0 : ℝ) 1)).prod volume] S1.indicator K1 := by
    have hae_fst : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (uIoc (0 : ℝ) 1)).prod volume),
        p.1 ∈ Ioc (0 : ℝ) 1 := by
      have hm : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (uIoc (0 : ℝ) 1)).prod volume),
          p.1 ∈ uIoc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
      simpa [Set.uIoc_of_le zero_le_one] using hm
    filter_upwards [hae_fst] with p hp1
    by_cases hp2 : p.2 ∈ Icc (0 : ℝ) 1
    · exact (Set.indicator_of_mem (show p ∈ S1 from ⟨hp1, hp2⟩) K1).symm
    · have hp_not : p ∉ S1 := fun h ↦ hp2 h.2
      rw [Set.indicator_of_notMem hp_not]
      have hBp2 : B p.2 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp2
      simp only [K1, hBp2, zero_mul]
  have hswap1 : Integrable
      (Function.uncurry fun v xStar : ℝ ↦
        ∫ vStar in (0 : ℝ)..1,
          B (xStar - 0) * ((1 / (1 - (1 / 2 : ℝ))) *
            (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
              (ovInverseVel (1 / 2) (V (velDensity (fun y w ↦ fEps y w 0) xStar)) v) *
            fEps xStar vStar 0 - fEps 0 v 0 * fEps xStar vStar 0))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) := by
    rw [hswap1_rew]
    have hS1_fin : ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) S1 ≠ ⊤ := by
      rw [Measure.prod_prod]; simp
    refine ((Measure.integrableOn_of_bounded hS1_fin hK1_meas.aestronglyMeasurable
      (M := 54) ?_).integrable_indicator hS1_meas).congr hK1_ind.symm
    rw [ae_restrict_iff' hS1_meas]
    filter_upwards with p hp
    have hB_le : |B p.2| ≤ 1 := by dsimp only [B]; split_ifs <;> norm_num
    have hind_bnd : |(Icc (0 : ℝ) 1).indicator (fun w : ℝ ↦ 6 * w)
        (2 * p.1 - 1 / (3 + Real.cos p.2))| ≤ 6 := by
      by_cases hmem : (2 * p.1 - 1 / (3 + Real.cos p.2)) ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hmem, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hmem.1]
        linarith [hmem.2]
      · rw [Set.indicator_of_notMem hmem, abs_zero]; norm_num
    have h6p1 : |6 * p.1| ≤ 6 := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_of_pos hp.1.1]; linarith [hp.1.2]
    have hmid : |2 * (Icc (0 : ℝ) 1).indicator (fun w : ℝ ↦ 6 * w)
        (2 * p.1 - 1 / (3 + Real.cos p.2)) - 6 * p.1| ≤ 18 :=
      (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h12 : |B p.2| * |2 * (Icc (0 : ℝ) 1).indicator (fun w : ℝ ↦ 6 * w)
        (2 * p.1 - 1 / (3 + Real.cos p.2)) - 6 * p.1| ≤ 18 :=
      (mul_le_mul hB_le hmid (abs_nonneg _) zero_le_one).trans_eq (one_mul 18)
    exact (mul_le_mul h12 (abs_two_add_cos_le p.2) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hswap2 : ∀ xStar : ℝ, Integrable
      (fun p : ℝ × ℝ ↦
        B (xStar - 0) * ((1 / (1 - (1 / 2 : ℝ))) *
          (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
            (ovInverseVel (1 / 2) (V (velDensity (fun y w ↦ fEps y w 0) xStar)) p.1) *
          fEps xStar p.2 0 - fEps 0 p.1 0 * fEps xStar p.2 0))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    intro xStar
    refine integrable_Ioc01_prod_of_bound (M := 108) (by norm_num) ?_ ?_
    · have harg : Measurable (fun p : ℝ × ℝ ↦
          ovInverseVel (1 / 2) (V (velDensity (fun y w ↦ fEps y w 0) xStar)) p.1) := by
        simp only [ovInverseVel_apply]
        exact measurable_fst.sub (measurable_const.mul (measurable_const.sub measurable_fst))
      have hg_m : Measurable (fun w : ℝ ↦ fEps 0 w 0) := by
        simp only [hfEps0, g]; exact measurable_const.mul (measurable_const.mul measurable_id)
      have hfp2 : Measurable (fun p : ℝ × ℝ ↦ fEps xStar p.2 0) := by
        simp only [hfEps0, g]; exact measurable_const.mul (measurable_const.mul measurable_snd)
      exact measurable_const.mul
        (((measurable_const.mul ((hg_m.indicator measurableSet_Icc).comp harg)).mul hfp2).sub
          ((hg_m.comp measurable_fst).mul hfp2))
    · intro p hp1 hp2
      have hB_le : |B (xStar - 0)| ≤ 1 := by dsimp only [B]; split_ifs <;> norm_num
      have hind_le : |(Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
          (ovInverseVel (1 / 2) (V (velDensity (fun y w ↦ fEps y w 0) xStar)) p.1)| ≤ 6 := by
        by_cases hm : ovInverseVel (1 / 2) (V (velDensity (fun y w ↦ fEps y w 0) xStar)) p.1 ∈
            Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hm, hfEps0]; exact g0_abs_le 0 hm
        · rw [Set.indicator_of_notMem hm, abs_zero]; norm_num
      have hfp2_le : |fEps xStar p.2 0| ≤ 6 := by
        rw [hfEps0]; exact g0_abs_le xStar ⟨hp2.1.le, hp2.2⟩
      have hfp1_le : |fEps 0 p.1 0| ≤ 6 := by rw [hfEps0]; exact g0_abs_le 0 ⟨hp1.1.le, hp1.2⟩
      have h12 : |1 / (1 - (1 / 2 : ℝ))| = 2 := by norm_num
      have hterm1 : |1 / (1 - (1 / 2 : ℝ)) * (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
          (ovInverseVel (1 / 2) (V (velDensity (fun y w ↦ fEps y w 0) xStar)) p.1) *
          fEps xStar p.2 0| ≤ 72 := by
        rw [abs_mul, abs_mul, h12]
        have h12' : 2 * |(Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
            (ovInverseVel (1 / 2) (V (velDensity (fun y w ↦ fEps y w 0) xStar)) p.1)| ≤ 12 := by
          linarith
        exact (mul_le_mul h12' hfp2_le (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      have hterm2 : |fEps 0 p.1 0 * fEps xStar p.2 0| ≤ 36 :=
        (abs_mul _ _).trans_le ((mul_le_mul hfp1_le hfp2_le (abs_nonneg _) (by norm_num)).trans_eq
          (by norm_num))
      rw [abs_mul]
      exact (mul_le_mul hB_le ((abs_sub _ _).trans (by linarith : _ ≤ (108 : ℝ)))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 108)
  have hov_int : IntervalIntegrable (fun v ↦ ovKineticOperator B V (1 / 2) g 0 v) volume 0 1 := by
    have hprod := hswap1.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hhalf := hprod.const_mul (1 / 2 : ℝ)
    have heq : (fun v ↦ (1 / 2 : ℝ) * ∫ xStar : ℝ,
        Function.uncurry (fun v xStar : ℝ ↦
          ∫ vStar in (0 : ℝ)..1,
            B (xStar - 0) * ((1 / (1 - (1 / 2 : ℝ))) *
              (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
                (ovInverseVel (1 / 2) (V (velDensity (fun y w ↦ fEps y w 0) xStar)) v) *
              fEps xStar vStar 0 - fEps 0 v 0 * fEps xStar vStar 0)) (v, xStar)) =
        fun v ↦ ovKineticOperator B V (1 / 2) g 0 v := by
      ext v; simp only [Function.uncurry_apply_pair, ovKineticOperator_def, hfEps0, sub_zero]
    rw [heq] at hhalf
    rwa [Set.uIoc_of_le zero_le_one] at hhalf
  have hdt_int : IntervalIntegrable (fun v ↦ df_t 0 v 0) volume 0 1 := by
    have hv_dx : IntervalIntegrable (fun v ↦ v * deriv (fun z ↦ g z v) 0) volume 0 1 := by
      have heq : (fun v ↦ v * deriv (fun z ↦ g z v) 0) = fun _ ↦ 0 := by
        ext v; dsimp only [g]; rw [g0_deriv_x]; simp
      rw [heq]; exact intervalIntegrable_const
    exact hov_int.sub hv_dx
  have hdt_meas : AEStronglyMeasurable (fun v ↦ df_t 0 v 0) (volume.restrict (Ioc 0 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hdt_int).aestronglyMeasurable
  have hcont_g0 : Continuous (fun v : ℝ ↦ g 0 v) :=
    continuous_const.mul (continuous_const.mul continuous_id)
  have hf_t_meas : ∀ᶠ τ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun v ↦ fEps 0 v τ) (volume.restrict (Ioc 0 1)) :=
    Eventually.of_forall fun τ ↦ hcont_g0.aestronglyMeasurable.add (hdt_meas.const_mul τ)
  have hf_x_meas : ∀ᶠ y in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun v ↦ fEps y v 0) (volume.restrict (Ioc 0 1)) :=
    Eventually.of_forall fun y ↦
      (continuous_const.mul (continuous_const.mul continuous_id) :
        Continuous (fun v : ℝ ↦ g y v)).aestronglyMeasurable.congr
        (ae_of_all _ fun v ↦ (hfEps0 y v).symm)
  have hdf_x_meas : AEStronglyMeasurable (fun v ↦ df_x 0 v 0) (volume.restrict (Ioc 0 1)) :=
    (continuous_const.mul (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hx_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ∀ y ∈ (univ : Set ℝ),
      ‖df_x y v 0‖ ≤ (2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv y _
    simp only [df_x, Real.norm_eq_abs, abs_mul, abs_neg]
    have h2v : |2| * |v| ≤ 2 := by
      rw [abs_of_pos (by norm_num), abs_of_pos hv.1]; linarith [hv.2]
    exact (mul_le_mul (Real.abs_sin_le_one y) h2v (by positivity) zero_le_one).trans_eq (one_mul 2)
  have hf0_int : IntervalIntegrable (fun v ↦ fEps 0 v 0) volume 0 1 :=
    (hcont_g0.intervalIntegrable 0 1).congr fun v _ ↦ (hfEps0 0 v).symm
  refine ⟨ovScaledConservationLaw fEps df_t df_x (fun v ↦ ‖df_t 0 v 0‖) (fun _ ↦ 2)
    (by norm_num) (by norm_num) one_ne_zero hV hρ_nn univ_mem hf_t_meas hf0_int hdt_meas
    (ae_of_all _ fun v τ _ ↦ by dsimp only [df_t]; exact le_rfl)
    hdt_int.norm hht_diff univ_mem hf_x_meas hdf_x_meas hx_bound
    intervalIntegrable_const hhx_diff hswap1 hswap2 ?_, hvel0⟩
  intro v _
  have hfun : (fun y w ↦ fEps y w 0) = g := by ext y w; exact hfEps0 y w
  rw [hfun]
  have hdg0 : deriv (fun z ↦ g z v) 0 = 0 := by dsimp only [g]; rw [g0_deriv_x]; simp
  dsimp only [df_t, df_x]
  rw [hdg0]
  simp only [Real.sin_zero, neg_zero, zero_mul, one_div, inv_one, one_mul, mul_zero, sub_zero,
    add_zero]

/-! ### Witness 2: `ovHydrodynamicLimit_conservationLaw_witness` -/

/-- Joint non-vacuity witness instantiating `ovHydrodynamicLimit_conservationLaw` with `a = 1 / 2`,
`B = 1_{[0,1]}`, `V ≡ 1 / 2`, and `f⁰(x, v, t) = (2 + cos (x - t / 2)) * 2 * 1_{[1/4, 3/4]}(v)`
at `(0, 0)`. -/
theorem ovHydrodynamicLimit_conservationLaw_witness :
    let B : ℝ → ℝ := fun y ↦ if y ∈ Icc (0 : ℝ) 1 then 1 else 0
    let V : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let f0 : ℝ → ℝ → ℝ → ℝ := fun x v t ↦
      (2 + Real.cos (x - t / 2)) * (if v ∈ Icc (1 / 4 : ℝ) (3 / 4) then 2 else 0)
    (∀ y : ℝ, velDensity (fun z v ↦ f0 z v 0) y ≠ 0) ∧
      (∀ y : ℝ, ovWeakKineticOperator B V (1 / 2) (fun z v ↦ f0 z v 0) id y = 0) ∧
      (deriv (fun τ ↦ velDensity (fun y v ↦ f0 y v τ) 0) 0 +
        deriv (fun y ↦
          nonLocalFluxModelOne B V (fun z ↦ velDensity (fun w v ↦ f0 w v 0) z) y) 0 = 0) ∧
      nonLocalFluxModelOne B V (fun z ↦ velDensity (fun w v ↦ f0 w v 0) z) 0 = 3 / 2 := by
  intro B V f0
  have hvel : ∀ z τ, velDensity (fun y v ↦ f0 y v τ) z = 2 + Real.cos (z - τ / 2) := fun z τ ↦ by
    rw [velDensity_def]
    simp only [f0, intervalIntegral.integral_const_mul, integral_indicator_Icc_quarter, mul_one]
  have hvel0 : ∀ z, velDensity (fun y v ↦ f0 y v 0) z = 2 + Real.cos z := fun z ↦ by
    simpa using hvel z 0
  have hρ_ne : ∀ y : ℝ, velDensity (fun z v ↦ f0 z v 0) y ≠ 0 := fun y ↦ by
    rw [hvel0 y]; linarith [Real.neg_one_le_cos y]
  have hmom0 : ∀ z, velMomentum (fun y v ↦ f0 y v 0) z = (1 / 2) * (2 + Real.cos z) := fun z ↦ by
    rw [velMomentum_def]
    have hrew : (fun v ↦ v * f0 z v 0) =
        fun v ↦ (2 + Real.cos z) * (v * (if v ∈ Icc (1 / 4 : ℝ) (3 / 4) then (2 : ℝ) else 0)) := by
      ext v; simp [f0]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_mul_indicator_Icc_quarter, mul_comm]
  have hf0_int : ∀ y : ℝ, IntervalIntegrable (fun v ↦ f0 y v 0) volume 0 1 := fun y ↦ by
    simp only [f0]
    exact (IntegrableOn.intervalIntegrable
      (((measurable_const.ite measurableSet_Icc measurable_const).aestronglyMeasurable
        |> fun hm ↦ Measure.integrableOn_of_bounded (by simp) hm (M := 2) (ae_of_all _ fun v ↦ by
          rw [Real.norm_eq_abs]; split_ifs <;> norm_num)))).const_mul _
  have hf1_int : ∀ y : ℝ, IntervalIntegrable (fun v ↦ v * f0 y v 0) volume 0 1 := fun y ↦
    (hf0_int y).continuousOn_mul continuousOn_id
  have hmean0 : ∀ y : ℝ, velMeanSpeed (fun z v ↦ f0 z v 0) y = 1 / 2 := fun y ↦ by
    rw [velMeanSpeed_def, hmom0 y, hvel0 y]
    have hne : 2 + Real.cos y ≠ 0 := by linarith [Real.neg_one_le_cos y]
    field_simp [hne]
  have hmaxw : ∀ y : ℝ, ovWeakKineticOperator B V (1 / 2) (fun z v ↦ f0 z v 0) id y = 0 := by
    intro y
    rw [integral_id_mul_ovWeakKineticOperator (hρ_ne y) (hf0_int y) (hf1_int y)]
    simp only [V, hmean0 y, sub_self, mul_zero, integral_zero]
  have hdt : deriv (fun τ ↦ velDensity (fun y v ↦ f0 y v τ) 0) 0 = 0 := by
    have hrew : (fun τ ↦ velDensity (fun y v ↦ f0 y v τ) 0) = fun τ ↦ 2 + Real.cos (0 - τ / 2) := by
      ext τ; exact hvel 0 τ
    rw [hrew]
    have harg : HasDerivAt (fun τ : ℝ ↦ 0 - τ / 2) (-(1 / 2 : ℝ)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub (0 : ℝ)).congr_deriv (by norm_num)
    have hd : HasDerivAt (fun τ ↦ 2 + Real.cos (0 - τ / 2))
        (-Real.sin (0 - 0 / 2) * (-(1 / 2 : ℝ))) 0 :=
      (((Real.hasDerivAt_cos _).comp 0 harg).const_add (2 : ℝ)).congr_deriv (by ring)
    rw [hd.deriv]; simp
  have hdx : deriv (fun y ↦ velMomentum (fun z v ↦ f0 z v 0) y) 0 = 0 := by
    have hrew : (fun y ↦ velMomentum (fun z v ↦ f0 z v 0) y) =
        fun y ↦ (1 / 2 : ℝ) * (2 + Real.cos y) := by ext y; exact hmom0 y
    rw [hrew, ((hasDerivAt_two_add_cos 0).const_mul (1 / 2 : ℝ)).deriv]; simp
  have hInt2 : ∀ y : ℝ,
      Integrable (fun xStar ↦ B (xStar - y) * velDensity (fun z v ↦ f0 z v 0) xStar) volume := by
    intro y
    have hrew : (fun xStar ↦ B (xStar - y) * velDensity (fun z v ↦ f0 z v 0) xStar) =
        fun xStar ↦ B (xStar - y) * (2 + Real.cos xStar) := by ext xStar; rw [hvel0 xStar]
    rw [hrew]
    refine integrable_B01_mul (h := fun xStar ↦ 2 + Real.cos xStar) (M := 3) ?_
      fun xStar _ ↦ abs_two_add_cos_le xStar
    exact ((Measurable.ite measurableSet_Icc measurable_const measurable_const).comp
      (measurable_id.sub measurable_const)).mul
      (measurable_const.add Real.continuous_cos.measurable)
  have hInt1 : ∀ y : ℝ,
      Integrable (fun xStar ↦ B (xStar - y) * velDensity (fun z v ↦ f0 z v 0) xStar *
        V (velDensity (fun z v ↦ f0 z v 0) xStar)) volume := fun y ↦ by
    simpa only [V] using (hInt2 y).mul_const (1 / 2 : ℝ)
  have hden : ∀ y : ℝ,
      (convolution (reflectKernel B) (velDensity (fun z v ↦ f0 z v 0))
        (ContinuousLinearMap.mul ℝ ℝ) volume) y ≠ 0 := by
    intro y
    rw [reflectKernel_convolution_apply]
    have hlow : (1 : ℝ) ≤ ∫ xStar : ℝ, B (xStar - y) * velDensity (fun z v ↦ f0 z v 0) xStar := by
      have hind_int : Integrable ((Icc y (y + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
        (Measure.integrableOn_of_bounded measure_Icc_lt_top.ne aestronglyMeasurable_const
          (M := 1) (ae_of_all _ fun _ ↦ by norm_num)).integrable_indicator measurableSet_Icc
      have hind_val : (∫ xStar : ℝ, (Icc y (y + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) xStar) = 1 := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by linarith)]; ring
      rw [← hind_val]
      refine integral_mono hind_int (hInt2 y) fun xStar ↦ ?_
      by_cases hx : xStar ∈ Icc y (y + 1)
      · have hx' : xStar - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hB1 : B (xStar - y) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hx' h
        rw [Set.indicator_of_mem hx, hB1, one_mul, hvel0 xStar]
        linarith [Real.neg_one_le_cos xStar]
      · have hnot : xStar - y ∉ Icc (0 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
        have hB0 : B (xStar - y) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        rw [Set.indicator_of_notMem hx, hB0, zero_mul]
    linarith
  have hflux0 : nonLocalFluxModelOne B V (fun z ↦ velDensity (fun w v ↦ f0 w v 0) z) 0 =
      3 / 2 := by
    rw [nonLocalFluxModelOne_def, reflectKernel_convolution_apply, reflectKernel_convolution_apply]
    have hnum :
        (∫ xStar : ℝ, B (xStar - 0) *
          (velDensity (fun w v ↦ f0 w v 0) xStar * V (velDensity (fun w v ↦ f0 w v 0) xStar))) =
        (1 / 2 : ℝ) * ∫ xStar : ℝ, B (xStar - 0) * velDensity (fun w v ↦ f0 w v 0) xStar := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun xStar ↦ by simp only [V]; ring)
    have hden0 : (∫ xStar : ℝ, B (xStar - 0) * velDensity (fun w v ↦ f0 w v 0) xStar) ≠ 0 := by
      simpa [reflectKernel_convolution_apply] using hden 0
    rw [hnum, hvel0 0, Real.cos_zero]
    field_simp [hden0]
    norm_num
  refine ⟨hρ_ne, hmaxw, ?_, hflux0⟩
  exact ovHydrodynamicLimit_conservationLaw (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (by rw [hdt, hdx, add_zero]) (Eventually.of_forall hρ_ne) (Eventually.of_forall hf0_int)
    (Eventually.of_forall hf1_int) (Eventually.of_forall hInt1) (Eventually.of_forall hInt2)
    (Eventually.of_forall hden) (Eventually.of_forall hmaxw)

/-! ### Witness 3: `ftlScaledBalanceLaws_witness` -/

/-- Joint non-vacuity witness instantiating `ftlScaledBalanceLaws` with `λ = 1 / 2`, `ε = 1`,
`B = 1_{[0,1]}`, and `g(x, v) = (2 + cos x) (2 v)` at `(0, 0)`. -/
theorem ftlScaledBalanceLaws_witness :
    let B : ℝ → ℝ := fun y ↦ if y ∈ Icc (0 : ℝ) 1 then 1 else 0
    let g : ℝ → ℝ → ℝ := fun x v ↦ (2 + Real.cos x) * (2 * v)
    let fEps : ℝ → ℝ → ℝ → ℝ := fun x v t ↦
      g x v + t *
        ((kernelMass B / 1) * boltzmannFTLOperator (1 / 2) g g x v +
          kernelFirstMoment B *
            boltzmannFTLOperator (1 / 2) g (fun y w ↦ deriv (fun z ↦ g z w) y) x v -
          v * deriv (fun z ↦ g z v) x)
    (deriv (fun τ ↦ velDensity (fun y v ↦ fEps y v τ) 0) 0 +
        deriv (fun y ↦ velMomentum (fun z v ↦ fEps z v 0) y) 0 = 0) ∧
      (deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) 0) 0 +
        deriv (fun y ↦ velSecondMoment (fun z v ↦ fEps z v 0) y) 0 =
        ((1 / 2 : ℝ) * kernelFirstMoment B / 2) *
          (velDensity (fun y v ↦ fEps y v 0) 0 *
              deriv (fun y ↦ velMomentum (fun z v ↦ fEps z v 0) y) 0 -
            velMomentum (fun y v ↦ fEps y v 0) 0 *
              deriv (fun y ↦ velDensity (fun z v ↦ fEps z v 0) y) 0)) ∧
      velDensity (fun y v ↦ fEps y v 0) 0 = 3 := by
  intro B g fEps
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Ioc01
  have hfEps0 : ∀ y w, fEps y w 0 = g y w := fun y w ↦ by simp [fEps]
  have hvel0 : velDensity (fun y v ↦ fEps y v 0) 0 = 3 := by
    have hfun : (fun y v ↦ fEps y v 0) = g := by ext y v; exact hfEps0 y v
    rw [hfun, g0_velDensity 0, Real.cos_zero]; norm_num
  let df_t0 : ℝ → ℝ := fun v ↦
    (kernelMass B / 1) * boltzmannFTLOperator (1 / 2) g g 0 v +
      kernelFirstMoment B *
        boltzmannFTLOperator (1 / 2) g (fun y w ↦ deriv (fun z ↦ g z w) y) 0 v -
      v * deriv (fun z ↦ g z v) 0
  have hdt_eq : ∀ v τ, deriv (fun s ↦ fEps 0 v s) τ = df_t0 v := fun v τ ↦
    (hasDerivAt_linear_t (g 0 v) (df_t0 v) τ).deriv
  have hdt_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ τ ∈ (univ : Set ℝ), DifferentiableAt ℝ (fun s ↦ fEps 0 v s) τ :=
    ae_of_all _ fun v τ _ ↦ (hasDerivAt_linear_t (g 0 v) (df_t0 v) τ).differentiableAt
  have hdx_eq : ∀ v y, deriv (fun z ↦ fEps z v 0) y = -Real.sin y * (2 * v) := fun v y ↦ by
    have hfun : (fun z ↦ fEps z v 0) = fun z ↦ g z v := by ext z; exact hfEps0 z v
    rw [hfun, g0_deriv_x y v]
  have hdx_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ y ∈ (univ : Set ℝ), DifferentiableAt ℝ (fun z ↦ fEps z v 0) y := by
    refine ae_of_all _ fun v y _ ↦ ?_
    have hfun : (fun z ↦ fEps z v 0) = fun z ↦ g z v := by ext z; exact hfEps0 z v
    rw [hfun]
    exact ((hasDerivAt_two_add_cos y).mul_const (2 * v)).differentiableAt
  have hswap_ff : Integrable
      (fun p : ℝ × ℝ ↦
        (1 / (1 - (1 / 2 : ℝ))) * (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
            (ftlInverseVel (1 / 2) p.2 p.1) * fEps 0 p.2 0 -
          fEps 0 p.1 0 * fEps 0 p.2 0)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine integrable_Ioc01_prod_of_bound (M := 108) (by norm_num) ?_ ?_
    · have harg : Measurable (fun p : ℝ × ℝ ↦ ftlInverseVel (1 / 2) p.2 p.1) := by
        simp only [ftlInverseVel_apply]
        exact measurable_fst.sub (measurable_const.mul (measurable_snd.sub measurable_fst))
      have hf0_m : Measurable (fun w : ℝ ↦ fEps 0 w 0) := by
        simp only [hfEps0, g]; exact measurable_const.mul (measurable_const.mul measurable_id)
      exact ((measurable_const.mul ((hf0_m.indicator measurableSet_Icc).comp harg)).mul
        (hf0_m.comp measurable_snd)).sub ((hf0_m.comp measurable_fst).mul
          (hf0_m.comp measurable_snd))
    · intro p hp1 hp2
      have hind_le : |(Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
          (ftlInverseVel (1 / 2) p.2 p.1)| ≤ 6 := by
        by_cases hm : ftlInverseVel (1 / 2) p.2 p.1 ∈ Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hm, hfEps0]; exact g0_abs_le 0 hm
        · rw [Set.indicator_of_notMem hm, abs_zero]; norm_num
      have hp1_le : |fEps 0 p.1 0| ≤ 6 := by rw [hfEps0]; exact g0_abs_le 0 ⟨hp1.1.le, hp1.2⟩
      have hp2_le : |fEps 0 p.2 0| ≤ 6 := by rw [hfEps0]; exact g0_abs_le 0 ⟨hp2.1.le, hp2.2⟩
      have h12 : |1 / (1 - (1 / 2 : ℝ))| = 2 := by norm_num
      have hterm1 : |1 / (1 - (1 / 2 : ℝ)) * (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
          (ftlInverseVel (1 / 2) p.2 p.1) * fEps 0 p.2 0| ≤ 72 := by
        rw [abs_mul, abs_mul, h12]
        have h12' : 2 * |(Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
            (ftlInverseVel (1 / 2) p.2 p.1)| ≤ 12 := by linarith
        exact (mul_le_mul h12' hp2_le (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      have hterm2 : |fEps 0 p.1 0 * fEps 0 p.2 0| ≤ 36 :=
        (abs_mul _ _).trans_le ((mul_le_mul hp1_le hp2_le (abs_nonneg _) (by norm_num)).trans_eq
          (by norm_num))
      exact (abs_sub _ _).trans (by linarith)
  have hswap_fdf : Integrable
      (fun p : ℝ × ℝ ↦
        (1 / (1 - (1 / 2 : ℝ))) * (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
            (ftlInverseVel (1 / 2) p.2 p.1) * deriv (fun z ↦ fEps z p.2 0) 0 -
          fEps 0 p.1 0 * deriv (fun z ↦ fEps z p.2 0) 0)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hzero : (fun p : ℝ × ℝ ↦
        (1 / (1 - (1 / 2 : ℝ))) * (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
            (ftlInverseVel (1 / 2) p.2 p.1) * deriv (fun z ↦ fEps z p.2 0) 0 -
          fEps 0 p.1 0 * deriv (fun z ↦ fEps z p.2 0) 0) = fun _ ↦ 0 := by
      ext p; rw [hdx_eq p.2 0]; simp
    rw [hzero]; exact integrable_zero _ _ _
  have hgain : ∀ vStar : ℝ,
      IntervalIntegrable
        (fun v ↦ (1 / (1 - (1 / 2 : ℝ))) *
          (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0) (ftlInverseVel (1 / 2) vStar v))
        volume 0 1 := by
    intro vStar
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hm : Measurable (fun v ↦ (1 / (1 - (1 / 2 : ℝ))) *
        (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0) (ftlInverseVel (1 / 2) vStar v)) := by
      have harg : Measurable (fun v ↦ ftlInverseVel (1 / 2) vStar v) := by
        simp only [ftlInverseVel_apply]
        exact measurable_id.sub (measurable_const.mul (measurable_const.sub measurable_id))
      have hf0_m : Measurable (fun w : ℝ ↦ fEps 0 w 0) := by
        simp only [hfEps0, g]; exact measurable_const.mul (measurable_const.mul measurable_id)
      exact measurable_const.mul ((hf0_m.indicator measurableSet_Icc).comp harg)
    refine (integrable_const (12 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, show |1 / (1 - (1 / 2 : ℝ))| = 2 by norm_num]
    by_cases hmem : ftlInverseVel (1 / 2) vStar v ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hmem, hfEps0]; linarith [g0_abs_le 0 hmem]
    · rw [Set.indicator_of_notMem hmem, abs_zero, mul_zero]; norm_num
  have hB_gg_int : IntervalIntegrable (boltzmannFTLOperator (1 / 2) g g 0) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hprod := (hswap_ff.integral_prod_left).const_mul (1 / 2 : ℝ)
    refine hprod.congr (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [boltzmannFTLOperator_def, intervalIntegral.integral_of_le zero_le_one]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun vStar _ ↦ ?_
    simp only [hfEps0]
  have hB_gdf_int : IntervalIntegrable
      (boltzmannFTLOperator (1 / 2) g (fun y w ↦ deriv (fun z ↦ g z w) y) 0) volume 0 1 := by
    have hzero : boltzmannFTLOperator (1 / 2) g (fun y w ↦ deriv (fun z ↦ g z w) y) 0 =
        fun _ ↦ 0 := by
      ext v
      rw [boltzmannFTLOperator_def]
      dsimp only [g]
      simp_rw [g0_deriv_x]
      simp
    rw [hzero]; exact intervalIntegrable_const
  have hdt_int : IntervalIntegrable df_t0 volume 0 1 := by
    have hrew : df_t0 = fun v ↦ (kernelMass B / 1) * boltzmannFTLOperator (1 / 2) g g 0 v +
        kernelFirstMoment B *
          boltzmannFTLOperator (1 / 2) g (fun y w ↦ deriv (fun z ↦ g z w) y) 0 v - 0 := by
      ext v; dsimp only [df_t0]; rw [g0_deriv_x 0 v]; simp
    rw [hrew]
    exact ((hB_gg_int.const_mul _).add (hB_gdf_int.const_mul _)).sub intervalIntegrable_const
  have hdt_meas : AEStronglyMeasurable (fun v ↦ deriv (fun s ↦ fEps 0 v s) 0)
      (volume.restrict (Ioc 0 1)) := by
    have heq : (fun v ↦ deriv (fun s ↦ fEps 0 v s) 0) = df_t0 := by ext v; exact hdt_eq v 0
    rw [heq]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      hdt_int).aestronglyMeasurable
  have hcont_g0 : Continuous (fun v : ℝ ↦ g 0 v) :=
    continuous_const.mul (continuous_const.mul continuous_id)
  have hf_t_meas : ∀ᶠ τ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun v ↦ fEps 0 v τ) (volume.restrict (Ioc 0 1)) :=
    Eventually.of_forall fun τ ↦ hcont_g0.aestronglyMeasurable.add
      ((((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        hdt_int).aestronglyMeasurable).const_mul τ)
  have hf_t0_int : IntervalIntegrable (fun v ↦ fEps 0 v 0) volume 0 1 :=
    (hcont_g0.intervalIntegrable 0 1).congr fun v _ ↦ (hfEps0 0 v).symm
  have hf_x_meas : ∀ᶠ y in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun v ↦ fEps y v 0) (volume.restrict (Ioc 0 1)) :=
    Eventually.of_forall fun y ↦
      (continuous_const.mul (continuous_const.mul continuous_id) :
        Continuous (fun v : ℝ ↦ g y v)).aestronglyMeasurable.congr
        (ae_of_all _ fun v ↦ (hfEps0 y v).symm)
  have hdx_meas : AEStronglyMeasurable (fun v ↦ deriv (fun z ↦ fEps z v 0) 0)
      (volume.restrict (Ioc 0 1)) := by
    have heq : (fun v ↦ deriv (fun z ↦ fEps z v 0) 0) = fun _ ↦ 0 := by
      ext v; rw [hdx_eq v 0]; simp
    rw [heq]; exact aestronglyMeasurable_const
  have hdx_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ y ∈ (univ : Set ℝ), ‖deriv (fun z ↦ fEps z v 0) y‖ ≤ (2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv y _
    rw [hdx_eq v y, Real.norm_eq_abs, abs_mul, abs_neg]
    have h2v : |2 * v| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_of_pos hv.1]; linarith [hv.2]
    exact (mul_le_mul (Real.abs_sin_le_one y) h2v (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hres := ftlScaledBalanceLaws (B := B) (lam := 1 / 2) (eps := 1) (x₀ := 0) (t₀ := 0) fEps
    (by norm_num) (by norm_num) one_ne_zero univ_mem hf_t_meas hf_t0_int hdt_meas
    (ae_of_all _ fun v τ _ ↦ by rw [hdt_eq v τ]) hdt_int.norm hdt_diff
    univ_mem hf_x_meas hdx_meas hdx_bound intervalIntegrable_const hdx_diff
    hgain hswap_ff hswap_fdf ?_
  · exact ⟨hres.1, hres.2, hvel0⟩
  · intro v _
    rw [hdt_eq v 0, hdx_eq v 0]
    have hf_fun : (fun y w ↦ fEps y w 0) = g := by ext y w; exact hfEps0 y w
    have hdx_fun : (fun y w ↦ deriv (fun z ↦ fEps z w 0) y) =
        fun y w ↦ deriv (fun z ↦ g z w) y := by
      ext y w; rw [hdx_eq w y, g0_deriv_x y w]
    rw [hf_fun, hdx_fun]
    dsimp only [df_t0]
    rw [g0_deriv_x 0 v]
    simp

/-! ### Witness 4: `arzMacroscopicSystem_of_balanceLaws_witness` -/

/-- Joint non-vacuity witness instantiating `arzMacroscopicSystem_of_balanceLaws` with `λ = 1 / 2`,
`ℬ₁ = 1`, `ρ(x, t) = 1 - 2 t + x`, and `u(x, t) = 1 + x - (3 / 4) t` at `(0, 0)`. -/
theorem arzMacroscopicSystem_of_balanceLaws_witness :
    let ρ : ℝ → ℝ → ℝ := fun x t ↦ 1 - 2 * t + x
    let u : ℝ → ℝ → ℝ := fun x t ↦ 1 + x - (3 / 4) * t
    (deriv (fun τ ↦ ρ 0 τ) 0 + deriv (fun y ↦ ρ y 0 * u y 0) 0 = 0 ∧
        deriv (fun τ ↦ u 0 τ) 0 +
          (u 0 0 - ρ 0 0 * ((1 / 2 : ℝ) * 1 / 2)) * deriv (fun y ↦ u y 0) 0 = 0) ∧
      ρ 0 0 = 1 ∧ u 0 0 = 1 ∧ deriv (fun y ↦ u y 0) 0 = 1 := by
  intro ρ u
  have ht_rho : HasDerivAt (fun τ ↦ ρ 0 τ) (-2) 0 :=
    (hasDerivAt_linear_t 1 (-2) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [ρ]; ring)
  have hx_rho : HasDerivAt (fun y ↦ ρ y 0) 1 0 :=
    (hasDerivAt_affine_x 1 1 0).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [ρ])
  have ht_u : HasDerivAt (fun τ ↦ u 0 τ) (-3 / 4) 0 :=
    (hasDerivAt_linear_t 1 (-3 / 4) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [u]; ring)
  have hx_u : HasDerivAt (fun y ↦ u y 0) 1 0 :=
    (hasDerivAt_affine_x 1 1 0).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [u])
  have hρ0 : ρ 0 0 = 1 := by simp [ρ]
  have hu0 : u 0 0 = 1 := by simp [u]
  have hmass : deriv (fun τ ↦ ρ 0 τ) 0 + deriv (fun y ↦ ρ y 0 * u y 0) 0 = 0 := by
    have hdx_ru : deriv (fun y ↦ ρ y 0 * u y 0) 0 = 1 * u 0 0 + ρ 0 0 * 1 := (hx_rho.mul hx_u).deriv
    rw [ht_rho.deriv, hdx_ru, hρ0, hu0]; norm_num
  have hmom : deriv (fun τ ↦ ρ 0 τ * u 0 τ) 0 + deriv (fun y ↦ ρ y 0 * (u y 0) ^ 2) 0 =
      ((1 / 2 : ℝ) * 1 / 2) *
        (ρ 0 0 * deriv (fun y ↦ ρ y 0 * u y 0) 0 - (ρ 0 0 * u 0 0) * deriv (fun y ↦ ρ y 0) 0) := by
    have hdx_u2 : HasDerivAt (fun y ↦ (u y 0) ^ 2) (2 * u 0 0 * 1) 0 :=
      (hx_u.pow 2).congr_deriv (by simp)
    have hdt_ru : deriv (fun τ ↦ ρ 0 τ * u 0 τ) 0 = (-2) * u 0 0 + ρ 0 0 * (-3 / 4) :=
      (ht_rho.mul ht_u).deriv
    have hdx_ru2 : deriv (fun y ↦ ρ y 0 * (u y 0) ^ 2) 0 =
        1 * (u 0 0) ^ 2 + ρ 0 0 * (2 * u 0 0 * 1) := (hx_rho.mul hdx_u2).deriv
    have hdx_ru : deriv (fun y ↦ ρ y 0 * u y 0) 0 = 1 * u 0 0 + ρ 0 0 * 1 := (hx_rho.mul hx_u).deriv
    rw [hdt_ru, hdx_ru2, hdx_ru, hx_rho.deriv, hρ0, hu0]
    norm_num
  exact ⟨arzMacroscopicSystem_of_balanceLaws (lam := 1 / 2) (B1 := 1) (ρ := ρ) (u := u)
    (x := 0) (t := 0) (by rw [hρ0]; norm_num) ht_rho.differentiableAt hx_rho.differentiableAt
    ht_u.differentiableAt hx_u.differentiableAt hmass hmom, hρ0, hu0, hx_u.deriv⟩

/-! ### Witness 5: `genFTLScaledBalanceLaws_witness` -/

/-- Joint non-vacuity witness instantiating `genFTLScaledBalanceLaws` with `V(s) = s / (1 + s)`,
`ℬ₀ = 1 / 2`, `ℬ₁ = 1 / 6`, `ε = 1`, and an exponential headway distribution on `(0, ∞)` with
non-zero time and space derivatives at `(0, 0)`. -/
theorem genFTLScaledBalanceLaws_witness :
    let V : ℝ → ℝ := fun s ↦ s / (1 + s)
    let fEps : ℝ → ℝ → ℝ → ℝ := fun x s t ↦
      (2 + Real.cos x) * Real.exp (-s) +
        (1 / 2 : ℝ) * (1 + Real.sin x) * ((1 + s) * Real.exp (-s)) +
        t * ((-1 / 8 : ℝ) * Real.exp (-s) + (-3 / 8 : ℝ) * (s * Real.exp (-s)))
    (deriv (fun τ ↦ ∫ s in Ioi (0 : ℝ), fEps 0 s τ) 0 +
        deriv (fun y ↦ ∫ s in Ioi (0 : ℝ), V s * fEps y s 0) 0 = 0) ∧
      (deriv (fun τ ↦ ∫ s in Ioi (0 : ℝ), s * fEps 0 s τ) 0 +
        deriv (fun y ↦ ∫ s in Ioi (0 : ℝ), s * (V s * fEps y s 0)) 0 =
        ((1 / 6 : ℝ) / 2) *
          ((∫ s in Ioi (0 : ℝ), fEps 0 s 0) *
              deriv (fun y ↦ ∫ sStar in Ioi (0 : ℝ), sStar * fEps y sStar 0) 0 -
            (∫ s in Ioi (0 : ℝ), s * fEps 0 s 0) *
              deriv (fun y ↦ ∫ sStar in Ioi (0 : ℝ), fEps y sStar 0) 0)) ∧
      (∫ s in Ioi (0 : ℝ), fEps 0 s 0) = 4 := by
  intro V fEps
  have he0_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_neg_Ioi 0
  have he0_val : (∫ s in Ioi (0 : ℝ), Real.exp (-s)) = 1 := integral_exp_neg_Ioi_zero
  obtain ⟨he1_int, he1_val⟩ := integrableOn_id_mul_exp_neg
  obtain ⟨he2_int, he2_val⟩ := integrableOn_sq_mul_exp_neg
  have hV : IsOptimalSpeed V := fun s hs ↦
    ⟨div_nonneg hs (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have hV_meas : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))) :=
    (measurable_id.div (measurable_const.add measurable_id)).aestronglyMeasurable
  have hf0_eq : (fun s ↦ fEps 0 s 0) =
      fun s ↦ (7 / 2 : ℝ) * Real.exp (-s) + (1 / 2 : ℝ) * (s * Real.exp (-s)) := by
    ext s; simp only [fEps, Real.cos_zero, Real.sin_zero]; ring
  have hsf0_eq : (fun s ↦ s * fEps 0 s 0) =
      fun s ↦ s * ((7 / 2 : ℝ) * Real.exp (-s) + (1 / 2 : ℝ) * (s * Real.exp (-s))) := by
    ext s; rw [congrFun hf0_eq s]
  have hf0 : IntegrableOn (fun s ↦ fEps 0 s 0) (Ioi (0 : ℝ)) volume := by
    rw [hf0_eq]; exact linearExpNeg_integrableOn _ _
  have hf1 : IntegrableOn (fun s ↦ s * fEps 0 s 0) (Ioi (0 : ℝ)) volume := by
    rw [hsf0_eq]; exact mul_linearExpNeg_integrableOn _ _
  have hrho0 : (∫ s in Ioi (0 : ℝ), fEps 0 s 0) = 4 := by
    rw [hf0_eq, integral_add (he0_int.const_mul _) (he1_int.const_mul _),
      integral_const_mul, integral_const_mul, he0_val, he1_val]; norm_num
  have hm0 : (∫ s in Ioi (0 : ℝ), s * fEps 0 s 0) = 9 / 2 := by
    have hsf' : (fun s ↦ s * fEps 0 s 0) =
        fun s ↦ (7 / 2 : ℝ) * (s * Real.exp (-s)) + (1 / 2 : ℝ) * (s ^ 2 * Real.exp (-s)) := by
      ext s; rw [congrFun hf0_eq s]; ring
    rw [hsf', integral_add (he1_int.const_mul _) (he2_int.const_mul _),
      integral_const_mul, integral_const_mul, he1_val, he2_val]; norm_num
  let dt_fn : ℝ → ℝ := fun s ↦ (-1 / 8 : ℝ) * Real.exp (-s) + (-3 / 8 : ℝ) * (s * Real.exp (-s))
  have hdt_deriv : ∀ s τ : ℝ, HasDerivAt (fun τ' ↦ fEps 0 s τ') (dt_fn s) τ := fun s τ ↦
    hasDerivAt_linear_t ((2 + Real.cos 0) * Real.exp (-s) +
      (1 / 2 : ℝ) * (1 + Real.sin 0) * ((1 + s) * Real.exp (-s))) (dt_fn s) τ
  have hdt_eq : ∀ s τ, deriv (fun τ' ↦ fEps 0 s τ') τ = dt_fn s := fun s τ ↦
    (hdt_deriv s τ).deriv
  have hdx_deriv : ∀ y s : ℝ, HasDerivAt (fun y' ↦ fEps y' s 0)
      (-Real.sin y * Real.exp (-s) + (1 / 2 : ℝ) * Real.cos y * ((1 + s) * Real.exp (-s))) y := by
    intro y s
    have h1 := (hasDerivAt_two_add_cos y).mul_const (Real.exp (-s))
    have hsin : HasDerivAt (fun y' : ℝ ↦ (1 / 2 : ℝ) * (1 + Real.sin y'))
        ((1 / 2 : ℝ) * Real.cos y) y :=
      (((hasDerivAt_const y (1 : ℝ)).add (Real.hasDerivAt_sin y)).const_mul
        (1 / 2 : ℝ)).congr_deriv (by ring)
    have h2 := hsin.mul_const ((1 + s) * Real.exp (-s))
    exact ((h1.add h2).add_const (0 * dt_fn s)).congr_of_eventuallyEq
      (Eventually.of_forall fun y' ↦ by simp [fEps, dt_fn])
  have hdx_eq : ∀ y s, deriv (fun y' ↦ fEps y' s 0) y =
      -Real.sin y * Real.exp (-s) + (1 / 2 : ℝ) * Real.cos y * ((1 + s) * Real.exp (-s)) :=
    fun y s ↦ (hdx_deriv y s).deriv
  have hf_t_meas : ∀ᶠ τ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun s ↦ fEps 0 s τ) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun τ ↦
      (by dsimp only [fEps]; fun_prop : Continuous (fun s : ℝ ↦ fEps 0 s τ)).aestronglyMeasurable
  have hf_x_meas : ∀ᶠ y in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun s ↦ fEps y s 0) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun y ↦
      (by dsimp only [fEps]; fun_prop : Continuous (fun s : ℝ ↦ fEps y s 0)).aestronglyMeasurable
  have hdt_meas : AEStronglyMeasurable (fun s ↦ deriv (fun τ ↦ fEps 0 s τ) 0)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have heq : (fun s ↦ deriv (fun τ ↦ fEps 0 s τ) 0) = dt_fn := by ext s; exact hdt_eq s 0
    rw [heq]; exact (by dsimp only [dt_fn]; fun_prop : Continuous dt_fn).aestronglyMeasurable
  have hdx_meas : AEStronglyMeasurable (fun s ↦ deriv (fun y ↦ fEps y s 0) 0)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have heq : (fun s ↦ deriv (fun y ↦ fEps y s 0) 0) =
        fun s ↦ (1 / 2 : ℝ) * ((1 + s) * Real.exp (-s)) := by ext s; simp [hdx_eq 0 s]
    rw [heq]
    exact (by fun_prop : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 + s) * Real.exp (-s))))
      |>.aestronglyMeasurable
  let bound_t : ℝ → ℝ := fun s ↦ (1 / 8 : ℝ) * Real.exp (-s) + (3 / 8 : ℝ) * (s * Real.exp (-s))
  let bound_x : ℝ → ℝ := fun s ↦ (3 / 2 : ℝ) * Real.exp (-s) + (1 / 2 : ℝ) * (s * Real.exp (-s))
  have hdt_bound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ τ ∈ (univ : Set ℝ), ‖deriv (fun τ' ↦ fEps 0 s τ') τ‖ ≤ bound_t s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs τ _
    rw [hdt_eq s τ, Real.norm_eq_abs]
    have hexp : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    have hs_exp : 0 ≤ s * Real.exp (-s) := mul_nonneg hs.le hexp
    dsimp only [dt_fn, bound_t]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hexp, abs_of_nonneg hs_exp]; norm_num
  have hdx_bound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ y ∈ (univ : Set ℝ), ‖deriv (fun y' ↦ fEps y' s 0) y‖ ≤ bound_x s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs y _
    rw [hdx_eq y s, Real.norm_eq_abs]
    have hexp : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    have h1s_exp : 0 ≤ (1 + s) * Real.exp (-s) := mul_nonneg (by linarith [hs.out]) hexp
    have h1 : |-Real.sin y * Real.exp (-s)| ≤ 1 * Real.exp (-s) := by
      rw [abs_mul, abs_neg, abs_of_nonneg hexp]
      exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_one y) hexp
    have h2 : |(1 / 2 : ℝ) * Real.cos y * ((1 + s) * Real.exp (-s))| ≤
        (1 / 2 : ℝ) * ((1 + s) * Real.exp (-s)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg h1s_exp]
      exact mul_le_mul_of_nonneg_right (by have := Real.abs_cos_le_one y; linarith) h1s_exp
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [bound_x]; ring))
  have hdx0_eq : ∀ s, deriv (fun y ↦ fEps y s 0) 0 =
      (1 / 2 : ℝ) * Real.exp (-s) + (1 / 2 : ℝ) * (s * Real.exp (-s)) := fun s ↦ by
    rw [hdx_eq 0 s]; simp; ring
  have hdx0_int : IntegrableOn (fun s ↦ deriv (fun y ↦ fEps y s 0) 0) (Ioi (0 : ℝ)) volume := by
    have heq : (fun s ↦ deriv (fun y ↦ fEps y s 0) 0) =
        fun s ↦ (1 / 2 : ℝ) * Real.exp (-s) + (1 / 2 : ℝ) * (s * Real.exp (-s)) := by
      ext s; exact hdx0_eq s
    rw [heq]; exact linearExpNeg_integrableOn _ _
  have hsdx0_int :
      IntegrableOn (fun s ↦ s * deriv (fun y ↦ fEps y s 0) 0) (Ioi (0 : ℝ)) volume := by
    have heq : (fun s ↦ s * deriv (fun y ↦ fEps y s 0) 0) =
        fun s ↦ s * ((1 / 2 : ℝ) * Real.exp (-s) + (1 / 2 : ℝ) * (s * Real.exp (-s))) := by
      ext s; rw [hdx0_eq s]
    rw [heq]; exact mul_linearExpNeg_integrableOn _ _
  have hpde_one :
      (∫ s in Ioi (0 : ℝ), deriv (fun τ ↦ fEps 0 s τ) 0 + V s * deriv (fun y ↦ fEps y s 0) 0) =
        ((1 / 2 : ℝ) / 1) * genFTLBoltzmannWeak (fun y s ↦ fEps y s 0) (fun y s ↦ fEps y s 0)
          (fun _ ↦ 1) 0 +
          (1 / 6 : ℝ) * genFTLBoltzmannWeak (fun y s ↦ fEps y s 0)
            (fun y s ↦ deriv (fun z ↦ fEps z s 0) y) (fun _ ↦ 1) 0 := by
    rw [integral_genFTLBoltzmannWeak_one, integral_genFTLBoltzmannWeak_one, mul_zero, mul_zero,
      add_zero]
    have hlhs : (∫ s in Ioi (0 : ℝ),
        deriv (fun τ ↦ fEps 0 s τ) 0 + V s * deriv (fun y ↦ fEps y s 0) 0) =
        ∫ s in Ioi (0 : ℝ), ((-1 / 8 : ℝ) * Real.exp (-s) + (1 / 8 : ℝ) * (s * Real.exp (-s))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs1 : 1 + s ≠ 0 := by linarith [show (0 : ℝ) < s from hs]
      rw [hdt_eq s 0, hdx_eq 0 s]
      simp only [V, dt_fn, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, zero_add]
      field_simp [hs1]; ring
    rw [hlhs, integral_add (he0_int.const_mul _) (he1_int.const_mul _),
      integral_const_mul, integral_const_mul, he0_val, he1_val]; norm_num
  have hpde_id :
      (∫ s in Ioi (0 : ℝ), s * (deriv (fun τ ↦ fEps 0 s τ) 0 +
          V s * deriv (fun y ↦ fEps y s 0) 0)) =
        ((1 / 2 : ℝ) / 1) * genFTLBoltzmannWeak (fun y s ↦ fEps y s 0) (fun y s ↦ fEps y s 0)
          id 0 +
          (1 / 6 : ℝ) * genFTLBoltzmannWeak (fun y s ↦ fEps y s 0)
            (fun y s ↦ deriv (fun z ↦ fEps z s 0) y) id 0 := by
    rw [integral_genFTLBoltzmannWeak_id _ 0 hf0 hf1,
      integral_genFTLBoltzmannWeak_correction_id hf0 hf1 hdx0_int hsdx0_int, mul_zero, zero_add]
    have hdx_rho : headwayDensity (fun y s ↦ deriv (fun z ↦ fEps z s 0) y) 0 = 1 := by
      rw [headwayDensity_def]
      have heq : (fun s ↦ deriv (fun z ↦ fEps z s 0) 0) =
          fun s ↦ (1 / 2 : ℝ) * Real.exp (-s) + (1 / 2 : ℝ) * (s * Real.exp (-s)) := by
        ext s; exact hdx0_eq s
      rw [heq, integral_add (he0_int.const_mul _) (he1_int.const_mul _),
        integral_const_mul, integral_const_mul, he0_val, he1_val]; norm_num
    have hdx_m : headwayFirstMoment (fun y s ↦ deriv (fun z ↦ fEps z s 0) y) 0 = 3 / 2 := by
      rw [headwayFirstMoment_def]
      have heq : (fun s ↦ s * deriv (fun z ↦ fEps z s 0) 0) =
          fun s ↦ (1 / 2 : ℝ) * (s * Real.exp (-s)) + (1 / 2 : ℝ) * (s ^ 2 * Real.exp (-s)) := by
        ext s; rw [hdx0_eq s]; ring
      rw [heq, integral_add (he1_int.const_mul _) (he2_int.const_mul _),
        integral_const_mul, integral_const_mul, he1_val, he2_val]; norm_num
    have hrho0' : headwayDensity (fun y s ↦ fEps y s 0) 0 = 4 := hrho0
    have hm0' : headwayFirstMoment (fun y s ↦ fEps y s 0) 0 = 9 / 2 := hm0
    rw [hrho0', hm0', hdx_rho, hdx_m]
    have hlhs : (∫ s in Ioi (0 : ℝ), s * (deriv (fun τ ↦ fEps 0 s τ) 0 +
        V s * deriv (fun y ↦ fEps y s 0) 0)) =
        ∫ s in Ioi (0 : ℝ),
          ((-1 / 8 : ℝ) * (s * Real.exp (-s)) + (1 / 8 : ℝ) * (s ^ 2 * Real.exp (-s))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs1 : 1 + s ≠ 0 := by linarith [show (0 : ℝ) < s from hs]
      rw [hdt_eq s 0, hdx_eq 0 s]
      simp only [V, dt_fn, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, zero_add]
      field_simp [hs1]; ring
    rw [hlhs, integral_add (he1_int.const_mul _) (he2_int.const_mul _),
      integral_const_mul, integral_const_mul, he1_val, he2_val]; norm_num
  have hres := genFTLScaledBalanceLaws (V := V) (fEps := fEps) (bound_t := bound_t)
    (bound_x := bound_x) (B0 := 1 / 2) (B1 := 1 / 6) (eps := 1) (x := 0) (t := 0)
    (U_t := univ) (U_x := univ) one_ne_zero hV hV_meas univ_mem univ_mem hf0 hf1
    hf_t_meas hf_x_meas hdt_meas hdx_meas (linearExpNeg_integrableOn _ _)
    (mul_linearExpNeg_integrableOn _ _) (linearExpNeg_integrableOn _ _)
    (mul_linearExpNeg_integrableOn _ _) hdt_bound hdx_bound
    (ae_of_all _ fun s τ _ ↦ (hdt_deriv s τ).differentiableAt)
    (ae_of_all _ fun s y _ ↦ (hdx_deriv y s).differentiableAt) hpde_one hpde_id
  exact ⟨hres.1, hres.2, hrho0⟩

/-! ### Witness 6: `generalisedARZ_of_balanceLaws_witness` -/

/-- Joint non-vacuity witness instantiating `generalisedARZ_of_balanceLaws` with
`V(s) = s / (1 + s)`, `ℬ₁ = 2`, `ρ(x, t) = 1 - (3 / 4) t + x`, and `h(x, t) = 1 + x + (1 / 2) t`
at `(0, 0)`. -/
theorem generalisedARZ_of_balanceLaws_witness :
    let V : ℝ → ℝ := fun s ↦ s / (1 + s)
    let ρ : ℝ → ℝ → ℝ := fun x t ↦ 1 - (3 / 4) * t + x
    let h : ℝ → ℝ → ℝ := fun x t ↦ 1 + x + (1 / 2) * t
    (deriv (fun τ ↦ ρ 0 τ) 0 + deriv (fun y ↦ ρ y 0 * V (h y 0)) 0 = 0 ∧
        deriv (fun τ ↦ h 0 τ) 0 +
          (V (h 0 0) - ρ 0 0 * ((2 : ℝ) / 2)) * deriv (fun y ↦ h y 0) 0 = 0) ∧
      ρ 0 0 = 1 ∧ h 0 0 = 1 := by
  intro V ρ h
  have ht_rho : HasDerivAt (fun τ ↦ ρ 0 τ) (-3 / 4) 0 :=
    (hasDerivAt_linear_t 1 (-3 / 4) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [ρ]; ring)
  have hx_rho : HasDerivAt (fun y ↦ ρ y 0) 1 0 :=
    (hasDerivAt_affine_x 1 1 0).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [ρ])
  have ht_h : HasDerivAt (fun τ ↦ h 0 τ) (1 / 2) 0 :=
    (hasDerivAt_linear_t 1 (1 / 2) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [h]; ring)
  have hx_h : HasDerivAt (fun y ↦ h y 0) 1 0 :=
    (hasDerivAt_affine_x 1 1 0).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [h])
  have hh0 : h 0 0 = 1 := by simp [h]
  have hρ0 : ρ 0 0 = 1 := by simp [ρ]
  have hV_deriv : HasDerivAt V (1 / 4) (h 0 0) := by
    rw [hh0]
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 1 :=
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (hasDerivAt_id 1)).congr_deriv (by ring)
    exact ((hasDerivAt_id (1 : ℝ)).div hden (by norm_num : (1 : ℝ) + 1 ≠ 0)).congr_deriv
      (by norm_num)
  have hVh : HasDerivAt (fun y ↦ V (h y 0)) ((1 / 4 : ℝ) * 1) 0 :=
    HasDerivAt.comp (x := 0) (h := fun y ↦ h y 0) hV_deriv hx_h
  have hmass : deriv (fun τ ↦ ρ 0 τ) 0 + deriv (fun y ↦ ρ y 0 * V (h y 0)) 0 = 0 := by
    have hdx_rV : deriv (fun y ↦ ρ y 0 * V (h y 0)) 0 = 1 * V (h 0 0) + ρ 0 0 * (1 / 4 * 1) :=
      (hx_rho.mul hVh).deriv
    rw [ht_rho.deriv, hdx_rV, hρ0, hh0]; simp only [V]; norm_num
  have hmom : deriv (fun τ ↦ ρ 0 τ * h 0 τ) 0 + deriv (fun y ↦ ρ y 0 * h y 0 * V (h y 0)) 0 =
      ((2 : ℝ) / 2) * (ρ 0 0 * deriv (fun y ↦ ρ y 0 * h y 0) 0 -
        (ρ 0 0 * h 0 0) * deriv (fun y ↦ ρ y 0) 0) := by
    have hdx_rh_at : HasDerivAt (fun y ↦ ρ y 0 * h y 0) (1 * h 0 0 + ρ 0 0 * 1) 0 :=
      hx_rho.mul hx_h
    have hdt_rh : deriv (fun τ ↦ ρ 0 τ * h 0 τ) 0 = (-3 / 4) * h 0 0 + ρ 0 0 * (1 / 2) :=
      (ht_rho.mul ht_h).deriv
    have hdx_rh : deriv (fun y ↦ ρ y 0 * h y 0) 0 = 1 * h 0 0 + ρ 0 0 * 1 := hdx_rh_at.deriv
    have hdx_rhV : deriv (fun y ↦ ρ y 0 * h y 0 * V (h y 0)) 0 =
        (1 * h 0 0 + ρ 0 0 * 1) * V (h 0 0) + (ρ 0 0 * h 0 0) * (1 / 4 * 1) :=
      (hdx_rh_at.mul hVh).deriv
    rw [hdt_rh, hdx_rhV, hdx_rh, hx_rho.deriv, hρ0, hh0]
    simp only [V]; norm_num
  exact ⟨generalisedARZ_of_balanceLaws (V := V) (ρ := ρ) (h := h) (B1 := 2) (x := 0) (t := 0)
    (by rw [hρ0]; norm_num) ht_rho.differentiableAt hx_rho.differentiableAt ht_h.differentiableAt
    hx_h.differentiableAt hV_deriv.differentiableAt hmass hmom, hρ0, hh0⟩

/-! ### Witness 7: `genFTLLimitWeak_taylorApproximation_bound_of_contDiff_witness` -/

/-- Joint non-vacuity witness instantiating `genFTLLimitWeak_taylorApproximation_bound_of_contDiff`
with `B = 1_{[0,1]}`, `f(y, s) = (2 + cos y) exp(-s)`, `R₂(s) = (1 / 2) exp(-s)`, and `φ = sin`
at `x = 0`, verifying `headwayDensity f 0 = 3` and `headwayFirstMoment f 0 = 3`. -/
theorem genFTLLimitWeak_taylorApproximation_bound_of_contDiff_witness :
    let B : ℝ → ℝ := fun y ↦ if y ∈ Icc (0 : ℝ) 1 then 1 else 0
    let f : ℝ → ℝ → ℝ := fun y s ↦ (2 + Real.cos y) * Real.exp (-s)
    let R₂ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.exp (-s)
    |genFTLLimitWeakOperator B f Real.sin 0 -
          (kernelMass B * genFTLBoltzmannWeak f f Real.sin 0 +
            kernelFirstMoment B *
              genFTLBoltzmannWeak f (fun y sStar ↦ deriv (fun z ↦ f z sStar) y) Real.sin 0)| ≤
        (1 / 2 : ℝ) * 1 *
          (headwayDensity f 0 * (∫ sStar in Ioi (0 : ℝ), sStar * R₂ sStar) +
            headwayFirstMoment f 0 * (∫ sStar in Ioi (0 : ℝ), R₂ sStar)) *
          1 ^ 2 * kernelMass B ∧
      headwayDensity f 0 = 3 ∧
      headwayFirstMoment f 0 = 3 := by
  intro B f R₂
  have he0_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_neg_Ioi 0
  have he0_val : (∫ s in Ioi (0 : ℝ), Real.exp (-s)) = 1 := integral_exp_neg_Ioi_zero
  obtain ⟨he1_int, he1_val⟩ := integrableOn_id_mul_exp_neg
  have hdens : headwayDensity f 0 = 3 := by
    rw [headwayDensity_def]
    have hfun : (fun s ↦ f 0 s) = fun s ↦ (3 : ℝ) * Real.exp (-s) := by
      ext s; simp only [f, Real.cos_zero]; norm_num
    rw [hfun, integral_const_mul, he0_val, mul_one]
  have hmom : headwayFirstMoment f 0 = 3 := by
    rw [headwayFirstMoment_def]
    have hfun : (fun s ↦ s * f 0 s) = fun s ↦ (3 : ℝ) * (s * Real.exp (-s)) := by
      ext s; simp only [f, Real.cos_zero]; ring
    rw [hfun, integral_const_mul, he1_val, mul_one]
  have hφ1 : ∀ s : ℝ, 0 < s → |deriv Real.sin s| ≤ (1 : ℝ) := fun s _ ↦ by
    rw [(Real.hasDerivAt_sin s).deriv]; exact Real.abs_cos_le_one s
  have hf_nn : ∀ s : ℝ, 0 < s → 0 ≤ f 0 s := fun s _ ↦ by simp only [f, Real.cos_zero]; positivity
  have hf_c2 : ∀ sStar : ℝ, 0 < sStar → ContDiff ℝ 2 (fun y ↦ f y sStar) := fun sStar _ ↦
    (contDiff_const.add Real.contDiff_cos).mul contDiff_const
  have hR2_bound : ∀ y ∈ Icc (0 : ℝ) (0 + 1), ∀ sStar : ℝ, 0 < sStar →
      |iteratedDeriv 2 (fun z ↦ f z sStar) y| / 2 ≤ R₂ sStar := by
    intro y _ sStar _
    have hd1 : (fun z : ℝ ↦ deriv (fun w ↦ f w sStar) z) =
        fun z ↦ (-Real.sin z) * Real.exp (-sStar) := by
      ext z; exact ((hasDerivAt_two_add_cos z).mul_const (Real.exp (-sStar))).deriv
    have hd2 : iteratedDeriv 2 (fun z ↦ f z sStar) y = (-Real.cos y) * Real.exp (-sStar) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      change deriv (fun z ↦ deriv (fun w ↦ f w sStar) z) y = _
      rw [hd1]
      exact ((Real.hasDerivAt_sin y).neg.mul_const (Real.exp (-sStar))).deriv
    rw [hd2, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hle : |Real.cos y| * Real.exp (-sStar) ≤ 1 * Real.exp (-sStar) :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one y) (Real.exp_pos _).le
    dsimp only [R₂]; linarith
  have hf_meas : ∀ y ∈ Icc (0 : ℝ) (0 + 1),
      AEStronglyMeasurable (f y) (volume.restrict (Ioi (0 : ℝ))) := fun y _ ↦
    ((Real.continuous_exp.comp continuous_neg).const_mul (2 + Real.cos y)).aestronglyMeasurable
  have hf0 : IntegrableOn (f 0) (Ioi (0 : ℝ)) volume := by
    have hfun : f 0 = fun s ↦ (3 : ℝ) * Real.exp (-s) := by
      ext s; simp only [f, Real.cos_zero]; norm_num
    rw [hfun]; exact he0_int.const_mul 3
  have hf1 : IntegrableOn (fun s ↦ s * f 0 s) (Ioi (0 : ℝ)) volume := by
    have hfun : (fun s ↦ s * f 0 s) = fun s ↦ (3 : ℝ) * (s * Real.exp (-s)) := by
      ext s; simp only [f, Real.cos_zero]; ring
    rw [hfun]; exact he1_int.const_mul 3
  have hdx0 : (fun sStar ↦ deriv (fun y ↦ f y sStar) 0) = fun _ ↦ 0 := by
    ext sStar; rw [((hasDerivAt_two_add_cos 0).mul_const (Real.exp (-sStar))).deriv]; simp
  have hdf0 : IntegrableOn (fun sStar ↦ deriv (fun y ↦ f y sStar) 0) (Ioi (0 : ℝ)) volume := by
    rw [hdx0]; exact integrableOn_zero
  have hdf1 : IntegrableOn (fun sStar ↦ sStar * deriv (fun y ↦ f y sStar) 0)
      (Ioi (0 : ℝ)) volume := by
    have hzero : (fun sStar ↦ sStar * deriv (fun y ↦ f y sStar) 0) = fun _ ↦ 0 := by
      ext sStar; rw [congrFun hdx0 sStar]; ring
    rw [hzero]; exact integrableOn_zero
  have hR1 : IntegrableOn (fun sStar ↦ sStar * R₂ sStar) (Ioi (0 : ℝ)) volume := by
    have hfun : (fun sStar ↦ sStar * R₂ sStar) =
        fun sStar ↦ (1 / 2 : ℝ) * (sStar * Real.exp (-sStar)) := by
      ext sStar; dsimp only [R₂]; ring
    rw [hfun]; exact he1_int.const_mul (1 / 2)
  have hInt_full : Integrable
      (fun xStar ↦ ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - 0) * deriv Real.sin s * (sStar - s) * f 0 s * f xStar sStar)
      volume := by
    let C_const : ℝ := ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
      deriv Real.sin s * (sStar - s) * f 0 s * Real.exp (-sStar)
    have hrew : (fun xStar ↦ ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - 0) * deriv Real.sin s * (sStar - s) * f 0 s * f xStar sStar) =
        fun xStar ↦ B (xStar - 0) * ((2 + Real.cos xStar) * C_const) := by
      ext xStar
      have h1 : (fun sStar ↦ ∫ s in Ioi (0 : ℝ),
          B (xStar - 0) * deriv Real.sin s * (sStar - s) * f 0 s * f xStar sStar) =
          fun sStar ↦ (B (xStar - 0) * (2 + Real.cos xStar)) *
            ∫ s in Ioi (0 : ℝ), deriv Real.sin s * (sStar - s) * f 0 s * Real.exp (-sStar) := by
        ext sStar; rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        simp only [f]; ring
      rw [h1, integral_const_mul, mul_assoc]
    rw [hrew]
    refine integrable_B01_mul (h := fun xStar ↦ (2 + Real.cos xStar) * C_const)
      (M := 3 * |C_const|) ?_ fun xStar _ ↦ ?_
    · exact ((Measurable.ite measurableSet_Icc measurable_const measurable_const).comp
        (measurable_id.sub measurable_const)).mul
        ((measurable_const.add Real.continuous_cos.measurable).mul measurable_const)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_two_add_cos_le xStar) (abs_nonneg _)
  exact ⟨genFTLLimitWeak_taylorApproximation_bound_of_contDiff
    isForwardLookingKernel_Icc01 zero_le_one Real.contDiff_sin hφ1 hf_nn hf_c2 hR2_bound
    hf_meas hf0 hf1 hdf0 hdf1 (he0_int.const_mul (1 / 2)) hR1 hInt_full, hdens, hmom⟩

/-! ### Witness 8: `genFTLCutoffWeakOperator_tendsto_limit_witness` -/

/-- Joint non-vacuity witness instantiating `genFTLCutoffWeakOperator_tendsto_limit` with
`B = 1_{[0,1]}`, `Ψ_λ(s) = λ s / (1 + λ s)`, `f(x, s) = 1_{[0,1]}(x) * 1_{(0,2]}(s)`, and
`φ = sin` at `x = 0`, verifying `headwayDensity f 0 = 2`. -/
theorem genFTLCutoffWeakOperator_tendsto_limit_witness :
    let B : ℝ → ℝ := fun y ↦ if y ∈ Icc (0 : ℝ) 1 then 1 else 0
    let Ψ : ℝ → ℝ → ℝ := fun lam s ↦ lam * s / (1 + lam * s)
    let f : ℝ → ℝ → ℝ := fun x s ↦
      (if x ∈ Icc (0 : ℝ) 1 then 1 else 0) * (if s ∈ Ioc (0 : ℝ) 2 then 1 else 0)
    Tendsto (fun lam ↦ genFTLCutoffWeakOperator B (Ψ lam) lam f Real.sin 0)
        (nhdsWithin 0 (Ioi 0)) (nhds (genFTLLimitWeakOperator B f Real.sin 0)) ∧
      headwayDensity f 0 = 2 := by
  intro B Ψ f
  let ψ : ℝ → ℝ → ℝ := fun lam s ↦ 1 / (1 + lam * s)
  have hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r := fun l r _ _ ↦ by
    dsimp only [Ψ, ψ]; ring
  have hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ (1 : ℝ) := fun l r hl hr ↦ by
    dsimp only [ψ]
    have hlr : 0 ≤ l * r := mul_nonneg hl.le hr
    exact ⟨div_nonneg zero_le_one (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have hlim : ∀ r : ℝ, 0 ≤ r → Tendsto (fun l ↦ ψ l r) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    intro r _
    have hden : Tendsto (fun l : ℝ ↦ 1 + l * r) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hid : Tendsto (fun l : ℝ ↦ l) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using tendsto_const_nhds.add (hid.mul_const r)
    simpa [ψ, one_div] using hden.inv₀ one_ne_zero
  have hφ1 : ∀ y : ℝ, |deriv Real.sin y| ≤ (1 : ℝ) := fun y ↦ by
    rw [(Real.hasDerivAt_sin y).deriv]; exact Real.abs_cos_le_one y
  have hφ2 : ∀ y : ℝ, |iteratedDeriv 2 Real.sin y| ≤ (1 : ℝ) := fun y ↦
    Real.abs_iteratedDeriv_sin_le_one 2 y
  have hf_nn : ∀ y s : ℝ, 0 < s → 0 ≤ f y s := fun y s _ ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
  let μ : Measure (ℝ × ℝ × ℝ) := volume.prod ν
  let S : Set (ℝ × ℝ × ℝ) := (Icc (0 : ℝ) 1) ×ˢ ((Ioc (0 : ℝ) 2) ×ˢ (Ioc (0 : ℝ) 2))
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hS_fin : μ S ≠ ⊤ := by
    rw [Measure.prod_prod, Measure.prod_prod]
    have h1 : volume (Icc (0 : ℝ) 1) < ⊤ := measure_Icc_lt_top
    have h2 : (volume.restrict (Ioi (0 : ℝ))) (Ioc (0 : ℝ) 2) < ⊤ :=
      (Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top
    exact ENNReal.mul_ne_top h1.ne (ENNReal.mul_ne_top h2.ne h2.ne)
  have hf_meas : Measurable (Function.uncurry f) :=
    ((Measurable.ite measurableSet_Icc measurable_const measurable_const).comp measurable_fst).mul
      ((Measurable.ite measurableSet_Ioc measurable_const measurable_const).comp measurable_snd)
  have hf_eq_one : ∀ {x s : ℝ}, x ∈ Icc (0 : ℝ) 1 → s ∈ Ioc (0 : ℝ) 2 → f x s = 1 := by
    intro x s hx hs; dsimp only [f]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    ring
  have hf_eq_zero_x : ∀ {x s : ℝ}, x ∉ Icc (0 : ℝ) 1 → f x s = 0 := by
    intro x s hx; dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul]
  have hf_eq_zero_s : ∀ {x s : ℝ}, s ∉ Ioc (0 : ℝ) 2 → f x s = 0 := by
    intro x s hs; dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), mul_zero]
  let dom : ℝ × ℝ × ℝ → ℝ := fun p ↦
    (1 : ℝ) * 1 * 1 * (p.2.1 + p.2.2) * f 0 p.2.2 * f p.1 p.2.1 +
      (1 / 2 : ℝ) * 1 * 1 * 1 ^ 2 * (p.2.1 + p.2.2) ^ 2 * f 0 p.2.2 * f p.1 p.2.1
  have hdom_meas : Measurable dom := by
    have hp21 : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := measurable_fst.comp measurable_snd
    have hp22 : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := measurable_snd.comp measurable_snd
    have hf0_m := hf_meas.comp ((measurable_const (a := (0 : ℝ))).prodMk hp22)
    have hfp_m := hf_meas.comp (measurable_fst.prodMk hp21)
    have hsum := hp21.add hp22
    exact ((((measurable_const.mul hsum).mul hf0_m).mul hfp_m)).add
      ((((measurable_const.mul (hsum.pow_const 2)).mul hf0_m).mul hfp_m))
  have hdom_ind : dom = S.indicator dom := by
    ext p; by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      have h0 : f 0 p.2.2 * f p.1 p.2.1 = 0 := by
        by_cases hp1 : p.1 ∈ Icc (0 : ℝ) 1
        · by_cases hp21 : p.2.1 ∈ Ioc (0 : ℝ) 2
          · by_cases hp22 : p.2.2 ∈ Ioc (0 : ℝ) 2
            · exact absurd ⟨hp1, hp21, hp22⟩ hp
            · rw [hf_eq_zero_s hp22, zero_mul]
          · rw [hf_eq_zero_s hp21, mul_zero]
        · rw [hf_eq_zero_x hp1, mul_zero]
      dsimp only [dom]
      linear_combination (1 * 1 * 1 * (p.2.1 + p.2.2) +
        (1 / 2 : ℝ) * 1 * 1 * 1 ^ 2 * (p.2.1 + p.2.2) ^ 2) * h0
  have hInt_dom : Integrable dom μ := by
    rw [hdom_ind]
    refine (Measure.integrableOn_of_bounded hS_fin hdom_meas.aestronglyMeasurable
      (M := 12) ?_).integrable_indicator hS_meas
    rw [ae_restrict_iff' hS_meas]
    filter_upwards with p hp
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hsum_nn : 0 ≤ p.2.1 + p.2.2 := by linarith [hp.2.1.1, hp.2.2.1]
    have hsum_le : p.2.1 + p.2.2 ≤ 4 := by linarith [hp.2.1.2, hp.2.2.2]
    have hsq_le : (p.2.1 + p.2.2) ^ 2 ≤ 16 := by nlinarith
    dsimp only [dom]
    rw [hf_eq_one h0_mem hp.2.2, hf_eq_one hp.1 hp.2.1, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    linarith
  have hF_meas : ∀ lam : ℝ, 0 < lam →
      AEStronglyMeasurable
        (fun p : ℝ × ℝ × ℝ ↦
          B (p.1 - 0) * ((Real.sin (genFTLDirectHeadway (Ψ lam) p.2.2 p.2.1) - Real.sin p.2.2) /
            lam) * f 0 p.2.2 * f p.1 p.2.1) μ := by
    intro lam _
    have hp21 : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := measurable_fst.comp measurable_snd
    have hp22 : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := measurable_snd.comp measurable_snd
    have hB_m : Measurable (fun p : ℝ × ℝ × ℝ ↦ B (p.1 - 0)) :=
      (Measurable.ite measurableSet_Icc measurable_const measurable_const).comp
        (measurable_fst.sub measurable_const)
    have hPsi_m : Measurable (fun s : ℝ ↦ Ψ lam s) :=
      (measurable_const.mul measurable_id).div
        (measurable_const.add (measurable_const.mul measurable_id))
    have hdir_m : Measurable (fun p : ℝ × ℝ × ℝ ↦
        genFTLDirectHeadway (Ψ lam) p.2.2 p.2.1) := by
      simp only [genFTLDirectHeadway_apply]
      exact (hp22.add (hPsi_m.comp hp21)).sub (hPsi_m.comp hp22)
    have hsin_m := ((Real.continuous_sin.measurable.comp hdir_m).sub
      (Real.continuous_sin.measurable.comp hp22)).div_const lam
    exact (((hB_m.mul hsin_m).mul (hf_meas.comp (measurable_const.prodMk hp22))).mul
      (hf_meas.comp (measurable_fst.prodMk hp21))).aestronglyMeasurable
  have hdens : headwayDensity f 0 = 2 := by
    rw [headwayDensity_def]
    have hfun : (fun s ↦ f 0 s) = (Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) := by
      ext s; by_cases hs : s ∈ Ioc (0 : ℝ) 2
      · rw [hf_eq_one ⟨le_rfl, zero_le_one⟩ hs, Set.indicator_of_mem hs]
      · rw [hf_eq_zero_s hs, Set.indicator_of_notMem hs]
    rw [hfun, setIntegral_indicator measurableSet_Ioc]
    have hinter : Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) 2 = Ioc (0 : ℝ) 2 :=
      inter_eq_right.mpr fun _ hs ↦ hs.1
    rw [hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  exact ⟨genFTLCutoffWeakOperator_tendsto_limit isForwardLookingKernel_Icc01 zero_lt_one hdef hbnd
    hlim Real.contDiff_sin hφ1 hφ2 hf_nn hInt_dom hF_meas, hdens⟩

end Papers.arxiv_2206_00914
