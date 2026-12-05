module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.FrobeniusManifold
public import Papers.arxiv_2203_13142.CanonicalSpecial

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Integral Solutions of the Dubrovin Equation and Representability

This module formalizes Sections 6.1–6.3 (`sec:analyticsolutions`) of Carlet–Hernández Iglesias
(`arXiv:2203.13142v1`), constructing the unit-circle contour integral solutions `y_σ(ζ)` and
their differentials `dy_σ(ζ)`, proving Proposition 6.1 (that `dy_σ(ζ)` satisfies the generalized
Dubrovin equation on the universal cover and slit plane), and proving Remark 6.2 (that `dy_σ(ζ)`
is representable via `η_*`).
-/

namespace Papers.arxiv_2203_13142

public section

open Complex Filter Metric Set TauCeti Topology MeasureTheory
open scoped Real

/-! ### 1. Integral solutions `y_σ(ζ)` and differentials `dy_σ(ζ)` (§6.1, Eq. (6.1)–(6.2)) -/

/-- Universal-cover half-power `(e^w)^{1/2} = e^{w/2}`. -/
noncomputable def zetaHalfUniv (w : ℂ) : ℂ := Complex.exp (w / 2)

/-- Unapplied definitional equation for `zetaHalfUniv`. -/
theorem zetaHalfUniv_def : zetaHalfUniv = fun w ↦ Complex.exp (w / 2) := (rfl)

/-- Principal-branch half-power `ζ^{1/2} = e^{(\log ζ)/2}`. -/
noncomputable def zetaHalf (ζ : ℂ) : ℂ := Complex.exp (Complex.log ζ / 2)

/-- Unapplied definitional equation for `zetaHalf`. -/
theorem zetaHalf_def : zetaHalf = fun ζ ↦ Complex.exp (Complex.log ζ / 2) := (rfl)

/-- Universal-cover integral solution `y_σ(e^w)` from Eq. (6.1). -/
noncomputable def integralSolYUniv (pt : WCoordM0) (σ w : ℂ) : ℂ :=
  Complex.exp (-w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C(0, 1), Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) / z

/-- Unapplied definitional equation for `integralSolYUniv`. -/
theorem integralSolYUniv_def (pt : WCoordM0) (σ : ℂ) :
    integralSolYUniv pt σ = fun w ↦
      Complex.exp (-w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, 1), Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) / z :=
  (rfl)

/-- Principal-branch integral solution `y_σ(ζ)` from Eq. (6.1). -/
noncomputable def integralSolY (pt : WCoordM0) (σ ζ : ℂ) : ℂ :=
  integralSolYUniv pt σ (Complex.log ζ)

/-- Unapplied definitional equation for `integralSolY`. -/
theorem integralSolY_def (pt : WCoordM0) (σ : ℂ) :
    integralSolY pt σ = fun ζ ↦ integralSolYUniv pt σ (Complex.log ζ) :=
  (rfl)

private lemma one_mem_unitCircle : (1 : ℂ) ∈ unitCircle :=
  mem_unitCircle_iff.mpr norm_one

private lemma isPreconnected_polar {I : Set ℝ} (hI : IsPreconnected I) :
    IsPreconnected
      ((fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (I ×ˢ univ)) :=
  (hI.prod isPreconnected_univ).image _ (by fun_prop)

private lemma isPreconnected_exterior : IsPreconnected {z : ℂ | 1 ≤ ‖z‖} := by
  rw [show {z : ℂ | 1 ≤ ‖z‖} =
      (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ici 1 ×ˢ univ) from by
    ext z
    refine ⟨fun hz ↦ ⟨(‖z‖, Complex.arg z), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩,
      fun ⟨⟨r, θ⟩, ⟨hr, _⟩, h⟩ ↦ ?_⟩
    subst h
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (zero_le_one.trans hr)] using hr]
  exact isPreconnected_polar isPreconnected_Ici

private lemma isPreconnected_puncturedClosedUnitDisc :
    IsPreconnected (closedUnitDisc \ {0}) := by
  rw [show closedUnitDisc \ {0} =
      (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioc 0 1 ×ˢ univ) from by
    ext z
    refine ⟨fun ⟨hzD, hz0⟩ ↦ ⟨(‖z‖, Complex.arg z),
      ⟨⟨norm_pos_iff.mpr hz0, mem_closedUnitDisc_iff.mp hzD⟩, trivial⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩, fun ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, _⟩, h⟩ ↦ ?_⟩
    subst h
    exact ⟨mem_closedUnitDisc_iff.mpr
      (by simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0] using hr1),
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)⟩]
  exact isPreconnected_polar isPreconnected_Ioc

private lemma frequently_unitCircle_nhdsWithin {p : ℂ} (hp : p ∈ unitCircle) :
    ∃ᶠ z in 𝓝[≠] p, z ∈ unitCircle := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨V, hVo, hpV, hVU⟩ := mem_nhdsWithin.mp hU
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (((by fun_prop : ContinuousAt (fun t : ℝ ↦ p * Complex.exp (t * Complex.I)) 0).preimage_mem_nhds
      ((show p * Complex.exp ((0 : ℝ) * Complex.I) = p by simp) ▸ hVo.mem_nhds hpV)))
  let t : ℝ := min (δ / 2) (Real.pi / 2)
  have ht0 : 0 < t := lt_min (half_pos hδ) (half_pos Real.pi_pos)
  refine ⟨p * Complex.exp (t * Complex.I), hVU ⟨hb (mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))), fun heq ↦ ?_⟩,
    mem_unitCircle_iff.mpr (by
      rw [norm_mul, mem_unitCircle_iff.mp hp, Complex.norm_exp_ofReal_mul_I, mul_one])⟩
  have him := congrArg Complex.im (mul_left_cancel₀ (ne_zero_of_mem_unitCircle hp)
    (heq.trans (mul_one p).symm))
  rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im,
    Complex.sin_ofReal_re, zero_add, Complex.one_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi ht0
    ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))).ne' him

/-- Analytic continuation on the exterior `{z : ℂ | 1 ≤ ‖z‖}` from equality on `unitCircle`. -/
theorem eqOn_exterior_of_analytic_unitCircle {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 1 ≤ ‖z‖})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 1 ≤ ‖z‖})
    (heq : ∀ z ∈ unitCircle, f z = g z) :
    EqOn f g {z : ℂ | 1 ≤ ‖z‖} :=
  hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_exterior
    (by simp : (1 : ℂ) ∈ {z : ℂ | 1 ≤ ‖z‖})
    ((frequently_unitCircle_nhdsWithin one_mem_unitCircle).mono heq)

/-- Analytic continuation on `closedUnitDisc \ {0}` from equality on `unitCircle`. -/
theorem eqOn_puncturedDisc_of_analytic_unitCircle {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedUnitDisc \ {0}))
    (hg : AnalyticOnNhd ℂ g (closedUnitDisc \ {0}))
    (heq : ∀ z ∈ unitCircle, f z = g z) :
    EqOn f g (closedUnitDisc \ {0}) :=
  hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_puncturedClosedUnitDisc
    ⟨unitCircle_subset_closedUnitDisc one_mem_unitCircle, one_ne_zero⟩
    ((frequently_unitCircle_nhdsWithin one_mem_unitCircle).mono heq)

/-- Local analytic continuation in `𝓝 p` at `p ∈ unitCircle` from equality on `unitCircle`. -/
theorem eventuallyEq_nhds_of_analyticAt_unitCircle {f g : ℂ → ℂ} {p : ℂ}
    (hp : p ∈ unitCircle) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (heq : ∀ z ∈ unitCircle, f z = g z) :
    f =ᶠ[𝓝 p] g := by
  have hopen : IsOpen {z : ℂ | AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z} :=
    (isOpen_analyticAt ℂ f).inter (isOpen_analyticAt ℂ g)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p ⟨hf, hg⟩
  refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds p hr) ?_
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun z hz ↦ (hball hz).1) (fun z hz ↦ (hball hz).2)
    (convex_ball p r).isPreconnected (mem_ball_self hr) ?_
  exact (frequently_unitCircle_nhdsWithin hp).mono heq

/-- Analytic continuation of `dλ(X)` to `{z : ℂ | 1 ≤ ‖z‖}`. -/
noncomputable def dLambdaFun (pt : WCoordM0) (X : TodaWTangent) (z : ℂ) : ℂ :=
  evalSimplePoleDInftyFun
    ⟨((pairToWTangentEquiv pt.u).symm X).1.1,
      holomorphicDInftySubmodule_le_simplePoleDInftySubmodule
        ((pairToWTangentEquiv pt.u).symm X).1.2⟩ z

/-- Unapplied definitional equation for `dLambdaFun`. -/
theorem dLambdaFun_def (pt : WCoordM0) (X : TodaWTangent) :
    dLambdaFun pt X = evalSimplePoleDInftyFun
      ⟨((pairToWTangentEquiv pt.u).symm X).1.1,
        holomorphicDInftySubmodule_le_simplePoleDInftySubmodule
          ((pairToWTangentEquiv pt.u).symm X).1.2⟩ :=
  (rfl)

/-- Analytic continuation of `dλ̄(X)` to `closedUnitDisc \ {0}`. -/
noncomputable def dBarLambdaFun (pt : WCoordM0) (X : TodaWTangent) (z : ℂ) : ℂ :=
  evalPoleD0Fun ((pairToWTangentEquiv pt.u).symm X).2 z

/-- Unapplied definitional equation for `dBarLambdaFun`. -/
theorem dBarLambdaFun_def (pt : WCoordM0) (X : TodaWTangent) :
    dBarLambdaFun pt X = evalPoleD0Fun ((pairToWTangentEquiv pt.u).symm X).2 :=
  (rfl)

/-- Analytic continuation of `dλ_σ(X)` to a neighborhood of `unitCircle`. -/
noncomputable def dLambdaSigmaFun (pt : WCoordM0) (σ : ℂ) (X : TodaWTangent)
    (z : ℂ) : ℂ :=
  (σ - 1) * dLambdaFun pt X z + σ * dBarLambdaFun pt X z

/-- Unapplied definitional equation for `dLambdaSigmaFun`. -/
theorem dLambdaSigmaFun_def (pt : WCoordM0) (σ : ℂ) (X : TodaWTangent) :
    dLambdaSigmaFun pt σ X = fun z ↦ (σ - 1) * dLambdaFun pt X z + σ * dBarLambdaFun pt X z :=
  (rfl)

/-- Analyticity of `dLambdaFun pt X` on `{z : ℂ | 1 ≤ ‖z‖}`. -/
theorem analyticOnNhd_dLambdaFun (pt : WCoordM0) (X : TodaWTangent) :
    AnalyticOnNhd ℂ (dLambdaFun pt X) {z : ℂ | 1 ≤ ‖z‖} :=
  analyticOnNhd_evalSimplePoleDInftyFun _

/-- Analyticity of `dBarLambdaFun pt X` on `closedUnitDisc \ {0}`. -/
theorem analyticOnNhd_dBarLambdaFun (pt : WCoordM0) (X : TodaWTangent) :
    AnalyticOnNhd ℂ (dBarLambdaFun pt X) (closedUnitDisc \ {0}) :=
  analyticOnNhd_evalPoleD0Fun _

/-- Agreement of `dLambdaFun pt X` with `dLambda pt.u z hz X` on `{z : ℂ | 1 ≤ ‖z‖}`. -/
theorem dLambdaFun_eq_on_exterior (pt : WCoordM0) (X : TodaWTangent) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    dLambdaFun pt X z = dLambda pt.u z hz X := by
  rw [dLambdaFun_def, ← evalHolomorphicDInfty_apply z hz, ← dLambda_apply]

/-- Agreement of `dBarLambdaFun pt X` with `dBarLambda pt.u z hz X` on `closedUnitDisc \ {0}`. -/
theorem dBarLambdaFun_eq_on_puncturedDisc (pt : WCoordM0) (X : TodaWTangent) {z : ℂ}
    (hz : z ≠ 0 ∧ ‖z‖ ≤ 1) :
    dBarLambdaFun pt X z = dBarLambda pt.u z hz X := by
  rw [dBarLambdaFun_def, ← evalPoleD0_apply z hz, ← dBarLambda_apply]

/-- Additivity of `dLambdaFun` on `{z : ℂ | 1 ≤ ‖z‖}`. -/
theorem dLambdaFun_add_on_exterior (pt : WCoordM0) (X Y : TodaWTangent) :
    EqOn (dLambdaFun pt (X + Y)) (fun z ↦ dLambdaFun pt X z + dLambdaFun pt Y z)
      {z : ℂ | 1 ≤ ‖z‖} := by
  refine eqOn_exterior_of_analytic_unitCircle
    (analyticOnNhd_dLambdaFun pt (X + Y))
    ((analyticOnNhd_dLambdaFun pt X).add (analyticOnNhd_dLambdaFun pt Y))
    fun p hp ↦ ?_
  have hp1 : 1 ≤ ‖p‖ := (mem_unitCircle_iff.mp hp).ge
  rw [dLambdaFun_eq_on_exterior pt (X + Y) hp1, dLambdaFun_eq_on_exterior pt X hp1,
    dLambdaFun_eq_on_exterior pt Y hp1, map_add]

/-- Scalar-linearity of `dLambdaFun` on `{z : ℂ | 1 ≤ ‖z‖}`. -/
theorem dLambdaFun_smul_on_exterior (pt : WCoordM0) (c : ℂ) (X : TodaWTangent) :
    EqOn (dLambdaFun pt (c • X)) (fun z ↦ c * dLambdaFun pt X z) {z : ℂ | 1 ≤ ‖z‖} := by
  refine eqOn_exterior_of_analytic_unitCircle
    (analyticOnNhd_dLambdaFun pt (c • X))
    (analyticOnNhd_const.mul (analyticOnNhd_dLambdaFun pt X))
    fun p hp ↦ ?_
  have hp1 : 1 ≤ ‖p‖ := (mem_unitCircle_iff.mp hp).ge
  rw [dLambdaFun_eq_on_exterior pt (c • X) hp1, dLambdaFun_eq_on_exterior pt X hp1,
    map_smul, smul_eq_mul]

/-- Additivity of `dBarLambdaFun` on `closedUnitDisc \ {0}`. -/
theorem dBarLambdaFun_add_on_puncturedDisc (pt : WCoordM0) (X Y : TodaWTangent) :
    EqOn (dBarLambdaFun pt (X + Y)) (fun z ↦ dBarLambdaFun pt X z + dBarLambdaFun pt Y z)
      (closedUnitDisc \ {0}) := by
  refine eqOn_puncturedDisc_of_analytic_unitCircle
    (analyticOnNhd_dBarLambdaFun pt (X + Y))
    ((analyticOnNhd_dBarLambdaFun pt X).add (analyticOnNhd_dBarLambdaFun pt Y))
    fun p hp ↦ ?_
  have hp1 : p ≠ 0 ∧ ‖p‖ ≤ 1 := ⟨ne_zero_of_mem_unitCircle hp, (mem_unitCircle_iff.mp hp).le⟩
  rw [dBarLambdaFun_eq_on_puncturedDisc pt (X + Y) hp1,
    dBarLambdaFun_eq_on_puncturedDisc pt X hp1,
    dBarLambdaFun_eq_on_puncturedDisc pt Y hp1, map_add]

/-- Scalar-linearity of `dBarLambdaFun` on `closedUnitDisc \ {0}`. -/
theorem dBarLambdaFun_smul_on_puncturedDisc (pt : WCoordM0) (c : ℂ) (X : TodaWTangent) :
    EqOn (dBarLambdaFun pt (c • X)) (fun z ↦ c * dBarLambdaFun pt X z)
      (closedUnitDisc \ {0}) := by
  refine eqOn_puncturedDisc_of_analytic_unitCircle
    (analyticOnNhd_dBarLambdaFun pt (c • X))
    (analyticOnNhd_const.mul (analyticOnNhd_dBarLambdaFun pt X))
    fun p hp ↦ ?_
  have hp1 : p ≠ 0 ∧ ‖p‖ ≤ 1 := ⟨ne_zero_of_mem_unitCircle hp, (mem_unitCircle_iff.mp hp).le⟩
  rw [dBarLambdaFun_eq_on_puncturedDisc pt (c • X) hp1,
    dBarLambdaFun_eq_on_puncturedDisc pt X hp1, map_smul, smul_eq_mul]

/-- Analyticity of `dLambdaSigmaFun pt σ X` at every point `p ∈ unitCircle`. -/
theorem analyticAt_dLambdaSigmaFun (pt : WCoordM0) (σ : ℂ) (X : TodaWTangent)
    {p : ℂ} (hp : p ∈ unitCircle) :
    AnalyticAt ℂ (dLambdaSigmaFun pt σ X) p :=
  (analyticAt_const.mul (analyticOnNhd_dLambdaFun pt X p (mem_unitCircle_iff.mp hp).ge)).add
    (analyticAt_const.mul (analyticOnNhd_dBarLambdaFun pt X p
      ⟨unitCircle_subset_closedUnitDisc hp, ne_zero_of_mem_unitCircle hp⟩))

/-- Agreement of `dLambdaSigmaFun pt σ X` with `dLambdaSigma pt.u σ p hp X` on `unitCircle`. -/
theorem dLambdaSigmaFun_eq_on_unitCircle (pt : WCoordM0) (σ : ℂ) (X : TodaWTangent)
    {p : ℂ} (hp : p ∈ unitCircle) :
    dLambdaSigmaFun pt σ X p = dLambdaSigma pt.u σ p hp X := by
  rw [dLambdaSigmaFun_def]
  dsimp only
  rw [dLambdaFun_eq_on_exterior pt X (mem_unitCircle_iff.mp hp).ge,
    dBarLambdaFun_eq_on_puncturedDisc pt X
      ⟨ne_zero_of_mem_unitCircle hp, (mem_unitCircle_iff.mp hp).le⟩,
    dLambdaSigma_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul]

/-- Analytic representative function on a neighborhood of `unitCircle` for the germ
`lambdaSigma pt σ`. -/
noncomputable def lambdaSigmaFun (pt : WCoordM0) (σ : ℂ) : ℂ → ℂ :=
  (exists_annulus_hasLaurentSeries (lambdaSigma pt σ)).choose_spec.choose_spec.choose

/-- `lambdaSigmaFun pt σ` is analytic on `unitCircle` and agrees with
`evalCircle (lambdaSigma pt σ)` on `unitCircle`. -/
theorem lambdaSigmaFun_spec (pt : WCoordM0) (σ : ℂ) :
    AnalyticOnNhd ℂ (lambdaSigmaFun pt σ) unitCircle ∧
      ∀ z ∈ unitCircle, lambdaSigmaFun pt σ z = evalCircle (lambdaSigma pt σ) z := by
  obtain ⟨hφ, _, _, _, heq, _⟩ :=
    (exists_annulus_hasLaurentSeries (lambdaSigma pt σ)).choose_spec.choose_spec.choose_spec
  refine ⟨hφ, fun z hz ↦ ?_⟩
  have h := congrArg (fun g ↦ evalCircle g z) heq
  rw [evalCircle_ofFunCircle _ hφ hz] at h
  exact h

/-- Derivative identity for `lambdaSigmaFun pt σ` along `unitCircle`. -/
theorem deriv_lambdaSigmaFun_eq (pt : WCoordM0) (σ : ℂ) {p : ℂ} (hp : p ∈ unitCircle) :
    deriv (lambdaSigmaFun pt σ) p = evalCircle (derivCircle (lambdaSigma pt σ)) p := by
  obtain ⟨hφ, heq⟩ := lambdaSigmaFun_spec pt σ
  have hof : ofFunCircle (lambdaSigmaFun pt σ) hφ = lambdaSigma pt σ :=
    evalCircle_ext fun w hw ↦ by rw [evalCircle_ofFunCircle _ hφ hw, heq w hw]
  rw [← hof, evalCircle_derivCircle_ofFunCircle _ hφ hp]

private lemma circleIntegrable_of_continuousOn {f : ℂ → ℂ} (hf : ContinuousOn f unitCircle) :
    CircleIntegrable f 0 1 := by
  rw [unitCircle_def] at hf
  exact hf.circleIntegrable zero_le_one

private lemma circleIntegrable_const_mul {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) (c : ℂ) :
    CircleIntegrable (fun z ↦ c * f z) 0 1 :=
  IntervalIntegrable.const_mul hf c

private lemma circleIntegrable_mul_const {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) (c : ℂ) :
    CircleIntegrable (fun z ↦ f z * c) 0 1 :=
  IntervalIntegrable.mul_const hf c

private lemma circleIntegrable_add_fun {f g : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1) :
    CircleIntegrable (fun z ↦ f z + g z) 0 1 :=
  hf.add hg

private lemma circleIntegrable_sub_fun {f g : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1) :
    CircleIntegrable (fun z ↦ f z - g z) 0 1 :=
  hf.sub hg

private lemma circleIntegral_add_fun {f g : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1) :
    (∮ z in C(0, 1), (f z + g z)) = (∮ z in C(0, 1), f z) + ∮ z in C(0, 1), g z :=
  circleIntegral.integral_add hf hg

private lemma circleIntegral_sub_fun {f g : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1) :
    (∮ z in C(0, 1), (f z - g z)) = (∮ z in C(0, 1), f z) - ∮ z in C(0, 1), g z :=
  circleIntegral.integral_sub hf hg

private lemma circleIntegral_mul_const {f : ℂ → ℂ} (c : ℂ) :
    (∮ z in C(0, 1), f z * c) = (∮ z in C(0, 1), f z) * c := by
  have hc : (∮ z in C(0, 1), f z * c) = ∮ z in C(0, 1), c * f z :=
    circleIntegral.integral_congr zero_le_one fun z _ ↦ mul_comm (f z) c
  rw [hc, circleIntegral.integral_const_mul, mul_comm]

private lemma circleIntegrable_dLambdaSigmaFun (pt : WCoordM0) (σ w : ℂ) (X : TodaWTangent) :
    CircleIntegrable (fun z ↦
      Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) * dLambdaSigmaFun pt σ X z / z) 0 1 := by
  refine circleIntegrable_of_continuousOn ?_
  obtain ⟨hφ, _⟩ := lambdaSigmaFun_spec pt σ
  exact (((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (fun z hz ↦ (hφ z hz).continuousAt.continuousWithinAt))).mul
    (fun z hz ↦ (analyticAt_dLambdaSigmaFun pt σ X hz).continuousAt.continuousWithinAt)).div
    continuousOn_id fun z hz ↦ ne_zero_of_mem_unitCircle hz)

private noncomputable def dIntegralSolYUnivFun (pt : WCoordM0) (σ w : ℂ) (X : TodaWTangent) : ℂ :=
  Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C(0, 1),
      Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
        (@dite ℂ (z ∈ unitCircle) (Classical.dec _)
          (fun hp ↦ dLambdaSigma pt.u σ z hp X) (fun _ ↦ 0)) / z

private lemma dIntegralSolYUnivFun_eq_fun (pt : WCoordM0) (σ w : ℂ) (X : TodaWTangent) :
    dIntegralSolYUnivFun pt σ w X =
      Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, 1),
          Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) * dLambdaSigmaFun pt σ X z / z := by
  dsimp only [dIntegralSolYUnivFun]
  congr 1
  refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
  rw [← unitCircle_def] at hz
  rw [dite_eq_left hz, dLambdaSigmaFun_eq_on_unitCircle pt σ X hz,
    (lambdaSigmaFun_spec pt σ).2 z hz]

/-- Universal-cover cotangent differential `dy_σ(e^w)` from Eq. (6.2). -/
noncomputable def dIntegralSolYUniv (pt : WCoordM0) (σ w : ℂ) : TodaCotangent where
  toFun := dIntegralSolYUnivFun pt σ w
  map_add' X Y := by
    rw [dIntegralSolYUnivFun_eq_fun pt σ w (X + Y),
      dIntegralSolYUnivFun_eq_fun pt σ w X, dIntegralSolYUnivFun_eq_fun pt σ w Y]
    have hcongr : (∮ z in C(0, 1), Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
          dLambdaSigmaFun pt σ (X + Y) z / z) =
        ∮ z in C(0, 1),
          (Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) * dLambdaSigmaFun pt σ X z / z +
            Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
              dLambdaSigmaFun pt σ Y z / z) := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [← unitCircle_def] at hz
      rw [dLambdaSigmaFun_eq_on_unitCircle pt σ (X + Y) hz,
        dLambdaSigmaFun_eq_on_unitCircle pt σ X hz,
        dLambdaSigmaFun_eq_on_unitCircle pt σ Y hz, map_add]
      ring
    rw [hcongr, circleIntegral.integral_add (circleIntegrable_dLambdaSigmaFun pt σ w X)
      (circleIntegrable_dLambdaSigmaFun pt σ w Y), mul_add]
  map_smul' c X := by
    rw [dIntegralSolYUnivFun_eq_fun pt σ w (c • X), dIntegralSolYUnivFun_eq_fun pt σ w X]
    have hcongr : (∮ z in C(0, 1), Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
          dLambdaSigmaFun pt σ (c • X) z / z) =
        ∮ z in C(0, 1), c *
          (Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) * dLambdaSigmaFun pt σ X z / z) := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [← unitCircle_def] at hz
      rw [dLambdaSigmaFun_eq_on_unitCircle pt σ (c • X) hz,
        dLambdaSigmaFun_eq_on_unitCircle pt σ X hz, map_smul, smul_eq_mul]
      ring
    rw [hcongr, circleIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-- Pointwise evaluation of `dIntegralSolYUniv`. -/
@[simp] theorem dIntegralSolYUniv_apply (pt : WCoordM0) (σ w : ℂ) (X : TodaWTangent) :
    dIntegralSolYUniv pt σ w X =
      Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, 1),
          Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
            (@dite ℂ (z ∈ unitCircle) (Classical.dec _)
              (fun hp ↦ dLambdaSigma pt.u σ z hp X) (fun _ ↦ 0)) / z :=
  (rfl)

/-- Analytic-integrand form of `dIntegralSolYUniv pt σ w X`. -/
theorem dIntegralSolYUniv_apply_fun (pt : WCoordM0) (σ w : ℂ) (X : TodaWTangent) :
    dIntegralSolYUniv pt σ w X =
      Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, 1),
          Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) * dLambdaSigmaFun pt σ X z / z :=
  dIntegralSolYUnivFun_eq_fun pt σ w X

/-- Principal-branch cotangent differential `dy_σ(ζ)` from Eq. (6.2). -/
noncomputable def dIntegralSolY (pt : WCoordM0) (σ ζ : ℂ) : TodaCotangent :=
  dIntegralSolYUniv pt σ (Complex.log ζ)

/-- Unapplied definitional equation for `dIntegralSolY`. -/
theorem dIntegralSolY_def (pt : WCoordM0) (σ : ℂ) :
    dIntegralSolY pt σ = fun ζ ↦ dIntegralSolYUniv pt σ (Complex.log ζ) :=
  (rfl)

/-- Pointwise evaluation of `dIntegralSolY`. -/
@[simp] theorem dIntegralSolY_apply (pt : WCoordM0) (σ ζ : ℂ) (X : TodaWTangent) :
    dIntegralSolY pt σ ζ X =
      Complex.exp (Complex.log ζ / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, 1),
          Complex.exp (Complex.exp (Complex.log ζ) * evalCircle (lambdaSigma pt σ) z) *
            (@dite ℂ (z ∈ unitCircle) (Classical.dec _)
              (fun hp ↦ dLambdaSigma pt.u σ z hp X) (fun _ ↦ 0)) / z :=
  (rfl)

/-! ### 2. Proposition 6.1: `dy_σ(ζ)` solves the generalized Dubrovin equation -/

/-- Vanishing of the unit-circle integral of the derivative of an analytic function. -/
theorem circleIntegral_deriv_eq_zero {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F unitCircle) :
    (∮ z in C(0, 1), deriv F z) = 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ F (circleMap 0 1 t))
        (deriv (circleMap 0 1) θ • deriv F (circleMap 0 1 θ)) θ := by
    intro θ _
    have hd1 := (hF _ (circleMap_mem_unitCircle θ)).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (circleMap 0 1) (deriv (circleMap 0 1) θ) θ := by
      rw [deriv_circleMap]
      exact hasDerivAt_circleMap 0 1 θ
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hd1.comp θ hd2
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap 0 1) θ • deriv F (circleMap 0 1 θ))
      volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcm : Continuous (circleMap 0 1) := continuous_circleMap 0 1
    have hdcm : Continuous (fun θ ↦ deriv (circleMap 0 1) θ) := by
      have : (fun θ ↦ deriv (circleMap 0 1) θ) = fun θ ↦ circleMap 0 1 θ * Complex.I :=
        funext fun θ ↦ deriv_circleMap 0 1 θ
      rw [this]
      exact hcm.mul continuous_const
    have hF' : ContinuousOn (deriv F) unitCircle :=
      fun z hz ↦ (hF z hz).deriv.continuousAt.continuousWithinAt
    exact hdcm.continuousOn.smul (hF'.comp hcm.continuousOn fun θ _ ↦ circleMap_mem_unitCircle θ)
  rw [circleIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [circleMap, Complex.exp_two_pi_mul_I]

/-- Differential identity `z · (dλ_σ(Y))'(z) = dλ_σ((z Y₁', 0, -Y₃))(z)` on `unitCircle`. -/
theorem mul_deriv_dLambdaSigmaFun_eq (pt : WCoordM0) (σ : ℂ) (Y : TodaWTangent)
    {p : ℂ} (hp : p ∈ unitCircle) :
    p * deriv (dLambdaSigmaFun pt σ Y) p =
      dLambdaSigma pt.u σ p hp (coordZ * derivCircle Y.1, 0, -Y.2.2) := by
  let FY : HolomorphicCircle :=
    (σ - 1) • Y.1 + projGe 1 Y.1 + algebraMap ℂ HolomorphicCircle Y.2.1 +
      (Complex.exp pt.u * Y.2.2) • coordZInv
  obtain ⟨_, _, φ, hφ, _, _, _, heq, _⟩ := exists_annulus_hasLaurentSeries FY
  have hφ_eq : ∀ z ∈ unitCircle, φ z = dLambdaSigmaFun pt σ Y z := by
    intro z hz
    have h1 := congrArg (fun g ↦ evalCircle g z) heq
    rw [evalCircle_ofFunCircle φ hφ hz] at h1
    rw [h1, dLambdaSigmaFun_eq_on_unitCircle pt σ Y hz, dLambdaSigma_apply]
    simp only [FY, evalCircle_add, evalCircle_smul, evalCircle_algebraMap _ hz,
      evalCircle_coordZInv hz]
    ring
  have hderiv_eq : deriv (dLambdaSigmaFun pt σ Y) p = deriv φ p :=
    (eventuallyEq_nhds_of_analyticAt_unitCircle hp
      (analyticAt_dLambdaSigmaFun pt σ Y hp) (hφ p hp) fun z hz ↦ (hφ_eq z hz).symm).deriv_eq
  rw [hderiv_eq, ← evalCircle_derivCircle_ofFunCircle φ hφ hp, heq]
  have hFY_deriv : coordZ * derivCircle FY =
      (σ - 1) • (coordZ * derivCircle Y.1) + projGe 1 (coordZ * derivCircle Y.1) +
        (Complex.exp pt.u * (-Y.2.2)) • coordZInv := by
    have hc1 : coordZ * derivCircle ((σ - 1) • Y.1) = (σ - 1) • (coordZ * derivCircle Y.1) := by
      rw [derivCircle.map_smul, mul_smul_comm]
    have hc2 : coordZ * derivCircle (algebraMap ℂ HolomorphicCircle Y.2.1) = 0 := by
      rw [derivCircle_algebraMap, mul_zero]
    have hc3 : coordZ * derivCircle ((Complex.exp pt.u * Y.2.2) • coordZInv) =
        (Complex.exp pt.u * (-Y.2.2)) • coordZInv := by
      rw [derivCircle.map_smul, derivCircle_coordZInv, mul_smul_comm]
      refine evalCircle_ext fun z hz ↦ ?_
      simp only [evalCircle_smul, evalCircle_mul, evalCircle_neg, evalCircle_pow _ _ hz,
        evalCircle_coordZ hz, evalCircle_coordZInv hz]
      field_simp [ne_zero_of_mem_unitCircle hz]
    simp only [FY, map_add, mul_add, hc1, hc2, hc3, coordZ_mul_derivCircle_projGe]
    abel
  have hmul : p * evalCircle (derivCircle FY) p = evalCircle (coordZ * derivCircle FY) p := by
    rw [evalCircle_mul, evalCircle_coordZ hp]
  rw [hmul, hFY_deriv, dLambdaSigma_apply]
  simp only [evalCircle_add, evalCircle_smul, evalCircle_coordZInv hp]
  ring

private lemma hasDerivAt_dIntegralSolYUniv_integral (pt : WCoordM0) (σ w : ℂ) (X : TodaWTangent) :
    HasDerivAt
      (fun s ↦ ∮ z in C(0, 1),
        Complex.exp (Complex.exp s * lambdaSigmaFun pt σ z) * dLambdaSigmaFun pt σ X z / z)
      (∮ z in C(0, 1),
        Complex.exp w * lambdaSigmaFun pt σ z *
          Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
            dLambdaSigmaFun pt σ X z / z) w := by
  let L : ℝ → ℂ := fun θ ↦ lambdaSigmaFun pt σ (circleMap 0 1 θ)
  let D : ℝ → ℂ := fun θ ↦ dLambdaSigmaFun pt σ X (circleMap 0 1 θ)
  have hL_cont : Continuous L := by
    obtain ⟨hφ, _⟩ := lambdaSigmaFun_spec pt σ
    refine continuous_iff_continuousAt.mpr fun θ ↦
      (hφ _ (circleMap_mem_unitCircle θ)).continuousAt.comp (continuous_circleMap 0 1).continuousAt
  have hD_cont : Continuous D := by
    refine continuous_iff_continuousAt.mpr fun θ ↦
      (analyticAt_dLambdaSigmaFun pt σ X (circleMap_mem_unitCircle θ)).continuousAt.comp
        (continuous_circleMap 0 1).continuousAt
  obtain ⟨ML, hML⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont.continuousOn
  obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn hD_cont.continuousOn
  let M : ℝ :=
    Real.exp (‖w‖ + 1) * max ML 0 * Real.exp (Real.exp (‖w‖ + 1) * max ML 0) * max MD 0
  let F : ℂ → ℝ → ℂ := fun s θ ↦
    deriv (circleMap 0 1) θ • (Complex.exp (Complex.exp s * L θ) * D θ / circleMap 0 1 θ)
  let F' : ℂ → ℝ → ℂ := fun s θ ↦
    deriv (circleMap 0 1) θ •
      (Complex.exp s * L θ * Complex.exp (Complex.exp s * L θ) * D θ / circleMap 0 1 θ)
  have hcF : ∀ s : ℂ, Continuous (F s) := fun s ↦
    (Complex.continuous_deriv_circleMap 0 1).smul
      (((Complex.continuous_exp.comp (continuous_const.mul hL_cont)).mul hD_cont).div
        (continuous_circleMap 0 1) fun θ ↦ ne_zero_of_mem_unitCircle (circleMap_mem_unitCircle θ))
  have hcF' : Continuous (F' w) :=
    (Complex.continuous_deriv_circleMap 0 1).smul
      ((((continuous_const.mul hL_cont).mul
        (Complex.continuous_exp.comp (continuous_const.mul hL_cont))).mul hD_cont).div
        (continuous_circleMap 0 1) fun θ ↦ ne_zero_of_mem_unitCircle (circleMap_mem_unitCircle θ))
  have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (Metric.ball_mem_nhds w zero_lt_one)
    (Filter.Eventually.of_forall fun s ↦ (hcF s).aestronglyMeasurable)
    ((hcF w).intervalIntegrable 0 (2 * Real.pi)) hcF'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ hθ s hs ↦ by
      have hθ_icc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        Ioc_subset_Icc_self (by rwa [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ)
      have hd_norm : ‖deriv (circleMap 0 1) θ‖ = 1 := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
          mem_unitCircle_iff.mp (circleMap_mem_unitCircle θ)]
      have hz_norm : ‖circleMap 0 1 θ‖ = 1 :=
        mem_unitCircle_iff.mp (circleMap_mem_unitCircle θ)
      have hs_norm : ‖s‖ ≤ ‖w‖ + 1 := by
        have h1 : ‖s - w‖ < 1 := by simpa [dist_eq_norm] using hs
        calc ‖s‖ = ‖(s - w) + w‖ := by ring_nf
          _ ≤ ‖s - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ 1 + ‖w‖ := by linarith
          _ = ‖w‖ + 1 := by ring
      have hexp_s : ‖Complex.exp s‖ ≤ Real.exp (‖w‖ + 1) := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm s).trans hs_norm)
      have hL_le : ‖L θ‖ ≤ max ML 0 := (hML θ hθ_icc).trans (le_max_left _ _)
      have hD_le : ‖D θ‖ ≤ max MD 0 := (hMD θ hθ_icc).trans (le_max_left _ _)
      have hexp_sl : ‖Complex.exp (Complex.exp s * L θ)‖ ≤
          Real.exp (Real.exp (‖w‖ + 1) * max ML 0) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
        rw [norm_mul]
        exact mul_le_mul hexp_s hL_le (norm_nonneg _) (Real.exp_nonneg _)
      dsimp only [F', M]
      rw [norm_smul, hd_norm, one_mul, norm_div, hz_norm, div_one, norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul hexp_s hL_le (norm_nonneg _) (Real.exp_nonneg _))
        hexp_sl (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (le_max_right _ _)))
        hD_le (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (le_max_right _ _))
          (Real.exp_nonneg _)))
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun θ _ s _ ↦ by
      have hd1 : HasDerivAt (fun z ↦ Complex.exp (Complex.exp z * L θ))
          (Complex.exp (Complex.exp s * L θ) * (Complex.exp s * L θ)) s :=
        ((Complex.hasDerivAt_exp s).mul_const (L θ)).cexp
      have hd2 : HasDerivAt (fun z ↦ Complex.exp (Complex.exp z * L θ) * D θ / circleMap 0 1 θ)
          (Complex.exp s * L θ * Complex.exp (Complex.exp s * L θ) *
            D θ / circleMap 0 1 θ) s := by
        convert (hd1.mul_const (D θ)).div_const (circleMap 0 1 θ) using 1
        ring
      exact hd2.const_smul (deriv (circleMap 0 1) θ))
  exact hint.2

/-- **Proposition 6.1 (`eq:ysol`, universal cover)**: For every `pt : WCoordM0` and `σ : ℂ`,
`w ↦ dIntegralSolYUniv pt σ w` solves the universal-cover generalized Dubrovin equation. -/
theorem isGeneralizedDubrovinSol_dIntegralSolYUniv (pt : WCoordM0) (σ w : ℂ) (X : TodaWTangent) :
    HasDerivAt (fun s ↦ dIntegralSolYUniv pt σ s X)
      (Complex.exp w * (opU_dual pt (dIntegralSolYUniv pt σ w) -
        Complex.exp (-w) • opV_dual pt (dIntegralSolYUniv pt σ w)) X) w := by
  let I₀ : ℂ → ℂ := fun s ↦ ∮ z in C(0, 1),
    Complex.exp (Complex.exp s * lambdaSigmaFun pt σ z) * dLambdaSigmaFun pt σ X z / z
  have hI₀ := hasDerivAt_dIntegralSolYUniv_integral pt σ w X
  have hpre : HasDerivAt (fun s ↦ Complex.exp (s / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹)
      ((Complex.exp (w / 2) * (1 / 2)) * (2 * Real.pi * Complex.I : ℂ)⁻¹) w :=
    ((Complex.hasDerivAt_exp (w / 2)).comp w ((hasDerivAt_id w).div_const 2)).mul_const _
  have hprod : HasDerivAt (fun s ↦ dIntegralSolYUniv pt σ s X)
      (((Complex.exp (w / 2) * (1 / 2)) * (2 * Real.pi * Complex.I : ℂ)⁻¹) * I₀ w +
        (Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹) *
          (∮ z in C(0, 1), Complex.exp w * lambdaSigmaFun pt σ z *
            Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
              dLambdaSigmaFun pt σ X z / z)) w := by
    simpa only [dIntegralSolYUniv_apply_fun] using hpre.fun_mul hI₀
  let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
  let C : ℂ := laurentCoeff 0 ((1 - divCircle pt.w (coordZ * derivCircle pt.w)) * X.1) - X.2.1
  let G : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) * (-dLambdaSigmaFun pt σ Y z + C)
  have hG_an : AnalyticOnNhd ℂ G unitCircle := by
    obtain ⟨hφ, _⟩ := lambdaSigmaFun_spec pt σ
    exact fun z hz ↦ ((analyticAt_const.mul (hφ z hz)).cexp).mul
      ((analyticAt_dLambdaSigmaFun pt σ Y hz).neg.add analyticAt_const)
  have hG_deriv : ∀ z ∈ unitCircle, deriv G z =
      Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
        (Complex.exp w * (dLambdaSigmaFun pt σ (opU pt X) z -
            lambdaSigmaFun pt σ z * dLambdaSigmaFun pt σ X z) -
          (dLambdaSigmaFun pt σ (opV pt X) z + (1 / 2 : ℂ) * dLambdaSigmaFun pt σ X z)) / z := by
    intro z hz
    obtain ⟨hφ, hφ_eq⟩ := lambdaSigmaFun_spec pt σ
    have hd1 : HasDerivAt (fun ζ ↦ Complex.exp (Complex.exp w * lambdaSigmaFun pt σ ζ))
        (Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
          (Complex.exp w * deriv (lambdaSigmaFun pt σ) z)) z :=
      (((hφ z hz).differentiableAt.hasDerivAt).const_mul (Complex.exp w)).cexp
    have hd2 : HasDerivAt (fun ζ ↦ -dLambdaSigmaFun pt σ Y ζ + C)
        (-deriv (dLambdaSigmaFun pt σ Y) z) z := by
      simpa using
        ((analyticAt_dLambdaSigmaFun pt σ Y hz).differentiableAt.hasDerivAt.neg).add_const C
    have hdG : deriv G z =
        Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
          (Complex.exp w * deriv (lambdaSigmaFun pt σ) z) * (-dLambdaSigmaFun pt σ Y z + C) +
        Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) * (-deriv (dLambdaSigmaFun pt σ Y) z) :=
      (hd1.mul hd2).deriv
    have hkey := keyLemma_circle pt σ X hz
    have hmul_g := mul_deriv_dLambdaSigmaFun_eq pt σ Y hz
    have hopV : dLambdaSigma pt.u σ z hz (opV pt X) +
        (1 / 2 : ℂ) * dLambdaSigma pt.u σ z hz X =
        dLambdaSigma pt.u σ z hz (coordZ * derivCircle Y.1, 0, -Y.2.2) := by
      have hvec : opV pt X + (1 / 2 : ℂ) • X = (coordZ * derivCircle Y.1, 0, -Y.2.2) := by
        ext <;> simp [Y, opV_apply, smul_eq_mul] <;> ring
      rw [← hvec, map_add, map_smul, smul_eq_mul]
    rw [hdG, hφ_eq z hz, deriv_lambdaSigmaFun_eq pt σ hz,
      dLambdaSigmaFun_eq_on_unitCircle pt σ Y hz,
      dLambdaSigmaFun_eq_on_unitCircle pt σ (opU pt X) hz,
      dLambdaSigmaFun_eq_on_unitCircle pt σ (opV pt X) hz,
      dLambdaSigmaFun_eq_on_unitCircle pt σ X hz]
    have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
    apply mul_right_cancel₀ hz0
    rw [div_mul_cancel₀ _ hz0]
    calc
      (Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
          (Complex.exp w * evalCircle (derivCircle (lambdaSigma pt σ)) z) *
          (-dLambdaSigma pt.u σ z hz Y + C) +
        Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
          (-deriv (dLambdaSigmaFun pt σ Y) z)) * z
        = Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
            (Complex.exp w * (z * evalCircle (derivCircle (lambdaSigma pt σ)) z *
              (-dLambdaSigma pt.u σ z hz Y + C)) -
              (z * deriv (dLambdaSigmaFun pt σ Y) z)) := by ring
      _ = Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
            (Complex.exp w * (dLambdaSigma pt.u σ z hz (opU pt X) -
                evalCircle (lambdaSigma pt σ) z * dLambdaSigma pt.u σ z hz X) -
              (dLambdaSigma pt.u σ z hz (opV pt X) +
                (1 / 2 : ℂ) * dLambdaSigma pt.u σ z hz X)) := by
          rw [hmul_g, ← hopV]
          have hk' : z * evalCircle (derivCircle (lambdaSigma pt σ)) z *
              (-dLambdaSigma pt.u σ z hz Y + C) =
              dLambdaSigma pt.u σ z hz (opU pt X) -
                evalCircle (lambdaSigma pt σ) z * dLambdaSigma pt.u σ z hz X := by
            dsimp only [Y, C] at hkey ⊢
            linear_combination -hkey
          rw [hk']
  have hvanish : (∮ z in C(0, 1), deriv G z) = 0 := circleIntegral_deriv_eq_zero hG_an
  have hint_lam : CircleIntegrable (fun z ↦
      Complex.exp w * lambdaSigmaFun pt σ z *
        Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
          dLambdaSigmaFun pt σ X z / z) 0 1 := by
    refine circleIntegrable_of_continuousOn ?_
    obtain ⟨hφ, _⟩ := lambdaSigmaFun_spec pt σ
    have hc1 : ContinuousOn (lambdaSigmaFun pt σ) unitCircle :=
      fun z hz ↦ (hφ z hz).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (dLambdaSigmaFun pt σ X) unitCircle :=
      fun z hz ↦ (analyticAt_dLambdaSigmaFun pt σ X hz).continuousAt.continuousWithinAt
    exact (((((continuousOn_const.mul hc1).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hc1))).mul hc2).div
      continuousOn_id fun z hz ↦ ne_zero_of_mem_unitCircle hz))
  have hint_u : CircleIntegrable (fun z ↦
      Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
        (Complex.exp w * dLambdaSigmaFun pt σ (opU pt X) z -
          dLambdaSigmaFun pt σ (opV pt X) z) / z) 0 1 := by
    have h1 := circleIntegrable_sub_fun
      (circleIntegrable_const_mul (circleIntegrable_dLambdaSigmaFun pt σ w (opU pt X))
        (Complex.exp w))
      (circleIntegrable_dLambdaSigmaFun pt σ w (opV pt X))
    refine h1.congr fun z _ ↦ by ring
  have hdiff_int : (∮ z in C(0, 1), deriv G z) =
      (∮ z in C(0, 1), Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
        (Complex.exp w * dLambdaSigmaFun pt σ (opU pt X) z -
          dLambdaSigmaFun pt σ (opV pt X) z) / z) -
      ((∮ z in C(0, 1), Complex.exp w * lambdaSigmaFun pt σ z *
          Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
            dLambdaSigmaFun pt σ X z / z) + (1 / 2 : ℂ) * I₀ w) := by
    have hc1 : (∮ z in C(0, 1), deriv G z) =
        ∮ z in C(0, 1),
          (Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
            (Complex.exp w * dLambdaSigmaFun pt σ (opU pt X) z -
              dLambdaSigmaFun pt σ (opV pt X) z) / z -
          (Complex.exp w * lambdaSigmaFun pt σ z *
            Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) * dLambdaSigmaFun pt σ X z / z +
            (1 / 2 : ℂ) * (Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
              dLambdaSigmaFun pt σ X z / z))) := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [← unitCircle_def] at hz
      rw [hG_deriv z hz]
      ring
    have hint_half :=
      circleIntegrable_const_mul (circleIntegrable_dLambdaSigmaFun pt σ w X) (1 / 2)
    rw [hc1, circleIntegral_sub_fun hint_u (circleIntegrable_add_fun hint_lam hint_half),
      circleIntegral_add_fun hint_lam hint_half, circleIntegral.integral_const_mul]
  rw [hvanish] at hdiff_int
  have hdiff0 := sub_eq_zero.mp hdiff_int.symm
  have hexp_cancel : Complex.exp w * Complex.exp (-w) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let J : TodaWTangent → ℂ := fun Y ↦ ∮ z in C(0, 1),
    Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) * dLambdaSigmaFun pt σ Y z / z
  have hlin :
      Complex.exp w * (opU_dual pt (dIntegralSolYUniv pt σ w) -
          Complex.exp (-w) • opV_dual pt (dIntegralSolYUniv pt σ w)) X =
        (Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹) *
          (∮ z in C(0, 1), Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
            (Complex.exp w * dLambdaSigmaFun pt σ (opU pt X) z -
              dLambdaSigmaFun pt σ (opV pt X) z) / z) := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, opU_dual_apply, opV_dual_apply,
      dIntegralSolYUniv_apply_fun, smul_eq_mul]
    have hsub := circleIntegral_sub_fun
      (circleIntegrable_const_mul (circleIntegrable_dLambdaSigmaFun pt σ w (opU pt X))
        (Complex.exp w))
      (circleIntegrable_dLambdaSigmaFun pt σ w (opV pt X))
    rw [circleIntegral.integral_const_mul] at hsub
    have hcongr : (∮ z in C(0, 1), Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
          (Complex.exp w * dLambdaSigmaFun pt σ (opU pt X) z -
            dLambdaSigmaFun pt σ (opV pt X) z) / z) =
        ∮ z in C(0, 1), (Complex.exp w *
          (Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
            dLambdaSigmaFun pt σ (opU pt X) z / z) -
          Complex.exp (Complex.exp w * lambdaSigmaFun pt σ z) *
            dLambdaSigmaFun pt σ (opV pt X) z / z) := by
      refine circleIntegral.integral_congr zero_le_one fun z _ ↦ by ring
    rw [hcongr, hsub]
    calc Complex.exp w * (Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ * J (opU pt X) -
            Complex.exp (-w) * (Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              J (opV pt X)))
        = Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (Complex.exp w * J (opU pt X) -
              (Complex.exp w * Complex.exp (-w)) * J (opV pt X)) := by ring
      _ = Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (Complex.exp w * J (opU pt X) - J (opV pt X)) := by rw [hexp_cancel, one_mul]
  rw [hlin, hdiff0]
  convert hprod using 1
  ring

/-- **Proposition 6.1 (`eq:ysol`, slit plane)**: On `Complex.slitPlane`, `ζ ↦ dIntegralSolY pt σ ζ`
satisfies the generalized Dubrovin equation `IsGeneralizedDubrovinSol`. -/
theorem isGeneralizedDubrovinSol_dIntegralSolY (pt : WCoordM0) (σ : ℂ) :
    IsGeneralizedDubrovinSol pt (dIntegralSolY pt σ) {ζ : ℂ | ζ ∈ Complex.slitPlane} := by
  rw [isGeneralizedDubrovinSol_iff]
  refine ⟨fun h0 ↦ Complex.slitPlane_ne_zero h0 rfl, fun ζ hζ X ↦ ?_⟩
  have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
  have hcomp := (isGeneralizedDubrovinSol_dIntegralSolYUniv pt σ (Complex.log ζ) X).comp ζ
    (Complex.hasDerivAt_log hζ)
  have hexp1 : Complex.exp (Complex.log ζ) = ζ := Complex.exp_log hζ0
  have hexp2 : Complex.exp (-Complex.log ζ) = ζ⁻¹ := by rw [Complex.exp_neg, hexp1]
  refine hcomp.congr_deriv ?_
  rw [hexp1, hexp2, show dIntegralSolYUniv pt σ (Complex.log ζ) = dIntegralSolY pt σ ζ from rfl]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp [hζ0]

/-! ### 3. Remark 6.2 (`dyarerepresentable`): Tangent representative of `dy_σ(ζ)` -/

/-- Germ `e^{ζ λ_σ(z)}` in `HolomorphicCircle`. -/
noncomputable def expLambdaSigmaCircle (pt : WCoordM0) (σ ζ : ℂ) : HolomorphicCircle :=
  ofFunCircle (fun z ↦ Complex.exp (ζ * lambdaSigmaFun pt σ z))
    (fun z hz ↦ ((analyticAt_const.mul ((lambdaSigmaFun_spec pt σ).1 z hz)).cexp))

/-- Unapplied definitional equation for `expLambdaSigmaCircle`. -/
theorem expLambdaSigmaCircle_def (pt : WCoordM0) (σ ζ : ℂ) :
    expLambdaSigmaCircle pt σ ζ =
      ofFunCircle (fun z ↦ Complex.exp (ζ * lambdaSigmaFun pt σ z))
        (fun z hz ↦ ((analyticAt_const.mul ((lambdaSigmaFun_spec pt σ).1 z hz)).cexp)) :=
  (rfl)

/-- Pointwise evaluation of `expLambdaSigmaCircle` on `unitCircle`. -/
@[simp] theorem evalCircle_expLambdaSigmaCircle (pt : WCoordM0) (σ ζ : ℂ) {z : ℂ}
    (hz : z ∈ unitCircle) :
    evalCircle (expLambdaSigmaCircle pt σ ζ) z =
      Complex.exp (ζ * evalCircle (lambdaSigma pt σ) z) := by
  have hev := evalCircle_ofFunCircle (fun z ↦ Complex.exp (ζ * lambdaSigmaFun pt σ z))
    (fun z hz ↦ (analyticAt_const.mul ((lambdaSigmaFun_spec pt σ).1 z hz)).cexp) hz
  rw [expLambdaSigmaCircle_def, hev, (lambdaSigmaFun_spec pt σ).2 z hz]

/-- Universal-cover tangent representative of `dy_σ(e^w)` from Eq. (6.14). -/
noncomputable def dIntegralSolYRepUniv (pt : WCoordM0) (σ w : ℂ) : TodaWTangent :=
  (Complex.exp (w / 2) •
    (σ • (coordZ * derivCircle pt.w * expLambdaSigmaCircle pt σ (Complex.exp w)) -
      coordZ * derivCircle pt.w * projGe 0 (expLambdaSigmaCircle pt σ (Complex.exp w))),
   Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C(0, 1),
      Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) * (Complex.exp pt.u / z) / z,
   Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C(0, 1), Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) / z)

/-- Unapplied definitional equation for `dIntegralSolYRepUniv`. -/
theorem dIntegralSolYRepUniv_def (pt : WCoordM0) (σ w : ℂ) :
    dIntegralSolYRepUniv pt σ w =
      (Complex.exp (w / 2) •
        (σ • (coordZ * derivCircle pt.w * expLambdaSigmaCircle pt σ (Complex.exp w)) -
          coordZ * derivCircle pt.w * projGe 0 (expLambdaSigmaCircle pt σ (Complex.exp w))),
       Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, 1),
          Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
            (Complex.exp pt.u / z) / z,
       Complex.exp (w / 2) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, 1), Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) / z) :=
  (rfl)

/-- Principal-branch tangent representative of `dy_σ(ζ)` from Eq. (6.14). -/
noncomputable def dIntegralSolYRep (pt : WCoordM0) (σ ζ : ℂ) : TodaWTangent :=
  dIntegralSolYRepUniv pt σ (Complex.log ζ)

/-- Unapplied definitional equation for `dIntegralSolYRep`. -/
theorem dIntegralSolYRep_def (pt : WCoordM0) (σ ζ : ℂ) :
    dIntegralSolYRep pt σ ζ = dIntegralSolYRepUniv pt σ (Complex.log ζ) :=
  (rfl)

private lemma circleIntegrable_exp_mul_germ (pt : WCoordM0) (σ w : ℂ) (g : HolomorphicCircle) :
    CircleIntegrable (fun z ↦
      Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) * evalCircle g z / z) 0 1 := by
  refine circleIntegrable_of_continuousOn ?_
  obtain ⟨hφ, hφ_eq⟩ := lambdaSigmaFun_spec pt σ
  obtain ⟨_, _, ψ, hψ, _, _, _, hψ_eq, _⟩ := exists_annulus_hasLaurentSeries g
  have hc1 : ContinuousOn (fun z ↦ evalCircle (lambdaSigma pt σ) z) unitCircle :=
    ContinuousOn.congr (fun z hz ↦ (hφ z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hφ_eq z hz).symm)
  have hc2 : ContinuousOn (fun z ↦ evalCircle g z) unitCircle :=
    ContinuousOn.congr (fun z hz ↦ (hψ z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ by
        have h := congrArg (fun f ↦ evalCircle f z) hψ_eq
        rw [evalCircle_ofFunCircle ψ hψ hz] at h
        exact h.symm)
  exact (((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hc1)).mul hc2).div
    continuousOn_id fun z hz ↦ ne_zero_of_mem_unitCircle hz)

/-- **Remark 6.2 (`dyarerepresentable`)**: `metricToCotangent pt (dIntegralSolYRepUniv pt σ w)`
equals `dIntegralSolYUniv pt σ w` for all `pt : WCoordM0`, `σ, w : ℂ`. -/
theorem metricToCotangent_dIntegralSolYRepUniv (pt : WCoordM0) (σ w : ℂ) :
    metricToCotangent pt (dIntegralSolYRepUniv pt σ w) = dIntegralSolYUniv pt σ w := by
  refine LinearMap.ext fun X ↦ ?_
  let E : HolomorphicCircle := expLambdaSigmaCircle pt σ (Complex.exp w)
  have hdiv : divCircle ((dIntegralSolYRepUniv pt σ w).1 * X.1) (coordZ ^ 2 * derivCircle pt.w) =
      Complex.exp (w / 2) • (((σ - 1) • E + projLe (-1) E) * X.1 * coordZInv) := by
    refine evalCircle_ext fun z hz ↦ ?_
    rw [evalCircle_divCircle _ (coordZ_sq_mul_derivW_nonvanishing pt) hz]
    have hle : projLe (-1) E = E - projGe 0 E := by
      rw [projLe_def (-1) E]
      norm_num
    rw [dIntegralSolYRepUniv_def, hle]
    simp only [E, evalCircle_smul, evalCircle_sub, evalCircle_add, evalCircle_mul,
      evalCircle_pow _ _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz]
    have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
    have hw0 : evalCircle (derivCircle pt.w) z ≠ 0 :=
      isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz
    field_simp [hz0, hw0]
    ring
  have hproj_eq : laurentCoeff 0 (projLe (-1) E * X.1) = laurentCoeff 0 (E * projGe 1 X.1) := by
    have hXsplit : X.1 = projGe 1 X.1 + projLe 0 X.1 := by
      have h := projGe_add_projLe_sub_one 1 X.1
      simp only [sub_self] at h
      exact h.symm
    have hEsplit : E = projGe 0 E + projLe (-1) E := by
      have h := projGe_add_projLe_sub_one 0 E
      simp only [zero_sub] at h
      exact h.symm
    have h1 : laurentCoeff 0 (projLe (-1) E * projLe 0 X.1) = 0 :=
      laurentCoeff_projLe_mul_projLe_eq_zero (by omega : (-1 : ℤ) + 0 < 0) E X.1
    have h2 : laurentCoeff 0 (projGe 0 E * projGe 1 X.1) = 0 :=
      laurentCoeff_projGe_mul_projGe_eq_zero (by omega : (0 : ℤ) < 0 + 1) E X.1
    calc laurentCoeff 0 (projLe (-1) E * X.1)
        = laurentCoeff 0 (projLe (-1) E * projGe 1 X.1) +
            laurentCoeff 0 (projLe (-1) E * projLe 0 X.1) := by
          rw [← map_add, ← mul_add, ← hXsplit]
      _ = laurentCoeff 0 (projGe 0 E * projGe 1 X.1) +
            laurentCoeff 0 (projLe (-1) E * projGe 1 X.1) := by rw [h1, h2, add_zero, zero_add]
      _ = laurentCoeff 0 (E * projGe 1 X.1) := by rw [← map_add, ← add_mul, ← hEsplit]
  have hmul_inv : ∀ g : HolomorphicCircle, laurentCoeff (-1) (g * coordZInv) =
    laurentCoeff 0 g := by
    intro g
    rw [mul_comm, laurentCoeff_coordZInv_mul]
    norm_num
  have hci1 : circleInt (((σ - 1) • E + projLe (-1) E) * X.1 * coordZInv) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, 1), Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
          ((σ - 1) * evalCircle X.1 z + evalCircle (projGe 1 X.1) z) / z := by
    rw [add_mul, add_mul, map_add, circleInt_eq_laurentCoeff_neg_one,
      circleInt_eq_laurentCoeff_neg_one, hmul_inv, hmul_inv, hproj_eq, smul_mul_assoc, map_smul,
      smul_eq_mul, laurentCoeff_def, laurentCoeff_def]
    have h1 := circleIntegral_add_fun
      (circleIntegrable_const_mul (circleIntegrable_exp_mul_germ pt σ w X.1) (σ - 1))
      (circleIntegrable_exp_mul_germ pt σ w (projGe 1 X.1))
    rw [circleIntegral.integral_const_mul] at h1
    have hc_l : (∮ z in C(0, 1), z ^ (-0 - 1 : ℤ) * evalCircle (E * X.1) z) =
        ∮ z in C(0, 1), Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
          evalCircle X.1 z / z := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [← unitCircle_def] at hz
      simp only [E, evalCircle_mul, evalCircle_expLambdaSigmaCircle pt σ (Complex.exp w) hz,
        zero_sub, neg_zero, zpow_neg_one, div_eq_mul_inv]
      ring
    have hc_r : (∮ z in C(0, 1), z ^ (-0 - 1 : ℤ) * evalCircle (E * projGe 1 X.1) z) =
        ∮ z in C(0, 1), Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
          evalCircle (projGe 1 X.1) z / z := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [← unitCircle_def] at hz
      simp only [E, evalCircle_mul, evalCircle_expLambdaSigmaCircle pt σ (Complex.exp w) hz,
        zero_sub, neg_zero, zpow_neg_one, div_eq_mul_inv]
      ring
    rw [hc_l, hc_r, mul_left_comm (σ - 1) (2 * Real.pi * Complex.I : ℂ)⁻¹, ← mul_add, ← h1]
    congr 1
    refine circleIntegral.integral_congr zero_le_one fun z _ ↦ by ring
  rw [metricToCotangent_apply, hdiv, map_smul, smul_eq_mul, hci1, dIntegralSolYRepUniv_def]
  dsimp only
  have hi_a : CircleIntegrable (fun z ↦
      Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
        ((σ - 1) * evalCircle X.1 z + evalCircle (projGe 1 X.1) z) / z) 0 1 := by
    have h := circleIntegrable_add_fun
      (circleIntegrable_const_mul (circleIntegrable_exp_mul_germ pt σ w X.1) (σ - 1))
      (circleIntegrable_exp_mul_germ pt σ w (projGe 1 X.1))
    refine h.congr fun z _ ↦ by ring
  have hi_b : CircleIntegrable (fun z ↦
      Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
        (Complex.exp pt.u / z) / z) 0 1 := by
    refine circleIntegrable_of_continuousOn ?_
    obtain ⟨hφ, hφ_eq⟩ := lambdaSigmaFun_spec pt σ
    have hc1 : ContinuousOn (fun z ↦ evalCircle (lambdaSigma pt σ) z) unitCircle :=
      ContinuousOn.congr (fun z hz ↦ (hφ z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hφ_eq z hz).symm)
    exact (((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hc1)).mul
      (continuousOn_const.div continuousOn_id fun z hz ↦ ne_zero_of_mem_unitCircle hz)).div
      continuousOn_id fun z hz ↦ ne_zero_of_mem_unitCircle hz)
  have hi_c : CircleIntegrable (fun z ↦
      Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) / z) 0 1 := by
    refine circleIntegrable_of_continuousOn ?_
    obtain ⟨hφ, hφ_eq⟩ := lambdaSigmaFun_spec pt σ
    have hc1 : ContinuousOn (fun z ↦ evalCircle (lambdaSigma pt σ) z) unitCircle :=
      ContinuousOn.congr (fun z hz ↦ (hφ z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hφ_eq z hz).symm)
    exact ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hc1)).div
      continuousOn_id fun z hz ↦ ne_zero_of_mem_unitCircle hz)
  have hsum := circleIntegral_add_fun
    (circleIntegrable_add_fun hi_a (circleIntegrable_mul_const hi_b X.2.2))
    (circleIntegrable_mul_const hi_c X.2.1)
  rw [circleIntegral_add_fun hi_a (circleIntegrable_mul_const hi_b X.2.2),
    circleIntegral_mul_const X.2.2, circleIntegral_mul_const X.2.1] at hsum
  have hci2 :
      (∮ z in C(0, 1),
          Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
            ((σ - 1) * evalCircle X.1 z + evalCircle (projGe 1 X.1) z) / z) +
        (∮ z in C(0, 1),
          Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
            (Complex.exp pt.u / z) / z) * X.2.2 +
        (∮ z in C(0, 1),
          Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) / z) * X.2.1 =
      ∮ z in C(0, 1),
        Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
          (@dite ℂ (z ∈ unitCircle) (Classical.dec _)
            (fun hp ↦ dLambdaSigma pt.u σ z hp X) (fun _ ↦ 0)) / z := by
    rw [← hsum]
    refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
    rw [← unitCircle_def] at hz
    rw [dite_eq_left hz, dLambdaSigma_apply]
    ring
  rw [dIntegralSolYUniv_apply, ← hci2]
  ring

/-- Principal-branch representability `η_*(dIntegralSolYRep pt σ ζ) = dIntegralSolY pt σ ζ`. -/
theorem metricToCotangent_dIntegralSolYRep (pt : WCoordM0) (σ ζ : ℂ) :
    metricToCotangent pt (dIntegralSolYRep pt σ ζ) = dIntegralSolY pt σ ζ :=
  metricToCotangent_dIntegralSolYRepUniv pt σ (Complex.log ζ)

/-- Every integral differential `dIntegralSolYUniv pt σ w` lies in `representableCotangent pt`. -/
theorem dIntegralSolYUniv_mem_representableCotangent (pt : WCoordM0) (σ w : ℂ) :
    dIntegralSolYUniv pt σ w ∈ representableCotangent pt := by
  rw [mem_representableCotangent_iff]
  exact ⟨dIntegralSolYRepUniv pt σ w, metricToCotangent_dIntegralSolYRepUniv pt σ w⟩

end

end Papers.arxiv_2203_13142
