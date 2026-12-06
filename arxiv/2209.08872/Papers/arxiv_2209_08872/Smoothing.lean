module

/- Source paper attribution (adapted work):
   Adapted from: Jacques Peyrière, "Explicit fixed points of the smoothing
   transformation", arXiv:2209.08872 (v1), https://arxiv.org/abs/2209.08872.
   Copyright (c) 2022 Jacques Peyrière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2209_08872.LaplaceTransform
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Smoothing Transformation and Its Fixed-Point Equations

This file develops the smoothing transformation on `[0, ∞)` and its Laplace and zero-atom
fixed-point equations. Given an offspring distribution `κ` on `ℕ`, a weight distribution `μ` on
`[0, ∞)`, and a scaling parameter `b > 0`, the smoothing transformation maps a probability measure
`ν` on `[0, ∞)` to the law of `b⁻¹ * ∑_{0 ≤ j < N} W_j * Y_j`, where `N`, `(W_j)`, and `(Y_j)`
are independent with laws `κ`, `μ`, and `ν`.

## Main declarations

* `Papers.arxiv_2209_08872.smoothingTransform`, `Papers.arxiv_2209_08872.smoothingAuxU`,
  `Papers.arxiv_2209_08872.nonnegLaplace_smoothingTransform`,
  `Papers.arxiv_2209_08872.smoothingTransform_eq_self_iff_nonnegLaplace`: the smoothing
  transformation on probability laws, its distributional random-variable bridge, conditional and
  unconditional Laplace equations, and the Laplace fixed-point characterization.
* `Papers.arxiv_2209_08872.measureReal_zero_eq_pgf_of_smoothingTransform_eq`,
  `Papers.arxiv_2209_08872.exists_fixedPoint_pgf_affine_Ico_iff`,
  `Papers.arxiv_2209_08872.smoothingZeroAtom`,
  `Papers.arxiv_2209_08872.one_lt_measureReal_compl_zero_mul`,
  `Papers.arxiv_2209_08872.integral_mul_log_lt_log_of_sq_lt`: the zero-atom fixed-point equation,
  its convexity dichotomy on `[0, 1)`, and the Cauchy–Schwarz and `W log W` bounds from a
  second-moment bound.

## Source correspondence

* `main.tex`, lines 41–59 (`\label{equation}`): probability
  generating function `φ(x) = E[x^N]`, `b = φ'(1)`, and the distributional smoothing equation.
* `main.tex`, lines 114, 118–124: zero-atom fixed-point equation
  `β = φ(α β + 1 - α)`, convexity criterion `α b > 1`, and consequences of `E[W] = 1`, `E[W^2] < b`
  including `E[W log W] < log b`.
* `main.tex`, lines 129–158 (`\label{init}`, `\label{eqLaplace}`,
  `\label{init2}`): Laplace transform `g(t) = E[e^{-tY}]`, auxiliary transform
  `u(t) = ∫ g(tx/b) dμ(x)`, initial derivatives at `0`, limits at `+∞`, and `g = φ ∘ u`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08872

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma ae_nonneg_of_Iio_zero {ν : Measure ℝ} (hν : ν (Iio 0) = 0) :
    ∀ᵐ x ∂ν, 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rwa [hset]

/-! ### Smoothing transformation and auxiliary Laplace integral -/

section SmoothingTransform

/-- Measurability of the weighted random-prefix summation map defining the smoothing
transformation. -/
theorem measurable_smoothingSumEval (b : ℝ) :
    Measurable (fun p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) ↦
      b⁻¹ * ∑ j ∈ Finset.range p.1, p.2.1 j * p.2.2 j) :=
  measurable_from_prod_countable_right fun n ↦ by
    dsimp only
    exact measurable_const.mul (Finset.measurable_sum (Finset.range n) fun j _ ↦
      ((measurable_pi_apply j).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd))

/-- The smoothing transformation of a measure `ν` on `ℝ` with offspring distribution `κ` on `ℕ`,
weight distribution `μ` on `ℝ`, and scaling factor `b : ℝ`, defined as the law of
`b⁻¹ * ∑_{0 ≤ j < N} W_j * Y_j` under `κ ⊗ (μ^ℕ ⊗ ν^ℕ)`. -/
def smoothingTransform (κ : Measure ℕ) (μ : Measure ℝ) (b : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  (κ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))).map
    (fun p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) ↦ b⁻¹ * ∑ j ∈ Finset.range p.1, p.2.1 j * p.2.2 j)

/-- Defining pushforward formula for `smoothingTransform`. -/
theorem smoothingTransform_def (κ : Measure ℕ) (μ : Measure ℝ) (b : ℝ) (ν : Measure ℝ) :
    smoothingTransform κ μ b ν =
      (κ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))).map
        (fun p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) ↦
          b⁻¹ * ∑ j ∈ Finset.range p.1, p.2.1 j * p.2.2 j) := (rfl)

/-- The smoothing transformation of a probability measure with probability offspring and weight
laws is a probability measure. -/
instance instIsProbabilityMeasureSmoothingTransform (κ : Measure ℕ) (μ : Measure ℝ) (b : ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (smoothingTransform κ μ b ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_smoothingSumEval b).aemeasurable).mpr
    inferInstance

private lemma ae_forall_nonneg_infinitePi {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Iio 0) = 0) : ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ ρ), ∀ j : ℕ, 0 ≤ z j := by
  rw [ae_all_iff]; intro j
  have heval : (Measure.infinitePi fun _ : ℕ ↦ ρ).map (fun z : ℕ → ℝ ↦ z j) = ρ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) j
  have hiff := ae_map_iff (μ := Measure.infinitePi fun _ : ℕ ↦ ρ)
    (f := fun z : ℕ → ℝ ↦ z j) (p := fun x : ℝ ↦ 0 ≤ x)
    (measurable_pi_apply j).aemeasurable measurableSet_Ici
  rw [← hiff, heval]; exact ae_nonneg_of_Iio_zero hρ

private lemma ae_nonneg_prod_infinitePi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) :
    ∀ᵐ wy : (ℕ → ℝ) × (ℕ → ℝ)
      ∂((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)),
      (∀ j : ℕ, 0 ≤ wy.1 j) ∧ (∀ j : ℕ, 0 ≤ wy.2 j) :=
  ((Measure.quasiMeasurePreserving_fst (μ := Measure.infinitePi fun _ : ℕ ↦ μ)
    (ν := Measure.infinitePi fun _ : ℕ ↦ ν)).ae (ae_forall_nonneg_infinitePi hμ)).and
  ((Measure.quasiMeasurePreserving_snd (μ := Measure.infinitePi fun _ : ℕ ↦ μ)
    (ν := Measure.infinitePi fun _ : ℕ ↦ ν)).ae (ae_forall_nonneg_infinitePi hν))

/-- If `b > 0` and both `μ` and `ν` vanish on `(-∞, 0)`, then `smoothingTransform κ μ b ν` also
vanishes on `(-∞, 0)`. -/
theorem smoothingTransform_Iio_zero {κ : Measure ℕ} {μ ν : Measure ℝ} {b : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) :
    smoothingTransform κ μ b ν (Iio 0) = 0 := by
  rw [smoothingTransform_def, Measure.map_apply (measurable_smoothingSumEval b) measurableSet_Iio]
  have hwy := (Measure.quasiMeasurePreserving_snd (μ := κ)
    (ν := (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))).ae
    (ae_nonneg_prod_infinitePi hμ hν)
  have hae : ∀ᵐ p : ℕ × (ℕ → ℝ) × (ℕ → ℝ)
      ∂(κ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))),
      0 ≤ b⁻¹ * ∑ j ∈ Finset.range p.1, p.2.1 j * p.2.2 j := by
    filter_upwards [hwy] with p hp
    exact mul_nonneg (inv_nonneg.mpr hb.le)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.1 j) (hp.2 j))
  rw [ae_iff] at hae; convert hae using 2; ext p; simp

/-- Scale homogeneity of `smoothingTransform` under left multiplication on `ν`. -/
theorem smoothingTransform_map_mul_left (κ : Measure ℕ) (μ : Measure ℝ) (b : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) :
    smoothingTransform κ μ b (ν.map (c * ·)) =
      (smoothingTransform κ μ b ν).map (c * ·) := by
  have : IsProbabilityMeasure (ν.map (c * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).mpr inferInstance
  have hm_scale : Measurable fun (y : ℕ → ℝ) (j : ℕ) ↦ c * y j := by fun_prop
  have hm_pair : Measurable (Prod.map (id : (ℕ → ℝ) → ℕ → ℝ) fun (y : ℕ → ℝ) (j : ℕ) ↦ c * y j) :=
    measurable_id.prodMap hm_scale
  have hpi : (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun y (j : ℕ) ↦ c * y j) =
      Measure.infinitePi fun _ : ℕ ↦ ν.map (c * ·) :=
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ ν) (fun _ ↦ measurable_const_mul c)
  have hprod1 : (Measure.infinitePi fun _ : ℕ ↦ μ).prod
      (Measure.infinitePi fun _ : ℕ ↦ ν.map (c * ·)) =
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
        (Prod.map id fun y (j : ℕ) ↦ c * y j) := by
    rw [← hpi, ← Measure.map_prod_map _ _ measurable_id hm_scale, Measure.map_id]
  have hprod2 : κ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod
      (Measure.infinitePi fun _ : ℕ ↦ ν.map (c * ·))) =
      (κ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))).map
        (Prod.map id (Prod.map id fun y (j : ℕ) ↦ c * y j)) := by
    rw [hprod1, ← Measure.map_prod_map _ _ measurable_id hm_pair, Measure.map_id]
  rw [smoothingTransform_def, smoothingTransform_def, hprod2,
    Measure.map_map (measurable_smoothingSumEval b) (measurable_id.prodMap hm_pair),
    Measure.map_map (measurable_const_mul c) (measurable_smoothingSumEval b)]
  congr 1; ext ⟨n, w, y⟩
  simp only [Function.comp_apply, Prod.map_apply, id_eq, Finset.mul_sum]
  congr 1; ext j; ring

/-- Auxiliary Laplace integral `u(t) = ∫ x, g(t * x / b) ∂μ` associated with the smoothing
transformation. -/
def smoothingAuxU (μ : Measure ℝ) (b : ℝ) (ν : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, nonnegLaplace ν (t * x / b) ∂μ

/-- Defining integral formula for `smoothingAuxU`. -/
theorem smoothingAuxU_def (μ : Measure ℝ) (b : ℝ) (ν : Measure ℝ) (t : ℝ) :
    smoothingAuxU μ b ν t = ∫ x, nonnegLaplace ν (t * x / b) ∂μ := (rfl)

@[simp, grind =]
theorem smoothingAuxU_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] : smoothingAuxU μ b ν 0 = 1 := by
  simp [smoothingAuxU_def]

section SmoothingAuxUProps

variable {μ ν : Measure ℝ} {b : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma integrable_nonnegLaplace_mul_div (hb : 0 < b) (hμ : μ (Iio 0) = 0)
    (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ nonnegLaplace ν (t * x / b)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((stronglyMeasurable_nonnegLaplace ν).comp_measurable (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (nonnegLaplace_nonneg ν _)]
  simpa using nonnegLaplace_le_univ hν (div_nonneg (mul_nonneg ht hx) hb.le)

/-- For probability measures `μ` and `ν` supported on `[0, ∞)` with `b > 0` and `t ≥ 0`,
`smoothingAuxU μ b ν t` lies in `[0, 1]`. -/
theorem smoothingAuxU_mem_Icc (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) : smoothingAuxU μ b ν t ∈ Icc 0 1 := by
  refine ⟨integral_nonneg fun x ↦ nonnegLaplace_nonneg ν _, ?_⟩
  have hle : (fun x : ℝ ↦ nonnegLaplace ν (t * x / b)) ≤ᵐ[μ] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
    simpa using nonnegLaplace_le_univ hν (div_nonneg (mul_nonneg ht hx) hb.le)
  simpa [smoothingAuxU_def] using
    integral_mono_ae (integrable_nonnegLaplace_mul_div hb hμ hν ht) (integrable_const 1) hle

/-- Antitonicity of `smoothingAuxU μ b ν` on `[0, ∞)`. -/
theorem antitoneOn_smoothingAuxU (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) :
    AntitoneOn (smoothingAuxU μ b ν) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  refine integral_mono_ae (integrable_nonnegLaplace_mul_div hb hμ hν ht₂)
    (integrable_nonnegLaplace_mul_div hb hμ hν ht₁) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
  exact antitoneOn_nonnegLaplace hν (div_nonneg (mul_nonneg ht₁ hx) hb.le)
    (div_nonneg (mul_nonneg ht₂ hx) hb.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hx) hb.le)

/-- Continuity of `smoothingAuxU μ b ν` on `[0, ∞)`. -/
theorem continuousOn_smoothingAuxU (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) :
    ContinuousOn (smoothingAuxU μ b ν) (Ici 0) := by
  have hdom : ContinuousOn (fun t : ℝ ↦ ∫ x, nonnegLaplace ν (t * x / b) ∂μ) (Ici 0) :=
    continuousOn_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ))
      (fun _ _ ↦
        ((stronglyMeasurable_nonnegLaplace ν).comp_measurable (by fun_prop)).aestronglyMeasurable)
      (fun t ht ↦ by
        filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (nonnegLaplace_nonneg ν _)]
        simpa using nonnegLaplace_le_univ hν (div_nonneg (mul_nonneg ht hx) hb.le))
      (integrable_const (1 : ℝ))
      (by
        filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
        exact (continuousOn_nonnegLaplace hν).comp (by fun_prop)
          fun t ht ↦ div_nonneg (mul_nonneg ht hx) hb.le)
  exact hdom.congr fun t _ ↦ smoothingAuxU_def μ b ν t

/-- Limit of `smoothingAuxU μ b ν t` as `t → +∞`, equal to `α * β + 1 - α` where
`α = μ.real ({0}ᶜ)` and `β = ν.real {0}`. -/
theorem tendsto_smoothingAuxU_atTop (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) :
    Tendsto (smoothingAuxU μ b ν) atTop
      (𝓝 (μ.real ({0}ᶜ) * ν.real {0} + 1 - μ.real ({0}ᶜ))) := by
  let gLim : ℝ → ℝ := fun x ↦
    Set.indicator ({0}ᶜ : Set ℝ) (fun _ ↦ ν.real {0}) x +
      Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) x
  have hlim : Tendsto (fun t : ℝ ↦ ∫ x, nonnegLaplace ν (t * x / b) ∂μ) atTop
      (𝓝 (∫ x, gLim x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (Eventually.of_forall fun _ ↦
        ((stronglyMeasurable_nonnegLaplace ν).comp_measurable (by fun_prop)).aestronglyMeasurable)
      ?_ (integrable_const (1 : ℝ)) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (nonnegLaplace_nonneg ν _)]
      simpa using nonnegLaplace_le_univ hν (div_nonneg (mul_nonneg ht hx) hb.le)
    · filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      rcases hx.eq_or_lt with rfl | hx_pos
      · simp [gLim]
      · have hne : x ≠ 0 := hx_pos.ne'
        simp only [gLim, Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hne),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), add_zero]
        have hlin : Tendsto (fun t : ℝ ↦ t * (x / b)) atTop atTop :=
          tendsto_id.atTop_mul_const (div_pos hx_pos hb)
        exact (tendsto_nonnegLaplace_atTop hν).comp
          (hlin.congr fun t ↦ (mul_div_assoc t x b).symm)
  have hint_g : ∫ x, gLim x ∂μ = μ.real ({0}ᶜ) * ν.real {0} + 1 - μ.real ({0}ᶜ) := by
    have hi1 : Integrable (Set.indicator ({0}ᶜ : Set ℝ) (fun _ : ℝ ↦ ν.real {0})) μ :=
      (integrable_const _).indicator (measurableSet_singleton (0 : ℝ)).compl
    have hi2 : Integrable (Set.indicator ({0} : Set ℝ) (fun _ : ℝ ↦ (1 : ℝ))) μ :=
      (integrable_const _).indicator (measurableSet_singleton (0 : ℝ))
    have hcompl : μ.real ({0}ᶜ : Set ℝ) = 1 - μ.real ({0} : Set ℝ) := by
      simpa using probReal_compl_eq_one_sub (μ := μ) (measurableSet_singleton (0 : ℝ))
    rw [integral_add hi1 hi2,
      integral_indicator_const _ (measurableSet_singleton (0 : ℝ)).compl,
      integral_indicator_const _ (measurableSet_singleton (0 : ℝ)), smul_eq_mul, smul_eq_mul,
      mul_one, hcompl]
    ring
  rw [hint_g] at hlim
  exact hlim.congr fun t ↦ (smoothingAuxU_def μ b ν t).symm

/-- Right derivative `u'(0) = -1 / b` on `[0, ∞)` of `smoothingAuxU μ b ν` when `μ` and `ν` are
probability measures on `[0, ∞)` of unit mean and `b > 0`. -/
theorem hasDerivWithinAt_smoothingAuxU_zero (hb : 0 < b) (hμ : μ (Iio 0) = 0)
    (hν : ν (Iio 0) = 0) (hμ_int : Integrable id μ) (hμ_mean : ∫ x, x ∂μ = 1)
    (hν_int : Integrable id ν) (hν_mean : ∫ y, y ∂ν = 1) :
    HasDerivWithinAt (smoothingAuxU μ b ν) (-1 / b) (Ici 0) 0 := by
  rw [hasDerivWithinAt_Ioi_iff_Ici.symm, hasDerivWithinAt_iff_tendsto_slope,
    Set.sdiff_singleton_eq_self self_notMem_Ioi]
  have hlap_lip : ∀ s ≥ 0, |nonnegLaplace ν s - 1| ≤ s := fun s hs ↦ by
    have hsub : nonnegLaplace ν s - 1 = ∫ y, (Real.exp (-(s * y)) - 1) ∂ν := by
      simpa [nonnegLaplace_def] using
        (integral_sub (integrable_exp_neg_mul_of_Iio_zero hν hs) (integrable_const (1 : ℝ))).symm
    rw [hsub, ← Real.norm_eq_abs]
    have hnorm : ∀ᵐ y ∂ν, ‖Real.exp (-(s * y)) - 1‖ ≤ s * y := by
      filter_upwards [ae_nonneg_of_Iio_zero hν] with y hy
      have h1 : 1 - s * y ≤ Real.exp (-(s * y)) := by linarith [Real.add_one_le_exp (-(s * y))]
      have h2 : Real.exp (-(s * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hy))
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
    calc
      ‖∫ y, (Real.exp (-(s * y)) - 1) ∂ν‖
          ≤ ∫ y, s * y ∂ν := norm_integral_le_of_norm_le (hν_int.const_mul s) hnorm
      _ = s * ∫ y, y ∂ν := integral_const_mul s _
      _ = s := by rw [hν_mean, mul_one]
  have hsl : Tendsto (fun t : ℝ ↦ ∫ x, (nonnegLaplace ν (t * x / b) - 1) / t ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, -(x / b) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖x‖ / b)
      (Eventually.of_forall fun t ↦ by
        have hm1 : Measurable fun x : ℝ ↦ t * x / b := by fun_prop
        have hm2 : Measurable fun y : ℝ ↦ (y - 1) / t := by fun_prop
        exact (hm2.comp ((stronglyMeasurable_nonnegLaplace ν).measurable.comp
          hm1)).aestronglyMeasurable)
      ?_ (hμ_int.norm.div_const b) ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos ht, abs_of_nonneg hx,
        div_le_iff₀ ht]
      calc
        |nonnegLaplace ν (t * x / b) - 1| ≤ t * x / b :=
          hlap_lip (t * x / b) (div_nonneg (mul_nonneg ht.le hx) hb.le)
        _ = x / b * t := by ring
    · filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      rcases hx.eq_or_lt with rfl | hx_pos
      · simp
      · have hd0 : HasDerivWithinAt (nonnegLaplace ν) (-1) (Ioi 0) (0 * (x / b)) := by
          simpa using hasDerivWithinAt_Ioi_iff_Ici.mpr
            (hasDerivWithinAt_nonnegLaplace_zero hν hν_int hν_mean)
        have hlin : HasDerivWithinAt (fun t : ℝ ↦ t * (x / b)) (1 * (x / b)) (Ioi 0) 0 :=
          (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.mul_const (x / b)
        have hmaps : MapsTo (fun t : ℝ ↦ t * (x / b)) (Ioi 0) (Ioi 0) :=
          fun t ht ↦ mul_pos ht (div_pos hx_pos hb)
        have hcomp : HasDerivWithinAt (fun t : ℝ ↦ nonnegLaplace ν (t * x / b))
            ((-1) * (1 * (x / b))) (Ioi 0) 0 :=
          (hd0.comp (0 : ℝ) hlin hmaps).congr
            (fun t _ ↦ by simp only [Function.comp_apply, mul_div_assoc])
            (by simp only [Function.comp_apply, zero_mul, zero_div])
        have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hcomp
        rw [Set.sdiff_singleton_eq_self self_notMem_Ioi] at hslope
        have hval : (-1 : ℝ) * (1 * (x / b)) = -(x / b) := by ring
        rw [hval] at hslope
        exact hslope.congr fun t ↦ by simp [slope_def_field]
  have hint_lim : ∫ x, -(x / b) ∂μ = -1 / b := by
    rw [integral_neg, integral_div, hμ_mean, neg_div]
  rw [hint_lim] at hsl
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hsub := integral_sub (integrable_nonnegLaplace_mul_div hb hμ hν ht.le) (integrable_const 1)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hsub
  rw [slope_def_field, sub_zero, smoothingAuxU_zero, smoothingAuxU_def, integral_div, hsub]

/-- Right derivative value `derivWithin (smoothingAuxU μ b ν) (Ici 0) 0 = -1 / b`. -/
theorem derivWithin_smoothingAuxU_zero (hb : 0 < b) (hμ : μ (Iio 0) = 0)
    (hν : ν (Iio 0) = 0) (hμ_int : Integrable id μ) (hμ_mean : ∫ x, x ∂μ = 1)
    (hν_int : Integrable id ν) (hν_mean : ∫ y, y ∂ν = 1) :
    derivWithin (smoothingAuxU μ b ν) (Ici 0) 0 = -1 / b :=
  (hasDerivWithinAt_smoothingAuxU_zero hb hμ hν hμ_int hμ_mean hν_int hν_mean).derivWithin
    (uniqueDiffWithinAt_Ici 0)

end SmoothingAuxUProps

/-! ### Distributional bridge and conditional/unconditional Laplace equations -/

private lemma integral_prod_range_infinitePi {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (n : ℕ) (ϕ : ℕ → ℝ → ℝ) (hϕ : ∀ j, Measurable (ϕ j)) :
    (∫ z : ℕ → ℝ, (∏ j ∈ Finset.range n, ϕ j (z j)) ∂(Measure.infinitePi fun _ : ℕ ↦ ρ)) =
      ∏ j ∈ Finset.range n, ∫ x, ϕ j x ∂ρ := by
  let s := Finset.range n
  let Q := Measure.infinitePi fun _ : ℕ ↦ ρ
  let F : s → (ℕ → ℝ) → ℝ := fun j z ↦ ϕ j (z j)
  have hF_indep : iIndepFun F Q :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ρ)).precomp
      (Subtype.val_injective (p := (· ∈ s)))).comp (fun j : s ↦ ϕ j) fun j ↦ hϕ j
  simp_rw [show Finset.range n = s from rfl,
    fun z : ℕ → ℝ ↦ (s.prod_coe_sort fun j ↦ ϕ j (z j)).symm]
  rw [hF_indep.integral_fun_prod_eq_prod_integral
    fun j ↦ ((hϕ j).comp (measurable_pi_apply _)).aestronglyMeasurable]
  have hmarg : ∀ j : ℕ, ∫ z : ℕ → ℝ, ϕ j (z j) ∂Q = ∫ x, ϕ j x ∂ρ := fun j ↦ by
    have hlaw : HasLaw (fun z : ℕ → ℝ ↦ z j) ρ Q :=
      ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) j⟩
    simpa only [Function.comp_def] using hlaw.integral_comp (hϕ j).aestronglyMeasurable
  simpa only [F, hmarg] using (s.prod_coe_sort fun j ↦ ∫ x, ϕ j x ∂ρ)

private lemma integral_exp_smoothingSum_infinitePi_right {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (b t : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    (∫ y : ℕ → ℝ, Real.exp (-(t * (b⁻¹ * ∑ j ∈ Finset.range n, w j * y j)))
      ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) =
      ∏ j ∈ Finset.range n, nonnegLaplace ν (t * w j / b) := by
  have hrew : ∀ y : ℕ → ℝ, Real.exp (-(t * (b⁻¹ * ∑ j ∈ Finset.range n, w j * y j))) =
      ∏ j ∈ Finset.range n, Real.exp (-((t * w j / b) * y j)) := fun y ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
  simp_rw [hrew]
  simpa only [nonnegLaplace_def] using
    integral_prod_range_infinitePi (ρ := ν) n (fun j u ↦ Real.exp (-((t * w j / b) * u)))
      fun _ ↦ by fun_prop

private lemma integral_prod_nonnegLaplace_infinitePi_left {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (b t : ℝ) (n : ℕ) :
    (∫ w : ℕ → ℝ, (∏ j ∈ Finset.range n, nonnegLaplace ν (t * w j / b))
      ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) = smoothingAuxU μ b ν t ^ n := by
  simpa only [smoothingAuxU_def, Finset.prod_const, Finset.card_range] using
    integral_prod_range_infinitePi (ρ := μ) n (fun _ u ↦ nonnegLaplace ν (t * u / b))
      fun _ ↦ (stronglyMeasurable_nonnegLaplace ν).measurable.comp (by fun_prop)

private lemma integrable_exp_smoothingSum_prod_infinitePi {μ ν : Measure ℝ} {b : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Integrable
      (fun wy : (ℕ → ℝ) × (ℕ → ℝ) ↦
        Real.exp (-(t * (b⁻¹ * ∑ j ∈ Finset.range n, wy.1 j * wy.2 j))))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_nonneg_prod_infinitePi hμ hν] with wy hwy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht (mul_nonneg (inv_nonneg.mpr hb.le)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hwy.1 j) (hwy.2 j))))

private lemma integral_exp_smoothingSum_prod_infinitePi {μ ν : Measure ℝ} {b : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫ wy : (ℕ → ℝ) × (ℕ → ℝ),
      Real.exp (-(t * (b⁻¹ * ∑ j ∈ Finset.range n, wy.1 j * wy.2 j)))
      ∂((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))) =
      smoothingAuxU μ b ν t ^ n := by
  rw [integral_prod _ (integrable_exp_smoothingSum_prod_infinitePi hb hμ hν ht n)]
  simp_rw [integral_exp_smoothingSum_infinitePi_right]
  exact integral_prod_nonnegLaplace_infinitePi_left b t n

private lemma map_prodAssoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    (μ₁.prod (μ₂.prod μ₃)).map (fun p : α × β × γ ↦ ((p.1, p.2.1), p.2.2)) =
      (μ₁.prod μ₂).prod μ₃ := by
  symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
  have hm : Measurable (fun p : α × β × γ ↦ ((p.1, p.2.1), p.2.2)) := by fun_prop
  rw [Measure.map_apply hm (hA.prod hB), Measure.prod_apply (hm (hA.prod hB))]
  have hslice : ∀ a : α,
      (μ₂.prod μ₃) (Prod.mk a ⁻¹' ((fun p : α × β × γ ↦ ((p.1, p.2.1), p.2.2)) ⁻¹' (A ×ˢ B))) =
        μ₂ (Prod.mk a ⁻¹' A) * μ₃ B := fun a ↦ by
    have hset : Prod.mk a ⁻¹' ((fun p : α × β × γ ↦ ((p.1, p.2.1), p.2.2)) ⁻¹' (A ×ˢ B)) =
        (Prod.mk a ⁻¹' A) ×ˢ B := by ext bc; simp
    rw [hset, Measure.prod_prod]
  simp_rw [hslice]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hA), Measure.prod_apply hA]

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Measure ℕ} {μ ν : Measure ℝ}

private lemma hasLaw_smoothingTriple {N : Ω → ℕ} {W Y' : ℕ → Ω → ℝ}
    (hN : HasLaw N κ P) (hW : ∀ j, HasLaw (W j) μ P) (hY' : ∀ j, HasLaw (Y' j) ν P)
    (hW_indep : iIndepFun W P) (hY'_indep : iIndepFun Y' P)
    (hWY' : IndepFun (fun ω j ↦ W j ω) (fun ω j ↦ Y' j ω) P)
    (hN_WY' : IndepFun N (fun ω ↦ (fun j ↦ W j ω, fun j ↦ Y' j ω)) P) :
    HasLaw (fun ω ↦ (N ω, (fun j ↦ W j ω, fun j ↦ Y' j ω)))
      (κ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))) P := by
  have hW_seq : HasLaw (fun ω j ↦ W j ω) (Measure.infinitePi fun _ : ℕ ↦ μ) P :=
    hW_indep.hasLaw_infinitePi hW (aemeasurable_pi_iff.2 fun j ↦ (hW j).aemeasurable)
  have hY'_seq : HasLaw (fun ω j ↦ Y' j ω) (Measure.infinitePi fun _ : ℕ ↦ ν) P :=
    hY'_indep.hasLaw_infinitePi hY' (aemeasurable_pi_iff.2 fun j ↦ (hY' j).aemeasurable)
  exact hN_WY'.hasLaw_prod hN (hWY'.hasLaw_prod hW_seq hY'_seq)

/-- Distributional bridge: if `N`, `(W_j)`, and `(Y'_j)` satisfy the independence and marginal-law
assumptions of the smoothing equation, then `b⁻¹ * ∑_{0 ≤ j < N} W_j * Y'_j` has law
`smoothingTransform κ μ b ν`. -/
theorem hasLaw_smoothingSum (b : ℝ) {N : Ω → ℕ} {W Y' : ℕ → Ω → ℝ}
    (hN : HasLaw N κ P) (hW : ∀ j, HasLaw (W j) μ P) (hY' : ∀ j, HasLaw (Y' j) ν P)
    (hW_indep : iIndepFun W P) (hY'_indep : iIndepFun Y' P)
    (hWY' : IndepFun (fun ω j ↦ W j ω) (fun ω j ↦ Y' j ω) P)
    (hN_WY' : IndepFun N (fun ω ↦ (fun j ↦ W j ω, fun j ↦ Y' j ω)) P) :
    HasLaw (fun ω ↦ b⁻¹ * ∑ j ∈ Finset.range (N ω), W j ω * Y' j ω)
      (smoothingTransform κ μ b ν) P :=
  (hasLaw_map (measurable_smoothingSumEval b).aemeasurable).fun_comp
    (hasLaw_smoothingTriple hN hW hY' hW_indep hY'_indep hWY' hN_WY')

/-- A random variable `Y` with law `ν` satisfies the distributional smoothing equation
`Y =ᵈ b⁻¹ * ∑_{0 ≤ j < N} W_j * Y'_j` if and only if `ν` is a fixed point of
`smoothingTransform κ μ b`. -/
theorem identDistrib_smoothingSum_iff (b : ℝ) {Y : Ω → ℝ} {N : Ω → ℕ} {W Y' : ℕ → Ω → ℝ}
    (hY : HasLaw Y ν P) (hN : HasLaw N κ P)
    (hW : ∀ j, HasLaw (W j) μ P) (hY' : ∀ j, HasLaw (Y' j) ν P)
    (hW_indep : iIndepFun W P) (hY'_indep : iIndepFun Y' P)
    (hWY' : IndepFun (fun ω j ↦ W j ω) (fun ω j ↦ Y' j ω) P)
    (hN_WY' : IndepFun N (fun ω ↦ (fun j ↦ W j ω, fun j ↦ Y' j ω)) P) :
    IdentDistrib Y (fun ω ↦ b⁻¹ * ∑ j ∈ Finset.range (N ω), W j ω * Y' j ω) P P ↔
      smoothingTransform κ μ b ν = ν := by
  have hSum := hasLaw_smoothingSum b hN hW hY' hW_indep hY'_indep hWY' hN_WY'
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hY.aemeasurable, hSum.aemeasurable, ?_⟩⟩
  · rw [← hSum.map_eq, ← h.map_eq, hY.map_eq]
  · rw [hY.map_eq, hSum.map_eq, h]

private lemma condExp_comp_prodMk_ae_eq_of_hasLaw_indep {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {ρ : Measure β}
    (hX_meas : Measurable X) (hY_law : HasLaw Y ρ P) (hXY_indep : X ⟂ᵢ[P] Y)
    {f : α × β → ℝ} (hf_meas : Measurable f) (hint : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    P[fun ω ↦ f (X ω, Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ ∫ y, f (X ω, y) ∂ρ := by
  let Y₀ : Ω → β := hY_law.aemeasurable.mk Y
  have hY₀_ae : Y =ᵐ[P] Y₀ := hY_law.aemeasurable.ae_eq_mk
  have hY₀_map : P.map Y₀ = ρ := (hY_law.congr hY₀_ae.symm).map_eq
  have hXY₀_indep : Y₀ ⟂ᵢ[P] X := (hXY_indep.congr Filter.EventuallyEq.rfl hY₀_ae).symm
  have hfg_ae : (fun ω ↦ f (X ω, Y ω)) =ᵐ[P] (fun ω ↦ f (X ω, Y₀ ω)) := by
    filter_upwards [hY₀_ae] with ω hω; simp [hω]
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := MeasurableSpace.comap X inferInstance) hX_meas.comap_le (Measurable.of_comap_le le_rfl)
    hY_law.aemeasurable.measurable_mk hXY₀_indep hf_meas.stronglyMeasurable (hint.congr hfg_ae)
  refine (condExp_congr_ae hfg_ae).trans (hce.trans ?_)
  filter_upwards with ω; rw [hY₀_map]

/-- Conditional Laplace formula given `(N, W)`: conditioning
`exp (-t * b⁻¹ * ∑_{0 ≤ j < N} W_j * Y'_j)` on the σ-algebra generated by `(N, W)` yields
`∏_{0 ≤ j < N} g(t * W_j / b)` almost surely. -/
theorem condExp_exp_smoothingSum_given_count_weights {b : ℝ} {N : Ω → ℕ} {W Y' : ℕ → Ω → ℝ}
    (hN_meas : Measurable N) (hW_meas : ∀ j, Measurable (W j))
    (hN : HasLaw N κ P) (hW : ∀ j, HasLaw (W j) μ P) (hY' : ∀ j, HasLaw (Y' j) ν P)
    (hW_indep : iIndepFun W P) (hY'_indep : iIndepFun Y' P)
    (hWY' : IndepFun (fun ω j ↦ W j ω) (fun ω j ↦ Y' j ω) P)
    (hN_WY' : IndepFun N (fun ω ↦ (fun j ↦ W j ω, fun j ↦ Y' j ω)) P)
    (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    P[fun ω ↦ Real.exp (-(t * (b⁻¹ * ∑ j ∈ Finset.range (N ω), W j ω * Y' j ω))) |
        MeasurableSpace.comap (fun ω ↦ (N ω, fun j ↦ W j ω)) inferInstance] =ᵐ[P]
      fun ω ↦ ∏ j ∈ Finset.range (N ω), nonnegLaplace ν (t * W j ω / b) := by
  have := hN.isProbabilityMeasure_iff.mp inferInstance
  have := (hW 0).isProbabilityMeasure_iff.mp inferInstance
  have := (hY' 0).isProbabilityMeasure_iff.mp inferInstance
  let X : Ω → ℕ × (ℕ → ℝ) := fun ω ↦ (N ω, fun j ↦ W j ω)
  let Z : Ω → ℕ → ℝ := fun ω j ↦ Y' j ω
  have hZ_law : HasLaw Z (Measure.infinitePi fun _ : ℕ ↦ ν) P :=
    hY'_indep.hasLaw_infinitePi hY' (aemeasurable_pi_iff.2 fun j ↦ (hY' j).aemeasurable)
  have hassoc : Measurable (fun p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) ↦ ((p.1, p.2.1), p.2.2)) := by fun_prop
  have hXZ_law : HasLaw (fun ω ↦ (X ω, Z ω))
      ((κ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) P :=
    MeasurePreserving.fun_comp_hasLaw ⟨hassoc, map_prodAssoc_symm _ _ _⟩
      (hasLaw_smoothingTriple hN hW hY' hW_indep hY'_indep hWY' hN_WY')
  have hX_law : HasLaw X (κ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) P :=
    MeasurePreserving.fun_comp_hasLaw ⟨measurable_fst, Measure.fst_prod⟩ hXZ_law
  let f : (ℕ × (ℕ → ℝ)) × (ℕ → ℝ) → ℝ := fun p ↦
    Real.exp (-(t * (b⁻¹ * ∑ j ∈ Finset.range p.1.1, p.1.2 j * p.2 j)))
  have hf_meas : Measurable f :=
    (Real.continuous_exp.measurable.comp ((measurable_const_mul t).neg)).comp
      ((measurable_smoothingSumEval b).comp
        (by fun_prop : Measurable fun p : (ℕ × (ℕ → ℝ)) × (ℕ → ℝ) ↦ (p.1.1, p.1.2, p.2)))
  have hce := condExp_comp_prodMk_ae_eq_of_hasLaw_indep
    (hN_meas.prodMk (measurable_pi_iff.2 hW_meas)) hZ_law
    ((indepFun_iff_hasLaw_prodMk_prod hX_law hZ_law).mpr hXZ_law) hf_meas
    ((hasLaw_smoothingSum b hN hW hY' hW_indep hY'_indep hWY' hN_WY').integrable_fun_comp
      (integrable_exp_neg_mul_of_Iio_zero (smoothingTransform_Iio_zero hb hμ hν) ht))
  exact hce.trans (Eventually.of_forall fun ω ↦
    integral_exp_smoothingSum_infinitePi_right b t (N ω) (fun j ↦ W j ω))

/-- Conditional Laplace formula given `N`: conditioning
`exp (-t * b⁻¹ * ∑_{0 ≤ j < N} W_j * Y'_j)` on the σ-algebra generated by `N` yields
`u(t)^N` almost surely. -/
theorem condExp_exp_smoothingSum_given_count {b : ℝ} {N : Ω → ℕ} {W Y' : ℕ → Ω → ℝ}
    (hN_meas : Measurable N)
    (hN : HasLaw N κ P) (hW : ∀ j, HasLaw (W j) μ P) (hY' : ∀ j, HasLaw (Y' j) ν P)
    (hW_indep : iIndepFun W P) (hY'_indep : iIndepFun Y' P)
    (hWY' : IndepFun (fun ω j ↦ W j ω) (fun ω j ↦ Y' j ω) P)
    (hN_WY' : IndepFun N (fun ω ↦ (fun j ↦ W j ω, fun j ↦ Y' j ω)) P)
    (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    P[fun ω ↦ Real.exp (-(t * (b⁻¹ * ∑ j ∈ Finset.range (N ω), W j ω * Y' j ω))) |
        MeasurableSpace.comap N inferInstance] =ᵐ[P]
      fun ω ↦ smoothingAuxU μ b ν t ^ N ω := by
  have := hN.isProbabilityMeasure_iff.mp inferInstance
  have := (hW 0).isProbabilityMeasure_iff.mp inferInstance
  have := (hY' 0).isProbabilityMeasure_iff.mp inferInstance
  have hYZ_law : HasLaw (fun ω ↦ (fun j ↦ W j ω, fun j ↦ Y' j ω))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) P :=
    MeasurePreserving.fun_comp_hasLaw ⟨measurable_snd, Measure.snd_prod⟩
      (hasLaw_smoothingTriple hN hW hY' hW_indep hY'_indep hWY' hN_WY')
  let f : ℕ × ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun p ↦
    Real.exp (-(t * (b⁻¹ * ∑ j ∈ Finset.range p.1, p.2.1 j * p.2.2 j)))
  have hf_meas : Measurable f :=
    (Real.continuous_exp.measurable.comp ((measurable_const_mul t).neg)).comp
      (measurable_smoothingSumEval b)
  have hce := condExp_comp_prodMk_ae_eq_of_hasLaw_indep hN_meas hYZ_law hN_WY' hf_meas
    ((hasLaw_smoothingSum b hN hW hY' hW_indep hY'_indep hWY' hN_WY').integrable_fun_comp
      (integrable_exp_neg_mul_of_Iio_zero (smoothingTransform_Iio_zero hb hμ hν) ht))
  exact hce.trans (Eventually.of_forall fun ω ↦
    integral_exp_smoothingSum_prod_infinitePi hb hμ hν ht (N ω))

end RandomVariables

/-- Unconditional Laplace equation for the smoothing transformation: for `t ≥ 0`,
`nonnegLaplace (smoothingTransform κ μ b ν) t = φ(u(t))`. -/
theorem nonnegLaplace_smoothingTransform {κ : Measure ℕ} {μ ν : Measure ℝ} {b : ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    nonnegLaplace (smoothingTransform κ μ b ν) t =
      TauCeti.Probability.pgf id κ (smoothingAuxU μ b ν t) := by
  have hint_map : Integrable (fun x : ℝ ↦ Real.exp (-(t * x))) (smoothingTransform κ μ b ν) :=
    integrable_exp_neg_mul_of_Iio_zero (smoothingTransform_Iio_zero hb hμ hν) ht
  have hint_prod : Integrable
      (fun p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) ↦
        Real.exp (-(t * (b⁻¹ * ∑ j ∈ Finset.range p.1, p.2.1 j * p.2.2 j))))
      (κ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))) := by
    rwa [smoothingTransform_def, integrable_map_measure (by fun_prop)
      (measurable_smoothingSumEval b).aemeasurable] at hint_map
  rw [nonnegLaplace_def, smoothingTransform_def,
    integral_map (measurable_smoothingSumEval b).aemeasurable (by fun_prop),
    integral_prod _ hint_prod]
  simp_rw [integral_exp_smoothingSum_prod_infinitePi hb hμ hν ht]
  simp [TauCeti.Probability.pgf_def]

/-- Laplace characterization of fixed points of the smoothing transformation on `[0, ∞)`:
`smoothingTransform κ μ b ν = ν` holds if and only if `g(t) = φ(u(t))` for all `t ≥ 0`. -/
theorem smoothingTransform_eq_self_iff_nonnegLaplace {κ : Measure ℕ} {μ ν : Measure ℝ} {b : ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) :
    smoothingTransform κ μ b ν = ν ↔
      ∀ t ≥ 0, nonnegLaplace ν t = TauCeti.Probability.pgf id κ (smoothingAuxU μ b ν t) := by
  refine ⟨fun hfix t ht ↦ ?_, fun heq ↦ ?_⟩
  · rw [← nonnegLaplace_smoothingTransform hb hμ hν ht, hfix]
  · refine eq_of_nonnegLaplace_eq (smoothingTransform_Iio_zero hb hμ hν) hν fun t ht ↦ ?_
    rw [nonnegLaplace_smoothingTransform hb hμ hν ht, heq t ht]

end SmoothingTransform

/-! ### Zero-atom fixed point, convexity dichotomy, and second-moment bounds -/

section ZeroAtomAndMoments

private lemma affine_mem_Icc_zero_one {α β : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) :
    α * β + 1 - α ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hα.1, hα.2, hβ.1, hβ.2], by nlinarith [hα.1, hα.2, hβ.1, hβ.2]⟩

section FixedPointZeroAtom

variable {κ : Measure ℕ} {μ ν : Measure ℝ} {b : ℝ}
  [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Zero-atom fixed-point equation: if `ν` is a fixed point of `smoothingTransform κ μ b` supported
on `[0, ∞)`, then `β = φ(α * β + 1 - α)` where `α = μ.real ({0}ᶜ)` and `β = ν.real {0}`. -/
theorem measureReal_zero_eq_pgf_of_smoothingTransform_eq (hb : 0 < b) (hμ : μ (Iio 0) = 0)
    (hν : ν (Iio 0) = 0) (hfix : smoothingTransform κ μ b ν = ν) :
    ν.real {0} =
      TauCeti.Probability.pgf id κ (μ.real ({0}ᶜ) * ν.real {0} + 1 - μ.real ({0}ᶜ)) := by
  set α := μ.real ({0}ᶜ : Set ℝ); set β := ν.real ({0} : Set ℝ)
  have hL : α * β + 1 - α ∈ Icc (0 : ℝ) 1 :=
    affine_mem_Icc_zero_one ⟨measureReal_nonneg, measureReal_le_one⟩
      ⟨measureReal_nonneg, measureReal_le_one⟩
  have hpgf_cont : ContinuousWithinAt (TauCeti.Probability.pgf id κ) (Icc (-1) 1)
      (α * β + 1 - α) := continuousOn_pgf_Icc κ _ ⟨by linarith [hL.1], hL.2⟩
  have hu_within : Tendsto (smoothingAuxU μ b ν) atTop (𝓝[Icc (-1) 1] (α * β + 1 - α)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_smoothingAuxU_atTop hb hμ hν) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hm := smoothingAuxU_mem_Icc hb hμ hν ht
    exact ⟨by linarith [hm.1], hm.2⟩
  have hlhs : Tendsto (fun t : ℝ ↦ TauCeti.Probability.pgf id κ (smoothingAuxU μ b ν t)) atTop
      (𝓝 β) :=
    (tendsto_nonnegLaplace_atTop hν).congr' <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (smoothingTransform_eq_self_iff_nonnegLaplace hb hμ hν).mp hfix t ht
  exact tendsto_nhds_unique hlhs (hpgf_cont.tendsto.comp hu_within)

/-- For a fixed point `ν` of `smoothingTransform κ μ b` supported on `[0, ∞)`, the zero-atom mass
`ν.real {0}` lies in `[φ(0), 1]`. -/
theorem measureReal_zero_mem_Icc_pgf_zero_one (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    (hb_κ : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (hfix : smoothingTransform κ μ b ν = ν) :
    ν.real {0} ∈ Icc (TauCeti.Probability.pgf id κ 0) 1 := by
  have hL : μ.real ({0}ᶜ) * ν.real {0} + 1 - μ.real ({0}ᶜ) ∈ Icc (0 : ℝ) 1 :=
    affine_mem_Icc_zero_one ⟨measureReal_nonneg, measureReal_le_one⟩
      ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [measureReal_zero_eq_pgf_of_smoothingTransform_eq hb hμ hν hfix]
  simpa only [pgfOrderIso_apply_coe] using (pgfOrderIso κ hN1 hb_κ ⟨_, hL⟩).2

/-- Inverse-PGF relation `φ⁻¹(β) = α * β + 1 - α` for the zero-atom mass `β = ν.real {0}` of a
fixed point `ν` of `smoothingTransform κ μ b`. -/
theorem pgfOrderIso_symm_measureReal_zero (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    (hb_κ : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (hfix : smoothingTransform κ μ b ν = ν) :
    ((pgfOrderIso κ hN1 hb_κ).symm
      ⟨ν.real {0}, measureReal_zero_mem_Icc_pgf_zero_one hN1 hb_κ hb hμ hν hfix⟩ : ℝ) =
      μ.real ({0}ᶜ) * ν.real {0} + 1 - μ.real ({0}ᶜ) := by
  have hL : μ.real ({0}ᶜ) * ν.real {0} + 1 - μ.real ({0}ᶜ) ∈ Icc (0 : ℝ) 1 :=
    affine_mem_Icc_zero_one ⟨measureReal_nonneg, measureReal_le_one⟩
      ⟨measureReal_nonneg, measureReal_le_one⟩
  have happ : pgfOrderIso κ hN1 hb_κ ⟨_, hL⟩ =
      ⟨ν.real {0}, measureReal_zero_mem_Icc_pgf_zero_one hN1 hb_κ hb hμ hν hfix⟩ :=
    Subtype.ext <| (pgfOrderIso_apply_coe κ hN1 hb_κ ⟨_, hL⟩).trans
      (measureReal_zero_eq_pgf_of_smoothingTransform_eq hb hμ hν hfix).symm
  simpa only [← happ] using
    congrArg Subtype.val ((pgfOrderIso κ hN1 hb_κ).symm_apply_apply ⟨_, hL⟩)

end FixedPointZeroAtom

/-- A probability measure on `ℝ` with unit mean has atom mass strictly less than `1` at `0`. -/
theorem measureReal_zero_lt_one_of_integral_eq_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ y, y ∂ν = 1) : ν.real {0} < 1 := by
  refine lt_of_le_of_ne measureReal_le_one fun h1 ↦ ?_
  have hcompl_real : ν.real ({0}ᶜ : Set ℝ) = 0 := by
    linarith [probReal_compl_eq_one_sub (μ := ν) (measurableSet_singleton (0 : ℝ))]
  have hcompl : ν ({0}ᶜ : Set ℝ) = 0 :=
    (measureReal_eq_zero_iff (h := measure_ne_top ν _)).mp hcompl_real
  have hae : (fun y : ℝ ↦ y) =ᵐ[ν] fun _ : ℝ ↦ (0 : ℝ) := by
    rw [EventuallyEq, ae_iff]; simpa [Set.compl_def] using hcompl
  have hzero : ∫ y, y ∂ν = 0 := by rw [integral_congr_ae hae]; simp
  linarith

/-- The canonical fixed point in `[0, 1)` of `t ↦ φ(α * t + 1 - α)` when one exists, and `0`
otherwise. -/
def smoothingZeroAtom (κ : Measure ℕ) (α : ℝ) : ℝ := by
  classical
  exact if h : ∃ t ∈ Ico (0 : ℝ) 1, TauCeti.Probability.pgf id κ (α * t + 1 - α) = t
    then h.choose else 0

section Dichotomy

variable {κ : Measure ℕ} [IsProbabilityMeasure κ]

private lemma strictConvexOn_pgf_affine_sub (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    (hb : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    StrictConvexOn ℝ (Icc 0 1)
      (fun t : ℝ ↦ TauCeti.Probability.pgf id κ (α * t + 1 - α) - t) := by
  have hsc := strictConvexOn_pgf_Icc hN1 hb
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy p q hp hq hpq ↦ ?_⟩
  have huv : α * x + 1 - α ≠ α * y + 1 - α := fun h ↦ hxy (by nlinarith)
  have hcomb : α * (p * x + q * y) + 1 - α =
      p * (α * x + 1 - α) + q * (α * y + 1 - α) := by linear_combination -(1 - α) * hpq
  have hineq := hsc.2 (affine_mem_Icc_zero_one ⟨hα_pos.le, hα_le⟩ hx)
    (affine_mem_Icc_zero_one ⟨hα_pos.le, hα_le⟩ hy) huv hp hq hpq
  simp only [smul_eq_mul] at hineq ⊢
  rw [← hcomb] at hineq; linarith

private lemma hasDerivWithinAt_pgf_affine_sub_one (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) :
    HasDerivWithinAt (fun t : ℝ ↦ TauCeti.Probability.pgf id κ (α * t + 1 - α) - t)
      (α * (∫ n : ℕ, (n : ℝ) ∂κ) - 1) (Iio 1) 1 := by
  have haff : HasDerivWithinAt (fun t : ℝ ↦ α * t + 1 - α) α (Iio 1) 1 := by
    have hd : HasDerivAt (fun t : ℝ ↦ α * t + 1 - α) (α * 1 + 0 - 0) 1 :=
      (((hasDerivAt_id (1 : ℝ)).const_mul α).add (hasDerivAt_const 1 1)).sub (hasDerivAt_const 1 α)
    simpa using hd.hasDerivWithinAt (s := Iio 1)
  have hmaps : MapsTo (fun t : ℝ ↦ α * t + 1 - α) (Iio 1) (Iic 1) :=
    fun t (ht : t < 1) ↦ show α * t + 1 - α ≤ 1 by nlinarith
  have h1 : α * 1 + 1 - α = 1 := by ring
  have hcomp := HasDerivWithinAt.comp 1
    (by simpa only [h1] using hasDerivWithinAt_pgf_Iic_one hN1) haff hmaps
  have hsub := hcomp.sub (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt
  rw [mul_comm (∫ n : ℕ, (n : ℝ) ∂κ) α] at hsub
  exact hsub.congr (fun _ _ ↦ rfl) rfl

private lemma strictConvex_lt_on_Ioo_right {h : ℝ → ℝ} (hsc : StrictConvexOn ℝ (Icc 0 1) h)
    (hh1 : h 1 = 0) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (huv : u < v) (hv1 : v < 1) :
    h v < (1 - v) / (1 - u) * h u := by
  have hθ0 : 0 < (v - u) / (1 - u) := div_pos (sub_pos.mpr huv) (sub_pos.mpr hu.2)
  have hθ1 : 0 < (1 - v) / (1 - u) := div_pos (sub_pos.mpr hv1) (sub_pos.mpr hu.2)
  have hsum : (1 - v) / (1 - u) + (v - u) / (1 - u) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self (sub_ne_zero.mpr hu.2.ne')]
  have hcomb : (1 - v) / (1 - u) * u + (v - u) / (1 - u) * 1 = v := by
    field_simp [sub_ne_zero.mpr hu.2.ne']; ring
  have hstrict := hsc.2 ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu.2.ne hθ1 hθ0 hsum
  simp only [smul_eq_mul] at hstrict
  rw [hcomb, hh1, mul_zero, add_zero] at hstrict; exact hstrict

/-- Convexity dichotomy for the zero-atom equation: for `κ` with finite expectation `b > 1` and
`α ∈ [0, 1]`, the affine-composed generating function `t ↦ φ(α * t + 1 - α)` admits a fixed point
in `[0, 1)` if and only if `α * b > 1`. -/
theorem exists_fixedPoint_pgf_affine_Ico_iff (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    (hb : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∃ t ∈ Ico (0 : ℝ) 1, TauCeti.Probability.pgf id κ (α * t + 1 - α) = t) ↔
      1 < α * ∫ n : ℕ, (n : ℝ) ∂κ := by
  let h : ℝ → ℝ := fun t ↦ TauCeti.Probability.pgf id κ (α * t + 1 - α) - t
  have hh1 : h 1 = 0 := by simp [h]
  refine ⟨fun ⟨t, ht, hfix⟩ ↦ ?_, fun hαb ↦ ?_⟩
  · rcases hα.1.eq_or_lt with rfl | hα_pos
    · simp only [zero_mul, zero_add, sub_zero, TauCeti.Probability.pgf_one, probReal_univ] at hfix
      linarith [ht.2]
    · by_contra hle; push Not at hle
      have hsc : StrictConvexOn ℝ (Icc 0 1) h := strictConvexOn_pgf_affine_sub hN1 hb hα_pos hα.2
      have hht : h t = 0 := sub_eq_zero.mpr hfix
      let m := (t + 1) / 2
      have hm_lt1 : m < 1 := by dsimp [m]; linarith [ht.2]
      have hm_Ico : m ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [m]; linarith [ht.1], hm_lt1⟩
      have hm_neg : h m < 0 := by
        have hmid := strictConvex_lt_on_Ioo_right hsc hh1 ht (by dsimp [m]; linarith [ht.2]) hm_lt1
        rw [hht, mul_zero] at hmid; exact hmid
      have hslope_lim := hasDerivWithinAt_iff_tendsto_slope.mp
        (hasDerivWithinAt_pgf_affine_sub_one hN1 hα.1)
      rw [Set.sdiff_singleton_eq_self self_notMem_Iio] at hslope_lim
      have hsec : ∀ᶠ s in 𝓝[<] (1 : ℝ), -h m / (1 - m) ≤ slope h 1 s := by
        filter_upwards [Ioo_mem_nhdsLT hm_lt1] with s hs
        have hlt := (strictConvex_lt_on_Ioo_right hsc hh1 hm_Ico hs.1 hs.2).le
        have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
        have hslope_eq : slope h 1 s = -h s / (1 - s) := by
          rw [slope_def_field, hh1, sub_zero]
          field_simp [hs1.ne', sub_ne_zero.mpr hs.2.ne]; ring
        rw [hslope_eq, div_le_div_iff₀ (sub_pos.mpr hm_lt1) hs1]
        have hmul := mul_le_mul_of_nonneg_right hlt (sub_pos.mpr hm_lt1).le
        have hcancel : (1 - s) / (1 - m) * h m * (1 - m) = (1 - s) * h m := by
          field_simp [sub_ne_zero.mpr hm_lt1.ne']
        linarith
      have hlim_ge := ge_of_tendsto hslope_lim hsec
      have hpos : 0 < -h m / (1 - m) := div_pos (neg_pos.mpr hm_neg) (sub_pos.mpr hm_lt1)
      linarith
  · have hslope_lim := hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_pgf_affine_sub_one hN1 hα.1)
    rw [Set.sdiff_singleton_eq_self self_notMem_Iio] at hslope_lim
    have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ 0 < slope h 1 s := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
        hslope_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hαb))] with s hs1 hs2
      exact ⟨hs1, hs2⟩
    obtain ⟨s, hs_mem, hs_slope⟩ := hev.exists
    have hhs_neg : h s < 0 := by
      rw [slope_def_field, hh1, sub_zero, div_pos_iff] at hs_slope
      rcases hs_slope with ⟨_, hs1⟩ | ⟨hneg, _⟩
      · linarith [hs_mem.2]
      · exact hneg
    have hh0_nonneg : 0 ≤ h 0 := by
      simpa [h] using pgf_nonneg_of_mem_Icc κ ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hcont : ContinuousOn h (Icc 0 s) := by
      have hmaps : MapsTo (fun t : ℝ ↦ α * t + 1 - α) (Icc 0 s) (Icc (-1) 1) := fun t ht ↦
        ⟨by nlinarith [hα.1, hα.2, ht.1, ht.2, hs_mem.2],
          by nlinarith [hα.1, hα.2, ht.1, ht.2, hs_mem.2]⟩
      exact ((continuousOn_pgf_Icc κ).comp (by fun_prop) hmaps).sub continuousOn_id
    obtain ⟨t, ht_Icc, hht⟩ := intermediate_value_Icc' hs_mem.1.le hcont ⟨hhs_neg.le, hh0_nonneg⟩
    exact ⟨t, ⟨ht_Icc.1, ht_Icc.2.trans_lt hs_mem.2⟩, sub_eq_zero.mp hht⟩

/-- When `α ∈ [0, 1]` and `α * b > 1`, `t ↦ φ(α * t + 1 - α)` has a unique fixed point in
`[0, 1)`. -/
theorem existsUnique_fixedPoint_pgf_affine_Ico (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ) :
    ∃! t, t ∈ Ico (0 : ℝ) 1 ∧ TauCeti.Probability.pgf id κ (α * t + 1 - α) = t := by
  have hb : 1 < ∫ n : ℕ, (n : ℝ) ∂κ := by nlinarith [hα.1, hα.2]
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle
    have hpos : 0 < ∫ n : ℕ, (n : ℝ) ∂κ := by linarith
    nlinarith
  obtain ⟨t₀, ht₀, hfix₀⟩ := (exists_fixedPoint_pgf_affine_Ico_iff hN1 hb hα).mpr hαb
  refine ⟨t₀, ⟨ht₀, hfix₀⟩, fun t ⟨ht, hfix⟩ ↦ ?_⟩
  let h : ℝ → ℝ := fun u ↦ TauCeti.Probability.pgf id κ (α * u + 1 - α) - u
  have hsc : StrictConvexOn ℝ (Icc 0 1) h := strictConvexOn_pgf_affine_sub hN1 hb hα_pos hα.2
  have hh1 : h 1 = 0 := by simp [h]
  have hht : h t = 0 := sub_eq_zero.mpr hfix
  have hht₀ : h t₀ = 0 := sub_eq_zero.mpr hfix₀
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hstrict := strictConvex_lt_on_Ioo_right hsc hh1 ht hlt ht₀.2
    rw [hht, hht₀, mul_zero] at hstrict; linarith
  · rfl
  · have hstrict := strictConvex_lt_on_Ioo_right hsc hh1 ht₀ hgt ht.2
    rw [hht₀, hht, mul_zero] at hstrict; linarith

/-- Under `α ∈ [0, 1]` and `α * b > 1`, `smoothingZeroAtom κ α` belongs to `[0, 1)`. -/
theorem smoothingZeroAtom_mem_Ico (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ) :
    smoothingZeroAtom κ α ∈ Ico (0 : ℝ) 1 := by
  classical
  have hex := (exists_fixedPoint_pgf_affine_Ico_iff hN1 (by nlinarith [hα.1, hα.2]) hα).mpr hαb
  simp only [smoothingZeroAtom, hex, ↓reduceDIte]; exact hex.choose_spec.1

/-- Under `α ∈ [0, 1]` and `α * b > 1`, `smoothingZeroAtom κ α` satisfies the fixed-point equation
`φ(α * β + 1 - α) = β`. -/
theorem pgf_smoothingZeroAtom (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ) :
    TauCeti.Probability.pgf id κ (α * smoothingZeroAtom κ α + 1 - α) = smoothingZeroAtom κ α := by
  classical
  have hex := (exists_fixedPoint_pgf_affine_Ico_iff hN1 (by nlinarith [hα.1, hα.2]) hα).mpr hαb
  simp only [smoothingZeroAtom, hex, ↓reduceDIte]; exact hex.choose_spec.2

/-- Uniqueness characterization of `smoothingZeroAtom κ α` among fixed points in `[0, 1)`. -/
theorem eq_smoothingZeroAtom_of_mem_Ico (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hfix : TauCeti.Probability.pgf id κ (α * t + 1 - α) = t) :
    t = smoothingZeroAtom κ α :=
  (existsUnique_fixedPoint_pgf_affine_Ico hN1 hα hαb).unique ⟨ht, hfix⟩
    ⟨smoothingZeroAtom_mem_Ico hN1 hα hαb, pgf_smoothingZeroAtom hN1 hα hαb⟩

end Dichotomy

/-- Any unit-mean fixed point `ν` of `smoothingTransform κ μ b` supported on `[0, ∞)` has zero-atom
mass `ν.real {0} = smoothingZeroAtom κ (μ.real ({0}ᶜ))` whenever `α * E[N] > 1`. -/
theorem measureReal_zero_eq_smoothingZeroAtom {κ : Measure ℕ} {μ ν : Measure ℝ} {b : ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    (hb : 0 < b) (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (hν_mean : ∫ y, y ∂ν = 1) (hαb : 1 < μ.real ({0}ᶜ) * ∫ n : ℕ, (n : ℝ) ∂κ)
    (hfix : smoothingTransform κ μ b ν = ν) :
    ν.real {0} = smoothingZeroAtom κ (μ.real ({0}ᶜ)) :=
  eq_smoothingZeroAtom_of_mem_Ico hN1 ⟨measureReal_nonneg, measureReal_le_one⟩ hαb
    ⟨measureReal_nonneg, measureReal_zero_lt_one_of_integral_eq_one hν_mean⟩
    (measureReal_zero_eq_pgf_of_smoothingTransform_eq hb hμ hν hfix).symm

private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hW2_int : Integrable (fun x : ℝ ↦ x ^ 2) μ) : Integrable (fun x : ℝ ↦ x) μ := by
  refine (hW2_int.add (integrable_const (1 : ℝ))).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; nlinarith
  · rw [abs_of_neg hx]; nlinarith

private lemma one_le_measureReal_compl_zero_mul_integral_sq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hW2_int : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hW1 : ∫ x, x ∂μ = 1) :
    0 < μ.real ({0}ᶜ) ∧ 1 ≤ μ.real ({0}ᶜ) * ∫ x, x ^ 2 ∂μ := by
  let A : Set ℝ := ({0} : Set ℝ)ᶜ
  have hA : MeasurableSet A := (measurableSet_singleton (0 : ℝ)).compl
  set α := μ.real A
  have hW1_int : Integrable (fun x : ℝ ↦ x) μ := integrable_id_of_integrable_sq hW2_int
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ ?_
    have hnull : μ A = 0 := (measureReal_eq_zero_iff (h := measure_ne_top μ A)).mp h0.symm
    have hae : (fun x : ℝ ↦ x) =ᵐ[μ] fun _ : ℝ ↦ (0 : ℝ) := by
      rw [EventuallyEq, ae_iff]; simpa [A, Set.compl_def] using hnull
    have hzero : ∫ x, x ∂μ = 0 := by rw [integral_congr_ae hae]; simp
    linarith
  have hintA : ∀ (f : ℝ → ℝ), f 0 = 0 → ∫ x in A, f x ∂μ = ∫ x, f x ∂μ := fun f hf0 ↦ by
    rw [← integral_indicator hA]
    congr 1; ext x; by_cases hx : x = 0 <;> simp [A, hx, hf0]
  have hquad_nonneg : 0 ≤ ∫ x in A, (α * x - 1) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad_eq : ∫ x in A, (α * x - 1) ^ 2 ∂μ = α * (α * ∫ x, x ^ 2 ∂μ - 1) := by
    have hrew : (fun x : ℝ ↦ (α * x - 1) ^ 2) =
        fun x : ℝ ↦ (α ^ 2 * x ^ 2 - 2 * α * x) + 1 := by ext x; ring
    have h1 := integral_add ((hW2_int.integrableOn (s := A).const_mul (α ^ 2)).sub
      (hW1_int.integrableOn (s := A).const_mul (2 * α))) (integrableOn_const (C := (1 : ℝ)))
    have h2 := integral_sub (hW2_int.integrableOn (s := A).const_mul (α ^ 2))
      (hW1_int.integrableOn (s := A).const_mul (2 * α))
    simp only [Pi.sub_apply] at h1 h2
    rw [hrew, h1, h2, integral_const_mul, integral_const_mul, hintA _ (by simp),
      hintA _ rfl, hW1, integral_const, measureReal_restrict_apply_univ]
    simp only [smul_eq_mul, mul_one]
    change α ^ 2 * (∫ x, x ^ 2 ∂μ) - 2 * α + α = α * (α * (∫ x, x ^ 2 ∂μ) - 1)
    ring
  rw [hquad_eq] at hquad_nonneg
  exact ⟨hα_pos, by nlinarith⟩

/-- Cauchy–Schwarz / Paley–Zygmund consequence: if `μ` is a probability measure on `ℝ` with
`∫ x, x ∂μ = 1` and `∫ x, x ^ 2 ∂μ < b`, then `1 < μ.real ({0}ᶜ) * b`. -/
theorem one_lt_measureReal_compl_zero_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hW2_int : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hW1 : ∫ x, x ∂μ = 1)
    {b : ℝ} (hW2 : ∫ x, x ^ 2 ∂μ < b) : 1 < μ.real ({0}ᶜ) * b := by
  obtain ⟨hα_pos, hcs⟩ := one_le_measureReal_compl_zero_mul_integral_sq hW2_int hW1
  nlinarith

/-- Any finite measure on `ℝ` with a finite second moment integrates `x ↦ x * Real.log x`. -/
theorem integrable_mul_log_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hW2_int : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    Integrable (fun x : ℝ ↦ x * Real.log x) μ := by
  refine (hW2_int.add (integrable_const (2 : ℝ))).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hpos : 0 < |x| := abs_pos.mpr hx0
    rw [← Real.log_abs]
    rcases le_or_gt |x| 1 with hx1 | hx1
    · rw [abs_of_nonpos (Real.log_nonpos hpos.le hx1)]
      have hsq_pos : 0 < Real.sqrt |x| := Real.sqrt_pos.mpr hpos
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
      rw [Real.log_inv, Real.log_sqrt hpos.le] at hinv
      have hsq_le : Real.sqrt |x| ≤ 1 := Real.sqrt_le_one.mpr hx1
      have hprod : |x| * (Real.sqrt |x|)⁻¹ = Real.sqrt |x| :=
        calc |x| * (Real.sqrt |x|)⁻¹
          _ = (Real.sqrt |x| * Real.sqrt |x|) * (Real.sqrt |x|)⁻¹ := by
              rw [Real.mul_self_sqrt hpos.le]
          _ = Real.sqrt |x| := by field_simp [hsq_pos.ne']
      nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_left hinv hpos.le]
    · rw [abs_of_nonneg (Real.log_nonneg hx1.le)]
      have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
      have habs_sq : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
      nlinarith

/-- Second-moment entropy bound: if `μ` is a probability measure supported on `[0, ∞)` with unit
mean and `∫ x, x ^ 2 ∂μ < b`, then `∫ x, x * Real.log x ∂μ < Real.log b`. -/
theorem integral_mul_log_lt_log_of_sq_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hW2_int : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hW1 : ∫ x, x ∂μ = 1) {b : ℝ} (hW2 : ∫ x, x ^ 2 ∂μ < b) :
    ∫ x, x * Real.log x ∂μ < Real.log b := by
  let m₂ := ∫ x, x ^ 2 ∂μ
  have hW1_int : Integrable (fun x : ℝ ↦ x) μ := integrable_id_of_integrable_sq hW2_int
  obtain ⟨hα_pos, hcs⟩ := one_le_measureReal_compl_zero_mul_integral_sq hW2_int hW1
  have hm₂_pos : 0 < m₂ := by
    have hα_le : μ.real ({0}ᶜ : Set ℝ) ≤ 1 := measureReal_le_one
    dsimp [m₂]; nlinarith
  have hdom_int : Integrable (fun x : ℝ ↦ x * Real.log m₂ + x ^ 2 / m₂ - x) μ :=
    ((hW1_int.mul_const (Real.log m₂)).add (hW2_int.div_const m₂)).sub hW1_int
  have hae : (fun x : ℝ ↦ x * Real.log x) ≤ᵐ[μ]
      fun x : ℝ ↦ x * Real.log m₂ + x ^ 2 / m₂ - x := by
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hx_pos hm₂_pos)
      rw [Real.log_div hx_pos.ne' hm₂_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
      have hrew : x * (x / m₂ - 1) = x ^ 2 / m₂ - x := by ring
      linarith
  have hint_le := integral_mono_ae (integrable_mul_log_of_integrable_sq hW2_int) hdom_int hae
  have hrhs : ∫ x, (x * Real.log m₂ + x ^ 2 / m₂ - x) ∂μ = Real.log m₂ := by
    have h1 := integral_sub ((hW1_int.mul_const (Real.log m₂)).add (hW2_int.div_const m₂)) hW1_int
    have h2 := integral_add (hW1_int.mul_const (Real.log m₂)) (hW2_int.div_const m₂)
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_mul_const, integral_div, hW1]
    change 1 * Real.log m₂ + m₂ / m₂ - 1 = Real.log m₂
    rw [div_self hm₂_pos.ne']; ring
  rw [hrhs] at hint_le
  exact hint_le.trans_lt (Real.log_lt_log hm₂_pos hW2)

end ZeroAtomAndMoments

end Papers.arxiv_2209_08872

end

end
