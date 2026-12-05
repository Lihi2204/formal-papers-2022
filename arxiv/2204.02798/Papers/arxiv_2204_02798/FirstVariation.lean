module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vanderbei, "Flat Map of a Sphere via
   Stress Minimization", arXiv:2204.02798 (v1), https://arxiv.org/abs/2204.02798. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02798.StressFunctional

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# First Variation and Euler–Lagrange Equation for Flattened-Sphere Stress

This module formalizes the calculus-of-variations derivation for the flattened-disk stress
functional `flatStress`: the first and second variation quadratic forms, the exact quadratic
perturbation expansion `S(f + ε Δf)`, the Gâteaux directional derivative at `ε = 0`, integration
by parts against `C^2` variations, the fundamental lemma of the calculus of variations on
`[0, π / 2]`, and the equivalence between criticality of `S` and the Euler–Lagrange boundary value
problem.

## Main declarations

* `Papers.arxiv_2204_02798.firstVariation`: the first variation `δS(f)[Δf]`.
* `Papers.arxiv_2204_02798.secondVariationForm`: the positive-semidefinite second variation
  quadratic form `δ²S[Δf]`.
* `Papers.arxiv_2204_02798.secondVariationForm_nonneg` and
  `Papers.arxiv_2204_02798.secondVariationForm_eq_zero_iff`: nonnegativity and strict
  definiteness of the second variation on admissible variations.
* `Papers.arxiv_2204_02798.flatStress_add_smul`: exact quadratic expansion
  `S(f + ε Δf) = S(f) + ε δS(f)[Δf] + (ε^2 / 2) δ²S[Δf]`.
* `Papers.arxiv_2204_02798.tendsto_firstVariation`: convergence of the difference quotient
  `(S(f + ε Δf) - S(f)) / ε` to `firstVariation f Δf` as `ε → 0`.
* `Papers.arxiv_2204_02798.eulerLagrangeResidual`: the Euler–Lagrange operator
  `f''(θ) sin θ + (f'(θ) - 1) cos θ - (f(θ) / sin θ - 1)`.
* `Papers.arxiv_2204_02798.firstVariation_eq_ibp`: integration-by-parts identity for
  `firstVariation f Δf`.
* `Papers.arxiv_2204_02798.SatisfiesEulerLagrangeBVP`: the Euler–Lagrange ordinary differential
  equation with boundary conditions `f(0) = 0` and `f'(π / 2) = 1`.
* `Papers.arxiv_2204_02798.fundamental_lemma_northernInterval`: vanishing of a continuous
  residual orthogonal to all admissible variations vanishing at `π / 2`.
* `Papers.arxiv_2204_02798.firstVariation_eq_zero_iff_satisfiesEulerLagrangeBVP`: equivalence
  between vanishing of the first variation and `SatisfiesEulerLagrangeBVP`.

## Source correspondence

* `MinStressFlatMap.tex` (Section 4.1, lines 343–499, `\eqref{eq1}`, `\eqref{ode}`): calculus of
  variations perturbation expansion, first variation, integration by parts, and Euler–Lagrange
  boundary value problem.
-/

public section

namespace Papers.arxiv_2204_02798

open Set Filter MeasureTheory intervalIntegral

/-- The first variation `δS(f)[df]` of the flattened-disk stress functional `flatStress` at `f`
in the perturbation direction `df`. -/
noncomputable def firstVariation (f df : ℝ → ℝ) : ℝ :=
  4 * Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ((derivWithin f northernInterval θ - 1) * Real.sin θ * derivWithin df northernInterval θ +
      circumferentialStress f θ * df θ)

theorem firstVariation_def (f df : ℝ → ℝ) :
    firstVariation f df =
      4 * Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((derivWithin f northernInterval θ - 1) * Real.sin θ * derivWithin df northernInterval θ +
          circumferentialStress f θ * df θ) := by
  unfold firstVariation; rfl

@[simp, grind =]
theorem firstVariation_apply (f df : ℝ → ℝ) :
    firstVariation f df =
      4 * Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((derivWithin f northernInterval θ - 1) * Real.sin θ * derivWithin df northernInterval θ +
          circumferentialStress f θ * df θ) :=
  firstVariation_def f df

/-- The second variation quadratic form `δ²S[df]` of the flattened-disk stress functional. -/
noncomputable def secondVariationForm (df : ℝ → ℝ) : ℝ :=
  4 * Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ

theorem secondVariationForm_def (df : ℝ → ℝ) :
    secondVariationForm df =
      4 * Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ := by
  unfold secondVariationForm; rfl

@[simp, grind =]
theorem secondVariationForm_apply (df : ℝ → ℝ) :
    secondVariationForm df =
      4 * Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ :=
  secondVariationForm_def df

private theorem continuousOn_firstVariationIntegrand {f df : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hdf : IsAdmissibleProfile df) :
    ContinuousOn
      (fun θ ↦ (derivWithin f northernInterval θ - 1) * Real.sin θ *
          derivWithin df northernInterval θ +
        circumferentialStress f θ * df θ)
      northernInterval := by
  have h1 : ContinuousOn
      (fun θ ↦ (derivWithin f northernInterval θ - 1) * Real.sin θ *
        derivWithin df northernInterval θ)
      northernInterval :=
    ((hf.continuousOn_derivWithin.sub (continuousOn_const (c := (1 : ℝ)))).mul
      Real.continuous_sin.continuousOn).mul hdf.continuousOn_derivWithin
  have h2 : ContinuousOn (fun θ ↦ circumferentialStress f θ * df θ) northernInterval :=
    (continuousOn_circumferentialStress hf).mul hdf.continuousOn
  exact h1.add h2

private theorem continuousOn_secondVariationIntegrand {df : ℝ → ℝ}
    (hdf : IsAdmissibleProfile df) :
    ContinuousOn
      (fun θ ↦ ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ)
      northernInterval := by
  have h1 : ContinuousOn (fun θ ↦ (derivWithin df northernInterval θ) ^ 2) northernInterval :=
    hdf.continuousOn_derivWithin.pow 2
  have h2 : ContinuousOn (fun θ ↦ (radialRatio df θ) ^ 2) northernInterval :=
    (continuousOn_radialRatio hdf.continuousOn
      (hdf.differentiableOn 0 zero_mem_northernInterval) hdf.map_zero).pow 2
  exact (h1.add h2).mul Real.continuous_sin.continuousOn

/-- The second variation quadratic form `secondVariationForm df` is nonnegative for every `df`. -/
theorem secondVariationForm_nonneg (df : ℝ → ℝ) : 0 ≤ secondVariationForm df := by
  rw [secondVariationForm_def]
  refine mul_nonneg (by positivity) ?_
  refine integral_nonneg (le_of_lt zero_lt_half_pi) fun θ hθ ↦ ?_
  refine mul_nonneg (by positivity) ?_
  exact sin_nonneg_of_mem_northernInterval (mem_northernInterval.mpr hθ)

private theorem eqOn_zero_Ioo_of_nonneg_continuousOn_integral_eq_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g northernInterval)
    (hg_nonneg : ∀ θ ∈ northernInterval, 0 ≤ g θ)
    (hg_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ = 0) :
    EqOn g 0 (Ioo 0 (Real.pi / 2)) := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := le_of_lt zero_lt_half_pi
  have hg_ic : ContinuousOn g (Icc 0 (Real.pi / 2)) := by
    rwa [← northernInterval_def]
  have hunion : Ioc (0 : ℝ) (Real.pi / 2) ∪ Ioc (Real.pi / 2) 0 = Ioc 0 (Real.pi / 2) := by
    rw [Ioc_eq_empty (not_lt_of_ge hle), union_empty]
  have hae_nonneg :
      ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (Real.pi / 2) ∪ Ioc (Real.pi / 2) 0), 0 ≤ g θ := by
    rw [hunion]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_
    exact hg_nonneg θ (mem_northernInterval.mpr (Ioc_subset_Icc_self hθ))
  have hae_zero : g =ᶠ[ae (volume.restrict (Ioc 0 (Real.pi / 2)))] 0 := by
    have h := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hae_nonneg
      (hg_ic.intervalIntegrable_of_Icc hle)).mp hg_int
    rwa [hunion] at h
  intro θ₀ hθ₀
  by_contra hne
  have hg_contAt : ContinuousAt g θ₀ :=
    (hg_ic θ₀ (Ioo_subset_Icc_self hθ₀)).continuousAt (Icc_mem_nhds hθ₀.1 hθ₀.2)
  have hnhds : Ioo (0 : ℝ) (Real.pi / 2) ∩ {θ | g θ ≠ 0} ∈ nhds θ₀ :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hθ₀)
      (hg_contAt.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
  have hpos_meas : 0 < volume (Ioo (0 : ℝ) (Real.pi / 2) ∩ {θ | g θ ≠ 0}) :=
    Measure.measure_pos_of_mem_nhds (μ := volume) hnhds
  have hsub : Ioo (0 : ℝ) (Real.pi / 2) ∩ {θ | g θ ≠ 0} ⊆
      Ioc 0 (Real.pi / 2) ∩ {θ | g θ ≠ 0} :=
    inter_subset_inter_left _ Ioo_subset_Ioc_self
  have hzero_meas : volume (Ioc (0 : ℝ) (Real.pi / 2) ∩ {θ | g θ ≠ 0}) = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc, ae_iff] at hae_zero
    dsimp only [Pi.zero_apply] at hae_zero
    exact measure_mono_null (t := {a | ¬(a ∈ Ioc 0 (Real.pi / 2) → g a = 0)})
      (fun θ hθ himp ↦ hθ.2 (himp hθ.1)) hae_zero
  exact ne_of_gt (lt_of_lt_of_le hpos_meas (measure_mono hsub)) hzero_meas

private theorem eqOn_zero_northernInterval_of_eqOn_Ioo {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g northernInterval)
    (hg_ioo : EqOn g 0 (Ioo 0 (Real.pi / 2))) :
    EqOn g 0 northernInterval := by
  have hcl : closure (Ioo (0 : ℝ) (Real.pi / 2)) = northernInterval := by
    rw [closure_Ioo zero_lt_half_pi.ne, northernInterval_def]
  have hsub : Ioo (0 : ℝ) (Real.pi / 2) ⊆ northernInterval := by
    rw [northernInterval_def]; exact Ioo_subset_Icc_self
  intro θ hθ
  have hmem_cl : θ ∈ closure (Ioo (0 : ℝ) (Real.pi / 2)) := hcl.symm ▸ hθ
  have hnebot : NeBot (nhdsWithin θ (Ioo (0 : ℝ) (Real.pi / 2))) :=
    mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
  have ht1 : Tendsto g (nhdsWithin θ (Ioo (0 : ℝ) (Real.pi / 2))) (nhds (g θ)) :=
    (hg_cont θ hθ).mono_left (nhdsWithin_mono θ hsub)
  have ht2 : Tendsto g (nhdsWithin θ (Ioo (0 : ℝ) (Real.pi / 2))) (nhds 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn hg_ioo).symm
  exact tendsto_nhds_unique ht1 ht2

/-- For an admissible variation `df`, the second variation `secondVariationForm df` vanishes if
and only if `df` vanishes identically on `[0, π / 2]`. -/
theorem secondVariationForm_eq_zero_iff {df : ℝ → ℝ} (hdf : IsAdmissibleProfile df) :
    secondVariationForm df = 0 ↔ EqOn df 0 northernInterval := by
  constructor
  · intro hzero
    rw [secondVariationForm_def, mul_eq_zero] at hzero
    have h4pi : (4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hint :
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ = 0 :=
      hzero.resolve_left h4pi
    have hg_ioo := eqOn_zero_Ioo_of_nonneg_continuousOn_integral_eq_zero
      (continuousOn_secondVariationIntegrand hdf)
      (fun θ hθ ↦ mul_nonneg (by positivity) (sin_nonneg_of_mem_northernInterval hθ))
      hint
    have hdf_ioo : EqOn df 0 (Ioo 0 (Real.pi / 2)) := by
      intro θ hθ
      have hmem : θ ∈ northernInterval := mem_northernInterval.mpr (Ioo_subset_Icc_self hθ)
      have hsin_pos : 0 < Real.sin θ :=
        sin_pos_of_mem_northernInterval_of_ne_zero hmem (ne_of_gt hθ.1)
      have hprod : ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) *
          Real.sin θ = 0 := hg_ioo hθ
      rw [mul_eq_zero] at hprod
      have hsq : (derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2 = 0 :=
        hprod.resolve_right hsin_pos.ne'
      have hrat : radialRatio df θ = 0 := by
        nlinarith [sq_nonneg (derivWithin df northernInterval θ), sq_nonneg (radialRatio df θ)]
      rw [← radialRatio_mul_sin hdf.map_zero hmem, hrat, zero_mul]
      rfl
    exact eqOn_zero_northernInterval_of_eqOn_Ioo hdf.continuousOn hdf_ioo
  · intro hzero
    rw [secondVariationForm_def]
    have hint :
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ = 0 := by
      have heq : EqOn
          (fun θ ↦ ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ)
          (fun _ ↦ 0) (uIcc 0 (Real.pi / 2)) := by
        intro θ hθ
        rw [uIcc_of_le (le_of_lt zero_lt_half_pi)] at hθ
        have hmem : θ ∈ northernInterval := mem_northernInterval.mpr hθ
        have hd : derivWithin df northernInterval θ = 0 := by
          rw [derivWithin_congr hzero (hzero hmem)]
          simp
        have hr : radialRatio df θ = 0 := by
          by_cases h0 : θ = 0
          · subst h0
            rw [radialRatio_zero, hd]
          · rw [radialRatio_of_ne_zero df h0, hzero hmem]
            simp
        simp [hd, hr]
      rw [integral_congr heq, intervalIntegral.integral_zero]
    rw [hint, mul_zero]

/-- Exact quadratic expansion of `flatStress (f + ε • df)` around `f`. -/
theorem flatStress_add_smul {f df : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hdf : IsAdmissibleProfile df) (ε : ℝ) :
    flatStress (f + ε • df) =
      flatStress f + ε * firstVariation f df + (ε ^ 2 / 2) * secondVariationForm df := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := le_of_lt zero_lt_half_pi
  have hf0_diff : DifferentiableWithinAt ℝ f northernInterval 0 :=
    hf.differentiableOn 0 zero_mem_northernInterval
  have hdf0_diff : DifferentiableWithinAt ℝ df northernInterval 0 :=
    hdf.differentiableOn 0 zero_mem_northernInterval
  have hpt : ∀ θ ∈ northernInterval,
      flatStressIntegrand (f + ε • df) θ =
        flatStressIntegrand f θ +
          ε * (4 * Real.pi * ((derivWithin f northernInterval θ - 1) * Real.sin θ *
            derivWithin df northernInterval θ + circumferentialStress f θ * df θ)) +
          (ε ^ 2 / 2) * (4 * Real.pi *
            (((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ)) := by
    intro θ hθ
    have hderiv : derivWithin (f + ε • df) northernInterval θ =
        derivWithin f northernInterval θ + ε * derivWithin df northernInterval θ := by
      rw [derivWithin_add (hf.differentiableOn θ hθ) ((hdf.differentiableOn θ hθ).const_smul ε),
        derivWithin_const_smul ε (hdf.differentiableOn θ hθ), smul_eq_mul]
    have hcirc : circumferentialStress (f + ε • df) θ =
        circumferentialStress f θ + ε * radialRatio df θ := by
      rw [circumferentialStress_def, radialRatio_add hf0_diff (hdf0_diff.const_smul ε) θ,
        radialRatio_smul hdf0_diff ε θ, circumferentialStress_def]
      ring
    have hrat : radialRatio df θ * Real.sin θ = df θ := radialRatio_mul_sin hdf.map_zero hθ
    rw [flatStressIntegrand_def, flatStressIntegrand_def, hderiv, hcirc]
    calc
      ((derivWithin f northernInterval θ + ε * derivWithin df northernInterval θ - 1) ^ 2 +
            (circumferentialStress f θ + ε * radialRatio df θ) ^ 2) * (2 * Real.pi * Real.sin θ)
        = ((derivWithin f northernInterval θ - 1) ^ 2 + (circumferentialStress f θ) ^ 2) *
              (2 * Real.pi * Real.sin θ) +
            ε * (4 * Real.pi * ((derivWithin f northernInterval θ - 1) * Real.sin θ *
              derivWithin df northernInterval θ +
              circumferentialStress f θ * (radialRatio df θ * Real.sin θ))) +
            (ε ^ 2 / 2) * (4 * Real.pi *
              (((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) *
                Real.sin θ)) := by
          ring
      _ = _ := by rw [hrat]
  have hint1 : IntervalIntegrable (flatStressIntegrand f) volume 0 (Real.pi / 2) :=
    intervalIntegrable_flatStressIntegrand hf
  have hc2 : ContinuousOn
      (fun θ ↦ (derivWithin f northernInterval θ - 1) * Real.sin θ *
          derivWithin df northernInterval θ +
        circumferentialStress f θ * df θ)
      (Icc 0 (Real.pi / 2)) := by
    rw [← northernInterval_def]; exact continuousOn_firstVariationIntegrand hf hdf
  have hint2 : IntervalIntegrable
      (fun θ ↦ (derivWithin f northernInterval θ - 1) * Real.sin θ *
          derivWithin df northernInterval θ +
        circumferentialStress f θ * df θ)
      volume 0 (Real.pi / 2) :=
    hc2.intervalIntegrable_of_Icc hle
  have hc3 : ContinuousOn
      (fun θ ↦ ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ)
      (Icc 0 (Real.pi / 2)) := by
    rw [← northernInterval_def]; exact continuousOn_secondVariationIntegrand hdf
  have hint3 : IntervalIntegrable
      (fun θ ↦ ((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) * Real.sin θ)
      volume 0 (Real.pi / 2) :=
    hc3.intervalIntegrable_of_Icc hle
  rw [flatStress_def]
  have hcongr :
      ∫ θ in (0 : ℝ)..(Real.pi / 2), flatStressIntegrand (f + ε • df) θ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (flatStressIntegrand f θ +
            (ε * (4 * Real.pi)) * ((derivWithin f northernInterval θ - 1) * Real.sin θ *
              derivWithin df northernInterval θ + circumferentialStress f θ * df θ) +
            ((ε ^ 2 / 2) * (4 * Real.pi)) *
              (((derivWithin df northernInterval θ) ^ 2 + (radialRatio df θ) ^ 2) *
                Real.sin θ)) := by
    refine integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hle] at hθ
    rw [hpt θ (mem_northernInterval.mpr hθ)]
    ring
  rw [hcongr, integral_add (hint1.add (hint2.const_mul _)) (hint3.const_mul _),
    integral_add hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← flatStress_def, firstVariation_def, secondVariationForm_def]
  ring

/-- The first variation `firstVariation f df` is the directional derivative
`lim_{ε → 0} (S(f + ε df) - S(f)) / ε`. -/
theorem tendsto_firstVariation {f df : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hdf : IsAdmissibleProfile df) :
    Tendsto (fun ε ↦ (flatStress (f + ε • df) - flatStress f) / ε)
      (nhdsWithin 0 {0}ᶜ) (nhds (firstVariation f df)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ firstVariation f df + (ε / 2) * secondVariationForm df)
      (nhdsWithin 0 {0}ᶜ) (nhds (firstVariation f df)) := by
    have hc : Continuous (fun ε : ℝ ↦ firstVariation f df + (ε / 2) * secondVariationForm df) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  rw [flatStress_add_smul hf hdf ε]
  field_simp [hε]
  ring

/-- The Euler–Lagrange residual operator
`f''(θ) sin θ + (f'(θ) - 1) cos θ - (f(θ) / sin θ - 1)`. -/
noncomputable def eulerLagrangeResidual (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  derivWithin (derivWithin f northernInterval) northernInterval θ * Real.sin θ +
    (derivWithin f northernInterval θ - 1) * Real.cos θ - circumferentialStress f θ

theorem eulerLagrangeResidual_def (f : ℝ → ℝ) (θ : ℝ) :
    eulerLagrangeResidual f θ =
      derivWithin (derivWithin f northernInterval) northernInterval θ * Real.sin θ +
        (derivWithin f northernInterval θ - 1) * Real.cos θ - circumferentialStress f θ := by
  unfold eulerLagrangeResidual; rfl

@[simp, grind =]
theorem eulerLagrangeResidual_apply (f : ℝ → ℝ) (θ : ℝ) :
    eulerLagrangeResidual f θ =
      derivWithin (derivWithin f northernInterval) northernInterval θ * Real.sin θ +
        (derivWithin f northernInterval θ - 1) * Real.cos θ - circumferentialStress f θ :=
  eulerLagrangeResidual_def f θ

/-- For an admissible profile `f`, `eulerLagrangeResidual f` is continuous on `[0, π / 2]`. -/
theorem continuousOn_eulerLagrangeResidual {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    ContinuousOn (eulerLagrangeResidual f) northernInterval := by
  have h1 : ContinuousOn
      (fun θ ↦ derivWithin (derivWithin f northernInterval) northernInterval θ * Real.sin θ)
      northernInterval :=
    hf.continuousOn_secondDerivWithin.mul Real.continuous_sin.continuousOn
  have h2 : ContinuousOn
      (fun θ ↦ (derivWithin f northernInterval θ - 1) * Real.cos θ)
      northernInterval :=
    (hf.continuousOn_derivWithin.sub (continuousOn_const (c := (1 : ℝ)))).mul
      Real.continuous_cos.continuousOn
  exact ((h1.add h2).sub (continuousOn_circumferentialStress hf)).congr
    fun θ _ ↦ eulerLagrangeResidual_def f θ

/-- Integration-by-parts formula expressing `firstVariation f df` in terms of the boundary term
at `θ = π / 2` and the `L^2` pairing of `eulerLagrangeResidual f` with `df`. -/
theorem firstVariation_eq_ibp {f df : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hdf : IsAdmissibleProfile df) :
    firstVariation f df =
      4 * Real.pi * ((derivWithin f northernInterval (Real.pi / 2) - 1) * df (Real.pi / 2) -
        ∫ θ in (0 : ℝ)..(Real.pi / 2), eulerLagrangeResidual f θ * df θ) := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := le_of_lt zero_lt_half_pi
  let u : ℝ → ℝ := fun θ ↦ (derivWithin f northernInterval θ - 1) * Real.sin θ
  let u' : ℝ → ℝ := fun θ ↦
    derivWithin (derivWithin f northernInterval) northernInterval θ * Real.sin θ +
      (derivWithin f northernInterval θ - 1) * Real.cos θ
  have hu_cont : ContinuousOn u (uIcc 0 (Real.pi / 2)) := by
    rw [uIcc_of_le hle, ← northernInterval_def]
    exact ((hf.continuousOn_derivWithin.sub (continuousOn_const (c := (1 : ℝ)))).mul
      Real.continuous_sin.continuousOn)
  have hv_cont : ContinuousOn df (uIcc 0 (Real.pi / 2)) := by
    rw [uIcc_of_le hle, ← northernInterval_def]
    exact hdf.continuousOn
  have hu_deriv : ∀ θ ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)), HasDerivAt u (u' θ) θ := by
    intro θ hθ
    rw [min_eq_left hle, max_eq_right hle] at hθ
    have hnhds : northernInterval ∈ nhds θ := by
      rw [northernInterval_def]
      exact Icc_mem_nhds hθ.1 hθ.2
    have hmem : θ ∈ northernInterval := mem_northernInterval.mpr (Ioo_subset_Icc_self hθ)
    have hf2 : HasDerivAt (derivWithin f northernInterval)
        (derivWithin (derivWithin f northernInterval) northernInterval θ) θ :=
      (hf.differentiableOn_derivWithin θ hmem).hasDerivWithinAt.hasDerivAt hnhds
    have hmul := (hf2.sub_const 1).mul (Real.hasDerivAt_sin θ)
    convert hmul using 1
  have hv_deriv : ∀ θ ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)),
      HasDerivAt df (derivWithin df northernInterval θ) θ := by
    intro θ hθ
    rw [min_eq_left hle, max_eq_right hle] at hθ
    have hnhds : northernInterval ∈ nhds θ := by
      rw [northernInterval_def]
      exact Icc_mem_nhds hθ.1 hθ.2
    have hmem : θ ∈ northernInterval := mem_northernInterval.mpr (Ioo_subset_Icc_self hθ)
    exact (hdf.differentiableOn θ hmem).hasDerivWithinAt.hasDerivAt hnhds
  have hu'_cont : ContinuousOn u' (Icc 0 (Real.pi / 2)) := by
    rw [← northernInterval_def]
    exact (hf.continuousOn_secondDerivWithin.mul Real.continuous_sin.continuousOn).add
      ((hf.continuousOn_derivWithin.sub (continuousOn_const (c := (1 : ℝ)))).mul
        Real.continuous_cos.continuousOn)
  have hu'_int : IntervalIntegrable u' volume 0 (Real.pi / 2) :=
    hu'_cont.intervalIntegrable_of_Icc hle
  have hdf_deriv_ic : ContinuousOn (derivWithin df northernInterval) (Icc 0 (Real.pi / 2)) := by
    rw [← northernInterval_def]; exact hdf.continuousOn_derivWithin
  have hv'_int : IntervalIntegrable (derivWithin df northernInterval) volume 0 (Real.pi / 2) :=
    hdf_deriv_ic.intervalIntegrable_of_Icc hle
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_cont hv_cont hu_deriv hv_deriv
    hu'_int hv'_int
  have hc1_int : ContinuousOn
      (fun θ ↦ (derivWithin f northernInterval θ - 1) * Real.sin θ *
        derivWithin df northernInterval θ)
      (Icc 0 (Real.pi / 2)) := by
    rw [← northernInterval_def]
    exact ((hf.continuousOn_derivWithin.sub (continuousOn_const (c := (1 : ℝ)))).mul
      Real.continuous_sin.continuousOn).mul hdf.continuousOn_derivWithin
  have h1_int : IntervalIntegrable
      (fun θ ↦ (derivWithin f northernInterval θ - 1) * Real.sin θ *
        derivWithin df northernInterval θ)
      volume 0 (Real.pi / 2) :=
    hc1_int.intervalIntegrable_of_Icc hle
  have hc2_int : ContinuousOn (fun θ ↦ circumferentialStress f θ * df θ) (Icc 0 (Real.pi / 2)) := by
    rw [← northernInterval_def]
    exact (continuousOn_circumferentialStress hf).mul hdf.continuousOn
  have h2_int : IntervalIntegrable (fun θ ↦ circumferentialStress f θ * df θ)
      volume 0 (Real.pi / 2) :=
    hc2_int.intervalIntegrable_of_Icc hle
  have h3_int : IntervalIntegrable (fun θ ↦ u' θ * df θ) volume 0 (Real.pi / 2) := by
    have hdf_ic : ContinuousOn df (Icc 0 (Real.pi / 2)) := by
      rw [← northernInterval_def]; exact hdf.continuousOn
    exact (hu'_cont.mul hdf_ic).intervalIntegrable_of_Icc hle
  rw [firstVariation_def, integral_add h1_int h2_int]
  change 4 * Real.pi *
    ((∫ θ in (0 : ℝ)..(Real.pi / 2), u θ * derivWithin df northernInterval θ) +
      ∫ θ in (0 : ℝ)..(Real.pi / 2), circumferentialStress f θ * df θ) = _
  rw [hibp]
  have hbnd : u (Real.pi / 2) * df (Real.pi / 2) - u 0 * df 0 =
      (derivWithin f northernInterval (Real.pi / 2) - 1) * df (Real.pi / 2) := by
    simp [u]
  rw [hbnd, sub_add, ← integral_sub h3_int h2_int]
  have hres :
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (u' θ * df θ - circumferentialStress f θ * df θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), eulerLagrangeResidual f θ * df θ := by
    refine integral_congr fun θ _ ↦ ?_
    simp only [u', eulerLagrangeResidual_def]
    ring
  rw [hres]

/-- The Euler–Lagrange boundary value problem for the flattened-sphere stress functional:
`sin^2(θ) f''(θ) + sin(θ) cos(θ) f'(θ) - f(θ) = sin(θ) cos(θ) - sin(θ)` on `[0, π / 2]`,
with boundary conditions `f(0) = 0` and `f'(π / 2) = 1`. -/
def SatisfiesEulerLagrangeBVP (f : ℝ → ℝ) : Prop :=
  (∀ θ ∈ northernInterval,
    Real.sin θ ^ 2 * derivWithin (derivWithin f northernInterval) northernInterval θ +
      Real.sin θ * Real.cos θ * derivWithin f northernInterval θ - f θ =
    Real.sin θ * Real.cos θ - Real.sin θ) ∧
  f 0 = 0 ∧ derivWithin f northernInterval (Real.pi / 2) = 1

theorem satisfiesEulerLagrangeBVP_def (f : ℝ → ℝ) :
    SatisfiesEulerLagrangeBVP f ↔
      (∀ θ ∈ northernInterval,
        Real.sin θ ^ 2 * derivWithin (derivWithin f northernInterval) northernInterval θ +
          Real.sin θ * Real.cos θ * derivWithin f northernInterval θ - f θ =
        Real.sin θ * Real.cos θ - Real.sin θ) ∧
      f 0 = 0 ∧ derivWithin f northernInterval (Real.pi / 2) = 1 := by
  unfold SatisfiesEulerLagrangeBVP; exact Iff.rfl

@[simp, grind =]
theorem satisfiesEulerLagrangeBVP_iff {f : ℝ → ℝ} :
    SatisfiesEulerLagrangeBVP f ↔
      (∀ θ ∈ northernInterval,
        Real.sin θ ^ 2 * derivWithin (derivWithin f northernInterval) northernInterval θ +
          Real.sin θ * Real.cos θ * derivWithin f northernInterval θ - f θ =
        Real.sin θ * Real.cos θ - Real.sin θ) ∧
      f 0 = 0 ∧ derivWithin f northernInterval (Real.pi / 2) = 1 :=
  satisfiesEulerLagrangeBVP_def f

private noncomputable def cubicBump (θ₀ δ θ : ℝ) : ℝ :=
  if |θ - θ₀| < δ then (δ ^ 2 - (θ - θ₀) ^ 2) ^ 3 else 0

private noncomputable def cubicBumpDeriv (θ₀ δ θ : ℝ) : ℝ :=
  if |θ - θ₀| < δ then -6 * (θ - θ₀) * (δ ^ 2 - (θ - θ₀) ^ 2) ^ 2 else 0

private noncomputable def cubicBumpSecondDeriv (θ₀ δ θ : ℝ) : ℝ :=
  if |θ - θ₀| < δ then 6 * (δ ^ 2 - (θ - θ₀) ^ 2) * (5 * (θ - θ₀) ^ 2 - δ ^ 2) else 0

private theorem hasDerivAt_cubicBump (θ₀ δ θ : ℝ) :
    HasDerivAt (cubicBump θ₀ δ) (cubicBumpDeriv θ₀ δ θ) θ := by
  rcases lt_trichotomy |θ - θ₀| δ with hlt | heq | hgt
  · have hopen : IsOpen {t : ℝ | |t - θ₀| < δ} := isOpen_lt (by fun_prop) continuous_const
    have hev : cubicBump θ₀ δ =ᶠ[nhds θ] fun t ↦ (δ ^ 2 - (t - θ₀) ^ 2) ^ 3 := by
      filter_upwards [hopen.mem_nhds hlt] with t ht
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
    have hpoly : HasDerivAt (fun t : ℝ ↦ (δ ^ 2 - (t - θ₀) ^ 2) ^ 3)
        (-6 * (θ - θ₀) * (δ ^ 2 - (θ - θ₀) ^ 2) ^ 2) θ := by
      have hquad : HasDerivAt (fun t : ℝ ↦ (t - θ₀) ^ 2) (2 * (θ - θ₀) ^ 1) θ := by
        have hm := ((hasDerivAt_id' θ).sub_const θ₀).mul ((hasDerivAt_id' θ).sub_const θ₀)
        have hfn : (fun t : ℝ ↦ (t - θ₀) ^ 2) = fun t ↦ (t - θ₀) * (t - θ₀) :=
          funext fun t ↦ sq (t - θ₀)
        rw [hfn]
        convert hm using 1
        ring
      have h1 : HasDerivAt (fun t : ℝ ↦ δ ^ 2 - (t - θ₀) ^ 2) (0 - 2 * (θ - θ₀) ^ 1) θ :=
        (hasDerivAt_const θ (δ ^ 2)).sub hquad
      have h2 := h1.pow 3
      convert h2 using 1
      dsimp
      ring
    rw [cubicBumpDeriv, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
    exact hpoly.congr_of_eventuallyEq hev
  · have hb0 : cubicBump θ₀ δ θ = 0 := by simp [cubicBump, heq]
    have hb1 : cubicBumpDeriv θ₀ δ θ = 0 := by simp [cubicBumpDeriv, heq]
    have hsq : δ ^ 2 = (θ - θ₀) ^ 2 := by rw [← heq, sq_abs]
    rw [hb1, hasDerivAt_iff_tendsto_slope_zero, hb0]
    have hlim : Tendsto (fun t : ℝ ↦ (t ^ 2) * (|2 * θ + t - 2 * θ₀| ^ 3))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℝ ↦ (t ^ 2) * (|2 * θ + t - 2 * θ₀| ^ 3)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hdiff : δ ^ 2 - (θ + t - θ₀) ^ 2 = -t * (2 * θ + t - 2 * θ₀) := by
      rw [hsq]; ring
    by_cases hlt' : |(θ + t) - θ₀| < δ
    · simp only [cubicBump, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt' hnot,
        hdiff, abs_pow, abs_mul, abs_neg]
      have hle_eq : |t|⁻¹ * (|t| * |2 * θ + t - 2 * θ₀|) ^ 3 =
          t ^ 2 * |2 * θ + t - 2 * θ₀| ^ 3 := by
        rw [mul_pow, ← sq_abs t]
        field_simp [abs_ne_zero.mpr ht]
      exact le_of_eq hle_eq
    · simp only [cubicBump, ite_eq_right_iff.mpr fun hlt'' ↦ absurd hlt'' hlt',
        abs_zero, mul_zero]
      positivity
  · have hopen : IsOpen {t : ℝ | δ < |t - θ₀|} := isOpen_lt continuous_const (by fun_prop)
    have hev : cubicBump θ₀ δ =ᶠ[nhds θ] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hgt] with t ht
      exact ite_eq_right_iff.mpr fun hlt' ↦ absurd ht (not_lt_of_gt hlt')
    rw [cubicBumpDeriv, ite_eq_right_iff.mpr fun hlt' ↦ absurd hgt (not_lt_of_gt hlt')]
    exact (hasDerivAt_const θ 0).congr_of_eventuallyEq hev

private theorem hasDerivAt_cubicBumpDeriv (θ₀ δ θ : ℝ) :
    HasDerivAt (cubicBumpDeriv θ₀ δ) (cubicBumpSecondDeriv θ₀ δ θ) θ := by
  rcases lt_trichotomy |θ - θ₀| δ with hlt | heq | hgt
  · have hopen : IsOpen {t : ℝ | |t - θ₀| < δ} := isOpen_lt (by fun_prop) continuous_const
    have hev : cubicBumpDeriv θ₀ δ =ᶠ[nhds θ]
        fun t ↦ -6 * (t - θ₀) * (δ ^ 2 - (t - θ₀) ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with t ht
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
    have hpoly : HasDerivAt (fun t : ℝ ↦ -6 * (t - θ₀) * (δ ^ 2 - (t - θ₀) ^ 2) ^ 2)
        (6 * (δ ^ 2 - (θ - θ₀) ^ 2) * (5 * (θ - θ₀) ^ 2 - δ ^ 2)) θ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -6 * (t - θ₀)) (-6 * 1) θ :=
        ((hasDerivAt_id' θ).sub_const θ₀).const_mul (-6)
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - θ₀) ^ 2) (2 * (θ - θ₀) ^ 1) θ := by
        have hm := ((hasDerivAt_id' θ).sub_const θ₀).mul ((hasDerivAt_id' θ).sub_const θ₀)
        have hfn : (fun t : ℝ ↦ (t - θ₀) ^ 2) = fun t ↦ (t - θ₀) * (t - θ₀) :=
          funext fun t ↦ sq (t - θ₀)
        rw [hfn]
        convert hm using 1
        ring
      have hquad : HasDerivAt (fun t : ℝ ↦ δ ^ 2 - (t - θ₀) ^ 2) (0 - 2 * (θ - θ₀) ^ 1) θ :=
        (hasDerivAt_const θ (δ ^ 2)).sub hsq
      have hmul := hlin.mul (hquad.pow 2)
      convert hmul using 1
      dsimp
      ring
    rw [cubicBumpSecondDeriv, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
    exact hpoly.congr_of_eventuallyEq hev
  · have hb1 : cubicBumpDeriv θ₀ δ θ = 0 := by simp [cubicBumpDeriv, heq]
    have hb2 : cubicBumpSecondDeriv θ₀ δ θ = 0 := by simp [cubicBumpSecondDeriv, heq]
    have hsq : δ ^ 2 = (θ - θ₀) ^ 2 := by rw [← heq, sq_abs]
    rw [hb2, hasDerivAt_iff_tendsto_slope_zero, hb1]
    have hlim : Tendsto
        (fun t : ℝ ↦ 6 * |θ + t - θ₀| * |t| * |2 * θ + t - 2 * θ₀| ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Continuous
          (fun t : ℝ ↦ 6 * |θ + t - θ₀| * |t| * |2 * θ + t - 2 * θ₀| ^ 2) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hdiff : δ ^ 2 - (θ + t - θ₀) ^ 2 = -t * (2 * θ + t - 2 * θ₀) := by
      rw [hsq]; ring
    by_cases hlt' : |(θ + t) - θ₀| < δ
    · simp only [cubicBumpDeriv, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt' hnot,
        hdiff, abs_pow, abs_mul, abs_neg]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hle_eq : |t|⁻¹ * (6 * |θ + t - θ₀| * (|t| * |2 * θ + t - 2 * θ₀|) ^ 2) =
          6 * |θ + t - θ₀| * |t| * |2 * θ + t - 2 * θ₀| ^ 2 := by
        rw [mul_pow]
        field_simp [abs_ne_zero.mpr ht]
      exact le_of_eq hle_eq
    · simp only [cubicBumpDeriv, ite_eq_right_iff.mpr fun hlt'' ↦ absurd hlt'' hlt',
        abs_zero, mul_zero]
      positivity
  · have hopen : IsOpen {t : ℝ | δ < |t - θ₀|} := isOpen_lt continuous_const (by fun_prop)
    have hev : cubicBumpDeriv θ₀ δ =ᶠ[nhds θ] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hgt] with t ht
      exact ite_eq_right_iff.mpr fun hlt' ↦ absurd ht (not_lt_of_gt hlt')
    rw [cubicBumpSecondDeriv, ite_eq_right_iff.mpr fun hlt' ↦ absurd hgt (not_lt_of_gt hlt')]
    exact (hasDerivAt_const θ 0).congr_of_eventuallyEq hev

private theorem continuous_cubicBumpSecondDeriv (θ₀ δ : ℝ) :
    Continuous (cubicBumpSecondDeriv θ₀ δ) := by
  rw [continuous_iff_continuousAt]
  intro θ
  rcases lt_trichotomy |θ - θ₀| δ with hlt | heq | hgt
  · have hopen : IsOpen {t : ℝ | |t - θ₀| < δ} := isOpen_lt (by fun_prop) continuous_const
    have hev : cubicBumpSecondDeriv θ₀ δ =ᶠ[nhds θ]
        fun t ↦ 6 * (δ ^ 2 - (t - θ₀) ^ 2) * (5 * (t - θ₀) ^ 2 - δ ^ 2) := by
      filter_upwards [hopen.mem_nhds hlt] with t ht
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
    have hc : Continuous
        (fun t : ℝ ↦ 6 * (δ ^ 2 - (t - θ₀) ^ 2) * (5 * (t - θ₀) ^ 2 - δ ^ 2)) := by
      fun_prop
    exact hc.continuousAt.congr hev.symm
  · have hb2 : cubicBumpSecondDeriv θ₀ δ θ = 0 := by simp [cubicBumpSecondDeriv, heq]
    have hsq : δ ^ 2 = (θ - θ₀) ^ 2 := by rw [← heq, sq_abs]
    rw [ContinuousAt, hb2]
    have hlim : Tendsto
        (fun t : ℝ ↦ |6 * (δ ^ 2 - (t - θ₀) ^ 2) * (5 * (t - θ₀) ^ 2 - δ ^ 2)|)
        (nhds θ) (nhds 0) := by
      have hc : Continuous
          (fun t : ℝ ↦ |6 * (δ ^ 2 - (t - θ₀) ^ 2) * (5 * (t - θ₀) ^ 2 - δ ^ 2)|) := by
        fun_prop
      have hz : |6 * (δ ^ 2 - (θ - θ₀) ^ 2) * (5 * (θ - θ₀) ^ 2 - δ ^ 2)| = 0 := by
        simp [hsq]
      simpa [hz] using hc.tendsto θ
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm (fun t ↦ ?_) hlim
    simp only [Real.norm_eq_abs, cubicBumpSecondDeriv]
    by_cases hlt' : |t - θ₀| < δ
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt' hnot, abs_abs]
    · calc
        |(|if |t - θ₀| < δ then 6 * (δ ^ 2 - (t - θ₀) ^ 2) * (5 * (t - θ₀) ^ 2 - δ ^ 2) else 0|)| =
            |(|(0 : ℝ)|)| := by
          rw [ite_eq_right_iff.mpr fun hlt'' ↦ absurd hlt'' hlt']
        _ = 0 := by rw [abs_zero, abs_zero]
        _ ≤ |6 * (δ ^ 2 - (t - θ₀) ^ 2) * (5 * (t - θ₀) ^ 2 - δ ^ 2)| := abs_nonneg _
  · have hopen : IsOpen {t : ℝ | δ < |t - θ₀|} := isOpen_lt continuous_const (by fun_prop)
    have hev : cubicBumpSecondDeriv θ₀ δ =ᶠ[nhds θ] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hgt] with t ht
      exact ite_eq_right_iff.mpr fun hlt' ↦ absurd ht (not_lt_of_gt hlt')
    exact continuousAt_const.congr hev.symm

private theorem contDiff_cubicBump (θ₀ δ : ℝ) : ContDiff ℝ 2 (cubicBump θ₀ δ) := by
  have hd1 : deriv (cubicBump θ₀ δ) = cubicBumpDeriv θ₀ δ := by
    ext θ; exact (hasDerivAt_cubicBump θ₀ δ θ).deriv
  have hd2 : deriv (cubicBumpDeriv θ₀ δ) = cubicBumpSecondDeriv θ₀ δ := by
    ext θ; exact (hasDerivAt_cubicBumpDeriv θ₀ δ θ).deriv
  have hc1 : ContDiff ℝ 1 (cubicBumpDeriv θ₀ δ) :=
    contDiff_one_iff_deriv.mpr
      ⟨fun θ ↦ (hasDerivAt_cubicBumpDeriv θ₀ δ θ).differentiableAt,
        by rw [hd2]; exact continuous_cubicBumpSecondDeriv θ₀ δ⟩
  have htwo : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := rfl
  rw [htwo]
  refine contDiff_succ_iff_deriv.mpr ?_
  refine ⟨fun θ ↦ (hasDerivAt_cubicBump θ₀ δ θ).differentiableAt, by simp, ?_⟩
  rw [hd1]
  exact hc1

private theorem fundamental_lemma_pos_at {r : ℝ → ℝ} (hr : ContinuousOn r northernInterval)
    (hint : ∀ df, IsAdmissibleProfile df → df (Real.pi / 2) = 0 →
      ∫ θ in (0 : ℝ)..(Real.pi / 2), r θ * df θ = 0)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2)) (hrpos : 0 < r θ₀) : False := by
  have hr_contAt : ContinuousAt r θ₀ := by
    have hic : ContinuousOn r (Icc 0 (Real.pi / 2)) := by rwa [← northernInterval_def]
    exact (hic θ₀ (Ioo_subset_Icc_self hθ₀)).continuousAt (Icc_mem_nhds hθ₀.1 hθ₀.2)
  have hnhds : {θ | 0 < r θ} ∈ nhds θ₀ :=
    hr_contAt.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hrpos)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ₀, hδ₀_pos, hδ₀_ball⟩
  let δ : ℝ := min (δ₀ / 2) (min θ₀ (Real.pi / 2 - θ₀))
  have hδ_pos : 0 < δ := by
    refine lt_min (half_pos hδ₀_pos) (lt_min hθ₀.1 ?_)
    linarith [hθ₀.2]
  have hδ_le_θ₀ : δ ≤ θ₀ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_top : δ ≤ Real.pi / 2 - θ₀ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  let df : ℝ → ℝ := cubicBump θ₀ δ
  have hdf0 : df 0 = 0 := by
    have hnot : ¬ (|(0 : ℝ) - θ₀| < δ) := by
      rw [zero_sub, abs_neg, abs_of_pos hθ₀.1]
      exact not_lt_of_ge hδ_le_θ₀
    exact ite_eq_right_iff.mpr fun hlt' ↦ absurd hlt' hnot
  have hdf_end : df (Real.pi / 2) = 0 := by
    have hnot : ¬ (|Real.pi / 2 - θ₀| < δ) := by
      rw [abs_of_pos (sub_pos.mpr hθ₀.2)]
      exact not_lt_of_ge hδ_le_top
    exact ite_eq_right_iff.mpr fun hlt' ↦ absurd hlt' hnot
  have hdf_adm : IsAdmissibleProfile df :=
    (isAdmissibleProfile_def df).mpr ⟨(contDiff_cubicBump θ₀ δ).contDiffOn, hdf0⟩
  have horth : ∫ θ in (0 : ℝ)..(Real.pi / 2), r θ * df θ = 0 :=
    hint df hdf_adm hdf_end
  have hprod_cont : ContinuousOn (fun θ ↦ r θ * df θ) northernInterval :=
    hr.mul hdf_adm.continuousOn
  have hprod_nonneg : ∀ θ ∈ northernInterval, 0 ≤ r θ * df θ := by
    intro θ _
    by_cases hlt : |θ - θ₀| < δ
    · have hball : θ ∈ Metric.ball θ₀ δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact lt_trans hlt hδ_lt_δ₀
      have hrθ : 0 < r θ := hδ₀_ball hball
      have hdfθ : 0 ≤ df θ := by
        simp only [df, cubicBump, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
        have hsq_pos : 0 < δ ^ 2 - (θ - θ₀) ^ 2 := by
          nlinarith [abs_nonneg (θ - θ₀), sq_abs (θ - θ₀)]
        positivity
      exact mul_nonneg (le_of_lt hrθ) hdfθ
    · simp [df, cubicBump, ite_eq_right_iff.mpr fun hlt'' ↦ absurd hlt'' hlt]
  have hioo := eqOn_zero_Ioo_of_nonneg_continuousOn_integral_eq_zero hprod_cont hprod_nonneg horth
  have hzero_at := hioo hθ₀
  simp only [Pi.zero_apply, mul_eq_zero] at hzero_at
  have hdf_pos : 0 < df θ₀ := by
    simp only [df, cubicBump, sub_self, abs_zero, hδ_pos, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    positivity
  exact (ne_of_gt hrpos) (hzero_at.resolve_right (ne_of_gt hdf_pos))

/-- Fundamental lemma of the calculus of variations on `[0, π / 2]`: any continuous function on
`[0, π / 2]` orthogonal to all `C^2` variations vanishing at both `0` and `π / 2` is identically
zero. -/
theorem fundamental_lemma_northernInterval {r : ℝ → ℝ} (hr : ContinuousOn r northernInterval)
    (hint : ∀ df, IsAdmissibleProfile df → df (Real.pi / 2) = 0 →
      ∫ θ in (0 : ℝ)..(Real.pi / 2), r θ * df θ = 0) :
    ∀ θ ∈ northernInterval, r θ = 0 := by
  have hioo : EqOn r 0 (Ioo 0 (Real.pi / 2)) := by
    intro θ₀ hθ₀
    rcases lt_trichotomy (r θ₀) 0 with hneg | hzero | hpos
    · exfalso
      refine fundamental_lemma_pos_at hr.neg ?_ hθ₀ (neg_pos.mpr hneg)
      intro df hdf hdf_end
      have hcongr :
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (-r) θ * df θ =
            -(∫ θ in (0 : ℝ)..(Real.pi / 2), r θ * df θ) := by
        rw [← intervalIntegral.integral_neg]
        refine integral_congr fun θ _ ↦ ?_
        simp
      rw [hcongr, hint df hdf hdf_end, neg_zero]
    · exact hzero
    · exfalso
      exact fundamental_lemma_pos_at hr hint hθ₀ hpos
  exact eqOn_zero_northernInterval_of_eqOn_Ioo hr hioo

/-- Equivalence between vanishing of the first variation `firstVariation f df` for all admissible
variations `df` and the Euler–Lagrange boundary value problem `SatisfiesEulerLagrangeBVP f`. -/
theorem firstVariation_eq_zero_iff_satisfiesEulerLagrangeBVP {f : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) :
    (∀ df, IsAdmissibleProfile df → firstVariation f df = 0) ↔ SatisfiesEulerLagrangeBVP f := by
  have h4pi : (4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  constructor
  · intro hvar
    have hres_all : EqOn (eulerLagrangeResidual f) 0 northernInterval := by
      refine fundamental_lemma_northernInterval (continuousOn_eulerLagrangeResidual hf) ?_
      intro df hdf hdf_end
      have hv := hvar df hdf
      rw [firstVariation_eq_ibp hf hdf, hdf_end, mul_zero, zero_sub, mul_neg, neg_eq_zero,
        mul_eq_zero] at hv
      exact hv.resolve_left h4pi
    have hbnd_end : derivWithin f northernInterval (Real.pi / 2) = 1 := by
      have hv := hvar ggvProfile isAdmissibleProfile_ggvProfile
      rw [firstVariation_eq_ibp hf isAdmissibleProfile_ggvProfile] at hv
      have hint0 :
          ∫ θ in (0 : ℝ)..(Real.pi / 2), eulerLagrangeResidual f θ * ggvProfile θ = 0 := by
        have heq : EqOn (fun θ ↦ eulerLagrangeResidual f θ * ggvProfile θ) (fun _ ↦ 0)
            (uIcc 0 (Real.pi / 2)) := by
          intro θ hθ
          rw [uIcc_of_le (le_of_lt zero_lt_half_pi)] at hθ
          have hresθ : eulerLagrangeResidual f θ = 0 := hres_all (mem_northernInterval.mpr hθ)
          dsimp only
          rw [hresθ, zero_mul]
        rw [integral_congr heq, intervalIntegral.integral_zero]
      rw [hint0, sub_zero, ggvProfile_apply, mul_eq_zero, mul_eq_zero] at hv
      have hderiv_sub : derivWithin f northernInterval (Real.pi / 2) - 1 = 0 :=
        (mul_eq_zero.mp (hv.resolve_left (by norm_num [Real.pi_ne_zero]))).resolve_right
          zero_lt_half_pi.ne'
      linarith
    refine (satisfiesEulerLagrangeBVP_def f).mpr ⟨?_, hf.map_zero, hbnd_end⟩
    intro θ hθ
    by_cases h0 : θ = 0
    · subst h0
      simp [hf.map_zero]
    · have hsin : Real.sin θ ≠ 0 := sin_ne_zero_of_mem_northernInterval_of_ne_zero hθ h0
      have hresθ := hres_all hθ
      simp only [Pi.zero_apply, eulerLagrangeResidual_def,
        circumferentialStress_of_ne_zero f h0] at hresθ
      have hmul :
          (derivWithin (derivWithin f northernInterval) northernInterval θ * Real.sin θ +
            (derivWithin f northernInterval θ - 1) * Real.cos θ -
            (f θ / Real.sin θ - 1)) * Real.sin θ = 0 := by
        rw [hresθ, zero_mul]
      have hdiv : f θ / Real.sin θ * Real.sin θ = f θ := div_mul_cancel₀ (f θ) hsin
      linear_combination hmul + hdiv
  · intro hode df hdf
    rcases (satisfiesEulerLagrangeBVP_def f).mp hode with ⟨heq, _, hbnd_end⟩
    have hres_ioo : EqOn (eulerLagrangeResidual f) 0 (Ioo 0 (Real.pi / 2)) := by
      intro θ hθ
      have hmem : θ ∈ northernInterval := mem_northernInterval.mpr (Ioo_subset_Icc_self hθ)
      have h0 : θ ≠ 0 := ne_of_gt hθ.1
      have hsin : Real.sin θ ≠ 0 := sin_ne_zero_of_mem_northernInterval_of_ne_zero hmem h0
      simp only [Pi.zero_apply, eulerLagrangeResidual_def, circumferentialStress_of_ne_zero f h0]
      rw [← mul_eq_zero_iff_right hsin]
      have hdiv : f θ / Real.sin θ * Real.sin θ = f θ := div_mul_cancel₀ (f θ) hsin
      have hodeθ := heq θ hmem
      linear_combination hodeθ - hdiv
    have hres_all : EqOn (eulerLagrangeResidual f) 0 northernInterval :=
      eqOn_zero_northernInterval_of_eqOn_Ioo (continuousOn_eulerLagrangeResidual hf) hres_ioo
    rw [firstVariation_eq_ibp hf hdf, hbnd_end, sub_self, zero_mul, zero_sub]
    have hint0 : ∫ θ in (0 : ℝ)..(Real.pi / 2), eulerLagrangeResidual f θ * df θ = 0 := by
      have heq0 : EqOn (fun θ ↦ eulerLagrangeResidual f θ * df θ) (fun _ ↦ 0)
          (uIcc 0 (Real.pi / 2)) := by
        intro θ hθ
        rw [uIcc_of_le (le_of_lt zero_lt_half_pi)] at hθ
        have hresθ : eulerLagrangeResidual f θ = 0 := hres_all (mem_northernInterval.mpr hθ)
        dsimp only
        rw [hresθ, zero_mul]
      rw [integral_congr heq0, intervalIntegral.integral_zero]
    rw [hint0, neg_zero, mul_zero]

/-- Two-integral form of the first variation (`MinStressFlatMap.tex`, Eq. `\eqref{eq1}` before
dividing by `4π`). -/
theorem firstVariation_eq_four_pi_mul_add {f df : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hdf : IsAdmissibleProfile df) :
    firstVariation f df =
      4 * Real.pi *
        ((∫ θ in (0 : ℝ)..(Real.pi / 2),
            (derivWithin f northernInterval θ - 1) * Real.sin θ *
              derivWithin df northernInterval θ) +
          ∫ θ in (0 : ℝ)..(Real.pi / 2), circumferentialStress f θ * df θ) := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := le_of_lt zero_lt_half_pi
  have hc1 : ContinuousOn
      (fun θ ↦ (derivWithin f northernInterval θ - 1) * Real.sin θ *
        derivWithin df northernInterval θ)
      (Icc 0 (Real.pi / 2)) := by
    rw [← northernInterval_def]
    exact ((hf.continuousOn_derivWithin.sub (continuousOn_const (c := (1 : ℝ)))).mul
      Real.continuous_sin.continuousOn).mul hdf.continuousOn_derivWithin
  have hc2 : ContinuousOn (fun θ ↦ circumferentialStress f θ * df θ) (Icc 0 (Real.pi / 2)) := by
    rw [← northernInterval_def]
    exact (continuousOn_circumferentialStress hf).mul hdf.continuousOn
  rw [firstVariation_def,
    integral_add (hc1.intervalIntegrable_of_Icc hle) (hc2.intervalIntegrable_of_Icc hle)]

/-- Vanishing of the first variation is equivalent to the two-integral variational equation
(`MinStressFlatMap.tex`, Eq. `\eqref{eq1}`). -/
theorem firstVariation_eq_zero_iff_integral_eq {f df : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hdf : IsAdmissibleProfile df) :
    firstVariation f df = 0 ↔
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
          (derivWithin f northernInterval θ - 1) * Real.sin θ *
            derivWithin df northernInterval θ) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2), circumferentialStress f θ * df θ = 0 := by
  have h4pi : (4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [firstVariation_eq_four_pi_mul_add hf hdf, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left h4pi, fun h ↦ Or.inr h⟩

/-- Non-vacuity witness for `secondVariationForm`: the second variation is strictly positive at
the nonzero admissible profile `ggvProfile`. -/
theorem secondVariationForm_ggvProfile_pos : 0 < secondVariationForm ggvProfile := by
  refine lt_of_le_of_ne (secondVariationForm_nonneg ggvProfile) ?_
  intro hzero
  have heq := (secondVariationForm_eq_zero_iff isAdmissibleProfile_ggvProfile).mp hzero.symm
  have hpi : ggvProfile (Real.pi / 2) = 0 := heq half_pi_mem_northernInterval
  rw [ggvProfile_apply] at hpi
  exact zero_lt_half_pi.ne' hpi

/-- Non-vacuity witness for `firstVariation`: at the zero profile `0` in direction `ggvProfile`,
the first variation is strictly negative (`-4π (1 + π² / 8) < 0`). -/
theorem firstVariation_zero_ggvProfile_neg : firstVariation 0 ggvProfile < 0 := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := le_of_lt zero_lt_half_pi
  have hcongr :
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((derivWithin (0 : ℝ → ℝ) northernInterval θ - 1) * Real.sin θ *
            derivWithin ggvProfile northernInterval θ +
          circumferentialStress 0 θ * ggvProfile θ) =
      -(∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ + θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hle] at hθ
    have hmem : θ ∈ northernInterval := mem_northernInterval.mpr hθ
    have hd0 : derivWithin (0 : ℝ → ℝ) northernInterval θ = 0 := by simp
    have hdggv : derivWithin ggvProfile northernInterval θ = 1 := by
      have hfn : ggvProfile = id := funext ggvProfile_apply
      rw [hfn, derivWithin_id θ northernInterval (uniqueDiffOn_northernInterval θ hmem)]
    have hcirc0 : circumferentialStress 0 θ = -1 := by
      by_cases h0 : θ = 0
      · simp [radialRatio_def, h0]
      · simp [radialRatio_def, h0]
    rw [hd0, hdggv, hcirc0, ggvProfile_apply]
    ring
  rw [firstVariation_def, hcongr,
    integral_add (Real.continuous_sin.intervalIntegrable 0 (Real.pi / 2))
      (continuous_id'.intervalIntegrable 0 (Real.pi / 2))]
  have hsin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1 := by simp
  have hid : ∫ θ in (0 : ℝ)..(Real.pi / 2), θ = (Real.pi / 2) ^ 2 / 2 := by simp
  rw [hsin, hid]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith [sq_nonneg Real.pi]

end Papers.arxiv_2204_02798
