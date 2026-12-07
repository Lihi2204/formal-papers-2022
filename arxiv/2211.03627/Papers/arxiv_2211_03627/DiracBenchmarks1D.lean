module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v3), https://arxiv.org/abs/2211.03627v3, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2211_03627.AdjointRitz
public import Papers.arxiv_2211_03627.QuadratureLosses

/-!
# 1D Singular Benchmarks with Dirac Delta Sources (Sections 5.3 and 5.4)

Formalization of Sections 5.3 and 5.4 of Carlos Uriarte, David Pardo, Ignacio Muga, and Judit
Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for solving Partial Differential Equations using
Neural Networks* (`arXiv:2211.03627v3`, `main.tex`, lines 772–1070):

1. **Pure diffusion with Dirac delta source (`\label{section:Diffusion equation with a Dirac delta
   source}`, lines 772–914)**: singular forcing
   `fourDiracHalfH10 := (4 : ℝ) • diracHalfH10 ∉ L²(0, 1)`, piecewise-linear corner solution
   `cornerSolH10 : DirichletH10` with weak derivative `cornerDerivFun`, exact variational identity
   `⟪cornerSolH10, v⟫_ℝ = fourDiracHalfH10 v`, norms `‖cornerSolH10‖ = ‖fourDiracHalfH10‖ = 2`,
   optimal continuous Ritz loss `-2`, global `IsMinOn` uniqueness, D²RM fixed-point equivalence,
   non-membership in `H²(0, 1)`, and strict gap on smooth `Real.tanh` neural network lifts.
2. **Pure convection equation in ultraweak form (`\label{section:Advection equation in ultraweak
   formulation}`, lines 916–1070)**: ultraweak bilinear form
   `ultraweakConvectionBilin u v = -∫₀¹ u v'` on `UnitIntervalL2 × RightZeroH1`
   (`SatisfiesInfSupWith 1`, `IsAdjointNondegenerate`), integral trial-to-test operator
   `(T u)(x) = ∫ₓ¹ u(s) ds` with `-(T u)' = u`, exact step solution `advectionStepL2` and optimal
   test function `advectionOptTestFun` for `diracHalfRightZeroH1`, norms `√2 / 2`, Table 5 error
   identities `‖A' v - u*‖ = ‖v - T u*‖`, `(DRM)'` unique minimization and post-processing, D²RM
   fixed-point equivalence, and strict approximation gaps on smooth `Real.tanh` neural networks.

## Main declarations

* **Section 5.3**: `fourDiracHalfH10`,
  `not_exists_dirichletH10Forcing_eq_fourDiracHalfH10`, `cornerSolFun`,
  `cornerDerivFun`, `hasWeakLineDerivOn_cornerSolFun`,
  `cornerSolH10`, `dirichletH10ValueL_cornerSolH10_ae`,
  `dirichletH10DerivL_cornerSolH10_ae`, `dirichletH10EvalAt_cornerSolH10`,
  `inner_cornerSolH10_eq_fourDiracHalfH10`, `pgSolution_fourDiracHalfH10`,
  `norm_cornerSolH10`, `norm_fourDiracHalfH10`,
  `ritzFunctional_fourDiracHalfH10_cornerSolH10`,
  `isMinOn_ritzFunctional_fourDiracHalfH10_iff`,
  `doubleRitz_cornerSolH10_fixedPoint_iff`,
  `not_exists_dirichletH2_eq_cornerSolH10`,
  `annToDirichletH10_ne_cornerSolH10`.
* **Section 5.4**: `ultraweakConvectionBilin`,
  `ultraweakConvectionBilin_eq_neg_intervalIntegral`,
  `satisfiesInfSupWith_ultraweakConvectionBilin`,
  `isAdjointNondegenerate_ultraweakConvectionBilin`,
  `trialToTest_ultraweakConvectionBilin_apply`,
  `rightZeroH1EvalAt_trialToTest_ultraweakConvectionBilin`,
  `negDerivRightZero_trialToTest_ultraweakConvectionBilin`,
  `advectionStepFun`, `advectionOptTestFun`, `advectionStepL2`,
  `rightZeroH1EvalAt_invNegDerivRightZero_advectionStepL2`,
  `ultraweakConvectionBilin_advectionStepL2`,
  `pgSolution_ultraweakConvectionBilin_diracHalf`,
  `norm_advectionStepL2`, `norm_trialToTest_advectionStepL2`,
  `norm_negDerivRightZero_sub_advectionStepL2`,
  `relError_negDerivRightZero_eq`,
  `isMinOn_adjointRitzFunctional_convection_iff`,
  `postProcess_isMinOn_adjointRitzFunctional_convection`,
  `doubleRitz_ultraweakConvection_fixedPoint_iff`,
  `annToRightZeroH1_ne_trialToTest_advectionStepL2`,
  `annToUnitIntervalL2_ne_advectionStepL2`.

## Source correspondence

* `main.tex`, Section 5.3
  (`\label{section:Diffusion equation with a Dirac delta source}`, lines 772–914) and Section 5.4
  (`\label{section:Advection equation in ultraweak formulation}`, lines 916–1070).

## Formalization Notes

* Consistent with `GeneralizedRitz.lean` (Section 2.4(c)), `(T u)(x) = ∫ₓ¹ u(s) ds`
  (`\label{trial-to-test convection}`, line 928) and `v* = T u*` hold on `H¹₀)(0, 1)` when endowed
  with the homogeneous derivative inner product `⟪v₁, v₂⟫ = ∫₀¹ v₁'(x) v₂'(x) dx`
  (`RightZeroH1`), under which `A' = -d/dx` is a linear isometry onto `L²(0, 1)` and
  `‖A' v - u*‖_{L²} / ‖u*‖_{L²} = ‖v - T u*‖_V / ‖T u*‖_V`
  (`relError_negDerivRightZero_eq`).
-/

public section
noncomputable section
namespace Papers.arxiv_2211_03627

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

local instance instIsFiniteMeasureΩ₁Bench : IsFiniteMeasure (volume.restrict (Ω₁ : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma intervalIntegral_twoStep_mul_gradient (c₁ c₂ : ℝ) (w : TauCeti.W1p volume Ω₁ 2) :
    ∫ x in (0 : ℝ)..1, (if x < 1 / 2 then c₁ else c₂) * TauCeti.W1p.gradient w x =
      c₁ * (TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨1 / 2, by norm_num⟩ -
          TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨0, left_mem_Icc.mpr zero_le_one⟩) +
        c₂ * (TauCeti.W1p.intervalRepresentativeL zero_lt_one w
            ⟨1, right_mem_Icc.mpr zero_le_one⟩ -
          TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨1 / 2, by norm_num⟩) := by
  let φ : ℝ → ℝ := fun x ↦ if x < 1 / 2 then c₁ else c₂
  have hφ_meas : Measurable φ := Measurable.ite measurableSet_Iio measurable_const measurable_const
  let B : ℝ := max ‖c₁‖ ‖c₂‖
  have hB : ∀ x, ‖φ x‖ ≤ B := fun x ↦ by
    dsimp only [φ, B]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hw_int : IntegrableOn (TauCeti.W1p.gradient w : ℝ → ℝ) (Ioo 0 1) volume :=
    (Lp.memLp (TauCeti.W1p.gradient w)).integrable (by norm_num)
  have hprod_int : IntegrableOn (fun x ↦ φ x * TauCeti.W1p.gradient w x) (Ioo 0 1) volume := by
    refine Integrable.mono' (hw_int.norm.const_mul B)
      (hφ_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)))
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  have hprod_I : IntervalIntegrable (fun x ↦ φ x * TauCeti.W1p.gradient w x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hprod_int
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hprod_I.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (Icc_subset_uIcc (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1))))
    (hprod_I.mono_set (uIcc_subset_uIcc
      (Icc_subset_uIcc (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)) right_mem_uIcc))
  have hleft : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), φ x * TauCeti.W1p.gradient w x =
      c₁ * (TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨1 / 2, by norm_num⟩ -
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
    have h1 : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) (1 / 2 : ℝ) →
        φ x * TauCeti.W1p.gradient w x = c₁ * TauCeti.W1p.gradient w x := by
      filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with x hne hx
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      dsimp only [φ]; rw [ite_eq_left (lt_of_le_of_ne hx.2 hne)]
    rw [intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_const_mul,
      TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨1 / 2, by norm_num⟩]
  have hright : ∫ x in (1 / 2 : ℝ)..1, φ x * TauCeti.W1p.gradient w x =
      c₂ * (TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨1, right_mem_Icc.mpr zero_le_one⟩ -
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨1 / 2, by norm_num⟩) := by
    have h2 : ∀ᵐ x ∂volume, x ∈ uIoc (1 / 2 : ℝ) 1 →
        φ x * TauCeti.W1p.gradient w x = c₂ * TauCeti.W1p.gradient w x := by
      filter_upwards with x hx
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      dsimp only [φ]; rw [ite_eq_right (not_lt.mpr hx.1.le)]
    rw [intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_const_mul,
      TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w
        ⟨1 / 2, by norm_num⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩]
  change ∫ x in (0 : ℝ)..1, φ x * TauCeti.W1p.gradient w x = _
  rw [← hsplit, hleft, hright]

/-! ### 1. Pure Diffusion with Dirac Delta Source (Section 5.3) -/

section DiffusionDiracDelta

/-- Singular right-hand side `l = 4 δ_{1/2}` (`v ↦ 4 * v(1 / 2)`) in `StrongDual ℝ DirichletH10`. -/
def fourDiracHalfH10 : StrongDual ℝ DirichletH10 := (4 : ℝ) • diracHalfH10
lemma fourDiracHalfH10_def : fourDiracHalfH10 = (4 : ℝ) • diracHalfH10 := by rfl
@[simp, grind =] lemma fourDiracHalfH10_apply (v : DirichletH10) :
    fourDiracHalfH10 v = 4 * diracHalfH10 v := by
  rw [fourDiracHalfH10_def, smul_apply, smul_eq_mul]

/-- Point-evaluation formula `fourDiracHalfH10 v = 4 * v(1 / 2)` via `dirichletH10EvalAt`. -/
theorem fourDiracHalfH10_eq_eval (v : DirichletH10) :
    fourDiracHalfH10 v = 4 * dirichletH10EvalAt ⟨1 / 2, by norm_num⟩ v := by
  rw [fourDiracHalfH10_apply, diracHalfH10_def]

/-- `fourDiracHalfH10` is a nonzero element of `StrongDual ℝ DirichletH10`. -/
theorem fourDiracHalfH10_ne_zero : fourDiracHalfH10 ≠ 0 := by
  rw [fourDiracHalfH10_def]; exact smul_ne_zero (by norm_num) diracHalfH10_ne_zero

/-- **Singular source outside `L²(0, 1)`**: `dirichletH10Forcing f ≠ fourDiracHalfH10`. -/
theorem not_exists_dirichletH10Forcing_eq_fourDiracHalfH10 :
    ¬ ∃ f : UnitIntervalL2, dirichletH10Forcing f = fourDiracHalfH10 := by
  rintro ⟨f, hf⟩
  refine not_exists_dirichletH10Forcing_eq_diracHalfH10 ⟨(1 / 4 : ℝ) • f, ?_⟩
  ext u; have hu := DFunLike.congr_fun hf u
  rw [dirichletH10Forcing_apply, fourDiracHalfH10_apply] at hu
  rw [dirichletH10Forcing_apply, real_inner_smul_left, hu]; ring

/-- Analytic piecewise-linear corner solution. -/
def cornerSolFun (x : ℝ) : ℝ := if x ≤ 1 / 2 then 2 * x else 2 * (1 - x)
lemma cornerSolFun_def (x : ℝ) :
    cornerSolFun x = if x ≤ 1 / 2 then 2 * x else 2 * (1 - x) := by rfl

/-- Evaluation of `cornerSolFun` on `x ≤ 1 / 2`: `cornerSolFun x = 2 * x`. -/
theorem cornerSolFun_of_le {x : ℝ} (hx : x ≤ 1 / 2) : cornerSolFun x = 2 * x := by
  rw [cornerSolFun_def, ite_eq_left hx]
/-- Evaluation of `cornerSolFun` on `x < 1 / 2`: `cornerSolFun x = 2 * x`. -/
theorem cornerSolFun_of_lt {x : ℝ} (hx : x < 1 / 2) : cornerSolFun x = 2 * x :=
  cornerSolFun_of_le hx.le
/-- Evaluation of `cornerSolFun` on `1 / 2 < x`: `cornerSolFun x = 2 * (1 - x)`. -/
theorem cornerSolFun_of_gt {x : ℝ} (hx : 1 / 2 < x) : cornerSolFun x = 2 * (1 - x) := by
  rw [cornerSolFun_def, ite_eq_right (not_le.mpr hx)]

/-- Global absolute-value representation `cornerSolFun x = 1 - |2 * x - 1|`. -/
theorem cornerSolFun_eq_one_sub_abs (x : ℝ) : cornerSolFun x = 1 - |2 * x - 1| := by
  rw [cornerSolFun_def]; split_ifs with hx
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

@[simp, grind =] theorem cornerSolFun_zero : cornerSolFun 0 = 0 := by
  rw [cornerSolFun_of_le (by norm_num), mul_zero]
@[simp, grind =] theorem cornerSolFun_one : cornerSolFun 1 = 0 := by
  rw [cornerSolFun_of_gt (by norm_num), sub_self, mul_zero]
@[grind =] theorem cornerSolFun_half : cornerSolFun (1 / 2) = 1 := by
  rw [cornerSolFun_of_le le_rfl]; norm_num

/-- Continuity of `cornerSolFun` on `ℝ`. -/
theorem continuous_cornerSolFun : Continuous cornerSolFun := by
  rw [funext cornerSolFun_eq_one_sub_abs]
  exact continuous_const.sub (((continuous_const.mul continuous_id).sub continuous_const).abs)

/-- Piecewise-constant weak derivative (`2` on `x < 1 / 2`, `-2` on `x ≥ 1 / 2`) of
`cornerSolFun`. -/
def cornerDerivFun (x : ℝ) : ℝ := if x < 1 / 2 then 2 else -2
lemma cornerDerivFun_def (x : ℝ) : cornerDerivFun x = if x < 1 / 2 then 2 else -2 := by rfl
/-- Evaluation of `cornerDerivFun` on `x < 1 / 2`: `cornerDerivFun x = 2`. -/
theorem cornerDerivFun_of_lt {x : ℝ} (hx : x < 1 / 2) : cornerDerivFun x = 2 := by
  rw [cornerDerivFun_def, ite_eq_left hx]
/-- Evaluation of `cornerDerivFun` on `1 / 2 ≤ x`: `cornerDerivFun x = -2`. -/
theorem cornerDerivFun_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : cornerDerivFun x = -2 := by
  rw [cornerDerivFun_def, ite_eq_right (not_lt.mpr hx)]

private lemma measurable_cornerDerivFun : Measurable cornerDerivFun :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const
private lemma norm_cornerDerivFun_le (x : ℝ) : ‖cornerDerivFun x‖ ≤ 2 := by
  rw [cornerDerivFun_def]; split_ifs <;> norm_num
private lemma memLp_cornerDerivFun : MemLp cornerDerivFun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  MemLp.of_bound measurable_cornerDerivFun.aestronglyMeasurable 2
    (ae_of_all _ norm_cornerDerivFun_le)
private lemma integrableOn_cornerDerivFun : IntegrableOn cornerDerivFun (Ioo (0 : ℝ) 1) volume :=
  memLp_cornerDerivFun.integrable (by norm_num)
private lemma intervalIntegrable_cornerDerivFun :
    IntervalIntegrable cornerDerivFun volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 integrableOn_cornerDerivFun

/-- Primitive identity `∫ s in 0..t, cornerDerivFun s = cornerSolFun t` for all `t ∈ [0, 1]`. -/
theorem intervalIntegral_cornerDerivFun {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, cornerDerivFun s = cornerSolFun t := by
  have hI : IntervalIntegrable cornerDerivFun volume 0 t :=
    intervalIntegrable_cornerDerivFun.mono_set
      (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
  rcases le_or_gt t (1 / 2) with hle | hgt
  · have h1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t → cornerDerivFun s = 2 := by
      filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with s hne hs
      rw [uIoc_of_le ht.1] at hs
      exact cornerDerivFun_of_lt (lt_of_le_of_ne (hs.2.trans hle) hne)
    rw [intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_const, smul_eq_mul,
      cornerSolFun_of_le hle]; ring
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨by norm_num, hgt.le⟩)))
      (hI.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨by norm_num, hgt.le⟩) right_mem_uIcc))
    have hleft : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), cornerDerivFun s = 1 := by
      have h1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) (1 / 2 : ℝ) → cornerDerivFun s = 2 := by
        filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with s hne hs
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
        exact cornerDerivFun_of_lt (lt_of_le_of_ne hs.2 hne)
      rw [intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    have hright : ∫ s in (1 / 2 : ℝ)..t, cornerDerivFun s = 1 - 2 * t := by
      have h2 : ∀ᵐ s ∂volume, s ∈ uIoc (1 / 2 : ℝ) t → cornerDerivFun s = -2 := by
        filter_upwards with s hs
        rw [uIoc_of_le hgt.le] at hs; exact cornerDerivFun_of_ge hs.1.le
      rw [intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hsplit, hleft, hright, cornerSolFun_of_gt hgt]; ring

/-- `cornerSolFun` has weak line derivative `cornerDerivFun` on `Ω₁ = (0, 1)`. -/
theorem hasWeakLineDerivOn_cornerSolFun :
    TauCeti.HasWeakLineDerivOn volume Ω₁ cornerSolFun cornerDerivFun 1 := by
  refine (TauCeti.hasWeakLineDerivOn_intervalIntegral_left integrableOn_cornerDerivFun).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact intervalIntegral_cornerDerivFun (Ioo_subset_Icc_self ht)

private lemma memLp_cornerSolFun : MemLp cornerSolFun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_unitInterval_of_continuousOn continuous_cornerSolFun.continuousOn

private lemma hasWeakFDerivOn_cornerSolFun :
    TauCeti.HasWeakFDerivOn volume Ω₁ (memLp_cornerSolFun.toLp cornerSolFun)
      (fun x ↦ innerSL ℝ (memLp_cornerDerivFun.toLp cornerDerivFun x)) := by
  refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hsmul := hasWeakLineDerivOn_cornerSolFun.smul_direction v
  simp only [smul_eq_mul, mul_one] at hsmul
  refine (hsmul.congr_ae memLp_cornerSolFun.coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [memLp_cornerDerivFun.coeFn_toLp] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

private def cornerSolW1p : TauCeti.W1p volume Ω₁ 2 :=
  TauCeti.W1p.mk (memLp_cornerSolFun.toLp cornerSolFun)
    (memLp_cornerDerivFun.toLp cornerDerivFun) hasWeakFDerivOn_cornerSolFun

private lemma intervalRepresentativeL_cornerSolW1p (t : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one cornerSolW1p t = cornerSolFun t.1 := by
  let wc : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun s ↦ cornerSolFun s.1, continuous_cornerSolFun.continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one cornerSolW1p = wc := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one cornerSolW1p wc, cornerSolW1p,
      TauCeti.W1p.value_mk]
    filter_upwards [memLp_cornerSolFun.coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
      with x hx hmx
    change memLp_cornerSolFun.toLp cornerSolFun x = cornerSolFun (projIcc 0 1 zero_le_one x)
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmx)]; exact hx
  rw [hrep]; rfl

private lemma intervalTraceL_cornerSolW1p :
    TauCeti.W1p.intervalTraceL zero_lt_one cornerSolW1p = 0 := by
  rw [TauCeti.W1p.intervalTraceL_apply]
  exact Prod.ext
    ((intervalRepresentativeL_cornerSolW1p ⟨0, left_mem_Icc.mpr zero_le_one⟩).trans
      cornerSolFun_zero)
    ((intervalRepresentativeL_cornerSolW1p ⟨1, right_mem_Icc.mpr zero_le_one⟩).trans
      cornerSolFun_one)

private lemma cornerSolW1p_mem_w1p0 : cornerSolW1p ∈ TauCeti.w1p0Submodule volume Ω₁ 2 :=
  (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one
    cornerSolW1p).2 intervalTraceL_cornerSolW1p

/-- The exact corner solution `u* ∈ DirichletH10` of `-u'' = 4 δ_{1/2}` with homogeneous Dirichlet
boundary conditions `u*(0) = u*(1) = 0`. -/
def cornerSolH10 : DirichletH10 := ⟨⟨cornerSolW1p, cornerSolW1p_mem_w1p0⟩⟩

/-- Homogeneous endpoint trace identity `intervalTraceL = (0, 0)` for `cornerSolH10`. -/
theorem intervalTraceL_cornerSolH10 :
    TauCeti.W1p.intervalTraceL zero_lt_one (cornerSolH10.toW1p0 : TauCeti.W1p volume Ω₁ 2) = 0 :=
  intervalTraceL_cornerSolW1p

/-- Almost-everywhere value representative of `cornerSolH10` on `(0, 1)`. -/
theorem dirichletH10ValueL_cornerSolH10_ae :
    (dirichletH10ValueL cornerSolH10 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] cornerSolFun := by
  rw [dirichletH10ValueL_apply]
  change (TauCeti.W1p.value cornerSolW1p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] cornerSolFun
  rw [cornerSolW1p, TauCeti.W1p.value_mk]; exact memLp_cornerSolFun.coeFn_toLp

/-- Almost-everywhere weak-derivative representative of `cornerSolH10` on `(0, 1)`. -/
theorem dirichletH10DerivL_cornerSolH10_ae :
    (dirichletH10DerivL cornerSolH10 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      cornerDerivFun := by
  rw [dirichletH10DerivL_apply]
  change (TauCeti.W1p.gradient cornerSolW1p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
    cornerDerivFun
  rw [cornerSolW1p, TauCeti.W1p.gradient_mk]; exact memLp_cornerDerivFun.coeFn_toLp

/-- Continuous representative evaluation `dirichletH10EvalAt t cornerSolH10 = cornerSolFun t.1` for
every `t ∈ [0, 1]`. -/
@[grind =] theorem dirichletH10EvalAt_cornerSolH10 (t : Icc (0 : ℝ) 1) :
    dirichletH10EvalAt t cornerSolH10 = cornerSolFun t.1 := by
  rw [dirichletH10EvalAt_apply]; exact intervalRepresentativeL_cornerSolW1p t

/-- Midpoint Dirac evaluation `diracHalfH10 cornerSolH10 = 1`. -/
@[grind =] theorem diracHalfH10_cornerSolH10 : diracHalfH10 cornerSolH10 = 1 := by
  rw [diracHalfH10_def, dirichletH10EvalAt_cornerSolH10, cornerSolFun_half]

/-- Forcing evaluation `fourDiracHalfH10 cornerSolH10 = 4`. -/
@[grind =] theorem fourDiracHalfH10_cornerSolH10 : fourDiracHalfH10 cornerSolH10 = 4 := by
  rw [fourDiracHalfH10_apply, diracHalfH10_cornerSolH10, mul_one]

/-- **Variational solution identity**: for every `v : DirichletH10`,
`⟪cornerSolH10, v⟫_ℝ = fourDiracHalfH10 v`. -/
theorem inner_cornerSolH10_eq_fourDiracHalfH10 (v : DirichletH10) :
    ⟪cornerSolH10, v⟫_ℝ = fourDiracHalfH10 v := by
  let vw : TauCeti.W1p volume Ω₁ 2 := v.toW1p0
  rw [DirichletH10.inner_eq_intervalIntegral]
  have hae : (fun x ↦ TauCeti.W1p.gradient (cornerSolH10.toW1p0 : TauCeti.W1p volume Ω₁ 2) x *
        TauCeti.W1p.gradient vw x) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun x ↦ (if x < 1 / 2 then (2 : ℝ) else -2) * TauCeti.W1p.gradient vw x := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [dirichletH10DerivL_apply cornerSolH10 ▸ dirichletH10DerivL_cornerSolH10_ae]
      with x hx; rw [hx, cornerDerivFun_def]
  have hcongr : ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient (cornerSolH10.toW1p0 : TauCeti.W1p volume Ω₁ 2) x *
          TauCeti.W1p.gradient vw x =
      ∫ x in (0 : ℝ)..1, (if x < 1 / 2 then (2 : ℝ) else -2) * TauCeti.W1p.gradient vw x :=
    intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_Ioc).mp hae |>.mono fun x hx hmem ↦
        hx (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hmem))
  have htr : TauCeti.W1p.intervalTraceL zero_lt_one vw = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one v.toW1p0.2
  have h0 : TauCeti.W1p.intervalRepresentativeL zero_lt_one vw
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    simpa [TauCeti.W1p.intervalTraceL_apply] using congrArg Prod.fst htr
  have h1' : TauCeti.W1p.intervalRepresentativeL zero_lt_one vw
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
    simpa [TauCeti.W1p.intervalTraceL_apply] using congrArg Prod.snd htr
  rw [hcongr, intervalIntegral_twoStep_mul_gradient 2 (-2) vw, h0, h1', fourDiracHalfH10_apply,
    diracHalfH10_apply]; ring

/-- Riesz representative `(rieszOp DirichletH10).symm fourDiracHalfH10 = cornerSolH10`. -/
theorem rieszOp_symm_fourDiracHalfH10 :
    (rieszOp DirichletH10).symm fourDiracHalfH10 = cornerSolH10 := by
  apply (rieszOp DirichletH10).injective; ext v
  rw [LinearIsometryEquiv.apply_symm_apply, rieszOp_apply_apply,
    inner_cornerSolH10_eq_fourDiracHalfH10]

/-- Exact Petrov–Galerkin solution identity on `DirichletH10` for `fourDiracHalfH10`. -/
theorem pgSolution_fourDiracHalfH10 :
    pgSolution (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        (satisfiesInfSupWith_innerSL DirichletH10)
        (isAdjointNondegenerate_innerSL DirichletH10) fourDiracHalfH10 = cornerSolH10 := by
  rw [pgSolution_innerSL, rieszOp_symm_fourDiracHalfH10]

/-- Squared Dirichlet energy norm `‖cornerSolH10‖ ^ 2 = 4`. -/
theorem norm_cornerSolH10_sq : ‖cornerSolH10‖ ^ 2 = 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_cornerSolH10_eq_fourDiracHalfH10,
    fourDiracHalfH10_cornerSolH10]
/-- Exact Dirichlet energy norm `‖cornerSolH10‖ = 2`. -/
@[grind =] theorem norm_cornerSolH10 : ‖cornerSolH10‖ = 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [norm_cornerSolH10_sq]; norm_num
/-- Exact dual norm `‖fourDiracHalfH10‖ = 2` in `StrongDual ℝ DirichletH10`. -/
@[grind =] theorem norm_fourDiracHalfH10 : ‖fourDiracHalfH10‖ = 2 := by
  rw [← norm_rieszOp_symm, rieszOp_symm_fourDiracHalfH10, norm_cornerSolH10]
/-- Exact dual norm `‖diracHalfH10‖ = 1 / 2` in `StrongDual ℝ DirichletH10`. -/
@[grind =] theorem norm_diracHalfH10 : ‖diracHalfH10‖ = 1 / 2 := by
  have h := norm_fourDiracHalfH10
  rw [← norm_rieszOp_symm, fourDiracHalfH10_def, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num), norm_rieszOp_symm] at h; linarith
/-- Non-degeneracy: `cornerSolH10 ≠ 0`. -/
theorem cornerSolH10_ne_zero : cornerSolH10 ≠ 0 := by
  intro h0; have hnorm := norm_cornerSolH10; rw [h0, norm_zero] at hnorm; norm_num at hnorm

/-- **Optimal continuous Ritz loss**: `ritzFunctional fourDiracHalfH10 cornerSolH10 = -2`. -/
theorem ritzFunctional_fourDiracHalfH10_cornerSolH10 :
    ritzFunctional fourDiracHalfH10 cornerSolH10 = -2 := by
  rw [ritzFunctional_def, norm_cornerSolH10_sq, fourDiracHalfH10_cornerSolH10]; norm_num

/-- Quadratic energy gap `ritzFunctional fourDiracHalfH10 u - (-2) =
(1 / 2) * ‖u - cornerSolH10‖ ^ 2`. -/
theorem ritzFunctional_fourDiracHalfH10_sub (u : DirichletH10) :
    ritzFunctional fourDiracHalfH10 u - (-2) = (1 / 2 : ℝ) * ‖u - cornerSolH10‖ ^ 2 := by
  have h := ritzFunctional_sub_rieszOp_symm fourDiracHalfH10 u
  rw [rieszOp_symm_fourDiracHalfH10, norm_fourDiracHalfH10] at h; linarith

/-- Global minimizer characterization of `cornerSolH10` for `ritzFunctional fourDiracHalfH10`. -/
theorem isMinOn_ritzFunctional_fourDiracHalfH10_iff (u : DirichletH10) :
    IsMinOn (ritzFunctional fourDiracHalfH10) Set.univ u ↔ u = cornerSolH10 := by
  rw [isMinOn_ritzFunctional_iff, rieszOp_symm_fourDiracHalfH10]
/-- Unique global minimizer of `ritzFunctional fourDiracHalfH10` over `DirichletH10`. -/
theorem existsUnique_isMinOn_ritzFunctional_fourDiracHalfH10 :
    ∃! u : DirichletH10, IsMinOn (ritzFunctional fourDiracHalfH10) Set.univ u :=
  existsUnique_isMinOn_ritzFunctional fourDiracHalfH10
/-- Optimal inner Ritz loss `innerRitzFunctional (innerSL ℝ) cornerSolH10 cornerSolH10 = -2`. -/
theorem innerRitzFunctional_cornerSolH10 :
    innerRitzFunctional (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        cornerSolH10 cornerSolH10 = -2 := by
  rw [innerRitzFunctional_def, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    norm_cornerSolH10_sq]; norm_num

/-- **D²RM fixed-point equivalence** : when `(id : DirichletH10 → DirichletH10) ∈ M`,
`(u, id)` is a simultaneous inner–outer minimizer if and only if `u = cornerSolH10`. -/
theorem doubleRitz_cornerSolH10_fixedPoint_iff {M : Set (DirichletH10 → DirichletH10)}
    (hM : (id : DirichletH10 → DirichletH10) ∈ M) (u : DirichletH10) :
    (IsMinOn (fun τ : DirichletH10 → DirichletH10 ↦
        innerRitzFunctional (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) u (τ u)) M id ∧
      IsMinOn (fun w : DirichletH10 ↦ ritzFunctional fourDiracHalfH10 (id w)) Set.univ u) ↔
      u = cornerSolH10 := by
  have hid : (trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) :
      DirichletH10 → DirichletH10) = id := funext trialToTest_innerSL_apply
  have htrial : (trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) :
      DirichletH10 → DirichletH10) ∈ M := hid ▸ hM
  have hiff := doubleRitz_fixedPoint_trialToTest_iff (satisfiesInfSupWith_innerSL DirichletH10)
    (isAdjointNondegenerate_innerSL DirichletH10) fourDiracHalfH10 htrial u
  simpa only [hid, pgSolution_fourDiracHalfH10] using hiff

/-- Unconditional D²RM fixed-point optimality over `M = Set.univ` at `(cornerSolH10, id)`. -/
theorem doubleRitz_cornerSolH10_fixedPoint_univ :
    IsMinOn (fun τ : DirichletH10 → DirichletH10 ↦
        innerRitzFunctional (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
          cornerSolH10 (τ cornerSolH10)) Set.univ id ∧
      IsMinOn (fun w : DirichletH10 ↦ ritzFunctional fourDiracHalfH10 (id w))
        Set.univ cornerSolH10 :=
  (doubleRitz_cornerSolH10_fixedPoint_iff (Set.mem_univ _) cornerSolH10).mpr rfl

/-- `cornerSolFun` has a derivative jump `2 ≠ -2` at `x = 1 / 2` and therefore does not belong to
`W^{2,2}(0, 1)`. -/
theorem not_exists_wkp_two_value_ae_eq_cornerSolFun :
    ¬ ∃ w : TauCeti.Wkp volume Ω₁ 2 2,
      (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] cornerSolFun := by
  have hL : Tendsto (deriv cornerSolFun) (nhdsWithin (1 / 2 : ℝ) (Iio (1 / 2))) (nhds (2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1 / 2)
    have heq : cornerSolFun =ᶠ[nhds x] fun t ↦ 2 * t := by
      filter_upwards [Iio_mem_nhds hx] with t (ht : t < 1 / 2); exact cornerSolFun_of_lt ht
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact hd.deriv.symm
  have hR : Tendsto (deriv cornerSolFun) (nhdsWithin (1 / 2 : ℝ) (Ioi (1 / 2)))
      (nhds (-2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 / 2 < x)
    have heq : cornerSolFun =ᶠ[nhds x] fun t ↦ 2 * (1 - t) := by
      filter_upwards [Ioi_mem_nhds hx] with t (ht : 1 / 2 < t); exact cornerSolFun_of_gt ht
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) x := by
      simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul (2 : ℝ)
    exact hd.deriv.symm
  exact TauCeti.Wkp.not_exists_value_ae_eq_of_deriv_jump (p := 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    continuous_cornerSolFun.continuousOn continuous_cornerSolFun.continuousOn hL hR (by norm_num)

/-- **Inapplicability of the strong `H²` formulation**: `cornerSolH10` does not lie in the image of
`dirichletH2ToH10L : DirichletH2 →L[ℝ] DirichletH10`. -/
theorem not_exists_dirichletH2_eq_cornerSolH10 :
    ¬ ∃ w : DirichletH2, dirichletH2ToH10L w = cornerSolH10 := by
  rintro ⟨w, hw⟩
  have hval : TauCeti.Wkp.value 2 w.toWkp = dirichletH10ValueL cornerSolH10 := by
    rw [← hw, dirichletH10ValueL_apply, dirichletH2ToH10L_apply_toW1p0,
      TauCeti.Wkp.value_lowerOrder_one]
  refine not_exists_wkp_two_value_ae_eq_cornerSolFun ⟨w.toWkp, ?_⟩
  rw [hval]; exact dirichletH10ValueL_cornerSolH10_ae

/-- Smooth `Real.tanh` neural network lifts `annToDirichletH10 Φ hΦ` lie in `DirichletH2` and
therefore never attain the nonsmooth corner solution `cornerSolH10`. -/
theorem annToDirichletH10_ne_cornerSolH10 (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    annToDirichletH10 Φ hΦ ≠ cornerSolH10 := fun h ↦
  not_exists_dirichletH2_eq_cornerSolH10
    ⟨annToDirichletH2 Φ hΦ, (dirichletH2ToH10L_annToDirichletH2 Φ hΦ).trans h⟩

/-- Every smooth `Real.tanh` trial network lift has Ritz loss strictly greater than the `-2`
continuous optimum. -/
theorem neg_two_lt_ritzFunctional_annToDirichletH10 (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    -2 < ritzFunctional fourDiracHalfH10 (annToDirichletH10 Φ hΦ) := by
  have hgap := ritzFunctional_fourDiracHalfH10_sub (annToDirichletH10 Φ hΦ)
  have hpos : 0 < ‖annToDirichletH10 Φ hΦ - cornerSolH10‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (annToDirichletH10_ne_cornerSolH10 Φ hΦ)))
  linarith

end DiffusionDiracDelta

/-! ### 2. Pure Convection Equation in Ultraweak Form (Section 5.4) -/

section UltraweakConvection

/-- Ultraweak convection bilinear form `b(u, v) := ⟪u, -v'⟫_{L²}` on
`UnitIntervalL2 × RightZeroH1`. -/
def ultraweakConvectionBilin : UnitIntervalL2 →L[ℝ] RightZeroH1 →L[ℝ] ℝ :=
  ultraweakBilin negDerivRightZero.toLinearIsometry.toContinuousLinearMap
lemma ultraweakConvectionBilin_def :
    ultraweakConvectionBilin =
      ultraweakBilin negDerivRightZero.toLinearIsometry.toContinuousLinearMap := by rfl
@[simp, grind =] theorem ultraweakConvectionBilin_apply (u : UnitIntervalL2) (v : RightZeroH1) :
    ultraweakConvectionBilin u v = ⟪u, negDerivRightZero v⟫_ℝ := by
  rw [ultraweakConvectionBilin_def, ultraweakBilin_apply]; rfl

/-- Verbatim interval-integral representation `ultraweakConvectionBilin u v = -∫₀¹ u(x) v'(x) dx`
matching `b(u, v) := -∫₀¹ u v'` (eq. (925)). -/
theorem ultraweakConvectionBilin_eq_neg_intervalIntegral (u : UnitIntervalL2) (v : RightZeroH1) :
    ultraweakConvectionBilin u v =
      -∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * TauCeti.W1p.gradient v.toW1p x := by
  rw [ultraweakConvectionBilin_apply, negDerivRightZero_apply, inner_neg_right,
    inner_unitIntervalL2_eq_intervalIntegral]

/-- Inner-product preservation `⟪v₁, v₂⟫ = ⟪-v₁', -v₂'⟫_{L²}` on `RightZeroH1`. -/
theorem rightZeroH1_inner_eq_map (v₁ v₂ : RightZeroH1) :
    ⟪v₁, v₂⟫_ℝ =
      ⟪negDerivRightZero.toLinearIsometry.toContinuousLinearMap v₁,
        negDerivRightZero.toLinearIsometry.toContinuousLinearMap v₂⟫_ℝ :=
  (negDerivRightZero.inner_map_map v₁ v₂).symm
/-- Isometric dual-norm identity `‖ultraweakConvectionBilin u‖ = ‖u‖`. -/
@[grind =] theorem norm_ultraweakConvectionBilin_apply (u : UnitIntervalL2) :
    ‖ultraweakConvectionBilin u‖ = ‖u‖ := by
  rw [ultraweakConvectionBilin_def]
  exact norm_ultraweakBilin_apply_of_inner_eq rightZeroH1_inner_eq_map
    negDerivRightZero.surjective.denseRange u
/-- Trial inf–sup stability `ultraweakConvectionBilin.SatisfiesInfSupWith 1`. -/
theorem satisfiesInfSupWith_ultraweakConvectionBilin :
    ultraweakConvectionBilin.SatisfiesInfSupWith 1 := by
  rw [ultraweakConvectionBilin_def]
  exact satisfiesInfSupWith_ultraweakBilin_of_inner_eq rightZeroH1_inner_eq_map
    negDerivRightZero.surjective.denseRange
/-- Adjoint nondegeneracy of `ultraweakConvectionBilin`. -/
theorem isAdjointNondegenerate_ultraweakConvectionBilin :
    ultraweakConvectionBilin.IsAdjointNondegenerate := by
  rw [ultraweakConvectionBilin_def]
  exact isAdjointNondegenerate_ultraweakBilin_of_inner_eq rightZeroH1_inner_eq_map

/-- Identification of `trialToTest ultraweakConvectionBilin` with `negDerivRightZero.symm`. -/
theorem trialToTest_ultraweakConvectionBilin_eq_symm :
    trialToTest ultraweakConvectionBilin =
      negDerivRightZero.symm.toLinearIsometry.toContinuousLinearMap := by
  rw [ultraweakConvectionBilin_def]; exact trialToTest_ultraweakBilin_eq_symm negDerivRightZero
/-- Pointwise evaluation `trialToTest ultraweakConvectionBilin u = invNegDerivRightZero u`. -/
@[grind =] theorem trialToTest_ultraweakConvectionBilin_apply (u : UnitIntervalL2) :
    trialToTest ultraweakConvectionBilin u = invNegDerivRightZero u := by
  rw [trialToTest_ultraweakConvectionBilin_eq_symm, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, negDerivRightZero_symm_apply]
/-- **Integral trial-to-test formula (`\label{trial-to-test convection}`, eq. (928))**: for every
`u ∈ L²(0, 1)` and `x ∈ [0, 1]`, `(T u)(x) = ∫ₓ¹ u(s) ds`. -/
@[grind =] theorem rightZeroH1EvalAt_trialToTest_ultraweakConvectionBilin (x : Icc (0 : ℝ) 1)
    (u : UnitIntervalL2) :
    rightZeroH1EvalAt x (trialToTest ultraweakConvectionBilin u) =
      ∫ s in x.1..1, (u : ℝ → ℝ) s := by
  rw [trialToTest_ultraweakConvectionBilin_apply, rightZeroH1EvalAt_invNegDerivRightZero]
/-- Post-processing identity `-(T u)' = u` (`negDerivRightZero (trialToTest ... u) = u`). -/
@[grind =] theorem negDerivRightZero_trialToTest_ultraweakConvectionBilin (u : UnitIntervalL2) :
    negDerivRightZero (trialToTest ultraweakConvectionBilin u) = u := by
  rw [trialToTest_ultraweakConvectionBilin_apply, ← negDerivRightZero_symm_apply,
    negDerivRightZero.apply_symm_apply]
/-- Norm isometry `‖trialToTest ultraweakConvectionBilin u‖ = ‖u‖` for all `u : UnitIntervalL2`. -/
@[grind =] theorem norm_trialToTest_ultraweakConvectionBilin (u : UnitIntervalL2) :
    ‖trialToTest ultraweakConvectionBilin u‖ = ‖u‖ := by
  rw [norm_trialToTest_eq, norm_ultraweakConvectionBilin_apply]

/-- `diracHalfRightZeroH1` is not represented in `L²(0, 1)` (`δ_{1/2} ∉ L²(0, 1)`). -/
theorem not_exists_unitIntervalL2_eq_diracHalfRightZeroH1 :
    ¬ ∃ f : UnitIntervalL2, ∀ v : RightZeroH1,
      diracHalfRightZeroH1 v = ⟪f, rightZeroH1ValueL v⟫_ℝ := by
  rintro ⟨f, hf⟩
  refine not_exists_unitIntervalL2_eq_diracHalfH10 ⟨f, fun u ↦ ?_⟩
  have htr : (TauCeti.W1p.intervalTraceL zero_lt_one (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)).2 = 0 :=
    by rw [TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.toW1p0.2,
      Prod.snd_zero]
  let v : RightZeroH1 := ⟨(u.toW1p0 : TauCeti.W1p volume Ω₁ 2), htr⟩
  simpa only [diracHalfRightZeroH1_apply, rightZeroH1ValueL_apply, diracHalfH10_apply] using hf v

/-- Exact Heaviside step solution `u*(x) = 0` on `x < 1 / 2` and `1` on `x ≥ 1 / 2`
(`\label{equation:advection_solution}`, eq. (931)–(934)). -/
def advectionStepFun (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1
lemma advectionStepFun_def (x : ℝ) : advectionStepFun x = if x < 1 / 2 then 0 else 1 := by rfl
/-- Evaluation of `advectionStepFun` on `x < 1 / 2`: `0`. -/
theorem advectionStepFun_of_lt {x : ℝ} (hx : x < 1 / 2) : advectionStepFun x = 0 := by
  rw [advectionStepFun_def, ite_eq_left hx]
/-- Evaluation of `advectionStepFun` on `1 / 2 ≤ x`: `1`. -/
theorem advectionStepFun_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : advectionStepFun x = 1 := by
  rw [advectionStepFun_def, ite_eq_right (not_lt.mpr hx)]

/-- Exact optimal test function `(T u*)(x) = 1 / 2` on `x ≤ 1 / 2` and `1 - x` on `x > 1 / 2`
(`\label{equation:advection_solution}`, eq. (935)–(938)). -/
def advectionOptTestFun (x : ℝ) : ℝ := if x ≤ 1 / 2 then 1 / 2 else 1 - x
lemma advectionOptTestFun_def (x : ℝ) :
    advectionOptTestFun x = if x ≤ 1 / 2 then 1 / 2 else 1 - x := by rfl
/-- Evaluation of `advectionOptTestFun` on `x ≤ 1 / 2`: `1 / 2`. -/
theorem advectionOptTestFun_of_le {x : ℝ} (hx : x ≤ 1 / 2) : advectionOptTestFun x = 1 / 2 := by
  rw [advectionOptTestFun_def, ite_eq_left hx]
/-- Evaluation of `advectionOptTestFun` on `x < 1 / 2`: `1 / 2`. -/
theorem advectionOptTestFun_of_lt {x : ℝ} (hx : x < 1 / 2) : advectionOptTestFun x = 1 / 2 :=
  advectionOptTestFun_of_le hx.le
/-- Evaluation of `advectionOptTestFun` on `1 / 2 < x`: `1 - x`. -/
theorem advectionOptTestFun_of_gt {x : ℝ} (hx : 1 / 2 < x) : advectionOptTestFun x = 1 - x := by
  rw [advectionOptTestFun_def, ite_eq_right (not_le.mpr hx)]
/-- Minimum representation `advectionOptTestFun x = min (1 / 2) (1 - x)`. -/
theorem advectionOptTestFun_eq_min (x : ℝ) : advectionOptTestFun x = min (1 / 2) (1 - x) := by
  rw [advectionOptTestFun_def]; split_ifs with hx
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm
/-- Continuity of `advectionOptTestFun` on `ℝ`. -/
theorem continuous_advectionOptTestFun : Continuous advectionOptTestFun := by
  rw [funext advectionOptTestFun_eq_min]
  exact continuous_const.min (continuous_const.sub continuous_id)

private lemma measurable_advectionStepFun : Measurable advectionStepFun :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const
private lemma norm_advectionStepFun_le (x : ℝ) : ‖advectionStepFun x‖ ≤ 1 := by
  rw [advectionStepFun_def]; split_ifs <;> norm_num
private lemma memLp_advectionStepFun :
    MemLp advectionStepFun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  MemLp.of_bound measurable_advectionStepFun.aestronglyMeasurable 1
    (ae_of_all _ norm_advectionStepFun_le)
private lemma integrableOn_advectionStepFun :
    IntegrableOn advectionStepFun (Ioo (0 : ℝ) 1) volume :=
  memLp_advectionStepFun.integrable (by norm_num)
private lemma intervalIntegrable_advectionStepFun :
    IntervalIntegrable advectionStepFun volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 integrableOn_advectionStepFun

/-- `advectionStepFun` embedded as an element `u* ∈ UnitIntervalL2 = L²(0, 1)`. -/
def advectionStepL2 : UnitIntervalL2 := memLp_advectionStepFun.toLp advectionStepFun

/-- Almost-everywhere representative of `advectionStepL2` on `(0, 1)`. -/
theorem advectionStepL2_ae :
    (advectionStepL2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] advectionStepFun :=
  memLp_advectionStepFun.coeFn_toLp

/-- Integral evaluation `∫ s in x..1, advectionStepFun s = advectionOptTestFun x` on `[0, 1]`. -/
theorem intervalIntegral_advectionStepFun {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ s in x..1, advectionStepFun s = advectionOptTestFun x := by
  have hI : IntervalIntegrable advectionStepFun volume x 1 :=
    intervalIntegrable_advectionStepFun.mono_set
      (uIcc_subset_uIcc (Icc_subset_uIcc hx) right_mem_uIcc)
  rcases le_or_gt x (1 / 2) with hle | hgt
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hle, by norm_num⟩)))
      (hI.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hle, by norm_num⟩) right_mem_uIcc))
    have hleft : ∫ s in x..(1 / 2 : ℝ), advectionStepFun s = 0 := by
      have h1 : ∀ᵐ s ∂volume, s ∈ uIoc x (1 / 2 : ℝ) → advectionStepFun s = 0 := by
        filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with s hne hs
        rw [uIoc_of_le hle] at hs; exact advectionStepFun_of_lt (lt_of_le_of_ne hs.2 hne)
      rw [intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_zero]
    have hright : ∫ s in (1 / 2 : ℝ)..1, advectionStepFun s = 1 / 2 := by
      have h2 : ∀ᵐ s ∂volume, s ∈ uIoc (1 / 2 : ℝ) 1 → advectionStepFun s = 1 := by
        filter_upwards with s hs
        rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs; exact advectionStepFun_of_ge hs.1.le
      rw [intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [← hsplit, hleft, hright, zero_add, advectionOptTestFun_of_le hle]
  · have h2 : ∀ᵐ s ∂volume, s ∈ uIoc x 1 → advectionStepFun s = 1 := by
      filter_upwards with s hs
      rw [uIoc_of_le hx.2] at hs; exact advectionStepFun_of_ge (hgt.trans hs.1).le
    rw [intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, advectionOptTestFun_of_gt hgt]

/-- Continuous representative of `invNegDerivRightZero advectionStepL2` on `[0, 1]` equals
`advectionOptTestFun x.1`. -/
@[grind =] theorem rightZeroH1EvalAt_invNegDerivRightZero_advectionStepL2 (x : Icc (0 : ℝ) 1) :
    rightZeroH1EvalAt x (invNegDerivRightZero advectionStepL2) = advectionOptTestFun x.1 := by
  rw [rightZeroH1EvalAt_invNegDerivRightZero]
  have hae : (advectionStepL2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] advectionStepFun := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact advectionStepL2_ae
  have hcongr : ∫ s in x.1..1, (advectionStepL2 : ℝ → ℝ) s = ∫ s in x.1..1, advectionStepFun s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with s hs hsI
    rw [uIoc_of_le x.2.2] at hsI; exact hs (Ioc_subset_Ioc_left x.2.1 hsI)
  rw [hcongr, intervalIntegral_advectionStepFun x.2]

/-- Almost-everywhere value representative of `invNegDerivRightZero advectionStepL2` on `(0, 1)`. -/
theorem rightZeroH1ValueL_invNegDerivRightZero_advectionStepL2_ae :
    (rightZeroH1ValueL (invNegDerivRightZero advectionStepL2) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] advectionOptTestFun := by
  rw [rightZeroH1ValueL_apply]
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (invNegDerivRightZero advectionStepL2).toW1p,
    ae_restrict_mem measurableSet_Ioo] with x hx hmx
  rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmx),
    ← rightZeroH1EvalAt_apply, rightZeroH1EvalAt_invNegDerivRightZero_advectionStepL2]

/-- **Exact ultraweak operator solution**: `ultraweakConvectionBilin advectionStepL2 =
diracHalfRightZeroH1`. -/
theorem ultraweakConvectionBilin_advectionStepL2 :
    ultraweakConvectionBilin advectionStepL2 = diracHalfRightZeroH1 := by
  ext v
  rw [ultraweakConvectionBilin_eq_neg_intervalIntegral]
  have hae : (fun x ↦ (advectionStepL2 : ℝ → ℝ) x * TauCeti.W1p.gradient v.toW1p x) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) 1)]
      fun x ↦ (if x < 1 / 2 then (0 : ℝ) else 1) * TauCeti.W1p.gradient v.toW1p x := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [advectionStepL2_ae] with x hx; rw [hx, advectionStepFun_def]
  have hcongr : ∫ x in (0 : ℝ)..1, (advectionStepL2 : ℝ → ℝ) x * TauCeti.W1p.gradient v.toW1p x =
      ∫ x in (0 : ℝ)..1, (if x < 1 / 2 then (0 : ℝ) else 1) * TauCeti.W1p.gradient v.toW1p x :=
    intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_Ioc).mp hae |>.mono fun x hx hmem ↦
        hx (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hmem))
  have h1' : TauCeti.W1p.intervalRepresentativeL zero_lt_one v.toW1p
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
    simpa [TauCeti.W1p.intervalTraceL_apply] using v.right_trace_zero
  rw [hcongr, intervalIntegral_twoStep_mul_gradient 0 1 v.toW1p, h1', diracHalfRightZeroH1_apply]
  ring

/-- Petrov–Galerkin solution identity `pgSolution ultraweakConvectionBilin ... diracHalfRightZeroH1
= advectionStepL2`. -/
theorem pgSolution_ultraweakConvectionBilin_diracHalf :
    pgSolution ultraweakConvectionBilin satisfiesInfSupWith_ultraweakConvectionBilin
        isAdjointNondegenerate_ultraweakConvectionBilin diracHalfRightZeroH1 =
      advectionStepL2 :=
  (eq_pgSolution satisfiesInfSupWith_ultraweakConvectionBilin
    isAdjointNondegenerate_ultraweakConvectionBilin ultraweakConvectionBilin_advectionStepL2).symm
/-- Optimal test function `trialToTest ultraweakConvectionBilin advectionStepL2 =
invNegDerivRightZero advectionStepL2`. -/
theorem trialToTest_advectionStepL2 :
    trialToTest ultraweakConvectionBilin advectionStepL2 = invNegDerivRightZero advectionStepL2 :=
  trialToTest_ultraweakConvectionBilin_apply advectionStepL2
/-- Pointwise evaluation of the optimal test function `T u*` on `[0, 1]`. -/
@[grind =] theorem rightZeroH1EvalAt_trialToTest_advectionStepL2 (x : Icc (0 : ℝ) 1) :
    rightZeroH1EvalAt x (trialToTest ultraweakConvectionBilin advectionStepL2) =
      advectionOptTestFun x.1 := by
  rw [trialToTest_advectionStepL2, rightZeroH1EvalAt_invNegDerivRightZero_advectionStepL2]
/-- Riesz representative `(rieszOp RightZeroH1).symm diracHalfRightZeroH1 =
invNegDerivRightZero advectionStepL2`. -/
theorem rieszOp_symm_diracHalfRightZeroH1 :
    (rieszOp RightZeroH1).symm diracHalfRightZeroH1 = invNegDerivRightZero advectionStepL2 := by
  rw [← ultraweakConvectionBilin_advectionStepL2, ← trialToTest_apply, trialToTest_advectionStepL2]

/-- Squared `L²(0, 1)` norm `‖advectionStepL2‖ ^ 2 = 1 / 2`. -/
theorem norm_advectionStepL2_sq : ‖advectionStepL2‖ ^ 2 = 1 / 2 := by
  have h1 : ‖advectionStepL2‖ = ‖invNegDerivRightZero advectionStepL2‖ := by
    rw [← trialToTest_advectionStepL2, norm_trialToTest_ultraweakConvectionBilin]
  rw [h1, ← real_inner_self_eq_norm_sq, ← rieszOp_symm_diracHalfRightZeroH1,
    rieszOp_symm_inner, rieszOp_symm_diracHalfRightZeroH1, diracHalfRightZeroH1_def,
    rightZeroH1EvalAt_invNegDerivRightZero_advectionStepL2, advectionOptTestFun_of_le le_rfl]
/-- Exact `L²(0, 1)` norm `‖advectionStepL2‖ = Real.sqrt 2 / 2`. -/
@[grind =] theorem norm_advectionStepL2 : ‖advectionStepL2‖ = Real.sqrt 2 / 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_advectionStepL2_sq, div_pow, Real.sq_sqrt zero_le_two]; norm_num
/-- Exact `RightZeroH1` norm `‖trialToTest ultraweakConvectionBilin advectionStepL2‖ = √2 / 2`. -/
@[grind =] theorem norm_trialToTest_advectionStepL2 :
    ‖trialToTest ultraweakConvectionBilin advectionStepL2‖ = Real.sqrt 2 / 2 := by
  rw [norm_trialToTest_ultraweakConvectionBilin, norm_advectionStepL2]
/-- Exact dual norm `‖diracHalfRightZeroH1‖ = Real.sqrt 2 / 2` in `StrongDual ℝ RightZeroH1`. -/
@[grind =] theorem norm_diracHalfRightZeroH1 : ‖diracHalfRightZeroH1‖ = Real.sqrt 2 / 2 := by
  rw [← ultraweakConvectionBilin_advectionStepL2, norm_ultraweakConvectionBilin_apply,
    norm_advectionStepL2]
/-- Non-degeneracy: `advectionStepL2 ≠ 0`. -/
theorem advectionStepL2_ne_zero : advectionStepL2 ≠ 0 := by
  intro h0; have hnorm := norm_advectionStepL2_sq; rw [h0, norm_zero] at hnorm; norm_num at hnorm

/-- **Post-processing error identity**: for every `vNN : RightZeroH1`,
`‖negDerivRightZero vNN - advectionStepL2‖ =
‖vNN - trialToTest ultraweakConvectionBilin advectionStepL2‖`. -/
theorem norm_negDerivRightZero_sub_advectionStepL2 (vNN : RightZeroH1) :
    ‖negDerivRightZero vNN - advectionStepL2‖ =
      ‖vNN - trialToTest ultraweakConvectionBilin advectionStepL2‖ := by
  have hsub : negDerivRightZero vNN - advectionStepL2 =
      negDerivRightZero (vNN - trialToTest ultraweakConvectionBilin advectionStepL2) := by
    rw [map_sub, negDerivRightZero_trialToTest_ultraweakConvectionBilin]
  rw [hsub, LinearIsometryEquiv.norm_map]

/-- **Relative error identity**: for every `vNN : RightZeroH1`, the
post-processed trial relative error in `UnitIntervalL2` equals the test relative error in
`RightZeroH1` (with nonzero denominators `√2 / 2`). -/
theorem relError_negDerivRightZero_eq (vNN : RightZeroH1) :
    ‖negDerivRightZero vNN - advectionStepL2‖ / ‖advectionStepL2‖ =
      ‖vNN - trialToTest ultraweakConvectionBilin advectionStepL2‖ /
        ‖trialToTest ultraweakConvectionBilin advectionStepL2‖ := by
  rw [norm_negDerivRightZero_sub_advectionStepL2, norm_trialToTest_ultraweakConvectionBilin]

/-- Optimal continuous Adjoint Ritz `(DRM)'` loss `F'(T u*) = -1 / 4`. -/
theorem adjointRitzFunctional_convection_min :
    adjointRitzFunctional negDerivRightZero.toLinearIsometry.toContinuousLinearMap
        diracHalfRightZeroH1 (trialToTest ultraweakConvectionBilin advectionStepL2) =
      -(1 / 4 : ℝ) := by
  rw [adjointRitzFunctional_eq_ritzFunctional_of_inner_eq rightZeroH1_inner_eq_map,
    trialToTest_apply, ultraweakConvectionBilin_advectionStepL2, ritzFunctional_rieszOp_symm,
    ← ultraweakConvectionBilin_advectionStepL2, norm_ultraweakConvectionBilin_apply,
    norm_advectionStepL2_sq]; norm_num

/-- Exact quadratic error-loss identity for `(DRM)'`:
`F'(v) - (-1 / 4) = (1 / 2) * ‖negDerivRightZero v - advectionStepL2‖ ^ 2`. -/
theorem adjointRitzFunctional_convection_sub (v : RightZeroH1) :
    adjointRitzFunctional negDerivRightZero.toLinearIsometry.toContinuousLinearMap
        diracHalfRightZeroH1 v - (-(1 / 4 : ℝ)) =
      (1 / 2 : ℝ) * ‖negDerivRightZero v - advectionStepL2‖ ^ 2 := by
  have h := ritzFunctional_sub_rieszOp_symm diracHalfRightZeroH1 v
  rw [adjointRitzFunctional_eq_ritzFunctional_of_inner_eq rightZeroH1_inner_eq_map,
    norm_negDerivRightZero_sub_advectionStepL2, trialToTest_advectionStepL2,
    ← rieszOp_symm_diracHalfRightZeroH1]
  have hsq : ‖diracHalfRightZeroH1‖ ^ 2 = 1 / 2 := by
    rw [← ultraweakConvectionBilin_advectionStepL2, norm_ultraweakConvectionBilin_apply,
      norm_advectionStepL2_sq]
  rw [hsq] at h; linarith

/-- **Adjoint Deep Ritz `(DRM)'` global minimizer characterization**. -/
theorem isMinOn_adjointRitzFunctional_convection_iff (v : RightZeroH1) :
    IsMinOn (adjointRitzFunctional negDerivRightZero.toLinearIsometry.toContinuousLinearMap
        diracHalfRightZeroH1) Set.univ v ↔
      v = trialToTest ultraweakConvectionBilin advectionStepL2 := by
  rw [show adjointRitzFunctional negDerivRightZero.toLinearIsometry.toContinuousLinearMap
      diracHalfRightZeroH1 = ritzFunctional diracHalfRightZeroH1 from
    funext (adjointRitzFunctional_eq_ritzFunctional_of_inner_eq rightZeroH1_inner_eq_map _),
    isMinOn_ritzFunctional_iff, rieszOp_symm_diracHalfRightZeroH1, trialToTest_advectionStepL2]
/-- Existence and uniqueness of the global `(DRM)'` minimizer over `RightZeroH1`. -/
theorem existsUnique_isMinOn_adjointRitzFunctional_convection :
    ∃! v : RightZeroH1,
      IsMinOn (adjointRitzFunctional negDerivRightZero.toLinearIsometry.toContinuousLinearMap
        diracHalfRightZeroH1) Set.univ v :=
  existsUnique_isMinOn_adjointRitzFunctional rightZeroH1_inner_eq_map
    negDerivRightZero.surjective.denseRange diracHalfRightZeroH1
/-- **Adjoint Deep Ritz `(DRM)'` post-processing recovery**: `A' v* = u*`. -/
theorem postProcess_isMinOn_adjointRitzFunctional_convection {v : RightZeroH1}
    (hv : IsMinOn (adjointRitzFunctional negDerivRightZero.toLinearIsometry.toContinuousLinearMap
        diracHalfRightZeroH1) Set.univ v) :
    negDerivRightZero v = advectionStepL2 := by
  rw [(isMinOn_adjointRitzFunctional_convection_iff v).mp hv,
    negDerivRightZero_trialToTest_ultraweakConvectionBilin]

/-- Optimal continuous generalized Ritz value `-1 / 4` at `advectionStepL2`. -/
theorem genRitzFunctional_ultraweakConvectionBilin_min :
    genRitzFunctional ultraweakConvectionBilin diracHalfRightZeroH1 advectionStepL2 =
      -(1 / 4 : ℝ) := by
  rw [genRitzFunctional_eq_of_apply_eq ultraweakConvectionBilin_advectionStepL2,
    ← ultraweakConvectionBilin_advectionStepL2, norm_ultraweakConvectionBilin_apply,
    norm_advectionStepL2_sq]; norm_num
/-- Global minimizer characterization of `advectionStepL2` for `genRitzFunctional`. -/
theorem isMinOn_genRitzFunctional_ultraweakConvectionBilin_iff (u : UnitIntervalL2) :
    IsMinOn (genRitzFunctional ultraweakConvectionBilin diracHalfRightZeroH1) Set.univ u ↔
      u = advectionStepL2 := by
  rw [isMinOn_genRitzFunctional_iff satisfiesInfSupWith_ultraweakConvectionBilin
    isAdjointNondegenerate_ultraweakConvectionBilin, pgSolution_ultraweakConvectionBilin_diracHalf]
/-- **D²RM fixed-point equivalence**. -/
theorem doubleRitz_ultraweakConvection_fixedPoint_iff
    {M : Set (UnitIntervalL2 → RightZeroH1)}
    (hM : (trialToTest ultraweakConvectionBilin : UnitIntervalL2 → RightZeroH1) ∈ M)
    (u : UnitIntervalL2) :
    (IsMinOn (fun τ : UnitIntervalL2 → RightZeroH1 ↦
        innerRitzFunctional ultraweakConvectionBilin u (τ u))
        M (trialToTest ultraweakConvectionBilin) ∧
      IsMinOn (fun w : UnitIntervalL2 ↦
        ritzFunctional diracHalfRightZeroH1 (trialToTest ultraweakConvectionBilin w))
        Set.univ u) ↔ u = advectionStepL2 := by
  have hiff := doubleRitz_fixedPoint_trialToTest_iff satisfiesInfSupWith_ultraweakConvectionBilin
    isAdjointNondegenerate_ultraweakConvectionBilin diracHalfRightZeroH1 hM u
  simpa only [pgSolution_ultraweakConvectionBilin_diracHalf] using hiff
/-- Unconditional D²RM fixed-point optimality over `M = Set.univ` at
`(advectionStepL2, trialToTest ultraweakConvectionBilin)`. -/
theorem doubleRitz_ultraweakConvection_fixedPoint_univ :
    IsMinOn (fun τ : UnitIntervalL2 → RightZeroH1 ↦
        innerRitzFunctional ultraweakConvectionBilin advectionStepL2 (τ advectionStepL2))
        Set.univ (trialToTest ultraweakConvectionBilin) ∧
      IsMinOn (fun w : UnitIntervalL2 ↦
        ritzFunctional diracHalfRightZeroH1 (trialToTest ultraweakConvectionBilin w))
        Set.univ advectionStepL2 :=
  (doubleRitz_ultraweakConvection_fixedPoint_iff (Set.mem_univ _) advectionStepL2).mpr rfl

private lemma not_differentiableAt_advectionOptTestFun_half :
    ¬ DifferentiableAt ℝ advectionOptTestFun (1 / 2) := by
  intro hd
  have hleft_eq : Set.EqOn advectionOptTestFun (fun _ ↦ (1 / 2 : ℝ)) (Iic (1 / 2 : ℝ)) :=
    fun x hx ↦ advectionOptTestFun_of_le hx
  have hright_eq : Set.EqOn advectionOptTestFun (fun x ↦ 1 - x) (Ici (1 / 2 : ℝ)) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · rw [advectionOptTestFun_of_le le_rfl]; norm_num
    · exact advectionOptTestFun_of_gt hgt
  have hdL1 : HasDerivWithinAt advectionOptTestFun (deriv advectionOptTestFun (1 / 2))
      (Iic (1 / 2)) (1 / 2) := hd.hasDerivAt.hasDerivWithinAt
  have hdL2 : HasDerivWithinAt advectionOptTestFun 0 (Iic (1 / 2)) (1 / 2) :=
    ((hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).hasDerivWithinAt).congr hleft_eq
      (advectionOptTestFun_of_le le_rfl)
  have hdR1 : HasDerivWithinAt advectionOptTestFun (deriv advectionOptTestFun (1 / 2))
      (Ici (1 / 2)) (1 / 2) := hd.hasDerivAt.hasDerivWithinAt
  have hdR2 : HasDerivWithinAt advectionOptTestFun (-1) (Ici (1 / 2)) (1 / 2) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
    exact h1.hasDerivWithinAt.congr hright_eq (by rw [advectionOptTestFun_of_le le_rfl]; norm_num)
  have huL := uniqueDiffOn_Iic (1 / 2 : ℝ) (1 / 2) self_mem_Iic
  have huR := uniqueDiffOn_Ici (1 / 2 : ℝ) (1 / 2) self_mem_Ici
  linarith [(hdL1.derivWithin huL).symm.trans (hdL2.derivWithin huL),
    (hdR1.derivWithin huR).symm.trans (hdR2.derivWithin huR)]

/-- Smooth `Real.tanh` outflow-lifted test networks `annToRightZeroH1 Φ hΦ` never equal the
piecewise-linear optimal test function `trialToTest ultraweakConvectionBilin advectionStepL2`. -/
theorem annToRightZeroH1_ne_trialToTest_advectionStepL2 (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    annToRightZeroH1 Φ hΦ ≠ trialToTest ultraweakConvectionBilin advectionStepL2 := by
  intro h
  let g : ℝ → ℝ := fun x ↦ (1 - x) * annScalarRealize1D Real.tanh Φ hΦ x
  have hg_diff : DifferentiableAt ℝ g (1 / 2) :=
    (((contDiff_const.sub contDiff_id).mul
      (contDiff_annScalarRealize1D_tanh Φ hΦ)).differentiable (by decide)).differentiableAt
  have hev : g =ᶠ[nhds (1 / 2 : ℝ)] advectionOptTestFun := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    have heval := congrArg (rightZeroH1EvalAt ⟨x, Ioo_subset_Icc_self hx⟩) h
    rwa [rightZeroH1EvalAt_annToRightZeroH1, rightZeroH1EvalAt_trialToTest_advectionStepL2]
      at heval
  exact not_differentiableAt_advectionOptTestFun_half
    (hev.hasDerivAt_iff.mp hg_diff.hasDerivAt).differentiableAt

/-- Every smooth `Real.tanh` test network lift has `(DRM)'` loss strictly exceeding `-1 / 4`. -/
theorem neg_quarter_lt_adjointRitzFunctional_annToRightZeroH1 (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    -(1 / 4 : ℝ) <
      adjointRitzFunctional negDerivRightZero.toLinearIsometry.toContinuousLinearMap
        diracHalfRightZeroH1 (annToRightZeroH1 Φ hΦ) := by
  have hgap := adjointRitzFunctional_convection_sub (annToRightZeroH1 Φ hΦ)
  rw [norm_negDerivRightZero_sub_advectionStepL2] at hgap
  have hpos : 0 < ‖annToRightZeroH1 Φ hΦ -
      trialToTest ultraweakConvectionBilin advectionStepL2‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr (annToRightZeroH1_ne_trialToTest_advectionStepL2 Φ hΦ)))
  linarith

/-- Boundary-free smooth `Real.tanh` trial networks `annToUnitIntervalL2 Φ hΦ` never equal the
discontinuous Heaviside step solution `advectionStepL2`. -/
theorem annToUnitIntervalL2_ne_advectionStepL2 (Φ : NeuralNetwork.ANN)
    (hΦ : Φ.inDim = 1 ∧ Φ.outDim = 1) :
    annToUnitIntervalL2 Φ hΦ ≠ advectionStepL2 := by
  intro h
  let g := annScalarRealize1D Real.tanh Φ hΦ
  have hg_cont : ContinuousAt g (1 / 2) :=
    (contDiff_annScalarRealize1D_tanh Φ hΦ).continuous.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont (1 / 2) (by norm_num)
  let r := min δ (1 / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (by norm_num)
  have hae : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] advectionStepFun :=
    (annToUnitIntervalL2_ae Φ hΦ).symm.trans (h ▸ advectionStepL2_ae)
  have haeL : g =ᵐ[volume.restrict (Ioo (1 / 2 - r) (1 / 2))] advectionStepFun :=
    ae_restrict_of_ae_restrict_of_subset (s := Ioo (1 / 2 - r) (1 / 2)) (t := Ioo (0 : ℝ) 1)
      (fun x hx ↦ ⟨by linarith [hx.1, min_le_right δ (1 / 2)], by linarith [hx.2]⟩) hae
  have haeR : g =ᵐ[volume.restrict (Ioo (1 / 2) (1 / 2 + r))] advectionStepFun :=
    ae_restrict_of_ae_restrict_of_subset (s := Ioo (1 / 2) (1 / 2 + r)) (t := Ioo (0 : ℝ) 1)
      (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, min_le_right δ (1 / 2)]⟩) hae
  have hneL : (ae (volume.restrict (Ioo (1 / 2 - r) (1 / 2)))).NeBot :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne')
  have hneR : (ae (volume.restrict (Ioo (1 / 2) (1 / 2 + r)))).NeBot :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne')
  obtain ⟨x₁, hx₁_eq, hx₁_mem⟩ := (haeL.and (ae_restrict_mem measurableSet_Ioo)).exists
  obtain ⟨x₂, hx₂_eq, hx₂_mem⟩ := (haeR.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hg1 : g x₁ = 0 := hx₁_eq.trans (advectionStepFun_of_lt hx₁_mem.2)
  have hg2 : g x₂ = 1 := hx₂_eq.trans (advectionStepFun_of_ge hx₂_mem.1.le)
  have hd1 : |g x₁ - g (1 / 2)| < 1 / 2 := by
    simpa [Real.dist_eq] using hδ (by
      rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [hx₁_mem.1, hx₁_mem.2, hr_pos, min_le_left δ (1 / 2)])
  have hd2 : |g x₂ - g (1 / 2)| < 1 / 2 := by
    simpa [Real.dist_eq] using hδ (by
      rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [hx₂_mem.1, hx₂_mem.2, hr_pos, min_le_left δ (1 / 2)])
  rw [hg1, zero_sub, abs_neg] at hd1; rw [hg2] at hd2
  have htri : (1 : ℝ) ≤ |1 - g (1 / 2)| + |g (1 / 2)| := by
    calc (1 : ℝ) = |(1 - g (1 / 2)) + g (1 / 2)| := by ring_nf; norm_num
      _ ≤ |1 - g (1 / 2)| + |g (1 / 2)| := abs_add_le _ _
  linarith

end UltraweakConvection

end Papers.arxiv_2211_03627

end
