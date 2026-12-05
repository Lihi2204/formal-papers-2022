module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness", arXiv:2206.13290 (v1), https://arxiv.org/abs/2206.13290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_13290.StochasticOracle
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.OrderClosed

/-!
# Intended-Domain `d = 2` Nonconvex Stochastic Adam Model

Constructs a concrete two-dimensional (`d = 2`), unit-batch (`b = 1`), nonconvex `C^1` (and
non-`C^2`) stochastic optimization model on a countably infinite product probability space
`Measure.infinitePi` that simultaneously satisfies all standing assumptions `(S1)`--`(S3)`,
`(A1)`--`(A2)`, `0 < v_*`, and Condition `\eqref{max_1}` (`IsMonotoneSecondMomentHat`) with strictly
positive stochastic gradient variance (`σ^2 = 8` at the stationary point `0`), across both constant
and diminishing hyperparameter schedules (`arXiv:2206.13290v1`).

## Main declarations

- **1D nonconvex `C^1` potential**: `exampleScalarDeriv`, `exampleScalarLoss`,
  `hasDerivAt_exampleScalarLoss`, `contDiff_exampleScalarLoss`,
  `not_contDiff_two_exampleScalarLoss`, and `abs_exampleScalarDeriv_le_two`.
- **2D nonconvex `C^1` objective**: `exampleLoss`, `contDiff_exampleLoss`,
  `not_contDiff_two_exampleLoss`, `gradient_exampleLoss_apply`, `norm_gradient_exampleLoss_le`,
  `isStationaryPoint_exampleLoss_zero`, and `not_convexOn_exampleLoss`.
- **Infinite-product probability space & stochastic oracle**: `unitIocMeasure`,
  `exampleSampleMeasure`, `ExampleOmega`, `exampleMeasure`, `exampleSample`, `exampleCoordOracle`,
  `exampleOracle`, `measurable_uncurry_exampleOracle`, `unbiased_exampleOracle`,
  `variance_exampleOracle`, and `pos_variance_exampleOracle_zero`.
- **Stochastic Adam trajectory verification**: `exampleAdam`, `grad_sq_eq_four`,
  `norm_grad_le_three`, `secondMoment_eq`, `secondMomentHat_eq_four`, `secondMomentInf_pos`,
  `isMonotoneSecondMomentHat_const`, `secondMoment_eq_four`, `secondMomentInf_pos_dim`,
  `isMonotoneSecondMomentHat_dim`, `abs_params_le_of_const_beta1`,
  `exists_norm_params_sub_le_of_const_beta1`, `abs_params_le_five_halves`,
  `exists_norm_params_sub_le_const_third`, `abs_params_le_four_dim`, and
  `exists_norm_params_sub_le_dim`.

## Source correspondence

- `arXiv:2206.13290v1`, Section 2 (`(S1)`--`(S3)`, `(A1)`--`(A2)`, `Algorithm \ref{algo:1}`) and
  Section 3 (`\eqref{constant_lr}`, `\eqref{max_1}`, `\eqref{diminishing_lr}`,
  `\eqref{constant_lr_1}`, `\eqref{diminishing_lr_1}`, `\eqref{diminishing_lr_2}`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Optimization Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2206_13290

/-! ### 1. One-dimensional nonconvex `C^1` potential -/

/-- Piecewise polynomial derivative `ψ'(t)` equal to `-2` on `(-∞, -1]`, `4 t^3 - 2 t` on
`[-1, 1]`, and `2` on `[1, ∞)`. -/
noncomputable def exampleScalarDeriv (t : ℝ) : ℝ :=
  if t ≤ -1 then -2 else if t ≤ 1 then 4 * t ^ 3 - 2 * t else 2

/-- Definitional unfolding of `exampleScalarDeriv`. -/
theorem exampleScalarDeriv_def (t : ℝ) :
    exampleScalarDeriv t =
      if t ≤ -1 then -2 else if t ≤ 1 then 4 * t ^ 3 - 2 * t else 2 := by rfl

/-- Nonconvex `C^1` scalar potential `ψ : ℝ → ℝ` with double-well interior `t^4 - t^2 + 1/2` on
`[-1, 1]` and affine tails `∓ 2 t - 3/2` outside `[-1, 1]`. -/
noncomputable def exampleScalarLoss (t : ℝ) : ℝ :=
  if t ≤ -1 then -2 * t - 3 / 2 else if t ≤ 1 then t ^ 4 - t ^ 2 + 1 / 2 else 2 * t - 3 / 2

/-- Definitional unfolding of `exampleScalarLoss`. -/
theorem exampleScalarLoss_def (t : ℝ) :
    exampleScalarLoss t =
      if t ≤ -1 then -2 * t - 3 / 2
      else if t ≤ 1 then t ^ 4 - t ^ 2 + 1 / 2 else 2 * t - 3 / 2 := by rfl

/-- Continuity of `exampleScalarDeriv` on `ℝ`. -/
theorem continuous_exampleScalarDeriv : Continuous exampleScalarDeriv := by
  have h_inner : Continuous (fun t : ℝ ↦ if t ≤ 1 then 4 * t ^ 3 - 2 * t else 2) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      (fun t ht ↦ by subst ht; norm_num)
  exact Continuous.if_le continuous_const h_inner continuous_id continuous_const
    (fun t ht ↦ by subst ht; norm_num)

private lemma exampleScalarDeriv_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    exampleScalarDeriv t = 4 * t ^ 3 - 2 * t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · norm_num [exampleScalarDeriv_def]
  · simp [exampleScalarDeriv_def, not_le.mpr hgt, ht.2]

private lemma exampleScalarDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) : exampleScalarDeriv t = 2 := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · norm_num [exampleScalarDeriv_def]
  · simp [exampleScalarDeriv_def, show ¬ (t ≤ -1) by linarith, not_le.mpr hgt]

private lemma hasDerivWithinAt_exampleScalarLoss_Iic {t : ℝ} (ht : t ≤ -1) :
    HasDerivWithinAt exampleScalarLoss (exampleScalarDeriv t) (Iic (-1)) t := by
  have hpoly : HasDerivAt (fun x : ℝ ↦ -2 * x - 3 / 2) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2)).sub_const ((3 : ℝ) / 2)
  rw [show exampleScalarDeriv t = -2 by simp [exampleScalarDeriv_def, ht]]
  exact hpoly.hasDerivWithinAt.congr (fun x hx ↦ by simp [exampleScalarLoss_def, mem_Iic.mp hx])
    (by simp [exampleScalarLoss_def, ht])

private lemma hasDerivWithinAt_exampleScalarLoss_Icc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt exampleScalarLoss (exampleScalarDeriv t) (Icc (-1) 1) t := by
  have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 4 - x ^ 2 + 1 / 2) (4 * t ^ 3 - 2 * t) t := by
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    simpa using (h4.sub h2).add_const ((1 : ℝ) / 2)
  have heq : ∀ x ∈ Icc (-1 : ℝ) 1, exampleScalarLoss x = x ^ 4 - x ^ 2 + 1 / 2 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · norm_num [exampleScalarLoss_def]
    · simp [exampleScalarLoss_def, not_le.mpr hgt, hx.2]
  rw [exampleScalarDeriv_of_mem_Icc ht]
  exact hpoly.hasDerivWithinAt.congr heq (heq t ht)

private lemma hasDerivWithinAt_exampleScalarLoss_Ici {t : ℝ} (ht : 1 ≤ t) :
    HasDerivWithinAt exampleScalarLoss (exampleScalarDeriv t) (Ici 1) t := by
  have hpoly : HasDerivAt (fun x : ℝ ↦ 2 * x - 3 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const ((3 : ℝ) / 2)
  have heq : ∀ x ∈ Ici (1 : ℝ), exampleScalarLoss x = 2 * x - 3 / 2 := fun x hx ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hgt
    · norm_num [exampleScalarLoss_def]
    · simp [exampleScalarLoss_def, show ¬ (x ≤ -1) by linarith, not_le.mpr hgt]
  rw [exampleScalarDeriv_of_one_le ht]
  exact hpoly.hasDerivWithinAt.congr heq (heq t ht)

/-- Pointwise derivative `HasDerivAt exampleScalarLoss (exampleScalarDeriv t) t` for every `t`. -/
theorem hasDerivAt_exampleScalarLoss (t : ℝ) :
    HasDerivAt exampleScalarLoss (exampleScalarDeriv t) t := by
  rcases lt_trichotomy t (-1) with hlt | rfl | hgt
  · exact (hasDerivWithinAt_exampleScalarLoss_Iic hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · have hu := (hasDerivWithinAt_exampleScalarLoss_Iic le_rfl).union
      (hasDerivWithinAt_exampleScalarLoss_Icc ⟨le_rfl, by norm_num⟩)
    refine hu.hasDerivAt (mem_of_superset (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (-1 : ℝ) < 1)) fun x hx ↦ ?_)
    exact (le_or_gt x (-1)).imp id fun hxgt ↦ ⟨hxgt.le, hx.2.le⟩
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · exact (hasDerivWithinAt_exampleScalarLoss_Icc ⟨hgt.le, hlt1.le⟩).hasDerivAt
        (Icc_mem_nhds hgt hlt1)
    · have hu := (hasDerivWithinAt_exampleScalarLoss_Icc ⟨by norm_num, le_rfl⟩).union
        (hasDerivWithinAt_exampleScalarLoss_Ici le_rfl)
      refine hu.hasDerivAt (mem_of_superset (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2)) fun x hx ↦ ?_)
      exact (le_or_gt x 1).imp (fun hxle ↦ ⟨hx.1.le, hxle⟩) le_of_lt
    · exact (hasDerivWithinAt_exampleScalarLoss_Ici hgt1.le).hasDerivAt (Ici_mem_nhds hgt1)

/-- Function-level derivative identity `deriv exampleScalarLoss = exampleScalarDeriv`. -/
theorem deriv_exampleScalarLoss : deriv exampleScalarLoss = exampleScalarDeriv :=
  funext fun t ↦ (hasDerivAt_exampleScalarLoss t).deriv

/-- `exampleScalarLoss` is `C^1` on `ℝ`. -/
theorem contDiff_exampleScalarLoss : ContDiff ℝ 1 exampleScalarLoss :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_exampleScalarLoss t).differentiableAt,
    deriv_exampleScalarLoss ▸ continuous_exampleScalarDeriv⟩

/-- `exampleScalarLoss` is not `C^2` on `ℝ` (its derivative has a jump of `10` at `t = 1`). -/
theorem not_contDiff_two_exampleScalarLoss : ¬ ContDiff ℝ 2 exampleScalarLoss := by
  intro h2
  have hdiff : DifferentiableAt ℝ exampleScalarDeriv 1 :=
    deriv_exampleScalarLoss ▸ h2.differentiable_deriv_two 1
  have h_right : HasDerivWithinAt exampleScalarDeriv 0 (Ici 1) 1 :=
    (hasDerivAt_const (1 : ℝ) (2 : ℝ)).hasDerivWithinAt.congr
      (fun x hx ↦ exampleScalarDeriv_of_one_le (mem_Ici.mp hx))
      (exampleScalarDeriv_of_one_le le_rfl)
  have hpoly : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3 - 2 * x) 10 1 := by
    have h3 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3) (4 * (3 * (1 : ℝ) ^ 2)) 1 := by
      simpa [mul_assoc] using (hasDerivAt_pow 3 (1 : ℝ)).const_mul 4
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul 2
    convert h3.sub h1 using 1; norm_num
  have h_left : HasDerivWithinAt exampleScalarDeriv 10 (Icc (-1) 1) 1 :=
    hpoly.hasDerivWithinAt.congr (fun x hx ↦ exampleScalarDeriv_of_mem_Icc hx)
      (by norm_num [exampleScalarDeriv_def])
  have h0 : deriv exampleScalarDeriv 1 = 0 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Ici 1)).derivWithin
      (uniqueDiffWithinAt_Ici 1)).symm.trans (h_right.derivWithin (uniqueDiffWithinAt_Ici 1))
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩
  have h10 : deriv exampleScalarDeriv 1 = 10 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Icc (-1 : ℝ) 1)).derivWithin hu).symm.trans
      (h_left.derivWithin hu)
  linarith

/-- Uniform derivative bound `|exampleScalarDeriv t| ≤ 2` for all `t : ℝ`. -/
theorem abs_exampleScalarDeriv_le_two (t : ℝ) : |exampleScalarDeriv t| ≤ 2 := by
  rw [exampleScalarDeriv_def]
  split_ifs with h1 h2
  · norm_num
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (t - 1), sq_nonneg t],
      by nlinarith [sq_nonneg (t + 1), sq_nonneg t]⟩
  · norm_num

/-! ### 2. Two-dimensional nonconvex `C^1` objective -/

private lemma norm_le_of_coord_sq_sum_le {v : EuclideanSpace ℝ (Fin 2)} {B : ℝ} (hB : 0 ≤ B)
    (h : (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 ≤ B ^ 2) : ‖v‖ ≤ B := by
  rw [← abs_of_nonneg (norm_nonneg v), ← abs_of_nonneg hB, ← sq_le_sq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Separable two-dimensional nonconvex `C^1` objective `f(θ) = ψ(θ₀) + ψ(θ₁)`. -/
noncomputable def exampleLoss (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  exampleScalarLoss (θ.ofLp 0) + exampleScalarLoss (θ.ofLp 1)

/-- Definitional unfolding of `exampleLoss`. -/
theorem exampleLoss_def (θ : EuclideanSpace ℝ (Fin 2)) :
    exampleLoss θ = exampleScalarLoss (θ.ofLp 0) + exampleScalarLoss (θ.ofLp 1) := by rfl

/-- `exampleLoss` is `C^1` on `EuclideanSpace ℝ (Fin 2)` (`(S1)`). -/
theorem contDiff_exampleLoss : ContDiff ℝ 1 exampleLoss :=
  (contDiff_exampleScalarLoss.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
    (contDiff_exampleScalarLoss.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- `exampleLoss` is not `C^2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_contDiff_two_exampleLoss : ¬ ContDiff ℝ 2 exampleLoss := by
  intro h2
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hcomp : ContDiff ℝ 2 (fun t : ℝ ↦ exampleLoss (ι t) - exampleScalarLoss 0) :=
    (h2.comp ι.contDiff).sub contDiff_const
  have heq : (fun t : ℝ ↦ exampleLoss (ι t) - exampleScalarLoss 0) = exampleScalarLoss := by
    ext t; simp [ι, exampleLoss_def]
  exact not_contDiff_two_exampleScalarLoss (heq ▸ hcomp)

private lemma hasFDerivAt_scalar_coord (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ exampleScalarLoss (x.ofLp i))
      (exampleScalarDeriv (θ.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i) θ := by
  refine ((hasDerivAt_exampleScalarLoss (θ.ofLp i)).comp_hasFDerivAt θ
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).congr_fderiv ?_
  ext v; simp

/-- Explicit gradient `HasGradientAt` for `exampleLoss` at any `θ ∈ ℝ^2`. -/
theorem hasGradientAt_exampleLoss (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt exampleLoss (WithLp.toLp 2 fun i : Fin 2 ↦ exampleScalarDeriv (θ.ofLp i)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_scalar_coord θ 0).add (hasFDerivAt_scalar_coord θ 1)).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

@[simp, grind =] theorem gradient_exampleLoss_apply (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (gradient exampleLoss θ).ofLp i = exampleScalarDeriv (θ.ofLp i) := by
  rw [(hasGradientAt_exampleLoss θ).gradient]

/-- Uniform Euclidean norm bound `‖gradient exampleLoss θ‖ ≤ 3` for all `θ ∈ ℝ^2` (`(A1)`). -/
theorem norm_gradient_exampleLoss_le (θ : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient exampleLoss θ‖ ≤ 3 := by
  refine norm_le_of_coord_sq_sum_le (by positivity) ?_
  have hsq : ∀ i : Fin 2, ((gradient exampleLoss θ).ofLp i) ^ 2 ≤ 4 := fun i ↦ by
    rw [gradient_exampleLoss_apply, ← sq_abs]
    nlinarith [abs_exampleScalarDeriv_le_two (θ.ofLp i), abs_nonneg (exampleScalarDeriv (θ.ofLp i))]
  linarith [hsq 0, hsq 1]

/-- The origin `0 ∈ ℝ^2` is a stationary point of `exampleLoss`. -/
theorem isStationaryPoint_exampleLoss_zero : IsStationaryPoint exampleLoss 0 := by
  rw [isStationaryPoint_iff]; ext i; simp [gradient_exampleLoss_apply, exampleScalarDeriv_def]

/-- `exampleLoss` is nonconvex on `ℝ^2` (`0` is a strict local maximum along each coordinate). -/
theorem not_convexOn_exampleLoss : ¬ ConvexOn ℝ Set.univ exampleLoss := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := (-1 / 2 : ℝ) • EuclideanSpace.single 0 1
  let y : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hineq := hconv.2 (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = 0 := by
    ext i; fin_cases i
    · simp [x, y]; norm_num
    · simp [x, y]
  rw [hmid] at hineq
  have hx : exampleLoss x = 13 / 16 := by norm_num [x, exampleLoss_def, exampleScalarLoss_def]
  have hy : exampleLoss y = 13 / 16 := by norm_num [y, exampleLoss_def, exampleScalarLoss_def]
  have h0 : exampleLoss 0 = 1 := by norm_num [exampleLoss_def, exampleScalarLoss_def]
  simp only [smul_eq_mul, hx, hy, h0] at hineq
  linarith

/-! ### 3. Infinite-product probability space & stochastic first-order oracle -/

/-- Uniform probability measure on `Set.Ioc (0 : ℝ) 1`. -/
noncomputable def unitIocMeasure : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

/-- Definitional unfolding of `unitIocMeasure`. -/
theorem unitIocMeasure_def : unitIocMeasure = volume.restrict (Ioc (0 : ℝ) 1) := by rfl

/-- `unitIocMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIocMeasure : IsProbabilityMeasure unitIocMeasure := by
  rw [isProbabilityMeasure_iff, unitIocMeasure_def, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioc]
  norm_num

/-- Two-dimensional product sample distribution `unitIocMeasure × unitIocMeasure` on `ℝ × ℝ`. -/
noncomputable def exampleSampleMeasure : Measure (ℝ × ℝ) :=
  unitIocMeasure.prod unitIocMeasure

/-- Definitional unfolding of `exampleSampleMeasure`. -/
theorem exampleSampleMeasure_def :
    exampleSampleMeasure = unitIocMeasure.prod unitIocMeasure := by rfl

/-- `exampleSampleMeasure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureExampleSampleMeasure :
    IsProbabilityMeasure exampleSampleMeasure := by
  rw [exampleSampleMeasure_def]
  infer_instance

/-- Canonical infinite-horizon sample space `(ℕ × Fin 1) → (ℝ × ℝ)` for `b = 1` mini-batches. -/
abbrev ExampleOmega : Type := (ℕ × Fin 1) → (ℝ × ℝ)

/-- Countably infinite product probability measure `Measure.infinitePi` on `ExampleOmega`. -/
noncomputable def exampleMeasure : Measure ExampleOmega :=
  Measure.infinitePi (fun _ : ℕ × Fin 1 ↦ exampleSampleMeasure)

/-- Definitional unfolding of `exampleMeasure`. -/
theorem exampleMeasure_def :
    exampleMeasure = Measure.infinitePi (fun _ : ℕ × Fin 1 ↦ exampleSampleMeasure) := by rfl

/-- `exampleMeasure` is a probability measure on `ExampleOmega`. -/
instance instIsProbabilityMeasureExampleMeasure : IsProbabilityMeasure exampleMeasure := by
  rw [exampleMeasure_def]
  infer_instance

/-- Coordinate evaluation sample process `ξ_{k,i}(ω) = ω(k, i)` on `ExampleOmega` (`(S3)`). -/
def exampleSample (k : ℕ) (i : Fin 1) (ω : ExampleOmega) : ℝ × ℝ :=
  ω (k, i)

@[simp, grind =] theorem exampleSample_apply (k : ℕ) (i : Fin 1) (ω : ExampleOmega) :
    exampleSample k i ω = ω (k, i) := by rfl

/-- Measurability of each sample random variable `exampleSample k i`. -/
theorem measurable_exampleSample (k : ℕ) (i : Fin 1) : Measurable (exampleSample k i) :=
  measurable_pi_apply (k, i)

/-- Mutual independence `iIndepFun` of all mini-batch samples across iterations (`(S2)`--`(S3)`). -/
theorem iIndepFun_exampleSample :
    iIndepFun (fun p : ℕ × Fin 1 ↦ exampleSample p.1 p.2) exampleMeasure := by
  rw [exampleMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ × Fin 1 ↦ exampleSampleMeasure) (fun _ ↦ measurable_id)

private lemma map_exampleSample (k : ℕ) (i : Fin 1) :
    exampleMeasure.map (exampleSample k i) = exampleSampleMeasure := by
  rw [exampleMeasure_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ × Fin 1 ↦ exampleSampleMeasure) (k, i)

/-- One-dimensional `±2`-valued stochastic coordinate oracle with mean `exampleScalarDeriv t` under
`unitIocMeasure` and deterministic restoring sign outside `(-1, 1)`. -/
noncomputable def exampleCoordOracle (t u : ℝ) : ℝ :=
  if u ∈ Ioc (0 : ℝ) 1 then
    if u ≤ (2 + exampleScalarDeriv t) / 4 then 2 else -2
  else
    if 0 ≤ t then 2 else -2

/-- Definitional unfolding of `exampleCoordOracle`. -/
theorem exampleCoordOracle_def (t u : ℝ) :
    exampleCoordOracle t u =
      if u ∈ Ioc (0 : ℝ) 1 then
        if u ≤ (2 + exampleScalarDeriv t) / 4 then 2 else -2
      else
        if 0 ≤ t then 2 else -2 := by rfl

/-- Every output of `exampleCoordOracle` has square `4`. -/
theorem exampleCoordOracle_sq (t u : ℝ) : exampleCoordOracle t u ^ 2 = 4 := by
  rw [exampleCoordOracle_def]
  split_ifs <;> norm_num

/-- Deterministic positive restoring gradient `exampleCoordOracle t u = 2` for all `t ≥ 1` and all
`u : ℝ` (with zero null-set exception). -/
theorem exampleCoordOracle_of_one_le {t : ℝ} (ht : 1 ≤ t) (u : ℝ) :
    exampleCoordOracle t u = 2 := by
  rw [exampleCoordOracle_def, exampleScalarDeriv_of_one_le ht]
  split_ifs with hu hle ht0
  · rfl
  · linarith [hu.2]
  · rfl
  · linarith

/-- Deterministic negative restoring gradient `exampleCoordOracle t u = -2` for all `t ≤ -1` and all
`u : ℝ` (with zero null-set exception). -/
theorem exampleCoordOracle_of_le_neg_one {t : ℝ} (ht : t ≤ -1) (u : ℝ) :
    exampleCoordOracle t u = -2 := by
  rw [exampleCoordOracle_def, show exampleScalarDeriv t = -2 by simp [exampleScalarDeriv_def, ht]]
  split_ifs with hu hle ht0
  · linarith [hu.1]
  · rfl
  · linarith
  · rfl

private lemma measurable_uncurry_exampleCoordOracle :
    Measurable (Function.uncurry exampleCoordOracle) := by
  have hm_Ioc : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc (0 : ℝ) 1} :=
    measurableSet_Ioc.preimage measurable_snd
  have hm_thresh : MeasurableSet {p : ℝ × ℝ | p.2 ≤ (2 + exampleScalarDeriv p.1) / 4} :=
    measurableSet_le measurable_snd
      (((continuous_const.add continuous_exampleScalarDeriv).div_const 4).measurable.comp
        measurable_fst)
  refine Measurable.ite hm_Ioc (Measurable.ite hm_thresh measurable_const measurable_const)
    (Measurable.ite (measurableSet_le measurable_const measurable_fst)
      measurable_const measurable_const)

private lemma integral_exampleCoordOracle (t : ℝ) :
    ∫ u, exampleCoordOracle t u ∂unitIocMeasure = exampleScalarDeriv t := by
  let p := (2 + exampleScalarDeriv t) / 4
  have habs := abs_le.mp (abs_exampleScalarDeriv_le_two t)
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have hae : exampleCoordOracle t =ᶠ[ae unitIocMeasure]
      fun u ↦ (Ioc (0 : ℝ) p).indicator (fun _ ↦ (4 : ℝ)) u - 2 := by
    rw [unitIocMeasure_def]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
    simp only [exampleCoordOracle_def, hu, ↓reduceIte]
    change (if u ≤ p then (2 : ℝ) else -2) = (Ioc (0 : ℝ) p).indicator (fun _ ↦ (4 : ℝ)) u - 2
    split_ifs with hup
    · have hmem : u ∈ Ioc (0 : ℝ) p := ⟨hu.1, hup⟩
      rw [indicator_of_mem hmem]; norm_num
    · have hnmem : u ∉ Ioc (0 : ℝ) p := fun hm ↦ hup hm.2
      rw [indicator_of_notMem hnmem]; norm_num
  rw [integral_congr_ae hae,
    integral_sub ((integrable_const (4 : ℝ)).indicator measurableSet_Ioc) (integrable_const 2),
    integral_indicator_const (4 : ℝ) measurableSet_Ioc, integral_const, probReal_univ,
    smul_eq_mul, smul_eq_mul, one_mul, measureReal_def, unitIocMeasure_def,
    Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hp1), Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hp0]
  dsimp [p]; ring

/-- Two-dimensional stochastic first-order oracle `G(θ, u) = (g(θ₀, u₁), g(θ₁, u₂))` (`(S2)`). -/
noncomputable def exampleOracle (θ : EuclideanSpace ℝ (Fin 2)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  exampleCoordOracle (θ.ofLp 0) u.1 • EuclideanSpace.single 0 1 +
    exampleCoordOracle (θ.ofLp 1) u.2 • EuclideanSpace.single 1 1

/-- Definitional unfolding of `exampleOracle`. -/
theorem exampleOracle_def (θ : EuclideanSpace ℝ (Fin 2)) (u : ℝ × ℝ) :
    exampleOracle θ u =
      exampleCoordOracle (θ.ofLp 0) u.1 • EuclideanSpace.single 0 1 +
        exampleCoordOracle (θ.ofLp 1) u.2 • EuclideanSpace.single 1 1 := by rfl

@[simp, grind =] theorem exampleOracle_apply (θ : EuclideanSpace ℝ (Fin 2)) (u : ℝ × ℝ)
    (i : Fin 2) :
    (exampleOracle θ u).ofLp i =
      if i = 0 then exampleCoordOracle (θ.ofLp 0) u.1 else exampleCoordOracle (θ.ofLp 1) u.2 := by
  fin_cases i <;> simp [exampleOracle_def]

/-- Joint measurability `Measurable (Function.uncurry exampleOracle)`. -/
theorem measurable_uncurry_exampleOracle : Measurable (Function.uncurry exampleOracle) := by
  have hc0 : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      exampleCoordOracle (q.1.ofLp 0) q.2.1) :=
    measurable_uncurry_exampleCoordOracle.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.comp
        measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hc1 : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      exampleCoordOracle (q.1.ofLp 1) q.2.2) :=
    measurable_uncurry_exampleCoordOracle.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.comp
        measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  exact (hc0.smul_const (EuclideanSpace.single 0 1)).add
    (hc1.smul_const (EuclideanSpace.single 1 1))

/-- Coordinatewise squared magnitude `((exampleOracle θ u).ofLp i) ^ 2 = 4`. -/
theorem exampleOracle_sq (θ : EuclideanSpace ℝ (Fin 2)) (u : ℝ × ℝ) (i : Fin 2) :
    ((exampleOracle θ u).ofLp i) ^ 2 = 4 := by
  rw [exampleOracle_apply]; split_ifs <;> exact exampleCoordOracle_sq _ _

private lemma norm_sq_exampleOracle (θ : EuclideanSpace ℝ (Fin 2)) (u : ℝ × ℝ) :
    ‖exampleOracle θ u‖ ^ 2 = 8 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, exampleOracle_sq]; norm_num

private lemma coord_oracle_sample_integrable_and_integral (t : ℝ) (π : ℝ × ℝ → ℝ)
    (hπ : Measurable π) (hmap_π : exampleSampleMeasure.map π = unitIocMeasure)
    (k : ℕ) (i : Fin 1) :
    Integrable (fun ω ↦ exampleCoordOracle t (π (exampleSample k i ω))) exampleMeasure ∧
      ∫ ω, exampleCoordOracle t (π (exampleSample k i ω)) ∂exampleMeasure =
        exampleScalarDeriv t := by
  have hm : Measurable (fun u : ℝ ↦ exampleCoordOracle t u) :=
    measurable_uncurry_exampleCoordOracle.comp (measurable_const.prodMk measurable_id)
  let φ : ExampleOmega → ℝ := π ∘ exampleSample k i
  have hφ : Measurable φ := hπ.comp (measurable_exampleSample k i)
  have hint : Integrable (fun ω ↦ exampleCoordOracle t (φ ω)) exampleMeasure := by
    refine Integrable.of_bound (hm.comp hφ).aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← sq_le_sq,
      exampleCoordOracle_sq]
    norm_num
  have hmap : exampleMeasure.map φ = unitIocMeasure := by
    rw [← Measure.map_map hπ (measurable_exampleSample k i), map_exampleSample, hmap_π]
  refine ⟨hint, ?_⟩
  change ∫ ω, exampleCoordOracle t (φ ω) ∂exampleMeasure = exampleScalarDeriv t
  rw [← integral_map hφ.aemeasurable hm.aestronglyMeasurable, hmap, integral_exampleCoordOracle]

/-- Unbiasedness and Bochner integrability of `exampleOracle` (`(S2)\eqref{gradient}`). -/
theorem unbiased_exampleOracle (θ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (i : Fin 1) :
    Integrable (fun ω ↦ exampleOracle θ (exampleSample k i ω)) exampleMeasure ∧
      ∫ ω, exampleOracle θ (exampleSample k i ω) ∂exampleMeasure = gradient exampleLoss θ := by
  have hfst : exampleSampleMeasure.map Prod.fst = unitIocMeasure := by
    rw [exampleSampleMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : exampleSampleMeasure.map Prod.snd = unitIocMeasure := by
    rw [exampleSampleMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  obtain ⟨hi0, heval0⟩ :=
    coord_oracle_sample_integrable_and_integral (θ.ofLp 0) Prod.fst measurable_fst hfst k i
  obtain ⟨hi1, heval1⟩ :=
    coord_oracle_sample_integrable_and_integral (θ.ofLp 1) Prod.snd measurable_snd hsnd k i
  refine ⟨((hi0.smul_const (EuclideanSpace.single 0 1)).add
      (hi1.smul_const (EuclideanSpace.single 1 1))).congr
      (Eventually.of_forall fun ω ↦ (exampleOracle_def θ (exampleSample k i ω)).symm), ?_⟩
  simp only [exampleOracle_def]
  rw [integral_add (hi0.smul_const _) (hi1.smul_const _), integral_smul_const,
    integral_smul_const, heval0, heval1]
  ext j; fin_cases j <;> simp [gradient_exampleLoss_apply]

/-- Exact variance identity `𝔼[‖G(θ, ξ) - ∇f(θ)‖^2] = 8 - ‖∇f(θ)‖^2`. -/
theorem integral_norm_exampleOracle_sub_sq (θ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (i : Fin 1) :
    ∫ ω, ‖exampleOracle θ (exampleSample k i ω) - gradient exampleLoss θ‖ ^ 2 ∂exampleMeasure =
      8 - ‖gradient exampleLoss θ‖ ^ 2 := by
  set g := gradient exampleLoss θ
  have hpt : ∀ ω, ‖exampleOracle θ (exampleSample k i ω) - g‖ ^ 2 =
      (8 + ‖g‖ ^ 2) - 2 * ⟪exampleOracle θ (exampleSample k i ω), g⟫_ℝ := fun ω ↦ by
    rw [norm_sub_sq_real, norm_sq_exampleOracle]; ring
  have hintX := (unbiased_exampleOracle θ k i).1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ g
  have hinner_eq : (fun ω ↦ ⟪exampleOracle θ (exampleSample k i ω), g⟫_ℝ) =
      fun ω ↦ L (exampleOracle θ (exampleSample k i ω)) := by
    ext ω; dsimp only [L]; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  simp_rw [hpt]
  rw [integral_sub (integrable_const _) ((hinner_eq ▸ L.integrable_comp hintX).const_mul 2),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hinner_eq,
    L.integral_comp_comm hintX, (unbiased_exampleOracle θ k i).2]
  have hLg : L (gradient exampleLoss θ) = ‖g‖ ^ 2 := by
    dsimp only [L, g]; rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  rw [hLg]; ring

/-- Uniform variance bound `𝔼[‖G(θ, ξ) - ∇f(θ)‖^2] ≤ 3^2` (`(S2)\eqref{sigma}` with `σ = 3`). -/
theorem variance_exampleOracle (θ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (i : Fin 1) :
    Integrable (fun ω ↦ ‖exampleOracle θ (exampleSample k i ω) - gradient exampleLoss θ‖ ^ 2)
        exampleMeasure ∧
      ∫ ω, ‖exampleOracle θ (exampleSample k i ω) - gradient exampleLoss θ‖ ^ 2 ∂exampleMeasure ≤
        3 ^ 2 := by
  have hm : Measurable (fun ω ↦
      ‖exampleOracle θ (exampleSample k i ω) - gradient exampleLoss θ‖ ^ 2) :=
    (((measurable_uncurry_exampleOracle.comp
      (measurable_const.prodMk (measurable_exampleSample k i))).sub
      measurable_const).norm).pow_const 2
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable 36 (Eventually.of_forall fun ω ↦ ?_), ?_⟩
  · have hX : ‖exampleOracle θ (exampleSample k i ω)‖ ≤ 3 :=
      norm_le_of_coord_sq_sum_le (by positivity)
        (by rw [exampleOracle_sq, exampleOracle_sq]; norm_num)
    have htri : ‖exampleOracle θ (exampleSample k i ω) - gradient exampleLoss θ‖ ≤ 6 := by
      linarith [norm_sub_le (exampleOracle θ (exampleSample k i ω)) (gradient exampleLoss θ),
        norm_gradient_exampleLoss_le θ]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (exampleOracle θ (exampleSample k i ω) - gradient exampleLoss θ)]
  · rw [integral_norm_exampleOracle_sub_sq]; nlinarith [sq_nonneg ‖gradient exampleLoss θ‖]

/-- Strictly positive noise variance `𝔼[‖G(0, ξ) - ∇f(0)‖^2] = 8` at the stationary point `0`. -/
theorem pos_variance_exampleOracle_zero :
    ∫ ω, ‖exampleOracle 0 (exampleSample 0 0 ω) - gradient exampleLoss 0‖ ^ 2 ∂exampleMeasure =
      8 := by
  rw [integral_norm_exampleOracle_sub_sq,
    (isStationaryPoint_iff exampleLoss 0).mp isStationaryPoint_exampleLoss_zero, norm_zero]
  norm_num

/-! ### 4. Stochastic Adam trajectory verification (`exampleAdam`) -/

/-- Stochastic Adam instance on `exampleLoss` initialized at `θ₀ = 0` with `d = 2`, `b = 1`. -/
noncomputable def exampleAdam (lr beta1 beta2 : ℕ → ℝ) :
    StochasticAdam 2 1 ExampleOmega (ℝ × ℝ) where
  initParams := 0
  lr := lr
  beta1 := beta1
  beta2 := beta2
  gradOracle := exampleOracle
  sample := exampleSample

/-- Definitional unfolding of `exampleAdam`. -/
theorem exampleAdam_def (lr beta1 beta2 : ℕ → ℝ) :
    exampleAdam lr beta1 beta2 =
      { initParams := 0, lr := lr, beta1 := beta1, beta2 := beta2,
        gradOracle := exampleOracle, sample := exampleSample } := by rfl

@[simp, grind =] theorem exampleAdam_initParams (lr beta1 beta2 : ℕ → ℝ) :
    (exampleAdam lr beta1 beta2).initParams = 0 := by rfl

@[simp, grind =] theorem exampleAdam_lr (lr beta1 beta2 : ℕ → ℝ) :
    (exampleAdam lr beta1 beta2).lr = lr := by rfl

@[simp, grind =] theorem exampleAdam_beta1 (lr beta1 beta2 : ℕ → ℝ) :
    (exampleAdam lr beta1 beta2).beta1 = beta1 := by rfl

@[simp, grind =] theorem exampleAdam_beta2 (lr beta1 beta2 : ℕ → ℝ) :
    (exampleAdam lr beta1 beta2).beta2 = beta2 := by rfl

@[simp, grind =] theorem exampleAdam_gradOracle (lr beta1 beta2 : ℕ → ℝ) :
    (exampleAdam lr beta1 beta2).gradOracle = exampleOracle := by rfl

@[simp, grind =] theorem exampleAdam_sample (lr beta1 beta2 : ℕ → ℝ) :
    (exampleAdam lr beta1 beta2).sample = exampleSample := by rfl

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma range_triple_eq_singleton {F : ℕ → ExampleOmega → Fin 2 → ℝ} {c : ℝ}
    (hF : ∀ k ω i, F k ω i = c) : {r : ℝ | ∃ k ω i, F k ω i = r} = {c} := by
  have : Nonempty ExampleOmega := inferInstance
  obtain ⟨ω₀⟩ := ‹Nonempty ExampleOmega›
  ext r
  simp only [Set.mem_ofPred_eq, mem_singleton_iff, hF]
  exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, ω₀, 0, hr.symm⟩⟩

/-- Unit-batch stochastic gradient evaluation on `exampleAdam`. -/
theorem exampleAdam_grad_apply (lr beta1 beta2 : ℕ → ℝ) (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    ((exampleAdam lr beta1 beta2).grad k ω).ofLp i =
      (exampleOracle ((exampleAdam lr beta1 beta2).params k ω) (exampleSample k 0 ω)).ofLp i := by
  simp [StochasticAdam.grad_def, miniBatchGrad_apply]

/-- Pathwise coordinatewise squared stochastic gradient `g_{k,i}(ω)^2 = 4`. -/
theorem grad_sq_eq_four (lr beta1 beta2 : ℕ → ℝ) (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    (((exampleAdam lr beta1 beta2).grad k ω).ofLp i) ^ 2 = 4 := by
  rw [exampleAdam_grad_apply, exampleOracle_sq]

/-- Pathwise stochastic gradient norm bound `‖g_k(ω)‖ ≤ 3` (`(A1)` with `B = 3`). -/
theorem norm_grad_le_three (lr beta1 beta2 : ℕ → ℝ) (k : ℕ) (ω : ExampleOmega) :
    ‖(exampleAdam lr beta1 beta2).grad k ω‖ ≤ 3 :=
  norm_le_of_coord_sq_sum_le (by positivity) (by rw [grad_sq_eq_four, grad_sq_eq_four]; norm_num)

/-- Exact squared-gradient supremum `M = 4` for `exampleAdam`. -/
theorem gradSqSup_exampleAdam_eq_four (lr beta1 beta2 : ℕ → ℝ) :
    (exampleAdam lr beta1 beta2).gradSqSup = 4 := by
  rw [StochasticAdam.gradSqSup_def, range_triple_eq_singleton (grad_sq_eq_four lr beta1 beta2),
    csSup_singleton]

/-- Closed-form second moment `v_{k,i}(ω) = 4 (1 - β₂^{k+1})` for constant `beta2 = constLr β₂`. -/
theorem secondMoment_eq (lr beta1 : ℕ → ℝ) (β₂ : ℝ) (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    ((exampleAdam lr beta1 (constLr β₂)).secondMoment k ω).ofLp i = 4 * (1 - β₂ ^ (k + 1)) := by
  induction k with
  | zero =>
    rw [StochasticAdam.secondMoment_apply, StochasticAdam.secondMomentPrev_zero,
      exampleAdam_beta2, constLr_apply, PiLp.zero_apply, grad_sq_eq_four]; ring
  | succ k ih =>
    rw [StochasticAdam.secondMoment_apply, StochasticAdam.secondMomentPrev_succ,
      exampleAdam_beta2, constLr_apply, ih, grad_sq_eq_four]; ring

/-- Constant bias-corrected second moment `v̂_{k,i}(ω) = 4` for `constLr β₂` (`0 ≤ β₂ < 1`). -/
theorem secondMomentHat_eq_four (lr beta1 : ℕ → ℝ) {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    ((exampleAdam lr beta1 (constLr β₂)).secondMomentHat k ω).ofLp i = 4 := by
  have hden : 1 - β₂ ^ (k + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hβ₂0 hβ₂1 (Nat.succ_ne_zero k))).ne'
  rw [StochasticAdam.secondMomentHat_apply, secondMoment_eq, exampleAdam_beta2, constLr_apply,
    mul_div_cancel_right₀ 4 hden]

/-- Strict positivity `0 < v_*` of `secondMomentInf` for `constLr β₂` (`0 ≤ β₂ < 1`). -/
theorem secondMomentInf_pos (lr beta1 : ℕ → ℝ) {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    0 < (exampleAdam lr beta1 (constLr β₂)).secondMomentInf := by
  have : Nonempty ExampleOmega := inferInstance
  obtain ⟨ω₀⟩ := ‹Nonempty ExampleOmega›
  rw [StochasticAdam.secondMomentInf_def]
  have hlb : 4 * (1 - β₂) ≤ sInf {r : ℝ | ∃ k ω i,
      ((exampleAdam lr beta1 (constLr β₂)).secondMoment k ω).ofLp i = r} := by
    refine le_csInf ⟨4 * (1 - β₂ ^ 1), 0, ω₀, 0, secondMoment_eq lr beta1 β₂ 0 ω₀ 0⟩ ?_
    rintro r ⟨k, ω, i, rfl⟩
    rw [secondMoment_eq]
    have hpow : β₂ ^ (k + 1) ≤ β₂ := by
      simpa using pow_le_pow_of_le_one hβ₂0 hβ₂1.le (Nat.succ_pos k)
    linarith
  linarith

/-- Condition `\eqref{max_1}` (`IsMonotoneSecondMomentHat`) holds for `constLr β₂`. -/
theorem isMonotoneSecondMomentHat_const (lr beta1 : ℕ → ℝ) {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂)
    (hβ₂1 : β₂ < 1) :
    (exampleAdam lr beta1 (constLr β₂)).IsMonotoneSecondMomentHat := by
  rw [StochasticAdam.isMonotoneSecondMomentHat_iff]
  intro k ω i
  rw [secondMomentHat_eq_four lr beta1 hβ₂0 hβ₂1 k ω i,
    secondMomentHat_eq_four lr beta1 hβ₂0 hβ₂1 (k + 1) ω i]

/-- Exact second moment `v_{k,i}(ω) = 4` for diminishing `beta2 = diminishingBeta2 b₂`. -/
theorem secondMoment_eq_four (lr beta1 : ℕ → ℝ) (b₂ : ℝ) (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    ((exampleAdam lr beta1 (diminishingBeta2 b₂)).secondMoment k ω).ofLp i = 4 := by
  induction k with
  | zero =>
    rw [StochasticAdam.secondMoment_apply, StochasticAdam.secondMomentPrev_zero,
      exampleAdam_beta2, diminishingBeta2_zero, PiLp.zero_apply, grad_sq_eq_four]; ring
  | succ k ih =>
    rw [StochasticAdam.secondMoment_apply, StochasticAdam.secondMomentPrev_succ,
      exampleAdam_beta2, ih, grad_sq_eq_four]; ring

/-- Strict positivity `0 < v_*` of `secondMomentInf` for `diminishingBeta2 b₂`. -/
theorem secondMomentInf_pos_dim (lr beta1 : ℕ → ℝ) (b₂ : ℝ) :
    0 < (exampleAdam lr beta1 (diminishingBeta2 b₂)).secondMomentInf := by
  rw [StochasticAdam.secondMomentInf_def,
    range_triple_eq_singleton (secondMoment_eq_four lr beta1 b₂), csInf_singleton]
  norm_num

private lemma secondMomentHat_dim_zero (lr beta1 : ℕ → ℝ) (b₂ : ℝ) (ω : ExampleOmega) (i : Fin 2) :
    ((exampleAdam lr beta1 (diminishingBeta2 b₂)).secondMomentHat 0 ω).ofLp i = 4 := by
  rw [StochasticAdam.secondMomentHat_apply, secondMoment_eq_four, exampleAdam_beta2,
    diminishingBeta2_zero]
  norm_num

/-- Closed-form bias-corrected second moment `v̂_{k,i}(ω) = 4 k^{b₂}` (`k ≥ 1`) for
`diminishingBeta2 b₂` (`0 < b₂`). -/
theorem secondMomentHat_dim_eq (lr beta1 : ℕ → ℝ) {b₂ : ℝ} (hb₂ : 0 < b₂) {k : ℕ} (hk : 1 ≤ k)
    (ω : ExampleOmega) (i : Fin 2) :
    ((exampleAdam lr beta1 (diminishingBeta2 b₂)).secondMomentHat k ω).ofLp i =
      4 * (k : ℝ) ^ b₂ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [StochasticAdam.secondMomentHat_apply, secondMoment_eq_four, exampleAdam_beta2,
    one_sub_diminishingBeta2_pow_succ hb₂ hk, Real.rpow_neg hkpos.le, div_inv_eq_mul]

/-- Uniform lower bound `4 ≤ v̂_{k,i}(ω)` for `diminishingBeta2 b₂` (`0 < b₂`). -/
theorem four_le_secondMomentHat_dim (lr beta1 : ℕ → ℝ) {b₂ : ℝ} (hb₂ : 0 < b₂)
    (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    4 ≤ ((exampleAdam lr beta1 (diminishingBeta2 b₂)).secondMomentHat k ω).ofLp i := by
  cases k with
  | zero => rw [secondMomentHat_dim_zero]
  | succ m =>
    rw [secondMomentHat_dim_eq lr beta1 hb₂ (Nat.succ_pos m) ω i]
    linarith [Real.one_le_rpow (by exact_mod_cast Nat.succ_pos m : (1 : ℝ) ≤ (m + 1 : ℕ)) hb₂.le]

/-- Condition `\eqref{max_1}` (`IsMonotoneSecondMomentHat`) holds for `diminishingBeta2 b₂`
(`0 < b₂`). -/
theorem isMonotoneSecondMomentHat_dim (lr beta1 : ℕ → ℝ) {b₂ : ℝ} (hb₂ : 0 < b₂) :
    (exampleAdam lr beta1 (diminishingBeta2 b₂)).IsMonotoneSecondMomentHat := by
  rw [StochasticAdam.isMonotoneSecondMomentHat_iff]
  intro k ω i
  cases k with
  | zero => rw [secondMomentHat_dim_zero]; exact four_le_secondMomentHat_dim lr beta1 hb₂ 1 ω i
  | succ m =>
    rw [secondMomentHat_dim_eq lr beta1 hb₂ (Nat.succ_pos m) ω i,
      secondMomentHat_dim_eq lr beta1 hb₂ (Nat.succ_pos (m + 1)) ω i]
    linarith [Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_succ (m + 1) : ((m + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ)) hb₂.le]

/-! ### 5. Pathwise parameter boundedness `(A2)` across constant and diminishing schedules -/

private lemma abs_grad_eq_two (lr beta1 beta2 : ℕ → ℝ) (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    |((exampleAdam lr beta1 beta2).grad k ω).ofLp i| = 2 := by
  have hsq := grad_sq_eq_four lr beta1 beta2 k ω i
  nlinarith [abs_nonneg (((exampleAdam lr beta1 beta2).grad k ω).ofLp i),
    sq_abs (((exampleAdam lr beta1 beta2).grad k ω).ofLp i)]

private lemma abs_firstMoment_le_two (lr beta1 beta2 : ℕ → ℝ)
    (hβ1_0 : ∀ j, 0 ≤ beta1 j) (hβ1_1 : ∀ j, beta1 j ≤ 1)
    (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    |((exampleAdam lr beta1 beta2).firstMoment k ω).ofLp i| ≤ 2 := by
  induction k with
  | zero =>
    rw [StochasticAdam.firstMoment_apply, StochasticAdam.firstMomentPrev_zero]
    simp only [exampleAdam_beta1, PiLp.zero_apply, mul_zero, zero_add]
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hβ1_1 0)), abs_grad_eq_two]
    linarith [hβ1_0 0]
  | succ k ih =>
    rw [StochasticAdam.firstMoment_apply, StochasticAdam.firstMomentPrev_succ, exampleAdam_beta1]
    have hmul := mul_le_mul_of_nonneg_left ih (hβ1_0 (k + 1))
    calc
      |beta1 (k + 1) * ((exampleAdam lr beta1 beta2).firstMoment k ω).ofLp i +
          (1 - beta1 (k + 1)) * ((exampleAdam lr beta1 beta2).grad (k + 1) ω).ofLp i|
          ≤ beta1 (k + 1) * |((exampleAdam lr beta1 beta2).firstMoment k ω).ofLp i| +
              (1 - beta1 (k + 1)) * 2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hβ1_0 (k + 1)),
              abs_of_nonneg (sub_nonneg.mpr (hβ1_1 (k + 1))), abs_grad_eq_two]
      _ ≤ beta1 (k + 1) * 2 + (1 - beta1 (k + 1)) * 2 := by linarith
      _ = 2 := by ring

private lemma abs_firstMomentPrev_le_two (lr beta1 beta2 : ℕ → ℝ)
    (hβ1_0 : ∀ j, 0 ≤ beta1 j) (hβ1_1 : ∀ j, beta1 j ≤ 1)
    (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    |((exampleAdam lr beta1 beta2).firstMomentPrev k ω).ofLp i| ≤ 2 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [StochasticAdam.firstMomentPrev_succ]
    exact abs_firstMoment_le_two lr beta1 beta2 hβ1_0 hβ1_1 k ω i

private lemma abs_firstMoment_const_le (lr beta2 : ℕ → ℝ) {β₁ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1) (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    |((exampleAdam lr (constLr β₁) beta2).firstMoment k ω).ofLp i| ≤ 2 * (1 - β₁ ^ (k + 1)) := by
  induction k with
  | zero =>
    rw [StochasticAdam.firstMoment_apply, StochasticAdam.firstMomentPrev_zero]
    simp only [exampleAdam_beta1, constLr_apply, PiLp.zero_apply, mul_zero, zero_add, pow_one]
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hβ₁1), abs_grad_eq_two, mul_comm]
  | succ k ih =>
    rw [StochasticAdam.firstMoment_apply, StochasticAdam.firstMomentPrev_succ, exampleAdam_beta1,
      constLr_apply]
    have hmul := mul_le_mul_of_nonneg_left ih hβ₁0
    calc
      |β₁ * ((exampleAdam lr (constLr β₁) beta2).firstMoment k ω).ofLp i +
          (1 - β₁) * ((exampleAdam lr (constLr β₁) beta2).grad (k + 1) ω).ofLp i|
          ≤ β₁ * |((exampleAdam lr (constLr β₁) beta2).firstMoment k ω).ofLp i| +
              (1 - β₁) * 2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hβ₁0, abs_of_nonneg (sub_nonneg.mpr hβ₁1),
              abs_grad_eq_two]
      _ ≤ β₁ * (2 * (1 - β₁ ^ (k + 1))) + (1 - β₁) * 2 := by linarith
      _ = 2 * (1 - β₁ ^ (k + 2)) := by ring

private lemma abs_step_const_beta1_le_one (lr beta2 : ℕ → ℝ) {β₁ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hlr : ∀ k, 0 ≤ lr k ∧ lr k ≤ 1)
    (hv : ∀ k ω i, 4 ≤ ((exampleAdam lr (constLr β₁) beta2).secondMomentHat k ω).ofLp i)
    (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    |lr k * (((exampleAdam lr (constLr β₁) beta2).firstMomentHat k ω).ofLp i /
      Real.sqrt (((exampleAdam lr (constLr β₁) beta2).secondMomentHat k ω).ofLp i))| ≤ 1 := by
  have hden_pos : 0 < 1 - β₁ ^ (k + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ₁0 hβ₁1 (Nat.succ_ne_zero k))
  have hmhat : |((exampleAdam lr (constLr β₁) beta2).firstMomentHat k ω).ofLp i| ≤ 2 := by
    rw [StochasticAdam.firstMomentHat_apply, exampleAdam_beta1, constLr_apply, abs_div,
      abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    exact abs_firstMoment_const_le lr beta2 hβ₁0 hβ₁1.le k ω i
  have hsqrt : 2 ≤
      Real.sqrt (((exampleAdam lr (constLr β₁) beta2).secondMomentHat k ω).ofLp i) := by
    rw [← sqrt_four_eq_two]
    exact Real.sqrt_le_sqrt (hv k ω i)
  have hsqrt_pos : 0 <
      Real.sqrt (((exampleAdam lr (constLr β₁) beta2).secondMomentHat k ω).ofLp i) := by
    linarith
  rw [abs_mul, abs_div, abs_of_nonneg (hlr k).1, abs_of_pos hsqrt_pos]
  calc
    lr k * (|((exampleAdam lr (constLr β₁) beta2).firstMomentHat k ω).ofLp i| /
        Real.sqrt (((exampleAdam lr (constLr β₁) beta2).secondMomentHat k ω).ofLp i))
        ≤ 1 * (2 / 2) := by
          refine mul_le_mul (hlr k).2 ?_ (div_nonneg (abs_nonneg _) hsqrt_pos.le) zero_le_one
          rw [div_le_div_iff₀ hsqrt_pos two_pos]
          nlinarith
    _ = 1 := by norm_num

private lemma grad_eq_two_of_one_le (lr beta1 beta2 : ℕ → ℝ) {k : ℕ} {ω : ExampleOmega} {i : Fin 2}
    (ht : 1 ≤ ((exampleAdam lr beta1 beta2).params k ω).ofLp i) :
    ((exampleAdam lr beta1 beta2).grad k ω).ofLp i = 2 := by
  rw [exampleAdam_grad_apply, exampleOracle_apply]
  fin_cases i <;> exact exampleCoordOracle_of_one_le ht _

private lemma grad_eq_neg_two_of_le_neg_one (lr beta1 beta2 : ℕ → ℝ) {k : ℕ} {ω : ExampleOmega}
    {i : Fin 2} (ht : ((exampleAdam lr beta1 beta2).params k ω).ofLp i ≤ -1) :
    ((exampleAdam lr beta1 beta2).grad k ω).ofLp i = -2 := by
  rw [exampleAdam_grad_apply, exampleOracle_apply]
  fin_cases i <;> exact exampleCoordOracle_of_le_neg_one ht _

private lemma scalar_potential_step {θ m g α β₁ d s : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hd : 1 - β₁ ≤ d) (hs : 2 ≤ s)
    (hstep : |α * (((β₁ * m + (1 - β₁) * g) / d) / s)| ≤ 1)
    (hm'_abs : |β₁ * m + (1 - β₁) * g| ≤ 2)
    (hg_restore : 1 ≤ θ → g = 2)
    (hpot : max θ 1 + max (-m) 0 / (2 * (1 - β₁) ^ 2) ≤ 2 + 1 / (1 - β₁) ^ 2) :
    let m' := β₁ * m + (1 - β₁) * g
    let θ' := θ - α * ((m' / d) / s)
    max θ' 1 + max (-m') 0 / (2 * (1 - β₁) ^ 2) ≤ 2 + 1 / (1 - β₁) ^ 2 := by
  intro m' θ'
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hsq_pos : 0 < 2 * (1 - β₁) ^ 2 := by positivity
  have hd_pos : 0 < d := lt_of_lt_of_le h1β hd
  have hs_pos : 0 < s := by linarith
  rcases lt_or_ge θ 1 with hθlt | hθge
  · have hmaxθ : max θ' 1 ≤ 2 :=
      max_le (by dsimp [θ']; linarith [(abs_le.mp hstep).1]) (by norm_num)
    have hmaxm : max (-m') 0 / (2 * (1 - β₁) ^ 2) ≤ 1 / (1 - β₁) ^ 2 := by
      have hmle : max (-m') 0 ≤ 2 := max_le (by linarith [(abs_le.mp hm'_abs).1]) (by norm_num)
      rw [div_le_div_iff₀ hsq_pos (sq_pos_of_pos h1β)]; nlinarith [sq_pos_of_pos h1β]
    linarith
  · have hm'_eq : m' = β₁ * m + (1 - β₁) * 2 := by dsimp [m']; rw [hg_restore hθge]
    rcases le_or_gt 0 m' with hm'_nn | hm'_neg
    · have hΔ_nn : 0 ≤ α * ((m' / d) / s) :=
        mul_nonneg hα0 (div_nonneg (div_nonneg hm'_nn hd_pos.le) hs_pos.le)
      have hmaxθ : max θ' 1 ≤ max θ 1 :=
        max_le ((by dsimp [θ']; linarith : θ' ≤ θ).trans (le_max_left _ _))
          (hθge.trans (le_max_left _ _))
      have hprev_nn : 0 ≤ max (-m) 0 / (2 * (1 - β₁) ^ 2) :=
        div_nonneg (le_max_right _ _) hsq_pos.le
      rw [max_eq_right (by linarith : -m' ≤ 0), zero_div, add_zero]; linarith
    · have hm_neg : m < 0 := by
        by_contra hnn; push Not at hnn
        linarith [add_nonneg (mul_nonneg hβ₁0 hnn) (by positivity : 0 ≤ (1 - β₁) * 2)]
      have hprod_pos : 0 < d * s := mul_pos hd_pos hs_pos
      have hinc : θ' - θ ≤ 1 / (1 - β₁) := by
        rw [show θ' - θ = α * ((-m') / (d * s)) by dsimp [θ']; ring]
        calc
          α * ((-m') / (d * s)) ≤ 1 * ((-m') / (d * s)) :=
            mul_le_mul_of_nonneg_right hα1 (div_nonneg (by linarith) hprod_pos.le)
          _ ≤ 2 / (2 * (1 - β₁)) := by
            rw [one_mul, div_le_div_iff₀ hprod_pos (by positivity)]
            nlinarith [(abs_le.mp hm'_abs).1]
          _ = 1 / (1 - β₁) := by field_simp [h1β.ne']
      have hmaxθ : max θ' 1 ≤ max θ 1 + 1 / (1 - β₁) := by
        rw [max_eq_left hθge]; exact max_le (by linarith) (by linarith [div_pos one_pos h1β])
      have hmaxm_diff : max (-m') 0 / (2 * (1 - β₁) ^ 2) -
          max (-m) 0 / (2 * (1 - β₁) ^ 2) ≤ -(1 / (1 - β₁)) := by
        rw [max_eq_left (by linarith : 0 ≤ -m'), max_eq_left (by linarith : 0 ≤ -m), ← sub_div]
        calc
          ((-m') - (-m)) / (2 * (1 - β₁) ^ 2) ≤ (-2 * (1 - β₁)) / (2 * (1 - β₁) ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith [hm'_eq]) hsq_pos.le
          _ = -(1 / (1 - β₁)) := by field_simp [h1β.ne']
      linarith

/-- Coordinatewise parameter bound `|θ_{k,i}(ω)| ≤ 2 + (1 - β₁)^{-2}` for any constant momentum
`β₁ ∈ [0, 1)` (including `β₁` arbitrarily close to `1`) whenever `0 ≤ lr k ≤ 1` and
`4 ≤ v̂_{k,i}(ω)`. -/
theorem abs_params_le_of_const_beta1 (lr beta2 : ℕ → ℝ) {β₁ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hlr : ∀ k, 0 ≤ lr k ∧ lr k ≤ 1)
    (hv : ∀ k ω i, 4 ≤ ((exampleAdam lr (constLr β₁) beta2).secondMomentHat k ω).ofLp i)
    (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    |((exampleAdam lr (constLr β₁) beta2).params k ω).ofLp i| ≤ 2 + 1 / (1 - β₁) ^ 2 := by
  let adam := exampleAdam lr (constLr β₁) beta2
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hsq_pos : 0 < 2 * (1 - β₁) ^ 2 := by positivity
  suffices hpot :
      (max ((adam.params k ω).ofLp i) 1 +
        max (-(adam.firstMomentPrev k ω).ofLp i) 0 / (2 * (1 - β₁) ^ 2) ≤
        2 + 1 / (1 - β₁) ^ 2) ∧
      (max (-(adam.params k ω).ofLp i) 1 +
        max ((adam.firstMomentPrev k ω).ofLp i) 0 / (2 * (1 - β₁) ^ 2) ≤
        2 + 1 / (1 - β₁) ^ 2) by
    have hnn1 : 0 ≤ max (-(adam.firstMomentPrev k ω).ofLp i) 0 / (2 * (1 - β₁) ^ 2) :=
      div_nonneg (le_max_right _ _) hsq_pos.le
    have hnn2 : 0 ≤ max ((adam.firstMomentPrev k ω).ofLp i) 0 / (2 * (1 - β₁) ^ 2) :=
      div_nonneg (le_max_right _ _) hsq_pos.le
    exact abs_le.mpr ⟨by linarith [le_max_left (-(adam.params k ω).ofLp i) 1, hpot.2],
      (le_max_left _ 1).trans (by linarith [hpot.1])⟩
  induction k with
  | zero =>
    simp only [adam, StochasticAdam.params_zero, StochasticAdam.firstMomentPrev_zero,
      exampleAdam_initParams, PiLp.zero_apply, neg_zero, max_self, zero_div, add_zero]
    have hmax : max (0 : ℝ) 1 = 1 := by norm_num
    have hpos_inv : 0 ≤ 1 / (1 - β₁) ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  | succ k ih =>
    have hstep_abs := abs_step_const_beta1_le_one lr beta2 hβ₁0 hβ₁1 hlr hv k ω i
    have hm_abs := abs_firstMoment_le_two lr (constLr β₁) beta2
      (fun _ ↦ by simp [hβ₁0]) (fun _ ↦ by simp [hβ₁1.le]) k ω i
    have hd : 1 - β₁ ≤ 1 - β₁ ^ (k + 1) := by
      have hp : β₁ ^ (k + 1) ≤ β₁ := by
        simpa using pow_le_pow_of_le_one hβ₁0 hβ₁1.le (Nat.succ_pos k)
      linarith
    have hs : 2 ≤ Real.sqrt ((adam.secondMomentHat k ω).ofLp i) :=
      sqrt_four_eq_two ▸ Real.sqrt_le_sqrt (hv k ω i)
    simp only [StochasticAdam.params_succ_apply, StochasticAdam.firstMomentPrev_succ,
      StochasticAdam.firstMomentHat_apply, StochasticAdam.firstMoment_apply, adam,
      exampleAdam_lr, exampleAdam_beta1, constLr_apply] at hstep_abs hm_abs ⊢
    refine ⟨scalar_potential_step hβ₁0 hβ₁1 (hlr k).1 (hlr k).2 hd hs hstep_abs hm_abs
      (fun hge ↦ grad_eq_two_of_one_le lr (constLr β₁) beta2 hge) ih.1, ?_⟩
    set mprev := ((exampleAdam lr (constLr β₁) beta2).firstMomentPrev k ω).ofLp i
    set gk := ((exampleAdam lr (constLr β₁) beta2).grad k ω).ofLp i
    set vhat := ((exampleAdam lr (constLr β₁) beta2).secondMomentHat k ω).ofLp i
    have hstep_neg :
        |lr k * (((β₁ * (-mprev) + (1 - β₁) * (-gk)) / (1 - β₁ ^ (k + 1))) / Real.sqrt vhat)| ≤
          1 := by
      convert hstep_abs using 1; rw [← abs_neg]; congr 1; ring
    have hm_neg_abs : |β₁ * (-mprev) + (1 - β₁) * (-gk)| ≤ 2 := by
      convert hm_abs using 1; rw [← abs_neg]; congr 1; ring
    have hneg_step := scalar_potential_step hβ₁0 hβ₁1 (hlr k).1 (hlr k).2 hd hs
      hstep_neg hm_neg_abs
      (fun (hge : 1 ≤ -((exampleAdam lr (constLr β₁) beta2).params k ω).ofLp i) ↦ by
        dsimp only [gk]
        rw [grad_eq_neg_two_of_le_neg_one lr (constLr β₁) beta2 (by linarith)]; norm_num)
      (by simpa only [neg_neg] using ih.2)
    convert hneg_step using 2 <;> [congr 1; congr 2] <;> ring

private lemma norm_params_sub_le_of_coord_abs_le {adam : StochasticAdam 2 1 ExampleOmega (ℝ × ℝ)}
    {C : ℝ} (hC : 0 ≤ C) (hcoord : ∀ j ω i, |(adam.params j ω).ofLp i| ≤ C)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ∃ D : ℝ, ∀ j ω, ‖adam.params j ω - θ‖ ≤ D := by
  refine ⟨2 * C + ‖θ‖, fun j ω ↦ ?_⟩
  have hsq : ∀ i : Fin 2, ((adam.params j ω).ofLp i) ^ 2 ≤ C ^ 2 := fun i ↦ by
    rw [← sq_abs]; nlinarith [hcoord j ω i, abs_nonneg ((adam.params j ω).ofLp i)]
  have hnorm : ‖adam.params j ω‖ ≤ 2 * C :=
    norm_le_of_coord_sq_sum_le (by positivity) (by nlinarith [hsq 0, hsq 1, sq_nonneg C])
  linarith [norm_sub_le (adam.params j ω) θ]

/-- Assumption `(A2)` (`∀ θ, ∃ D, ∀ j ω, ‖θ_j(ω) - θ‖ ≤ D`) for any constant momentum `β₁ ∈ [0, 1)`
whenever `0 ≤ lr k ≤ 1` and `4 ≤ v̂_{k,i}(ω)`. -/
theorem exists_norm_params_sub_le_of_const_beta1 (lr beta2 : ℕ → ℝ) {β₁ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hlr : ∀ k, 0 ≤ lr k ∧ lr k ≤ 1)
    (hv : ∀ k ω i, 4 ≤ ((exampleAdam lr (constLr β₁) beta2).secondMomentHat k ω).ofLp i)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ∃ D : ℝ, ∀ j ω, ‖(exampleAdam lr (constLr β₁) beta2).params j ω - θ‖ ≤ D :=
  norm_params_sub_le_of_coord_abs_le (by positivity)
    (abs_params_le_of_const_beta1 lr beta2 hβ₁0 hβ₁1 hlr hv) θ

/-- Sharpened coordinate bound `|θ_{k,i}(ω)| ≤ 5 / 2` for constant `beta1 = constLr (1 / 3)`. -/
theorem abs_params_le_five_halves (lr beta2 : ℕ → ℝ)
    (hlr : ∀ k, 0 ≤ lr k ∧ lr k ≤ 1)
    (hv : ∀ k ω i, 4 ≤ ((exampleAdam lr (constLr (1 / 3)) beta2).secondMomentHat k ω).ofLp i)
    (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    |((exampleAdam lr (constLr (1 / 3)) beta2).params k ω).ofLp i| ≤ 5 / 2 := by
  let adam := exampleAdam lr (constLr (1 / 3)) beta2
  induction k with
  | zero =>
    dsimp only [adam]
    simp only [StochasticAdam.params_zero, exampleAdam_initParams, PiLp.zero_apply, abs_zero]
    norm_num
  | succ k ih =>
    have hstep_abs := abs_step_const_beta1_le_one lr beta2 (by norm_num) (by norm_num) hlr hv k ω i
    have hm_prev := abs_firstMomentPrev_le_two lr (constLr (1 / 3)) beta2
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) k ω i
    have hden_pos : 0 < 1 - ((1 : ℝ) / 3) ^ (k + 1) :=
      sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k))
    have hsqrt_pos : 0 < Real.sqrt ((adam.secondMomentHat k ω).ofLp i) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hv k ω i))
    set θk := (adam.params k ω).ofLp i
    set Δ := lr k * ((adam.firstMomentHat k ω).ofLp i /
      Real.sqrt ((adam.secondMomentHat k ω).ofLp i))
    rw [show (adam.params (k + 1) ω).ofLp i = θk - Δ by simp [adam, θk, Δ], abs_le]
    rcases abs_le.mp ih with ⟨hθlb, hθub⟩
    rcases abs_le.mp hstep_abs with ⟨hΔlb, hΔub⟩
    by_cases h1 : 1 ≤ θk
    · have hmk_pos : 0 ≤ (adam.firstMoment k ω).ofLp i := by
        rw [StochasticAdam.firstMoment_apply, grad_eq_two_of_one_le lr (constLr (1 / 3)) beta2 h1]
        simp only [adam, exampleAdam_beta1, constLr_apply]; linarith [(abs_le.mp hm_prev).1]
      have hΔ_nn : 0 ≤ Δ := by
        dsimp only [Δ]; rw [StochasticAdam.firstMomentHat_apply]
        simp only [adam, exampleAdam_beta1, constLr_apply]
        exact mul_nonneg (hlr k).1 (div_nonneg (div_nonneg hmk_pos hden_pos.le) hsqrt_pos.le)
      exact ⟨by linarith, by linarith⟩
    · by_cases h2 : θk ≤ -1
      · have hmk_np : (adam.firstMoment k ω).ofLp i ≤ 0 := by
          rw [StochasticAdam.firstMoment_apply,
            grad_eq_neg_two_of_le_neg_one lr (constLr (1 / 3)) beta2 h2]
          simp only [adam, exampleAdam_beta1, constLr_apply]; linarith [(abs_le.mp hm_prev).2]
        have hΔ_np : Δ ≤ 0 := by
          dsimp only [Δ]; rw [StochasticAdam.firstMomentHat_apply]
          simp only [adam, exampleAdam_beta1, constLr_apply]
          exact mul_nonpos_of_nonneg_of_nonpos (hlr k).1
            (div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hmk_np hden_pos.le)
              hsqrt_pos.le)
        exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩

/-- Assumption `(A2)` for constant `beta1 = constLr (1 / 3)` (`D = 5 + ‖θ‖`). -/
theorem exists_norm_params_sub_le_const_third (lr beta2 : ℕ → ℝ)
    (hlr : ∀ k, 0 ≤ lr k ∧ lr k ≤ 1)
    (hv : ∀ k ω i, 4 ≤ ((exampleAdam lr (constLr (1 / 3)) beta2).secondMomentHat k ω).ofLp i)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ∃ D : ℝ, ∀ j ω, ‖(exampleAdam lr (constLr (1 / 3)) beta2).params j ω - θ‖ ≤ D :=
  norm_params_sub_le_of_coord_abs_le (by norm_num) (abs_params_le_five_halves lr beta2 hlr hv) θ

private lemma dim_step_abs_le (j : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    |((exampleAdam (diminishingLr 2) (diminishingBeta1 (1 / 2))
        (diminishingBeta2 1)).params (j + 1) ω).ofLp i -
      ((exampleAdam (diminishingLr 2) (diminishingBeta1 (1 / 2))
        (diminishingBeta2 1)).params j ω).ofLp i| ≤
      if j < 2 then 1 else 1 / ((j - 1 : ℝ) * j) := by
  let adam := exampleAdam (diminishingLr 2) (diminishingBeta1 (1 / 2)) (diminishingBeta2 1)
  have hβ1_0 : ∀ n, 0 ≤ diminishingBeta1 (1 / 2) n := diminishingBeta1_nonneg (by norm_num)
  have hβ1_1 : ∀ n, diminishingBeta1 (1 / 2) n < 1 := diminishingBeta1_lt_one (1 / 2)
  rw [StochasticAdam.params_succ_apply, sub_sub_cancel_left, abs_neg]
  have hm_abs := abs_firstMoment_le_two (diminishingLr 2) (diminishingBeta1 (1 / 2))
    (diminishingBeta2 1) hβ1_0 (fun m ↦ (hβ1_1 m).le) j ω i
  rcases lt_or_ge j 2 with hj2 | hj2
  · simp only [hj2, ↓reduceIte]
    interval_cases j
    · have hmhat0 : (adam.firstMomentHat 0 ω).ofLp i = (adam.firstMoment 0 ω).ofLp i := by
        rw [StochasticAdam.firstMomentHat_apply, exampleAdam_beta1, diminishingBeta1_zero]; norm_num
      rw [show adam.lr 0 = 1 by simp [adam], one_mul, hmhat0,
        show (adam.secondMomentHat 0 ω).ofLp i = 4 from secondMomentHat_dim_zero _ _ _ _ _,
        sqrt_four_eq_two, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith
    · have hv1 : (adam.secondMomentHat 1 ω).ofLp i = 4 := by
        simpa [adam] using secondMomentHat_dim_eq (diminishingLr 2) (diminishingBeta1 (1 / 2))
          one_pos le_rfl ω i
      have hmhat1 : (adam.firstMomentHat 1 ω).ofLp i = (adam.firstMoment 1 ω).ofLp i := by
        rw [StochasticAdam.firstMomentHat_apply, exampleAdam_beta1, diminishingBeta1_succ]; norm_num
      rw [show adam.lr 1 = 1 by simp [adam], one_mul, hmhat1, hv1, sqrt_four_eq_two, abs_div,
        show |(2 : ℝ)| = 2 by norm_num]
      linarith
  · simp only [not_lt.mpr hj2, ↓reduceIte]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hj_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hj_sub_pos : (0 : ℝ) < (m + 1 : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have hlr_eq : adam.lr (m + 1) = ((m + 1 : ℝ) ^ 2)⁻¹ := by
      simp only [adam, exampleAdam_lr, diminishingLr_succ]
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hden1_lb : ((m + 1 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 1 - (adam.beta1 (m + 1)) ^ (m + 2) := by
      have hp : (adam.beta1 (m + 1)) ^ (m + 2) ≤ adam.beta1 (m + 1) := by
        simpa only [adam, exampleAdam_beta1, pow_one] using
          pow_le_pow_of_le_one (hβ1_0 (m + 1)) (hβ1_1 (m + 1)).le (Nat.succ_pos (m + 1))
      linarith [show 1 - adam.beta1 (m + 1) = ((m + 1 : ℝ)) ^ (-(1 / 2 : ℝ)) by
        simp [adam, diminishingBeta1_succ]]
    have hv_eq : Real.sqrt ((adam.secondMomentHat (m + 1) ω).ofLp i) =
        2 * ((m + 1 : ℝ)) ^ (1 / 2 : ℝ) := by
      have hv1 := secondMomentHat_dim_eq (diminishingLr 2) (diminishingBeta1 (1 / 2)) one_pos
        (Nat.succ_pos m) ω i
      simp only [Real.rpow_one] at hv1
      change Real.sqrt (((exampleAdam _ _ _).secondMomentHat (m + 1) ω).ofLp i) = _
      rw [hv1, Real.sqrt_mul (by norm_num), sqrt_four_eq_two, Real.sqrt_eq_rpow]
      push_cast; rfl
    have hprod_lb : 2 ≤ (1 - (adam.beta1 (m + 1)) ^ (m + 2)) *
        Real.sqrt ((adam.secondMomentHat (m + 1) ω).ofLp i) := by
      rw [hv_eq]
      have hcancel : ((m + 1 : ℝ)) ^ (-(1 / 2 : ℝ)) * (2 * ((m + 1 : ℝ)) ^ (1 / 2 : ℝ)) = 2 := by
        rw [show ((m + 1 : ℝ)) ^ (-(1 / 2 : ℝ)) * (2 * ((m + 1 : ℝ)) ^ (1 / 2 : ℝ)) =
          2 * (((m + 1 : ℝ)) ^ (-(1 / 2 : ℝ)) * ((m + 1 : ℝ)) ^ (1 / 2 : ℝ)) by ring,
          ← Real.rpow_add hj_pos]; norm_num
      calc
        2 = ((m + 1 : ℝ)) ^ (-(1 / 2 : ℝ)) * (2 * ((m + 1 : ℝ)) ^ (1 / 2 : ℝ)) := hcancel.symm
        _ ≤ (1 - (adam.beta1 (m + 1)) ^ (m + 2)) * (2 * ((m + 1 : ℝ)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hden1_lb (by positivity)
    have hden1_pos : 0 < 1 - (adam.beta1 (m + 1)) ^ (m + 2) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hj_pos _) hden1_lb
    have hsqrt_pos : 0 < Real.sqrt ((adam.secondMomentHat (m + 1) ω).ofLp i) := by
      rw [hv_eq]; positivity
    have hprod_pos : 0 < (1 - (adam.beta1 (m + 1)) ^ (m + 2)) *
        Real.sqrt ((adam.secondMomentHat (m + 1) ω).ofLp i) := mul_pos hden1_pos hsqrt_pos
    rw [StochasticAdam.firstMomentHat_apply, div_div, abs_mul, abs_div, hlr_eq,
      abs_of_pos (by positivity : 0 < ((m + 1 : ℝ) ^ 2)⁻¹), abs_of_pos hprod_pos]
    calc
      ((m + 1 : ℝ) ^ 2)⁻¹ * (|((adam.firstMoment (m + 1) ω).ofLp i)| /
          ((1 - (adam.beta1 (m + 1)) ^ (m + 2)) *
            Real.sqrt ((adam.secondMomentHat (m + 1) ω).ofLp i)))
          ≤ ((m + 1 : ℝ) ^ 2)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hprod_pos).mpr (hm_abs.trans hprod_lb))
              (by positivity)
      _ = 1 / ((m + 1 : ℝ) ^ 2) := by ring
      _ ≤ 1 / (((m + 1 : ℕ) - 1 : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          push_cast; rw [div_le_div_iff₀ (by positivity) (mul_pos hj_sub_pos hj_pos)]; nlinarith

/-- Coordinatewise parameter bound `|θ_{k,i}(ω)| ≤ 4` for the diminishing schedule
`lr = diminishingLr 2`, `beta1 = diminishingBeta1 (1 / 2)`, `beta2 = diminishingBeta2 1`. -/
theorem abs_params_le_four_dim (k : ℕ) (ω : ExampleOmega) (i : Fin 2) :
    |((exampleAdam (diminishingLr 2) (diminishingBeta1 (1 / 2))
      (diminishingBeta2 1)).params k ω).ofLp i| ≤ 4 := by
  let adam := exampleAdam (diminishingLr 2) (diminishingBeta1 (1 / 2)) (diminishingBeta2 1)
  let bound : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 1 else 3 - 1 / ((n - 1 : ℝ))
  have htele : ∀ n : ℕ, |(adam.params n ω).ofLp i| ≤ bound n := by
    intro n
    induction n with
    | zero => dsimp only [adam, bound]; simp
    | succ n ih =>
      have htri : |(adam.params (n + 1) ω).ofLp i| ≤
          |(adam.params n ω).ofLp i| +
            |(adam.params (n + 1) ω).ofLp i - (adam.params n ω).ofLp i| := by
        have h := abs_add_le ((adam.params n ω).ofLp i)
          ((adam.params (n + 1) ω).ofLp i - (adam.params n ω).ofLp i)
        rwa [add_sub_cancel] at h
      have hs := dim_step_abs_le n ω i
      have hbound_step : bound n + (if n < 2 then 1 else 1 / ((n - 1 : ℝ) * n)) ≤
          bound (n + 1) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · norm_num [bound]
        · rcases eq_or_ne n 1 with rfl | hn1
          · norm_num [bound]
          · have hn2 : 2 ≤ n := by omega
            have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
              linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
            have hn_pos : (0 : ℝ) < n := by positivity
            rw [show bound n = 3 - 1 / ((n : ℝ) - 1) by simp [bound, hn0, hn1],
              show bound (n + 1) = 3 - 1 / (((n + 1 : ℕ) : ℝ) - 1) by simp [bound, hn0]]
            simp only [not_lt.mpr hn2, ↓reduceIte]
            refine le_of_eq ?_
            push_cast; rw [add_sub_cancel_right]; field_simp [hn1_pos.ne', hn_pos.ne']; ring
      linarith
  have hk_bound := htele k
  dsimp only [bound] at hk_bound
  split_ifs at hk_bound with hk0 hk1
  · linarith
  · linarith
  · have hpos : 0 ≤ 1 / ((k : ℝ) - 1) :=
      div_nonneg zero_le_one (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast (by omega : 2 ≤ k)])
    linarith

/-- Assumption `(A2)` for the diminishing schedule `lr = diminishingLr 2`,
`beta1 = diminishingBeta1 (1 / 2)`, `beta2 = diminishingBeta2 1`. -/
theorem exists_norm_params_sub_le_dim (θ : EuclideanSpace ℝ (Fin 2)) :
    ∃ D : ℝ, ∀ j ω,
      ‖(exampleAdam (diminishingLr 2) (diminishingBeta1 (1 / 2))
        (diminishingBeta2 1)).params j ω - θ‖ ≤ D :=
  norm_params_sub_le_of_coord_abs_le (by norm_num) abs_params_le_four_dim θ

end Papers.arxiv_2206_13290
