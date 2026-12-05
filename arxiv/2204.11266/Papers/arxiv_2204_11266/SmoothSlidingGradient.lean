module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "On differential
   inclusions arising from some discontinuous systems", arXiv:2204.11266v1,
   https://arxiv.org/abs/2204.11266. Copyright © 2022 Alexander Fominyh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.ODE.PiecewiseSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2204_11266.Basic
public import Papers.arxiv_2204_11266.SmoothSlidingControlsBase
public import Papers.arxiv_2204_11266.VariationalReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gâteaux Gradient and Directional Derivatives for Smooth Sliding-Mode Controls

Intermediate module for Section 6 of Alexander Fominyh, *"On differential inclusions arising from
some discontinuous systems"* (compiled manuscript title: *"A method for solving discontinuous
systems with sliding modes"*, `arXiv:2204.11266v1`) under standard Lean axioms. Defines the Gâteaux
gradient components `smoothGradZ`, `smoothGradC`, `smoothGradB`, the continuous linear operator
`smoothGradCLM`, and the directional derivative formulas along piecewise continuous variations.

## Main declarations

* **Control derivatives**: `signVec`, `signVec_def`, `signVec_apply`, `controlDerivX`,
  `controlDerivX_def`, `controlDerivC`, `controlDerivC_def`, `controlDerivC_apply`,
  `controlDerivB`, `controlDerivB_def`.
* **Gâteaux gradient operator**: `smoothGradZRaw`, `smoothGradZRaw_def`, `smoothGradZ`,
  `smoothGradZ_apply`, `smoothGradC`, `smoothGradC_def`, `smoothGradB`, `smoothGradB_def`,
  `SmoothControlSpace`, `smoothGradCLM`, `smoothGradCLM_apply`, `smoothGradCLM_eq_zero_iff`.
* **Directional derivative lemmas**: `hasDerivAt_controlOfProfile_CB`,
  `hasDerivAt_phiSmooth_switched_coord`, `hasDerivAt_phiSmooth_unswitched_coord`,
  `hasDerivAt_chiFunctional_line`.

## Source correspondence

* Section 6 (`arXiv:2204.11266v1`): Gâteaux gradient formula for $I(z, C, b)$ (`smoothGradZ`,
  `smoothGradC`, `smoothGradB`, `smoothGradCLM`) and coordinatewise directional derivatives.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

/-! ### 3A. Isolated Zeros, Gâteaux Gradient, and Directional Derivatives -/

section SmoothGradient

private lemma ae_ne_zero_of_hasIsolatedZerosOn {n : ℕ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hiso : HasIsolatedZerosOn T x) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → ∀ i : Fin n, x t i ≠ 0 :=
  hiso.ae_ne_zero

/-- Coordinatewise sign vector $\mathrm{sign}(x) \in \mathbb{R}^n$. -/
noncomputable def signVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ Real.sign (x j)

/-- Definitional unfolding of `signVec`. -/
theorem signVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    signVec x = WithLp.toLp 2 fun j ↦ Real.sign (x j) := rfl

/-- Coordinate evaluation of `signVec`. -/
@[simp, grind =]
theorem signVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    signVec x j = Real.sign (x j) := rfl

private lemma measurable_real_sign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma norm_signVec_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖signVec x‖ ≤ Real.sqrt n := by
  rw [PiLp.norm_eq_of_L2]; refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin n, ‖signVec x j‖ ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, sq_abs, signVec_apply]
          rcases Real.sign_apply_eq (x j) with h | h | h <;> rw [h] <;> norm_num
    _ = n := by simp

/-- Spatial gradient $\frac{\partial u_i}{\partial x}(x, C, b) \in \mathbb{R}^n$ of the smooth
control $u_i(x, C, b) = -\alpha_i |x| \varphi(s_i(x))$. -/
noncomputable def controlDerivX {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  (-α i * φ (hyperplaneSurface C b x i)) • signVec x +
    (-α i * l1Norm x * deriv φ (hyperplaneSurface C b x i)) • cRow C i

/-- Definitional unfolding of `controlDerivX`. -/
theorem controlDerivX_def {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    controlDerivX α φ x C b i =
      (-α i * φ (hyperplaneSurface C b x i)) • signVec x +
        (-α i * l1Norm x * deriv φ (hyperplaneSurface C b x i)) • cRow C i := rfl

/-- Parameter gradient $\frac{\partial u_i}{\partial C}(x, C, b) \in \mathbb{R}^{m \times n}$
with $(k, j)$-entry $-\alpha_i |x| \varphi'(s_i(x)) x_j$ if $k = i$ and $0$ otherwise. -/
noncomputable def controlDerivC {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun p : Fin m × Fin n ↦
    if p.1 = i then -α i * l1Norm x * deriv φ (hyperplaneSurface C b x i) * x p.2 else 0

/-- Definitional unfolding of `controlDerivC`. -/
theorem controlDerivC_def {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    controlDerivC α φ x C b i =
      WithLp.toLp 2 fun p : Fin m × Fin n ↦
        if p.1 = i then -α i * l1Norm x * deriv φ (hyperplaneSurface C b x i) * x p.2 else 0 := rfl

/-- Entry evaluation of `controlDerivC`. -/
@[simp, grind =]
theorem controlDerivC_apply {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) (p : Fin m × Fin n) :
    controlDerivC α φ x C b i p =
      if p.1 = i then -α i * l1Norm x * deriv φ (hyperplaneSurface C b x i) * x p.2 else 0 := rfl

/-- Parameter gradient $\frac{\partial u_i}{\partial b}(x, C, b) =
\alpha_i |x| \varphi'(s_i(x)) \mathbf{e}_i \in \mathbb{R}^m$. -/
noncomputable def controlDerivB {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) : EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.single i (α i * l1Norm x * deriv φ (hyperplaneSurface C b x i))

/-- Definitional unfolding of `controlDerivB`. -/
theorem controlDerivB_def {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    controlDerivB α φ x C b i =
      EuclideanSpace.single i (α i * l1Norm x * deriv φ (hyperplaneSurface C b x i)) := rfl

/-- Pointwise formula for the $P_n[0, T]$ component of the Gâteaux gradient of $I(z, C, b)$. -/
noncomputable def smoothGradZRaw {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let x := trajectory x₀ z
  (∑ i : Fin m, hSmoothCoord hm A α φ i (x t) (z t) C b •
      EuclideanSpace.single (Fin.castLE hm i) (1 : ℝ)) -
  (∑ i : Fin m, ∫ τ in t..T, hSmoothCoord hm A α φ i (x τ) (z τ) C b •
      (rowVec A (Fin.castLE hm i) + controlDerivX α φ (x τ) C b i)) +
  (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
      hUnswitchedCoord A i (x t) (z t) • EuclideanSpace.single i (1 : ℝ)) -
  (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
      ∫ τ in t..T, hUnswitchedCoord A i (x τ) (z τ) • rowVec A i) +
  (∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) •
      EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `smoothGradZRaw`. -/
theorem smoothGradZRaw_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    smoothGradZRaw hm A α φ x₀ xT J T z C b t =
      let x := trajectory x₀ z
      (∑ i : Fin m, hSmoothCoord hm A α φ i (x t) (z t) C b •
          EuclideanSpace.single (Fin.castLE hm i) (1 : ℝ)) -
      (∑ i : Fin m, ∫ τ in t..T, hSmoothCoord hm A α φ i (x τ) (z τ) C b •
          (rowVec A (Fin.castLE hm i) + controlDerivX α φ (x τ) C b i)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
          hUnswitchedCoord A i (x t) (z t) • EuclideanSpace.single i (1 : ℝ)) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
          ∫ τ in t..T, hUnswitchedCoord A i (x τ) (z τ) • rowVec A i) +
      (∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) •
          EuclideanSpace.single j (1 : ℝ)) := rfl

/-- Uniform norm bound for a continuous function on `[0, T]`. -/
theorem norm_le_on_Icc_of_continuous {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) {f : ℝ → E} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hf).isBounded.exists_norm_le
  exact ⟨max M 0, le_max_right M 0, fun t ht ↦ (hM _ ⟨t, ht, rfl⟩).trans (le_max_left M 0)⟩

/-- Nonnegative global norm bound for `PiecewiseContOn n T`. -/
theorem piecewiseContOn_norm_le_nonneg {n : ℕ} {T : ℝ} (z : PiecewiseContOn n T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖z t‖ ≤ M := by
  obtain ⟨M, hM⟩ := z.exists_norm_le
  exact ⟨max M 0, le_max_right M 0, fun t ↦ (hM t).trans (le_max_left M 0)⟩

/-- Uniform norm bound on `[0, T]` for continuous functions of `(trajectory x₀ z t, z t)`. -/
theorem comp_traj_norm_le_on_Icc {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : PiecewiseContOn n T)
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → E} (hF : Continuous F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ‖F (trajectory x₀ z t, z t)‖ ≤ M := by
  obtain ⟨Cx, _, hCx⟩ := norm_le_on_Icc_of_continuous T (continuous_trajectory x₀ z)
  obtain ⟨Cz, _, hCz⟩ := piecewiseContOn_norm_le_nonneg z
  obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 Cx).prod
    (isCompact_closedBall 0 Cz) |>.image hF).isBounded.exists_norm_le
  refine ⟨max M 0, le_max_right M 0, fun t ht ↦ (hM _ ⟨(trajectory x₀ z t, z t),
    ⟨by simpa [dist_zero_right] using hCx t ht, by simpa [dist_zero_right] using hCz t⟩,
    rfl⟩).trans (le_max_left M 0)⟩

/-- Strong measurability of `PiecewiseContOn n T` with respect to Lebesgue measure. -/
theorem piecewiseContOn_aesm {n : ℕ} {T : ℝ} (z : PiecewiseContOn n T) :
    AEStronglyMeasurable z volume := by
  obtain ⟨D, hD⟩ := z.exists_finset_continuousOn
  have h_ae : (Set.Icc 0 T \ (D : Set ℝ)) =ᵐ[volume] Set.Icc 0 T := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, measure_mono_null (fun t ht ↦ by simp_all)
      (D.finite_toSet.countable.measure_zero volume)⟩
    have hemp : (Set.Icc 0 T \ (D : Set ℝ)) \ Set.Icc 0 T = ∅ := by
      ext t; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun ht ↦ ht.1
    simp [hemp]
  have hz_icc : AEStronglyMeasurable z (volume.restrict (Set.Icc 0 T)) := by
    rw [← Measure.restrict_congr_set h_ae]
    exact hD.aestronglyMeasurable (measurableSet_Icc.diff D.finite_toSet.measurableSet)
  have hind : Set.indicator (Set.Icc 0 T) z = z := by
    funext t; by_cases ht : t ∈ Set.Icc 0 T
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht]; exact (z.eq_zero_of_notMem t ht).symm
  rw [← hind]; exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hz_icc

/-- Interval integrability of bounded strongly measurable functions. -/
theorem intervalIntegrable_of_bounded_aesm {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hmeas : AEStronglyMeasurable f volume)
    (hbdd : ∃ M : ℝ, ∀ t ∈ Set.uIcc a b, ‖f t‖ ≤ M) :
    IntervalIntegrable f volume a b := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨IntegrableOn.of_bound measure_Ioc_lt_top hmeas.restrict M
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
        hM t (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc ht))),
    IntegrableOn.of_bound measure_Ioc_lt_top hmeas.restrict M
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
        hM t (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc' ht)))⟩

/-- Interval integrability of continuous functions of `(trajectory x₀ z t, z t)`. -/
theorem intervalIntegrable_comp_traj {n : ℕ} {T : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : PiecewiseContOn n T)
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Continuous F) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ F (trajectory x₀ z t, z t)) volume a b := by
  have hmeas : AEStronglyMeasurable (fun t ↦ F (trajectory x₀ z t, z t)) volume :=
    hF.comp_aestronglyMeasurable
      ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk (piecewiseContOn_aesm z))
  obtain ⟨Cx, hCx⟩ := (isCompact_uIcc.image (continuous_trajectory x₀ z)).isBounded.exists_norm_le
  obtain ⟨Cz, _, hCz⟩ := piecewiseContOn_norm_le_nonneg z
  obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 (max Cx 0)).prod
    (isCompact_closedBall 0 Cz) |>.image hF).isBounded.exists_norm_le
  refine intervalIntegrable_of_bounded_aesm hmeas ⟨M, fun t ht ↦ hM _ ⟨(trajectory x₀ z t, z t),
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]
        exact (hCx _ ⟨t, ht, rfl⟩).trans (le_max_left _ _),
     by simpa [dist_zero_right] using hCz t⟩, rfl⟩⟩

/-- Joint continuity of `hSmoothCoord` in `(x, z)`. -/
theorem continuous_hSmoothCoord_pair {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (i : Fin m) (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hSmoothCoord hm A α φ i p.1 p.2 C b) := by
  simp only [hSmoothCoord_def, controlOfProfile_def, hyperplaneSurface_apply]
  exact (((PiLp.continuous_apply 2 _ _).comp continuous_snd).sub
    (continuous_const.inner continuous_fst)).sub
    ((continuous_const.mul (continuous_l1Norm.comp continuous_fst)).mul
      (hφ.comp ((continuous_const.inner continuous_fst).sub continuous_const)))

/-- Joint continuity of `hUnswitchedCoord` in `(x, z)`. -/
theorem continuous_hUnswitchedCoord_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hUnswitchedCoord A i p.1 p.2) := by
  simp only [hUnswitchedCoord_def]
  exact ((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
    (continuous_const.inner continuous_fst)

/-- Continuity on a set of a finite sum of `ContinuousOn` functions. -/
theorem continuousOn_sum {ι X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → X → E) (t : Set X) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity on `[0, T]` of $t \mapsto \int_t^T g(\tau)\,d\tau$ for bounded measurable $g$. -/
theorem continuousOn_intervalIntegral_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {g : ℝ → E} (hmeas : AEStronglyMeasurable g volume)
    (hbdd : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 T, ‖g τ‖ ≤ M) :
    ContinuousOn (fun t : ℝ ↦ ∫ τ in t..T, g τ) (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Set.Icc_eq_empty_of_lt hT]; exact continuousOn_empty _
  · obtain ⟨M, hM⟩ := hbdd
    have hg : IntervalIntegrable g volume 0 T :=
      intervalIntegrable_of_bounded_aesm hmeas ⟨M, fun τ hτ ↦ hM τ (Set.uIcc_of_le hT ▸ hτ)⟩
    rw [Metric.continuousOn_iff]; intro t₁ ht₁ ε hε
    refine ⟨ε / (max M 0 + 1), div_pos hε (by positivity), fun t₂ ht₂ hdist ↦ ?_⟩
    have hsub1 : Set.uIcc t₂ t₁ ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ht₂ ht₁
    have hsub2 : Set.uIcc t₁ T ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ht₁ ⟨hT, le_rfl⟩
    have hdiff : (∫ τ in t₂..T, g τ) - ∫ τ in t₁..T, g τ = ∫ τ in t₂..t₁, g τ :=
      sub_eq_iff_eq_add.mpr (intervalIntegral.integral_add_adjacent_intervals
        (hg.mono_set (Set.uIcc_of_le hT ▸ hsub1)) (hg.mono_set (Set.uIcc_of_le hT ▸ hsub2))).symm
    rw [dist_eq_norm, hdiff]
    have hle : ‖∫ τ in t₂..t₁, g τ‖ ≤ max M 0 * |t₁ - t₂| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        fun τ hτ ↦ (hM τ (hsub1 (Set.uIoc_subset_uIcc hτ))).trans (le_max_left M 0)
    have habs : |t₁ - t₂| < ε / (max M 0 + 1) := by simpa [Real.dist_eq, abs_sub_comm] using hdist
    calc ‖∫ τ in t₂..t₁, g τ‖ ≤ max M 0 * |t₁ - t₂| := hle
      _ ≤ max M 0 * (ε / (max M 0 + 1)) := mul_le_mul_of_nonneg_left habs.le (le_max_right M 0)
      _ < (max M 0 + 1) * (ε / (max M 0 + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Strong measurability of $\tau \mapsto \frac{\partial u_i}{\partial x}(x(\tau), C, b)$. -/
theorem aesm_controlDerivX {n m : ℕ} (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) (z : PiecewiseContOn n T)
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    AEStronglyMeasurable (fun τ ↦ controlDerivX α φ (trajectory x₀ z τ) C b i) volume := by
  have hx := continuous_trajectory x₀ z
  have hsign : AEStronglyMeasurable (fun τ ↦ signVec (trajectory x₀ z τ)) volume :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun j ↦
        measurable_real_sign.comp
          ((PiLp.continuous_apply 2 _ j).measurable.comp hx.measurable))).aestronglyMeasurable
  have hs : Continuous (fun τ ↦ hyperplaneSurface C b (trajectory x₀ z τ) i) := by
    simp only [hyperplaneSurface_apply]; exact (continuous_const.inner hx).sub continuous_const
  exact ((continuous_const.mul (hφ.continuous.comp hs)).aestronglyMeasurable.smul hsign).add
    (((continuous_const.mul (continuous_l1Norm.comp hx)).mul
      ((hφ.continuous_deriv le_rfl).comp hs)).smul continuous_const).aestronglyMeasurable

/-- Uniform norm bound on `[0, T]` for
$\tau \mapsto \frac{\partial u_i}{\partial x}(x(\tau), C, b)$. -/
theorem bdd_controlDerivX {n m : ℕ} (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : PiecewiseContOn n T)
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.Icc 0 T, ‖controlDerivX α φ (trajectory x₀ z τ) C b i‖ ≤ M := by
  have hx := continuous_trajectory x₀ z
  have hs : Continuous (fun τ ↦ hyperplaneSurface C b (trajectory x₀ z τ) i) := by
    simp only [hyperplaneSurface_apply]; exact (continuous_const.inner hx).sub continuous_const
  obtain ⟨M₁, hM₁0, hM₁⟩ := norm_le_on_Icc_of_continuous T
    (continuous_const.mul (hφ.continuous.comp hs) :
      Continuous fun τ ↦ -α i * φ (hyperplaneSurface C b (trajectory x₀ z τ) i))
  obtain ⟨M₂, _, hM₂⟩ := norm_le_on_Icc_of_continuous T
    (((continuous_const.mul (continuous_l1Norm.comp hx)).mul
      ((hφ.continuous_deriv le_rfl).comp hs)).smul continuous_const :
      Continuous fun τ ↦ (-α i * l1Norm (trajectory x₀ z τ) *
        deriv φ (hyperplaneSurface C b (trajectory x₀ z τ) i)) • cRow C i)
  refine ⟨M₁ * Real.sqrt n + M₂, by positivity, fun τ hτ ↦ ?_⟩
  rw [controlDerivX_def]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_smul]; exact mul_le_mul (hM₁ τ hτ) (norm_signVec_le _) (norm_nonneg _) hM₁0)
    (hM₂ τ hτ))

/-- Embedding a continuous function of `(trajectory x₀ z t, z t)` into `PiecewiseContOn n T`. -/
noncomputable def piecewiseContOnOfTraj {n : ℕ} {T : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : PiecewiseContOn n T)
    (F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : Continuous F) : PiecewiseContOn n T where
  toFun := Set.indicator (Set.Icc 0 T) fun t ↦ F (trajectory x₀ z t, z t)
  eq_zero_of_notMem _ ht := Set.indicator_of_notMem ht _
  isBounded_image := by
    rcases lt_or_ge T 0 with hT | hT
    · rw [Set.Icc_eq_empty_of_lt hT, Set.image_empty]; exact Bornology.isBounded_empty
    · obtain ⟨M, _, hM⟩ := comp_traj_norm_le_on_Icc T x₀ z hF
      rw [isBounded_iff_forall_norm_le]; refine ⟨M, ?_⟩
      rintro _ ⟨t, ht, rfl⟩; rw [Set.indicator_of_mem ht]; exact hM t ht
  exists_finset_continuousOn := by
    obtain ⟨D, hD⟩ := z.exists_finset_continuousOn
    refine ⟨D, ?_⟩
    exact (hF.comp_continuousOn ((continuous_trajectory x₀ z).continuousOn.mono
      Set.sdiff_subset |>.prodMk hD)).congr fun t ht ↦ Set.indicator_of_mem ht.1 _
  continuousWithinAt_right t ht := by
    have hsub : Set.Ico t T ⊆ Set.Icc 0 T := fun τ hτ ↦ ⟨ht.1.trans hτ.1, hτ.2.le⟩
    exact (hF.continuousAt.comp_continuousWithinAt
      ((continuous_trajectory x₀ z).continuousWithinAt.prodMk
        (z.continuousWithinAt_right t ht))).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with τ hτ; exact Set.indicator_of_mem (hsub hτ) _)
      (Set.indicator_of_mem (s := Set.Icc 0 T) ⟨ht.1, ht.2.le⟩ _)
  continuousWithinAt_left := by
    rcases le_or_gt T 0 with hT | hT
    · simp [ContinuousWithinAt, Set.Ioc_eq_empty_of_le hT, nhdsWithin_empty]
    · exact (hF.continuousAt.comp_continuousWithinAt
        ((continuous_trajectory x₀ z).continuousWithinAt.prodMk
          z.continuousWithinAt_left)).congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin] with τ hτ
            exact Set.indicator_of_mem (Set.Ioc_subset_Icc_self hτ) _)
        (Set.indicator_of_mem (s := Set.Icc 0 T) ⟨hT.le, le_rfl⟩ _)

/-- Evaluation of `piecewiseContOnOfTraj` on `[0, T]`. -/
@[simp, grind =]
theorem piecewiseContOnOfTraj_apply {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T)
    (F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : Continuous F) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    piecewiseContOnOfTraj x₀ z F hF t = F (trajectory x₀ z t, z t) := by
  change Set.indicator (Set.Icc 0 T) (fun t ↦ F (trajectory x₀ z t, z t)) t = _
  exact Set.indicator_of_mem ht _

/-- The $P_n[0, T]$ component `smoothGradZ` of the Gâteaux gradient of $I(z, C, b)$, realized as an
element of $P_n[0, T]$. -/
noncomputable def smoothGradZ {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : PiecewiseContOn n T :=
  let gSw : Fin m → ℝ → EuclideanSpace ℝ (Fin n) := fun i τ ↦
    hSmoothCoord hm A α φ i (trajectory x₀ z τ) (z τ) C b •
      (rowVec A (Fin.castLE hm i) + controlDerivX α φ (trajectory x₀ z τ) C b i)
  let gUn : Fin n → ℝ → EuclideanSpace ℝ (Fin n) := fun i τ ↦
    hUnswitchedCoord A i (trajectory x₀ z τ) (z τ) • rowVec A i
  have hgSw_cont : ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ ∫ τ in t..T, gSw i τ) (Set.Icc 0 T) := by
    intro i
    have hmeas : AEStronglyMeasurable (gSw i) volume :=
      ((continuous_hSmoothCoord_pair hm A α hφ.continuous i C b).comp_aestronglyMeasurable
        ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk (piecewiseContOn_aesm z))).smul
        ((aestronglyMeasurable_const (b := rowVec A (Fin.castLE hm i))).add
          (aesm_controlDerivX α hφ x₀ z C b i))
    obtain ⟨Mh, _, hMh⟩ := comp_traj_norm_le_on_Icc T x₀ z
      (continuous_hSmoothCoord_pair hm A α hφ.continuous i C b)
    obtain ⟨Mx, _, hMx⟩ := bdd_controlDerivX α hφ T x₀ z C b i
    refine continuousOn_intervalIntegral_right hmeas
      ⟨Mh * (‖rowVec A (Fin.castLE hm i)‖ + Mx), fun τ hτ ↦ ?_⟩
    dsimp only [gSw]; rw [norm_smul]
    exact mul_le_mul (hMh τ hτ) ((norm_add_le _ _).trans (add_le_add le_rfl (hMx τ hτ)))
      (norm_nonneg _) (by positivity)
  have hgUn_cont : ∀ i : Fin n, ContinuousOn (fun t : ℝ ↦ ∫ τ in t..T, gUn i τ) (Set.Icc 0 T) := by
    intro i
    have hmeas : AEStronglyMeasurable (gUn i) volume :=
      ((continuous_hUnswitchedCoord_pair A i).comp_aestronglyMeasurable
        ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk (piecewiseContOn_aesm z))).smul
        (aestronglyMeasurable_const (b := rowVec A i))
    obtain ⟨Mh, _, hMh⟩ := comp_traj_norm_le_on_Icc T x₀ z (continuous_hUnswitchedCoord_pair A i)
    refine continuousOn_intervalIntegral_right hmeas ⟨Mh * ‖rowVec A i‖, fun τ hτ ↦ ?_⟩
    dsimp only [gUn]; rw [norm_smul]
    exact mul_le_mul (hMh τ hτ) le_rfl (norm_nonneg _) (by positivity)
  piecewiseContOnOfTraj x₀ z
    (fun p ↦ ∑ i : Fin m, hSmoothCoord hm A α φ i p.1 p.2 C b •
      EuclideanSpace.single (Fin.castLE hm i) (1 : ℝ))
    (continuousOn_univ.mp (continuousOn_sum _ _ Set.univ fun i _ ↦
      ((continuous_hSmoothCoord_pair hm A α hφ.continuous i C b).smul
        continuous_const).continuousOn)) -
  PiecewiseContOn.ofContinuousOn (fun t ↦ ∑ i : Fin m, ∫ τ in t..T, gSw i τ)
    (continuousOn_sum _ _ _ fun i _ ↦ hgSw_cont i) +
  piecewiseContOnOfTraj x₀ z
    (fun p ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
      hUnswitchedCoord A i p.1 p.2 • EuclideanSpace.single i (1 : ℝ))
    (continuousOn_univ.mp (continuousOn_sum _ _ Set.univ fun i _ ↦
      ((continuous_hUnswitchedCoord_pair A i).smul continuous_const).continuousOn)) -
  PiecewiseContOn.ofContinuousOn
    (fun t ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)), ∫ τ in t..T, gUn i τ)
    (continuousOn_sum _ _ _ fun i _ ↦ hgUn_cont i) +
  PiecewiseContOn.ofContinuousOn
    (fun _ ↦ ∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) •
      EuclideanSpace.single j (1 : ℝ)) continuousOn_const

/-- Evaluation of `smoothGradZ` on $[0, T]$. -/
@[simp, grind =]
theorem smoothGradZ_apply {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    smoothGradZ hm A α φ hφ x₀ xT J T z C b t = smoothGradZRaw hm A α φ x₀ xT J T z C b t := by
  rw [smoothGradZ, PiecewiseContOn.add_apply, PiecewiseContOn.sub_apply,
    PiecewiseContOn.add_apply, PiecewiseContOn.sub_apply,
    PiecewiseContOn.ofContinuousOn_apply _ _ ht, PiecewiseContOn.ofContinuousOn_apply _ _ ht,
    PiecewiseContOn.ofContinuousOn_apply _ _ ht, piecewiseContOnOfTraj_apply _ _ _ _ ht,
    piecewiseContOnOfTraj_apply _ _ _ _ ht, smoothGradZRaw_def]

/-- Matrix parameter component $\nabla_C I(z, C, b)$ of the Gâteaux gradient of $I(z, C, b)$. -/
noncomputable def smoothGradC {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m × Fin n) :=
  -∑ i : Fin m, ∫ t in (0 : ℝ)..T,
    hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
      controlDerivC α φ (trajectory x₀ z t) C b i

/-- Definitional unfolding of `smoothGradC`. -/
theorem smoothGradC_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    smoothGradC hm A α φ x₀ T z C b =
      -∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
          controlDerivC α φ (trajectory x₀ z t) C b i := rfl

/-- Threshold parameter component $\nabla_b I(z, C, b)$ of the Gâteaux gradient of $I(z, C, b)$. -/
noncomputable def smoothGradB {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  -∑ i : Fin m, ∫ t in (0 : ℝ)..T,
    hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
      controlDerivB α φ (trajectory x₀ z t) C b i

/-- Definitional unfolding of `smoothGradB`. -/
theorem smoothGradB_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    smoothGradB hm A α φ x₀ T z C b =
      -∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
          controlDerivB α φ (trajectory x₀ z t) C b i := rfl

/-- Ambient seminormed product space
$P_n[0, T] \times \mathbb{R}^{m \times n} \times \mathbb{R}^m$ equipped with the $L^2$ product
seminorm. -/
abbrev SmoothControlSpace (n m : ℕ) (T : ℝ) : Type :=
  WithLp 2 (PiecewiseContOn n T × EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m))

/-- Continuous linear Gâteaux derivative operator of $I(z, C, b)$ on `SmoothControlSpace n m T`.
-/
noncomputable def smoothGradCLM {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : SmoothControlSpace n m T →L[ℝ] ℝ :=
  let gZ := smoothGradZ hm A α φ hφ x₀ xT J T z C b
  let gC := smoothGradC hm A α φ x₀ T z C b
  let gB := smoothGradB hm A α φ x₀ T z C b
  LinearMap.mkContinuous
    { toFun := fun w ↦
        PiecewiseContOn.l2Inner gZ w.fst + inner ℝ gC w.snd.1 + inner ℝ gB w.snd.2
      map_add' := fun w₁ w₂ ↦ by
        simp only [WithLp.add_fst, WithLp.add_snd, Prod.fst_add, Prod.snd_add]
        have h1 : PiecewiseContOn.l2Inner gZ (w₁.fst + w₂.fst) =
            PiecewiseContOn.l2Inner gZ w₁.fst + PiecewiseContOn.l2Inner gZ w₂.fst :=
          (PiecewiseContOn.toDualCLM gZ).map_add w₁.fst w₂.fst
        rw [h1, inner_add_right, inner_add_right]; ring
      map_smul' := fun r w ↦ by
        simp only [WithLp.smul_fst, WithLp.smul_snd, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
          smul_eq_mul]
        have h1 : PiecewiseContOn.l2Inner gZ (r • w.fst) = r * PiecewiseContOn.l2Inner gZ w.fst :=
          (PiecewiseContOn.toDualCLM gZ).map_smul r w.fst
        rw [h1, real_inner_smul_right, real_inner_smul_right]; ring }
    (‖gZ‖ + ‖gC‖ + ‖gB‖)
    (fun w ↦ by
      rw [Real.norm_eq_abs]
      let P2 := EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m)
      have hfst : ‖w.fst‖ ≤ ‖w‖ := WithLp.norm_fst_le (α := PiecewiseContOn n T) (β := P2) w
      have hsnd : ‖w.snd‖ ≤ ‖w‖ := WithLp.norm_snd_le (α := PiecewiseContOn n T) (β := P2) w
      have h1 : |PiecewiseContOn.l2Inner gZ w.fst| ≤ ‖gZ‖ * ‖w‖ :=
        (PiecewiseContOn.abs_l2Inner_le gZ w.fst).trans
          (mul_le_mul_of_nonneg_left hfst (norm_nonneg gZ))
      have h2 : |inner ℝ gC w.snd.1| ≤ ‖gC‖ * ‖w‖ :=
        (abs_real_inner_le_norm gC w.snd.1).trans
          (mul_le_mul_of_nonneg_left
            ((le_max_left ‖w.snd.1‖ ‖w.snd.2‖).trans hsnd) (norm_nonneg gC))
      have h3 : |inner ℝ gB w.snd.2| ≤ ‖gB‖ * ‖w‖ :=
        (abs_real_inner_le_norm gB w.snd.2).trans
          (mul_le_mul_of_nonneg_left
            ((le_max_right ‖w.snd.1‖ ‖w.snd.2‖).trans hsnd) (norm_nonneg gB))
      calc |PiecewiseContOn.l2Inner gZ w.fst + inner ℝ gC w.snd.1 + inner ℝ gB w.snd.2|
          ≤ (|PiecewiseContOn.l2Inner gZ w.fst| + |inner ℝ gC w.snd.1|) + |inner ℝ gB w.snd.2| :=
            (abs_add_le (PiecewiseContOn.l2Inner gZ w.fst + inner ℝ gC w.snd.1)
              (inner ℝ gB w.snd.2)).trans
              (add_le_add (abs_add_le (PiecewiseContOn.l2Inner gZ w.fst)
                (inner ℝ gC w.snd.1)) le_rfl)
        _ ≤ (‖gZ‖ * ‖w‖ + ‖gC‖ * ‖w‖) + ‖gB‖ * ‖w‖ := add_le_add (add_le_add h1 h2) h3
        _ = (‖gZ‖ + ‖gC‖ + ‖gB‖) * ‖w‖ := by ring)

/-- Evaluation of `smoothGradCLM`. -/
@[simp, grind =]
theorem smoothGradCLM_apply {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w : SmoothControlSpace n m T) :
    smoothGradCLM hm A α φ hφ x₀ xT J T z C b w =
      PiecewiseContOn.l2Inner (smoothGradZ hm A α φ hφ x₀ xT J T z C b) w.fst +
        inner ℝ (smoothGradC hm A α φ x₀ T z C b) w.snd.1 +
        inner ℝ (smoothGradB hm A α φ x₀ T z C b) w.snd.2 := rfl

/-- Characterization of `smoothGradCLM = 0` when $0 < T$. -/
theorem smoothGradCLM_eq_zero_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    smoothGradCLM hm A α φ hφ x₀ xT J T z C b = 0 ↔
      smoothGradZ hm A α φ hφ x₀ xT J T z C b = 0 ∧
      smoothGradC hm A α φ x₀ T z C b = 0 ∧
      smoothGradB hm A α φ x₀ T z C b = 0 := by
  set gZ := smoothGradZ hm A α φ hφ x₀ xT J T z C b
  set gC := smoothGradC hm A α φ x₀ T z C b
  set gB := smoothGradB hm A α φ x₀ T z C b
  have h0 : PiecewiseContOn.l2Inner gZ (0 : PiecewiseContOn n T) = 0 :=
    (PiecewiseContOn.toDualCLM gZ).map_zero
  constructor
  · intro hL
    have hz0 : gZ = 0 := PiecewiseContOn.eq_zero_of_forall_l2Inner_eq_zero hT fun δz ↦ by
      simpa [smoothGradCLM_apply] using DFunLike.congr_fun hL (WithLp.toLp 2 (δz, 0, 0))
    have hc0 : gC = 0 := by
      have h := DFunLike.congr_fun hL (WithLp.toLp 2 (0, gC, 0))
      simp only [smoothGradCLM_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply] at h
      rw [h0, zero_add, inner_zero_right, add_zero, real_inner_self_eq_norm_sq] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hb0 : gB = 0 := by
      have h := DFunLike.congr_fun hL (WithLp.toLp 2 (0, 0, gB))
      simp only [smoothGradCLM_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply] at h
      rw [h0, zero_add, inner_zero_right, zero_add, real_inner_self_eq_norm_sq] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    exact ⟨hz0, hc0, hb0⟩
  · rintro ⟨hz0, hc0, hb0⟩; ext w
    have h0' : PiecewiseContOn.l2Inner (0 : PiecewiseContOn n T) w.fst = 0 := by
      rw [PiecewiseContOn.l2Inner_def]
      calc (∫ t in (0 : ℝ)..T, inner ℝ ((0 : PiecewiseContOn n T) t) (w.fst t))
          = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
              intervalIntegral.integral_congr fun t _ ↦ by simp
        _ = 0 := intervalIntegral.integral_zero
    change PiecewiseContOn.l2Inner gZ w.fst + inner ℝ gC w.snd.1 + inner ℝ gB w.snd.2 = 0
    rw [hz0, hc0, hb0, h0', inner_zero_left, inner_zero_left, add_zero, add_zero]

private lemma piecewiseContOn_intervalIntegrable {n : ℕ} {T : ℝ}
    (z : PiecewiseContOn n T) (a b : ℝ) : IntervalIntegrable z volume a b := by
  obtain ⟨M, _, hM⟩ := piecewiseContOn_norm_le_nonneg z
  exact intervalIntegrable_of_bounded_aesm (piecewiseContOn_aesm z) ⟨M, fun t _ ↦ hM t⟩

/-- Linearity of the trajectory operator under additive variations. -/
theorem trajectory_zero_add_smul {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z δz : PiecewiseContOn n T) (r t : ℝ) :
    trajectory x₀ (z + r • δz) t = trajectory x₀ z t + r • trajectory 0 δz t := by
  simp only [trajectory_def, zero_add]
  have hint_eq : (∫ τ in (0 : ℝ)..t, ((z : ℝ → EuclideanSpace ℝ (Fin n)) + r • δz) τ) =
      ∫ τ in (0 : ℝ)..t, (z τ + r • δz τ) := intervalIntegral.integral_congr fun τ _ ↦ rfl
  have hsm : IntervalIntegrable (fun τ ↦ r • δz τ) volume 0 t :=
    (piecewiseContOn_intervalIntegrable δz 0 t).smul r
  rw [hint_eq, intervalIntegral.integral_add (piecewiseContOn_intervalIntegrable z 0 t) hsm,
    intervalIntegral.integral_smul]
  abel

/-- Volterra Fubini integration-by-parts identity for inner products with `trajectory 0 δz`. -/
theorem volterra_fubini {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (w : ℝ → EuclideanSpace ℝ (Fin n)) (hw_meas : AEStronglyMeasurable w volume)
    (hw_bdd : ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ τ ∈ Set.Icc 0 T, ‖w τ‖ ≤ Mw) (δz : PiecewiseContOn n T) :
    (∫ τ in (0 : ℝ)..T, inner ℝ (w τ) (trajectory 0 δz τ)) =
      ∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T, w τ) (δz t) := by
  obtain ⟨Mw, hMw0, hMw⟩ := hw_bdd
  obtain ⟨Mδ, hMδ0, hMδ⟩ := piecewiseContOn_norm_le_nonneg δz
  have hw_int : IntervalIntegrable w volume 0 T :=
    intervalIntegrable_of_bounded_aesm hw_meas ⟨Mw, fun τ hτ ↦ hMw τ (Set.uIcc_of_le hT ▸ hτ)⟩
  let K : ℝ → ℝ → ℝ := fun τ t ↦ if t ≤ τ then inner ℝ (w τ) (δz t) else 0
  have hK_int : IntegrableOn K.uncurry (Set.uIoc 0 T ×ˢ Set.uIoc 0 T) := by
    rw [Set.uIoc_of_le hT]
    have hfin : (volume.prod volume) (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) < ∞ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    have hmeas : AEStronglyMeasurable K.uncurry volume := by
      have hind : K.uncurry = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
          (fun p : ℝ × ℝ ↦ inner ℝ (w p.1) (δz p.2)) := by
        ext ⟨τ, t⟩; simp [K, Set.indicator_apply]
      rw [hind]
      exact (continuous_inner.comp_aestronglyMeasurable
        (hw_meas.comp_fst.prodMk (piecewiseContOn_aesm δz).comp_snd)).indicator
        (measurableSet_le measurable_snd measurable_fst)
    refine IntegrableOn.of_bound hfin hmeas.restrict (Mw * Mδ) ?_
    rw [ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Eventually.of_forall fun ⟨τ, t⟩ hmem ↦ ?_
    dsimp only [K, Function.uncurry]; split_ifs
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (w τ) (δz t)).trans
        (mul_le_mul (hMw τ (Set.Ioc_subset_Icc_self hmem.1)) (hMδ t) (norm_nonneg _) hMw0)
    · rw [norm_zero]; exact mul_nonneg hMw0 hMδ0
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hK_int
  have hlhs : (∫ τ in (0 : ℝ)..T, inner ℝ (w τ) (trajectory 0 δz τ)) =
      ∫ τ in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, K τ t := by
    refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le hT]
    refine Eventually.of_forall fun τ hτ ↦ ?_
    have hKτ_int : IntervalIntegrable (K τ) volume 0 T := by
      have hmK : AEStronglyMeasurable (K τ) volume :=
        (((aestronglyMeasurable_const (b := w τ)).inner (piecewiseContOn_aesm δz)).indicator
          (measurableSet_Iic (a := τ))).congr (Eventually.of_forall fun t ↦ by
            by_cases ht : t ≤ τ <;> simp [K, ht])
      refine intervalIntegrable_of_bounded_aesm hmK ⟨‖w τ‖ * Mδ, fun t _ ↦ ?_⟩
      dsimp only [K]; split_ifs
      · rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hMδ t) (norm_nonneg _))
      · rw [norm_zero]; positivity
    have hs1 : Set.uIcc 0 τ ⊆ Set.uIcc 0 T :=
      (Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ ⟨hτ.1.le, hτ.2⟩).trans_eq (Set.uIcc_of_le hT).symm
    have hs2 : Set.uIcc τ T ⊆ Set.uIcc 0 T :=
      (Set.uIcc_subset_Icc ⟨hτ.1.le, hτ.2⟩ ⟨hT, le_rfl⟩).trans_eq (Set.uIcc_of_le hT).symm
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hKτ_int.mono_set hs1) (hKτ_int.mono_set hs2)).symm
    have h1 : ∫ t in (0 : ℝ)..τ, K τ t = ∫ t in (0 : ℝ)..τ, inner ℝ (w τ) (δz t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hτ.1.le]; exact Eventually.of_forall fun t ht ↦ ite_eq_left ht.2
    have h2 : ∫ t in τ..T, K τ t = 0 :=
      calc (∫ t in τ..T, K τ t) = ∫ _ in τ..T, (0 : ℝ) := by
            refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le hτ.2]
            exact Eventually.of_forall fun t ht ↦ ite_eq_right (not_le.mpr ht.1)
        _ = 0 := intervalIntegral.integral_zero
    rw [hsplit, h1, h2, add_zero, trajectory_def, zero_add]
    exact ((innerSL ℝ (w τ)).intervalIntegral_comp_comm
      (piecewiseContOn_intervalIntegrable δz 0 τ)).symm
  have hrhs : (∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T, w τ) (δz t)) =
      ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..T, K τ t := by
    refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le hT]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hKt_int : IntervalIntegrable (fun τ ↦ K τ t) volume 0 T := by
      have hmK : AEStronglyMeasurable (fun τ ↦ K τ t) volume :=
        ((hw_meas.inner (aestronglyMeasurable_const (b := δz t))).indicator
          (measurableSet_Ici (a := t))).congr (Eventually.of_forall fun τ ↦ by
            by_cases hτ : t ≤ τ <;> simp [K, hτ])
      refine intervalIntegrable_of_bounded_aesm hmK ⟨Mw * ‖δz t‖, fun τ hτ ↦ ?_⟩
      dsimp only [K]; split_ifs
      · rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hMw τ (Set.uIcc_of_le hT ▸ hτ)) (norm_nonneg _))
      · rw [norm_zero]; positivity
    have hs1 : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      (Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ ⟨ht.1.le, ht.2⟩).trans_eq (Set.uIcc_of_le hT).symm
    have hs2 : Set.uIcc t T ⊆ Set.uIcc 0 T :=
      (Set.uIcc_subset_Icc ⟨ht.1.le, ht.2⟩ ⟨hT, le_rfl⟩).trans_eq (Set.uIcc_of_le hT).symm
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hKt_int.mono_set hs1) (hKt_int.mono_set hs2)).symm
    have h1 : ∫ τ in (0 : ℝ)..t, K τ t = 0 :=
      calc (∫ τ in (0 : ℝ)..t, K τ t) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
            refine intervalIntegral.integral_congr_ae ?_
            rw [Set.uIoc_of_le ht.1.le, ← ae_restrict_iff' measurableSet_Ioc,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
            exact Eventually.of_forall fun τ hτ ↦ ite_eq_right (not_le.mpr hτ.2)
        _ = 0 := intervalIntegral.integral_zero
    have h2 : ∫ τ in t..T, K τ t = ∫ τ in t..T, inner ℝ (w τ) (δz t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le ht.2]; exact Eventually.of_forall fun τ hτ ↦ ite_eq_left hτ.1.le
    rw [hsplit, h1, zero_add, h2]
    have hcomm := (innerSL ℝ (δz t)).intervalIntegral_comp_comm (hw_int.mono_set hs2)
    symm
    calc (∫ τ in t..T, inner ℝ (w τ) (δz t))
        = ∫ τ in t..T, (innerSL ℝ (δz t)) (w τ) :=
            intervalIntegral.integral_congr fun τ _ ↦ real_inner_comm (δz t) (w τ)
      _ = (innerSL ℝ (δz t)) (∫ τ in t..T, w τ) := hcomm
      _ = inner ℝ (∫ τ in t..T, w τ) (δz t) := real_inner_comm (∫ τ in t..T, w τ) (δz t)
  exact hlhs.trans (hswap.trans hrhs.symm)

private lemma inner_controlDerivC {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C dC : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    inner ℝ (controlDerivC α φ x C b i) dC =
      (-α i * l1Norm x * deriv φ (hyperplaneSurface C b x i)) * inner ℝ (cRow dC i) x := by
  rw [PiLp.inner_apply]
  calc ∑ p : Fin m × Fin n, inner ℝ (controlDerivC α φ x C b i p) (dC p)
      = ∑ k : Fin m, ∑ j : Fin n, inner ℝ (controlDerivC α φ x C b i (k, j)) (dC (k, j)) :=
          Fintype.sum_prod_type
            (fun p : Fin m × Fin n ↦ inner ℝ (controlDerivC α φ x C b i p) (dC p))
    _ = ∑ j : Fin n, inner ℝ (controlDerivC α φ x C b i (i, j)) (dC (i, j)) :=
          Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦ by
            simp [controlDerivC_apply, hk]) (fun h ↦ absurd (Finset.mem_univ i) h)
    _ = (-α i * l1Norm x * deriv φ (hyperplaneSurface C b x i)) * inner ℝ (cRow dC i) x := by
          simp only [controlDerivC_apply, ↓reduceIte, PiLp.inner_apply, cRow_apply,
            RCLike.inner_apply, conj_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt abs (Real.sign x) x := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [Real.sign_of_neg hx_neg]
    exact (hasDerivAt_neg x).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx_neg] with y hy; exact abs_of_neg hy)
  · rw [Real.sign_of_pos hx_pos]
    exact (hasDerivAt_id x).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx_pos] with y hy; exact abs_of_pos hy)

/-- Directional derivative of `controlOfProfile` with respect to `(C, b)`. -/
theorem hasDerivAt_controlOfProfile_CB {n m : ℕ} (α : Fin m → ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x : EuclideanSpace ℝ (Fin n))
    (C dC : EuclideanSpace ℝ (Fin m × Fin n)) (b db : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    HasDerivAt
      (fun r : ℝ ↦ controlOfProfile α φ x (C + r • dC) (b + r • db) i)
      (inner ℝ (controlDerivC α φ x C b i) dC + inner ℝ (controlDerivB α φ x C b i) db) 0 := by
  let s₀ : ℝ := hyperplaneSurface C b x i
  let s' : ℝ := inner ℝ (cRow dC i) x - db i
  have hs_eq : ∀ r : ℝ, hyperplaneSurface (C + r • dC) (b + r • db) x i = s₀ + r * s' := fun r ↦ by
    simp only [s₀, s', hyperplaneSurface_apply, cRow_add, cRow_smul, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]; ring
  have hs_deriv :
      HasDerivAt (fun r : ℝ ↦ hyperplaneSurface (C + r • dC) (b + r • db) x i) s' 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ s₀ + r * s') s' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s').const_add s₀
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hs_eq)
  have hs0 : hyperplaneSurface (C + (0 : ℝ) • dC) (b + (0 : ℝ) • db) x i = s₀ := by simp [s₀]
  have hφ_deriv : HasDerivAt (fun r : ℝ ↦ φ (hyperplaneSurface (C + r • dC) (b + r • db) x i))
      (deriv φ s₀ * s') 0 := by
    have h : HasDerivAt φ (deriv φ s₀)
        (hyperplaneSurface (C + (0 : ℝ) • dC) (b + (0 : ℝ) • db) x i) := by
      rw [hs0]; exact (hφ.differentiable one_ne_zero s₀).hasDerivAt
    exact h.comp 0 hs_deriv
  refine (hφ_deriv.const_mul (-α i * l1Norm x)).congr_deriv ?_
  rw [inner_controlDerivC, controlDerivB_def, EuclideanSpace.inner_single_left, conj_trivial]
  dsimp only [s₀, s']; ring

private lemma hasDerivAt_controlOfProfile_line {n m : ℕ} (α : Fin m → ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x dx : EuclideanSpace ℝ (Fin n)) (C dC : EuclideanSpace ℝ (Fin m × Fin n))
    (b db : EuclideanSpace ℝ (Fin m)) (i : Fin m) (hx : ∀ j : Fin n, x j ≠ 0) :
    HasDerivAt
      (fun r : ℝ ↦ controlOfProfile α φ (x + r • dx) (C + r • dC) (b + r • db) i)
      (inner ℝ (controlDerivX α φ x C b i) dx +
        inner ℝ (controlDerivC α φ x C b i) dC +
        inner ℝ (controlDerivB α φ x C b i) db) 0 := by
  have hl1 : HasDerivAt (fun r : ℝ ↦ l1Norm (x + r • dx)) (inner ℝ (signVec x) dx) 0 := by
    have hterm : ∀ j : Fin n,
        HasDerivAt (fun r : ℝ ↦ |x j + r * dx j|) (Real.sign (x j) * dx j) 0 := by
      intro j
      have hlin : HasDerivAt (fun r : ℝ ↦ x j + r * dx j) (dx j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dx j)).const_add (x j)
      have habs : HasDerivAt abs (Real.sign (x j)) (x j + 0 * dx j) := by
        simpa using hasDerivAt_abs_of_ne_zero (hx j)
      exact habs.comp (0 : ℝ) hlin
    refine ((HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · rw [l1Norm_def]; simp [Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [signVec_apply, mul_comm]
  let s : ℝ → ℝ := fun r ↦ hyperplaneSurface (C + r • dC) (b + r • db) (x + r • dx) i
  let s₀ : ℝ := hyperplaneSurface C b x i
  let s' : ℝ := inner ℝ (cRow C i) dx + inner ℝ (cRow dC i) x - db i
  have hs_eq : ∀ r : ℝ, s r = s₀ + r * s' + r ^ 2 * inner ℝ (cRow dC i) dx := fun r ↦ by
    simp only [s, s₀, s', hyperplaneSurface_apply, cRow_add, cRow_smul, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]; ring
  have hs_deriv : HasDerivAt s s' 0 := by
    have h1 : HasDerivAt
        (((fun _ : ℝ ↦ s₀) + fun r : ℝ ↦ r * s') +
          fun r : ℝ ↦ r ^ 2 * inner ℝ (cRow dC i) dx) s' 0 := by
      simpa using (((hasDerivAt_const (0 : ℝ) s₀).add ((hasDerivAt_id (0 : ℝ)).mul_const s')).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (inner ℝ (cRow dC i) dx)))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      simp only [Pi.add_apply]; exact hs_eq r)
  have hs0 : s 0 = s₀ := by simp [s, s₀]
  have hφ_deriv : HasDerivAt (fun r : ℝ ↦ φ (s r)) (deriv φ s₀ * s') 0 := by
    have h : HasDerivAt φ (deriv φ s₀) (s 0) := by
      rw [hs0]; exact (hφ.differentiable one_ne_zero s₀).hasDerivAt
    exact h.comp 0 hs_deriv
  have hmul : HasDerivAt ((fun r : ℝ ↦ -α i * l1Norm (x + r • dx)) * fun r : ℝ ↦ φ (s r))
      ((-α i * inner ℝ (signVec x) dx) * φ s₀ +
        (-α i * l1Norm (x + (0 : ℝ) • dx)) * (deriv φ s₀ * s')) 0 := by
    simpa [hs0] using (hl1.const_mul (-α i)).mul hφ_deriv
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
    rw [controlOfProfile_def]; rfl)).congr_deriv ?_
  rw [inner_controlDerivC, controlDerivB_def, EuclideanSpace.inner_single_left, conj_trivial]
  have hinnerX : inner ℝ (controlDerivX α φ x C b i) dx =
      (-α i * φ s₀) * inner ℝ (signVec x) dx +
        (-α i * l1Norm x * deriv φ s₀) * inner ℝ (cRow C i) dx := by
    rw [controlDerivX_def, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [zero_smul, add_zero, hinnerX]; dsimp only [s', s₀]; ring

private lemma hSmoothCoord_bdd_lip {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (T : ℝ)
    (x δx : ℝ → EuclideanSpace ℝ (Fin n)) (hx_cont : Continuous x) (hδx_cont : Continuous δx)
    (z δz : PiecewiseContOn n T) (C dC : EuclideanSpace ℝ (Fin m × Fin n))
    (b db : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ∃ Mh Kh : ℝ, 0 ≤ Mh ∧ 0 ≤ Kh ∧
      (∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
        |hSmoothCoord hm A α φ i (x t + τ • δx t) (z t + τ • δz t) (C + τ • dC) (b + τ • db)| ≤
          Mh) ∧
      (∀ r ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
        |hSmoothCoord hm A α φ i (x t + r • δx t) (z t + r • δz t) (C + r • dC) (b + r • db) -
          hSmoothCoord hm A α φ i (x t) (z t) C b| ≤ Kh * |r|) := by
  obtain ⟨Cx, hCx0, hCx⟩ := norm_le_on_Icc_of_continuous T hx_cont
  obtain ⟨Cδx, hCδx0, hCδx⟩ := norm_le_on_Icc_of_continuous T hδx_cont
  obtain ⟨Cz, _, hCz⟩ := piecewiseContOn_norm_le_nonneg z
  obtain ⟨Cδz, _, hCδz⟩ := piecewiseContOn_norm_le_nonneg δz
  let Rx : ℝ := Cx + Cδx
  let Rz : ℝ := Cz + Cδz
  let Rs : ℝ := (‖C‖ + ‖dC‖) * Rx + (‖b‖ + ‖db‖)
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.image hφ.continuous :
    IsCompact (φ '' Set.Icc (-Rs) Rs)).isBounded.exists_norm_le
  obtain ⟨Mφ', hMφ'⟩ := (isCompact_Icc.image (hφ.continuous_deriv le_rfl) :
    IsCompact (deriv φ '' Set.Icc (-Rs) Rs)).isBounded.exists_norm_le
  have hrow : ∀ E : EuclideanSpace ℝ (Fin m × Fin n), ‖cRow E i‖ ≤ ‖E‖ := fun E ↦ by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; refine Real.sqrt_le_sqrt ?_
    have huniv : (Finset.univ : Finset (Fin m × Fin n)) =
        (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :=
      Finset.univ_product_univ.symm
    rw [huniv, Finset.sum_product]
    exact Finset.single_le_sum (f := fun k : Fin m ↦ ∑ j : Fin n, ‖E (k, j)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hx_step : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 T, ‖x t + τ • δx t‖ ≤ Rx := by
    intro τ hτ t ht
    refine (norm_add_le _ _).trans (add_le_add (hCx t ht) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hτ)).trans (hCδx t ht)
  have hmem_s : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      hyperplaneSurface (C + τ • dC) (b + τ • db) (x t + τ • δx t) i ∈ Set.Icc (-Rs) Rs := by
    intro τ hτ t ht
    have hc_le : ‖cRow (C + τ • dC) i‖ ≤ ‖C‖ + ‖dC‖ := by
      have hsm : ‖τ • dC‖ ≤ ‖dC‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hτ)
      exact (hrow _).trans ((norm_add_le _ _).trans (add_le_add le_rfl hsm))
    have hb_le : |(b + τ • db) i| ≤ ‖b‖ + ‖db‖ := by
      have hsm : ‖τ • db‖ ≤ ‖db‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hτ)
      have hbi : |(b + τ • db) i| ≤ ‖b + τ • db‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b + τ • db) i
      exact hbi.trans ((norm_add_le _ _).trans (add_le_add le_rfl hsm))
    rw [Set.mem_Icc, ← abs_le, hyperplaneSurface_apply]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hc_le (hx_step τ hτ t ht) (norm_nonneg _) (by positivity)))
      hb_le)
  have hl1_le : ∀ v : EuclideanSpace ℝ (Fin n), l1Norm v ≤ Real.sqrt n * ‖v‖ := fun v ↦ by
    rw [l1Norm_def]
    calc ∑ j : Fin n, |v j| = ∑ j : Fin n, (1 : ℝ) * ‖v j‖ := by simp [Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ _j : Fin n, (1 : ℝ) ^ 2) * Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ ↦ 1) (fun j ↦ ‖v j‖)
      _ = Real.sqrt n * ‖v‖ := by simp [PiLp.norm_eq_of_L2]
  let Ks : ℝ := (‖C‖ + ‖dC‖) * Cδx + ‖dC‖ * Rx + ‖db‖
  refine ⟨Rz + ‖rowVec A (Fin.castLE hm i)‖ * Rx + |α i| * (Real.sqrt n * Rx) * max Mφ 0,
    Cδz + ‖rowVec A (Fin.castLE hm i)‖ * Cδx +
      |α i| * ((Real.sqrt n * Cδx) * max Mφ 0 + (Real.sqrt n * Rx) * (max Mφ' 0 * Ks)),
    by positivity, by positivity, fun τ hτ t ht ↦ ?_, fun r hr t ht ↦ ?_⟩
  · have hz_le : |(z t + τ • δz t) (Fin.castLE hm i)| ≤ Rz := by
      have hzi : |(z t + τ • δz t) (Fin.castLE hm i)| ≤ ‖z t + τ • δz t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z t + τ • δz t) (Fin.castLE hm i)
      refine hzi.trans ((norm_add_le _ _).trans (add_le_add (hCz t) ?_))
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hτ)).trans (hCδz t)
    have hφ_le : |φ (hyperplaneSurface (C + τ • dC) (b + τ • db) (x t + τ • δx t) i)| ≤ max Mφ 0 :=
      (hMφ _ ⟨_, hmem_s τ hτ t ht, rfl⟩).trans (le_max_left _ _)
    rw [hSmoothCoord_def, controlOfProfile_def]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hz_le
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hx_step τ hτ t ht) (norm_nonneg _))))) ?_)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (l1Norm_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      ((hl1_le _).trans (mul_le_mul_of_nonneg_left (hx_step τ hτ t ht) (Real.sqrt_nonneg _)))
      (abs_nonneg _)) hφ_le (abs_nonneg _) (by positivity)
  · have hx0_le : ‖x t‖ ≤ Rx := (hCx t ht).trans (le_add_of_nonneg_right hCδx0)
    have hs_diff : |hyperplaneSurface (C + r • dC) (b + r • db) (x t + r • δx t) i -
        hyperplaneSurface C b (x t) i| ≤ Ks * |r| := by
      have hseq : hyperplaneSurface (C + r • dC) (b + r • db) (x t + r • δx t) i -
          hyperplaneSurface C b (x t) i =
          r * (inner ℝ (cRow (C + r • dC) i) (δx t) + inner ℝ (cRow dC i) (x t) - db i) := by
        simp only [hyperplaneSurface_apply, cRow_add, cRow_smul, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right]; ring
      have hc_le : ‖cRow (C + r • dC) i‖ ≤ ‖C‖ + ‖dC‖ := by
        have hsm : ‖r • dC‖ ≤ ‖dC‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hr)
        exact (hrow _).trans ((norm_add_le _ _).trans (add_le_add le_rfl hsm))
      rw [hseq, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul hc_le (hCδx t ht) (norm_nonneg _) (by positivity)))
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hrow dC) hx0_le (norm_nonneg _) (norm_nonneg _)))))
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le db i))) (abs_nonneg r)
    have hl1_diff : |l1Norm (x t + r • δx t) - l1Norm (x t)| ≤ Real.sqrt n * Cδx * |r| := by
      have hle : |l1Norm (x t + r • δx t) - l1Norm (x t)| ≤ l1Norm (r • δx t) := by
        simp only [l1Norm_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
          (abs_abs_sub_abs_le_abs_sub (x t j + r * δx t j) (x t j)).trans_eq
            (by rw [add_sub_cancel_left]))
      refine hle.trans ((hl1_le (r • δx t)).trans ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc Real.sqrt n * (|r| * ‖δx t‖) ≤ Real.sqrt n * (|r| * Cδx) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCδx t ht) (abs_nonneg r))
              (Real.sqrt_nonneg _)
        _ = Real.sqrt n * Cδx * |r| := by ring
    have hu_diff : |controlOfProfile α φ (x t + r • δx t) (C + r • dC) (b + r • db) i -
        controlOfProfile α φ (x t) C b i| ≤
        |α i| * ((Real.sqrt n * Cδx) * max Mφ 0 + (Real.sqrt n * Rx) * (max Mφ' 0 * Ks)) *
          |r| := by
      let s₁ := hyperplaneSurface (C + r • dC) (b + r • db) (x t + r • δx t) i
      let s₀ := hyperplaneSurface C b (x t) i
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hφ1 : |φ s₁| ≤ max Mφ 0 := (hMφ _ ⟨s₁, hmem_s r hr t ht, rfl⟩).trans (le_max_left _ _)
      have hmvt : |φ s₁ - φ s₀| ≤ max Mφ' 0 * |s₁ - s₀| := by
        simpa [Real.norm_eq_abs, s₁, s₀] using
          (convex_Icc (-Rs) Rs).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun y _ ↦ (hφ.differentiable one_ne_zero y).hasDerivAt.hasDerivWithinAt)
            (fun y hy ↦ (hMφ' _ ⟨y, hy, rfl⟩).trans (le_max_left Mφ' 0))
            (hmem_s 0 h0_mem t ht) (hmem_s r hr t ht)
      have hφd : |φ s₁ - φ s₀| ≤ max Mφ' 0 * (Ks * |r|) :=
        hmvt.trans (mul_le_mul_of_nonneg_left hs_diff (le_max_right _ _))
      have hl1_x0 : l1Norm (x t) ≤ Real.sqrt n * Rx :=
        (hl1_le (x t)).trans (mul_le_mul_of_nonneg_left hx0_le (Real.sqrt_nonneg _))
      have heq : controlOfProfile α φ (x t + r • δx t) (C + r • dC) (b + r • db) i -
          controlOfProfile α φ (x t) C b i =
          (-α i) * ((l1Norm (x t + r • δx t) - l1Norm (x t)) * φ s₁ +
            l1Norm (x t) * (φ s₁ - φ s₀)) := by
        simp only [controlOfProfile_def, s₁, s₀]; ring
      rw [heq, abs_mul, abs_neg]
      calc |α i| * |(l1Norm (x t + r • δx t) - l1Norm (x t)) * φ s₁ +
            l1Norm (x t) * (φ s₁ - φ s₀)|
          ≤ |α i| * ((Real.sqrt n * Cδx * |r|) * max Mφ 0 +
              (Real.sqrt n * Rx) * (max Mφ' 0 * (Ks * |r|))) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
              (by rw [abs_mul]; exact mul_le_mul hl1_diff hφ1 (abs_nonneg _) (by positivity))
              (by rw [abs_mul, abs_of_nonneg (l1Norm_nonneg _)]
                  exact mul_le_mul hl1_x0 hφd (abs_nonneg _) (by positivity)))) (abs_nonneg _)
        _ = |α i| * ((Real.sqrt n * Cδx) * max Mφ 0 +
              (Real.sqrt n * Rx) * (max Mφ' 0 * Ks)) * |r| := by ring
    have hh_eq :
        hSmoothCoord hm A α φ i (x t + r • δx t) (z t + r • δz t) (C + r • dC) (b + r • db) -
          hSmoothCoord hm A α φ i (x t) (z t) C b =
          r * (δz t (Fin.castLE hm i) - inner ℝ (rowVec A (Fin.castLE hm i)) (δx t)) -
          (controlOfProfile α φ (x t + r • δx t) (C + r • dC) (b + r • db) i -
            controlOfProfile α φ (x t) C b i) := by
      simp only [hSmoothCoord_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        inner_add_right, real_inner_smul_right]; ring
    rw [hh_eq]
    have hlin_le : |r * (δz t (Fin.castLE hm i) - inner ℝ (rowVec A (Fin.castLE hm i)) (δx t))| ≤
        (Cδz + ‖rowVec A (Fin.castLE hm i)‖ * Cδx) * |r| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (add_le_add ((PiLp.norm_apply_le (δz t) (Fin.castLE hm i)).trans (hCδz t))
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hCδx t ht) (norm_nonneg _)))))
        (abs_nonneg r)
    exact ((abs_sub _ _).trans (add_le_add hlin_le hu_diff)).trans_eq (by ring)

/-- Directional derivative of the switched-coordinate residual integral in `phiSmooth` ($0 < T$). -/
theorem hasDerivAt_phiSmooth_switched_coord {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 < T)
    (z δz : PiecewiseContOn n T) (C dC : EuclideanSpace ℝ (Fin m × Fin n))
    (b db : EuclideanSpace ℝ (Fin m)) (hiso : HasIsolatedZerosOn T (trajectory x₀ z)) (i : Fin m) :
    HasDerivAt
      (fun r : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        hSmoothCoord hm A α φ i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t)
          (C + r • dC) (b + r • db) ^ 2)
      ((∫ t in (0 : ℝ)..T,
          hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b * δz t (Fin.castLE hm i)) -
        (∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T,
          hSmoothCoord hm A α φ i (trajectory x₀ z τ) (z τ) C b •
            (rowVec A (Fin.castLE hm i) + controlDerivX α φ (trajectory x₀ z τ) C b i)) (δz t)) -
        inner ℝ (∫ t in (0 : ℝ)..T,
          hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
            controlDerivC α φ (trajectory x₀ z t) C b i) dC -
        inner ℝ (∫ t in (0 : ℝ)..T,
          hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
            controlDerivB α φ (trajectory x₀ z t) C b i) db) 0 := by
  let x := trajectory x₀ z
  let δx := trajectory 0 δz
  let h : ℝ → ℝ → ℝ := fun r t ↦
    hSmoothCoord hm A α φ i (x t + r • δx t) (z t + r • δz t) (C + r • dC) (b + r • db)
  let g : ℝ → ℝ → ℝ := fun r t ↦ (1 / 2 : ℝ) * h r t ^ 2
  let gDeriv : ℝ → ℝ := fun t ↦
    h 0 t * (δz t (Fin.castLE hm i) - inner ℝ (rowVec A (Fin.castLE hm i)) (δx t) -
      inner ℝ (controlDerivX α φ (x t) C b i) (δx t) -
      inner ℝ (controlDerivC α φ (x t) C b i) dC -
      inner ℝ (controlDerivB α φ (x t) C b i) db)
  have hg_eq : ∀ r : ℝ, ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
      hSmoothCoord hm A α φ i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t)
        (C + r • dC) (b + r • db) ^ 2) = ∫ t in (0 : ℝ)..T, g r t := fun r ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [g, h, x, δx, trajectory_zero_add_smul]
  have hg_int : ∀ r : ℝ, IntervalIntegrable (g r) volume 0 T := fun r ↦ by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * hSmoothCoord hm A α φ i p.1 p.2 (C + r • dC) (b + r • db) ^ 2) :=
      continuous_const.mul ((continuous_hSmoothCoord_pair hm A α hφ.continuous i _ _).pow 2)
    have heq_r : (fun t ↦ g r t) = fun t ↦
        (1 / 2 : ℝ) * hSmoothCoord hm A α φ i (trajectory x₀ (z + r • δz) t) ((z + r • δz) t)
          (C + r • dC) (b + r • db) ^ 2 := by
      funext t; simp [g, h, x, δx, trajectory_zero_add_smul]
    change IntervalIntegrable (fun t ↦ g r t) volume 0 T; rw [heq_r]
    exact intervalIntegrable_comp_traj x₀ (z + r • δz) hcont 0 T
  obtain ⟨Mh, Kh, hMh0, hKh0, hh_bdd, hh_lip⟩ := hSmoothCoord_bdd_lip hm A α hφ T x δx
    (continuous_trajectory x₀ z) (continuous_trajectory 0 δz) z δz C dC b db i
  have hg_hasDeriv : ∀ t ∈ Set.Icc 0 T, (∀ j : Fin n, x t j ≠ 0) →
      HasDerivAt (fun r : ℝ ↦ g r t) (gDeriv t) 0 := by
    intro t _ hx_ne
    have hu := hasDerivAt_controlOfProfile_line α hφ (x t) (δx t) C dC b db i hx_ne
    have hz_l : HasDerivAt (fun r : ℝ ↦ z t (Fin.castLE hm i) + r * δz t (Fin.castLE hm i))
        (δz t (Fin.castLE hm i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δz t (Fin.castLE hm i))).const_add
        (z t (Fin.castLE hm i))
    have hAx_l : HasDerivAt (fun r : ℝ ↦ inner ℝ (rowVec A (Fin.castLE hm i)) (x t) +
        r * inner ℝ (rowVec A (Fin.castLE hm i)) (δx t))
        (inner ℝ (rowVec A (Fin.castLE hm i)) (δx t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (inner ℝ (rowVec A (Fin.castLE hm i)) (δx t))).const_add
        (inner ℝ (rowVec A (Fin.castLE hm i)) (x t))
    have hh_line : HasDerivAt (fun r : ℝ ↦ h r t)
        (δz t (Fin.castLE hm i) - inner ℝ (rowVec A (Fin.castLE hm i)) (δx t) -
          (inner ℝ (controlDerivX α φ (x t) C b i) (δx t) +
            inner ℝ (controlDerivC α φ (x t) C b i) dC +
            inner ℝ (controlDerivB α φ (x t) C b i) db)) 0 :=
      ((hz_l.sub hAx_l).sub hu).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
        simp [h, hSmoothCoord_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right,
          real_inner_smul_right])
    exact (((hasDerivAt_pow 2 (h 0 t)).comp 0 hh_line).const_mul (1 / 2 : ℝ)).congr_deriv
      (by dsimp only [gDeriv]; ring)
  have hh0_aesm : AEStronglyMeasurable (fun t ↦ h 0 t) volume := by
    simpa [h] using
      (continuous_hSmoothCoord_pair hm A α hφ.continuous i C b).comp_aestronglyMeasurable
        ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk (piecewiseContOn_aesm z))
  have hM₀ : ∀ t ∈ Set.Icc 0 T, |h 0 t| ≤ Mh := fun t ht ↦ hh_bdd 0 ⟨by norm_num, by norm_num⟩ t ht
  obtain ⟨Cδx, _, hCδx⟩ := norm_le_on_Icc_of_continuous T (continuous_trajectory 0 δz)
  obtain ⟨Cδz, _, hCδz⟩ := piecewiseContOn_norm_le_nonneg δz
  obtain ⟨Mx, _, hMx⟩ := bdd_controlDerivX α hφ T x₀ z C b i
  have hcC_cont : Continuous (fun t ↦
      (-α i * l1Norm (x t) * deriv φ (hyperplaneSurface C b (x t) i)) *
        inner ℝ (cRow dC i) (x t)) :=
    ((continuous_const.mul (continuous_l1Norm.comp (continuous_trajectory x₀ z))).mul
      ((hφ.continuous_deriv le_rfl).comp ((continuous_const.inner (continuous_trajectory x₀ z)).sub
        continuous_const))).mul (continuous_const.inner (continuous_trajectory x₀ z))
  have hcB_cont : Continuous (fun t ↦
      (α i * l1Norm (x t) * deriv φ (hyperplaneSurface C b (x t) i)) * db i) :=
    ((continuous_const.mul (continuous_l1Norm.comp (continuous_trajectory x₀ z))).mul
      ((hφ.continuous_deriv le_rfl).comp ((continuous_const.inner (continuous_trajectory x₀ z)).sub
        continuous_const))).mul continuous_const
  obtain ⟨MC, _, hMC⟩ := norm_le_on_Icc_of_continuous T hcC_cont
  obtain ⟨MB, _, hMB⟩ := norm_le_on_Icc_of_continuous T hcB_cont
  have hi1 : IntervalIntegrable (fun t ↦ h 0 t * δz t (Fin.castLE hm i)) volume 0 T :=
    intervalIntegrable_of_bounded_aesm (hh0_aesm.mul
      ((PiLp.continuous_apply 2 _ (Fin.castLE hm i)).comp_aestronglyMeasurable
        (piecewiseContOn_aesm δz))) ⟨Mh * Cδz, fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM₀ t ht) ((PiLp.norm_apply_le (δz t) (Fin.castLE hm i)).trans (hCδz t))
        (abs_nonneg _) hMh0⟩
  have hi2 : IntervalIntegrable (fun t ↦
      inner ℝ (h 0 t • (rowVec A (Fin.castLE hm i) + controlDerivX α φ (x t) C b i)) (δx t))
      volume 0 T :=
    intervalIntegrable_of_bounded_aesm ((hh0_aesm.smul
      ((aestronglyMeasurable_const (b := rowVec A (Fin.castLE hm i))).add
        (aesm_controlDerivX α hφ x₀ z C b i))).inner
      (continuous_trajectory 0 δz).aestronglyMeasurable)
      ⟨Mh * (‖rowVec A (Fin.castLE hm i)‖ + Mx) * Cδx, fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht; rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans
          (mul_le_mul ?_ (hCδx t ht) (norm_nonneg _) (by positivity))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hM₀ t ht) ((norm_add_le _ _).trans (add_le_add le_rfl (hMx t ht)))
          (norm_nonneg _) hMh0⟩
  have hi3 : IntervalIntegrable
      (fun t ↦ inner ℝ (h 0 t • controlDerivC α φ (x t) C b i) dC) volume 0 T :=
    intervalIntegrable_of_bounded_aesm ((hh0_aesm.mul hcC_cont.aestronglyMeasurable).congr
      (Eventually.of_forall fun t ↦ by simp [real_inner_smul_left, inner_controlDerivC]))
      ⟨Mh * MC, fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht
        rw [Real.norm_eq_abs, real_inner_smul_left, inner_controlDerivC, abs_mul]
        exact mul_le_mul (hM₀ t ht) (hMC t ht) (abs_nonneg _) hMh0⟩
  have hi4 : IntervalIntegrable
      (fun t ↦ inner ℝ (h 0 t • controlDerivB α φ (x t) C b i) db) volume 0 T :=
    intervalIntegrable_of_bounded_aesm ((hh0_aesm.mul hcB_cont.aestronglyMeasurable).congr
      (Eventually.of_forall fun t ↦ by
        simp [real_inner_smul_left, controlDerivB_def, EuclideanSpace.inner_single_left]))
      ⟨Mh * MB, fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht
        rw [Real.norm_eq_abs, real_inner_smul_left, controlDerivB_def,
          EuclideanSpace.inner_single_left, conj_trivial, abs_mul]
        exact mul_le_mul (hM₀ t ht) (hMB t ht) (abs_nonneg _) hMh0⟩
  have hg_split : gDeriv = fun t ↦ h 0 t * δz t (Fin.castLE hm i) -
      inner ℝ (h 0 t • (rowVec A (Fin.castLE hm i) + controlDerivX α φ (x t) C b i)) (δx t) -
      inner ℝ (h 0 t • controlDerivC α φ (x t) C b i) dC -
      inner ℝ (h 0 t • controlDerivB α φ (x t) C b i) db := by
    funext t; dsimp only [gDeriv]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hg_deriv_int : IntervalIntegrable gDeriv volume 0 T := by
    rw [hg_split]; exact ((hi1.sub hi2).sub hi3).sub hi4
  have hdom : HasDerivAt (fun r : ℝ ↦ ∫ t in (0 : ℝ)..T, g r t)
      (∫ t in (0 : ℝ)..T, gDeriv t) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]; simp_rw [zero_add]
    have hsl : (fun r : ℝ ↦ r⁻¹ • ((∫ t in (0 : ℝ)..T, g r t) - ∫ t in (0 : ℝ)..T, g 0 t))
        =ᶠ[𝓝[≠] 0] fun r : ℝ ↦ ∫ t in Set.Ioc 0 T, (g r t - g 0 t) / r := by
      filter_upwards [self_mem_nhdsWithin] with r _
      rw [← intervalIntegral.integral_sub (hg_int r) (hg_int 0), smul_eq_mul,
        ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT.le]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    rw [tendsto_congr' hsl, intervalIntegral.integral_of_le hT.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Mh * Kh) ?_ ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_
    · exact Eventually.of_forall fun r ↦ by
        simp_rw [div_eq_mul_inv]
        exact ((hg_int r).1.aestronglyMeasurable.sub
          (hg_int 0).1.aestronglyMeasurable).mul_const r⁻¹
    · filter_upwards [inter_mem
        (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))
        self_mem_nhdsWithin] with r ⟨hr1, _⟩
      rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun t ht ↦ ?_
      have ht_icc := Set.Ioc_subset_Icc_self ht
      have hdiff : (g r t - g 0 t) / r = (1 / 2 : ℝ) * (h r t + h 0 t) * ((h r t - h 0 t) / r) := by
        dsimp only [g]; ring
      rw [Real.norm_eq_abs, hdiff, abs_mul, abs_mul, abs_div, abs_div, abs_one,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 1 / 2 * |h r t + h 0 t| ≤ Mh :=
        calc 1 / 2 * |h r t + h 0 t| ≤ 1 / 2 * (|h r t| + |h 0 t|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
          _ ≤ 1 / 2 * (Mh + Mh) :=
              mul_le_mul_of_nonneg_left (add_le_add (hh_bdd r ⟨hr1.1.le, hr1.2.le⟩ t ht_icc)
                (hM₀ t ht_icc)) (by positivity)
          _ = Mh := by ring
      have h2 : |h r t - h 0 t| / |r| ≤ Kh := by
        simpa [h, x, δx] using
          div_le_of_le_mul₀ (abs_nonneg r) hKh0 (hh_lip r ⟨hr1.1.le, hr1.2.le⟩ t ht_icc)
      exact mul_le_mul h1 h2 (by positivity) hMh0
    · have hae := ae_ne_zero_of_hasIsolatedZerosOn hiso
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [hae] with t hx_ne ht_ioc
      have htend := hasDerivAt_iff_tendsto_slope_zero.mp
        (hg_hasDeriv t (Set.Ioc_subset_Icc_self ht_ioc) (hx_ne (Set.Ioc_subset_Icc_self ht_ioc)))
      simp_rw [zero_add, smul_eq_mul, inv_mul_eq_div] at htend; exact htend
  have hint_eq : (∫ t in (0 : ℝ)..T, gDeriv t) =
      ((∫ t in (0 : ℝ)..T,
          hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b * δz t (Fin.castLE hm i)) -
        (∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T,
          hSmoothCoord hm A α φ i (trajectory x₀ z τ) (z τ) C b •
            (rowVec A (Fin.castLE hm i) + controlDerivX α φ (trajectory x₀ z τ) C b i)) (δz t)) -
        inner ℝ (∫ t in (0 : ℝ)..T,
          hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
            controlDerivC α φ (trajectory x₀ z t) C b i) dC -
        inner ℝ (∫ t in (0 : ℝ)..T,
          hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b •
            controlDerivB α φ (trajectory x₀ z t) C b i) db) := by
    rw [hg_split, intervalIntegral.integral_sub ((hi1.sub hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
    have hv : (∫ t in (0 : ℝ)..T,
        inner ℝ (h 0 t • (rowVec A (Fin.castLE hm i) + controlDerivX α φ (x t) C b i)) (δx t)) =
        ∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T,
          h 0 τ • (rowVec A (Fin.castLE hm i) + controlDerivX α φ (x τ) C b i)) (δz t) := by
      refine volterra_fubini hT.le _
        (hh0_aesm.smul ((aestronglyMeasurable_const (b := rowVec A (Fin.castLE hm i))).add
          (aesm_controlDerivX α hφ x₀ z C b i)))
        ⟨Mh * (‖rowVec A (Fin.castLE hm i)‖ + Mx), by positivity, fun τ hτ ↦ ?_⟩ δz
      change ‖h 0 τ • (rowVec A (Fin.castLE hm i) + controlDerivX α φ (x τ) C b i)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hM₀ τ hτ) ((norm_add_le _ _).trans (add_le_add le_rfl (hMx τ hτ)))
        (norm_nonneg _) hMh0
    have hC_int :
        IntervalIntegrable (fun t ↦ h 0 t • controlDerivC α φ (x t) C b i) volume 0 T := by
      have hc : Continuous (fun t ↦ controlDerivC α φ (x t) C b i) := by
        refine (EuclideanSpace.equiv (Fin m × Fin n) ℝ).symm.continuous.comp
          (continuous_pi fun p ↦ ?_)
        change Continuous fun t ↦
          if p.1 = i then -α i * l1Norm (x t) * deriv φ (hyperplaneSurface C b (x t) i) * x t p.2
          else 0
        split_ifs
        · exact ((continuous_const.mul (continuous_l1Norm.comp (continuous_trajectory x₀ z))).mul
            ((hφ.continuous_deriv le_rfl).comp ((continuous_const.inner
              (continuous_trajectory x₀ z)).sub continuous_const))).mul
            ((PiLp.continuous_apply 2 _ p.2).comp (continuous_trajectory x₀ z))
        · exact continuous_const
      obtain ⟨MC', _, hMC'⟩ := norm_le_on_Icc_of_continuous T hc
      refine intervalIntegrable_of_bounded_aesm (hh0_aesm.smul hc.aestronglyMeasurable)
        ⟨Mh * MC', fun t ht ↦ by
          rw [Set.uIcc_of_le hT.le] at ht; rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hM₀ t ht) (hMC' t ht) (norm_nonneg _) hMh0⟩
    have hB_int :
        IntervalIntegrable (fun t ↦ h 0 t • controlDerivB α φ (x t) C b i) volume 0 T := by
      have hc : Continuous (fun t ↦ controlDerivB α φ (x t) C b i) := by
        refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
        have hcont : Continuous fun t ↦
            if j = i then α i * l1Norm (x t) * deriv φ (hyperplaneSurface C b (x t) i) else 0 := by
          split_ifs
          · exact (continuous_const.mul (continuous_l1Norm.comp (continuous_trajectory x₀ z))).mul
              ((hφ.continuous_deriv le_rfl).comp ((continuous_const.inner
                (continuous_trajectory x₀ z)).sub continuous_const))
          · exact continuous_const
        refine hcont.congr fun t ↦ ?_
        change (if j = i then _ else 0) =
          Pi.single (M := fun _ : Fin m ↦ ℝ) i
            (α i * l1Norm (x t) * deriv φ (hyperplaneSurface C b (x t) i)) j
        rw [Pi.single_apply]
      obtain ⟨MB', _, hMB'⟩ := norm_le_on_Icc_of_continuous T hc
      refine intervalIntegrable_of_bounded_aesm (hh0_aesm.smul hc.aestronglyMeasurable)
        ⟨Mh * MB', fun t ht ↦ by
          rw [Set.uIcc_of_le hT.le] at ht; rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hM₀ t ht) (hMB' t ht) (norm_nonneg _) hMh0⟩
    have hcC_eq : (∫ t in (0 : ℝ)..T, inner ℝ (h 0 t • controlDerivC α φ (x t) C b i) dC) =
        inner ℝ (∫ t in (0 : ℝ)..T, h 0 t • controlDerivC α φ (x t) C b i) dC :=
      calc (∫ t in (0 : ℝ)..T, inner ℝ (h 0 t • controlDerivC α φ (x t) C b i) dC)
          = ∫ t in (0 : ℝ)..T, (innerSL ℝ dC) (h 0 t • controlDerivC α φ (x t) C b i) :=
              intervalIntegral.integral_congr fun t _ ↦ real_inner_comm dC _
        _ = (innerSL ℝ dC) (∫ t in (0 : ℝ)..T, h 0 t • controlDerivC α φ (x t) C b i) :=
              (innerSL ℝ dC).intervalIntegral_comp_comm hC_int
        _ = inner ℝ (∫ t in (0 : ℝ)..T, h 0 t • controlDerivC α φ (x t) C b i) dC :=
              real_inner_comm (∫ t in (0 : ℝ)..T, h 0 t • controlDerivC α φ (x t) C b i) dC
    have hcB_eq : (∫ t in (0 : ℝ)..T, inner ℝ (h 0 t • controlDerivB α φ (x t) C b i) db) =
        inner ℝ (∫ t in (0 : ℝ)..T, h 0 t • controlDerivB α φ (x t) C b i) db :=
      calc (∫ t in (0 : ℝ)..T, inner ℝ (h 0 t • controlDerivB α φ (x t) C b i) db)
          = ∫ t in (0 : ℝ)..T, (innerSL ℝ db) (h 0 t • controlDerivB α φ (x t) C b i) :=
              intervalIntegral.integral_congr fun t _ ↦ real_inner_comm db _
        _ = (innerSL ℝ db) (∫ t in (0 : ℝ)..T, h 0 t • controlDerivB α φ (x t) C b i) :=
              (innerSL ℝ db).intervalIntegral_comp_comm hB_int
        _ = inner ℝ (∫ t in (0 : ℝ)..T, h 0 t • controlDerivB α φ (x t) C b i) db :=
              real_inner_comm (∫ t in (0 : ℝ)..T, h 0 t • controlDerivB α φ (x t) C b i) db
    rw [hcC_eq, hcB_eq, hv]; simp only [h, x, zero_smul, add_zero]
  rw [← hint_eq]; exact hdom.congr_of_eventuallyEq (Eventually.of_forall hg_eq)

end SmoothGradient

end Papers.arxiv_2204_11266
