module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "On differential
   inclusions arising from some discontinuous systems", arXiv:2204.11266v2,
   https://arxiv.org/abs/2204.11266. Copyright © 2022–2023 Alexander Fominyh, licensed under CC
   BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_11266.Basic
public import Papers.arxiv_2204_11266.VariationalReduction
public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.ODE.PiecewiseSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.FilippovSignum
import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-Sphere Maximizers and Support-Function Derivatives (Section 5 Base)

Foundational Section 5 lemmas for Alexander Fominyh, *"On differential inclusions arising from
some discontinuous systems"* (`arXiv:2204.11266v2`, `sl_m.tex`) under standard Lean axioms.

## Main declarations

* **Analytic and integration-by-parts helpers**: `piecewiseContOn_aestronglyMeasurable`,
  `mkIndicatorPiecewise`, `integral_inner_trajectory_zero_eq`, `contDiff_s_coord`,
  `continuous_grad_s`, `hasDerivAt_s_coord_line`.
* **Unit-sphere maximizer and support-function gradient**: `psiStar`, `psiStar_def`,
  `abs_psiStar_eq_one`, `ellCoord_psiStar_eq_hCoord`, `eq_psiStar_of_ellCoord_eq_hCoord`,
  `existsUnique_ellCoord_eq_hCoord`, `hCoord_mul_psiStar_eq`, `supportGradX`, `supportGradX_def`,
  `supportGradX_lt`, `supportGradX_ge`, `hasGradientAt_supportFun1D_filippovCoord`,
  `hasDerivAt_half_hCoord_sq_comp_of_eq_zero`, `hasDerivAt_half_hCoord_sq_comp_of_pos`,
  `hasDerivAt_half_hCoord_sq_comp`.

## Source correspondence

* Section 5 (`arXiv:2204.11266v2`): unique unit-sphere maximizer $\psi_i^*(x, z)$ (`psiStar`,
  `existsUnique_ellCoord_eq_hCoord`), spatial gradient of the support function (`supportGradX`,
  `hasGradientAt_supportFun1D_filippovCoord`), and directional derivative of
  $\frac{1}{2} h_i^2(x(t), z(t))$ along linear perturbations (`hasDerivAt_half_hCoord_sq_comp`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

/-! ### Measure-Theoretic and Calculus Helpers -/

section Helpers

lemma piecewiseContOn_aestronglyMeasurable {n : ℕ} {T : ℝ} (z : PiecewiseContOn n T) :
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

private lemma intervalIntegrable_of_bound_all {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  obtain ⟨C, hC⟩ := hf_bdd
  exact ⟨IntegrableOn.of_bound measure_Ioc_lt_top hf_meas.restrict C
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t _ ↦ hC t)),
    IntegrableOn.of_bound measure_Ioc_lt_top hf_meas.restrict C
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t _ ↦ hC t))⟩

lemma intervalIntegrable_of_bound_Icc {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} (hT : 0 ≤ T) (f : ℝ → F) (hf_meas : AEStronglyMeasurable f volume)
    (B : ℝ) (hf_bdd : ∀ τ ∈ Set.Icc 0 T, ‖f τ‖ ≤ B) : IntervalIntegrable f volume 0 T :=
  ⟨IntegrableOn.of_bound measure_Ioc_lt_top hf_meas.restrict B
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun τ hτ ↦ hf_bdd τ (Set.Ioc_subset_Icc_self hτ))),
    IntegrableOn.of_bound measure_Ioc_lt_top hf_meas.restrict B
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun τ hτ ↦ False.elim (by linarith [hτ.1, hτ.2, hT])))⟩

private lemma piecewiseContOn_intervalIntegrable_all {n : ℕ} {T : ℝ}
    (z : PiecewiseContOn n T) (a b : ℝ) : IntervalIntegrable z volume a b :=
  intervalIntegrable_of_bound_all z (piecewiseContOn_aestronglyMeasurable z) z.exists_norm_le a b

lemma intervalIntegral_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hsum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b :=
      (IntervalIntegrable.sum s fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)).congr
        fun t _ ↦ Finset.sum_apply t s f
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum,
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

lemma continuous_finset_sum' {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

lemma continuousOn_finset_sum' {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (u : Set α) (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

lemma continuous_bdd_on_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (T : ℝ) : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hf.continuousOn).isBounded.exists_norm_le
  exact ⟨C, fun t ht ↦ hC _ ⟨t, ht, rfl⟩⟩

lemma norm_comp_bdd_on_Icc {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → E) (hG : Continuous G)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {z : ℝ → EuclideanSpace ℝ (Fin n)} (hz : ∃ Cz : ℝ, ∀ t, ‖z t‖ ≤ Cz) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ‖G (x t, z t)‖ ≤ M := by
  obtain ⟨Cx, hCx⟩ := continuous_bdd_on_Icc hx T
  obtain ⟨Cz, hCz⟩ := hz
  let R : ℝ := max (max Cx 0) (max Cz 0)
  obtain ⟨Cg, hCg⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) R).image
      hG).isBounded.exists_norm_le
  refine ⟨max Cg 0, le_max_right Cg 0, fun t ht ↦ ?_⟩
  have hmem : (x t, z t) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]
    exact max_le ((hCx t ht).trans ((le_max_left Cx 0).trans (le_max_left _ _)))
      ((hCz t).trans ((le_max_left Cz 0).trans (le_max_right _ _)))
  exact (hCg _ ⟨_, hmem, rfl⟩).trans (le_max_left Cg 0)

lemma l2Inner_eq {n : ℕ} {T : ℝ} (f g : PiecewiseContOn n T) :
    f.l2Inner g = ∫ t in (0 : ℝ)..T, inner ℝ (f t) (g t) := rfl

lemma l2Inner_add_left {n : ℕ} {T : ℝ} (f₁ f₂ g : PiecewiseContOn n T) :
    (f₁ + f₂).l2Inner g = f₁.l2Inner g + f₂.l2Inner g := by
  simp only [l2Inner_eq, PiecewiseContOn.add_apply, inner_add_left]
  exact intervalIntegral.integral_add
    (f₁.intervalIntegrable_inner g) (f₂.intervalIntegrable_inner g)

lemma l2Inner_sub_left {n : ℕ} {T : ℝ} (f₁ f₂ g : PiecewiseContOn n T) :
    (f₁ - f₂).l2Inner g = f₁.l2Inner g - f₂.l2Inner g := by
  simp only [l2Inner_eq, PiecewiseContOn.sub_apply, inner_sub_left]
  exact intervalIntegral.integral_sub
    (f₁.intervalIntegrable_inner g) (f₂.intervalIntegrable_inner g)

lemma l2Inner_ofContinuousOn_finset_sum {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → EuclideanSpace ℝ (Fin n))
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc 0 T))
    (hsum : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Icc 0 T))
    (v : PiecewiseContOn n T) :
    (PiecewiseContOn.ofContinuousOn (fun t ↦ ∑ i ∈ s, f i t) hsum).l2Inner v =
      ∑ i ∈ s, ∫ t in (0 : ℝ)..T, inner ℝ (f i t) (v t) := by
  rw [l2Inner_eq]
  have hint : ∀ i ∈ s, IntervalIntegrable (fun t ↦ inner ℝ (f i t) (v t)) volume 0 T := fun i hi ↦
    (PiecewiseContOn.ofContinuousOn (f i) (hf i hi)).intervalIntegrable_inner v |>.congr
      fun t ht ↦ by
        rw [uIoc_of_le hT] at ht
        rw [PiecewiseContOn.ofContinuousOn_apply (f i) (hf i hi) (Set.Ioc_subset_Icc_self ht)]
  rw [← intervalIntegral_finset_sum s _ 0 T hint]
  refine intervalIntegral.integral_congr_ae (uIoc_of_le hT ▸ Eventually.of_forall fun t ht ↦ ?_)
  rw [PiecewiseContOn.ofContinuousOn_apply (fun t ↦ ∑ i ∈ s, f i t) hsum
    (Set.Ioc_subset_Icc_self ht), sum_inner]

/-- Extend a continuous composition $t \mapsto G(x(t), z(t))$ by zero outside $[0, T]$ as a
`PiecewiseContOn` function. -/
noncomputable def mkIndicatorPiecewise {n : ℕ} {T : ℝ}
    (G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hG : Continuous G) (x : ℝ → EuclideanSpace ℝ (Fin n)) (hx : Continuous x)
    (z : PiecewiseContOn n T) : PiecewiseContOn n T where
  toFun := Set.indicator (Set.Icc 0 T) (fun t ↦ G (x t, z t))
  eq_zero_of_notMem := fun _ ht ↦ Set.indicator_of_notMem ht _
  isBounded_image := by
    obtain ⟨M, _, hM⟩ := norm_comp_bdd_on_Icc G hG hx z.exists_norm_le T
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩; rw [Set.indicator_of_mem ht]; exact hM t ht
  exists_finset_continuousOn := by
    obtain ⟨D, hD⟩ := z.exists_finset_continuousOn
    exact ⟨D, (hG.continuousOn.comp ((hx.continuousOn.mono Set.sdiff_subset).prodMk hD)
      (fun _ _ ↦ Set.mem_univ _)).congr fun _ ht ↦ Set.indicator_of_mem ht.1 _⟩
  continuousWithinAt_right := fun t ht ↦
    (hG.continuousAt.comp_continuousWithinAt
      (hx.continuousAt.continuousWithinAt.prodMk (z.continuousWithinAt_right t ht))).congr
      (fun _ hτ ↦ Set.indicator_of_mem
        ((Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht.1)) hτ) _)
      (Set.indicator_of_mem (s := Set.Icc 0 T) ⟨ht.1, ht.2.le⟩ _)
  continuousWithinAt_left := by
    rcases le_or_gt T 0 with hT | hT
    · simp [ContinuousWithinAt, Set.Ioc_eq_empty (not_lt.mpr hT)]
    · exact (hG.continuousAt.comp_continuousWithinAt
        (hx.continuousAt.continuousWithinAt.prodMk z.continuousWithinAt_left)).congr
        (fun _ hτ ↦ Set.indicator_of_mem (Set.Ioc_subset_Icc_self hτ) _)
        (Set.indicator_of_mem (Set.right_mem_Icc.mpr hT.le) _)

lemma mkIndicatorPiecewise_apply {n : ℕ} {T : ℝ}
    (G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hG : Continuous G) (x : ℝ → EuclideanSpace ℝ (Fin n)) (hx : Continuous x)
    (z : PiecewiseContOn n T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    mkIndicatorPiecewise G hG x hx z t = G (x t, z t) :=
  Set.indicator_of_mem ht (fun τ ↦ G (x τ, z τ))

lemma continuousOn_tail_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {w : ℝ → E} (hw_meas : AEStronglyMeasurable w volume)
    (hw_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ‖w t‖ ≤ C) :
    ContinuousOn (fun t ↦ ∫ τ in t..T, w τ) (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Set.Icc_eq_empty (not_le_of_gt hT)]; exact continuousOn_empty _
  · let w₀ : ℝ → E := Set.indicator (Set.Icc 0 T) w
    obtain ⟨C, hC⟩ := hw_bdd
    have hw₀_int : ∀ a b : ℝ, IntervalIntegrable w₀ volume a b := by
      refine intervalIntegrable_of_bound_all w₀ (hw_meas.indicator measurableSet_Icc)
        ⟨max C 0, fun t ↦ ?_⟩
      dsimp only [w₀]; by_cases ht : t ∈ Set.Icc 0 T
      · rw [Set.indicator_of_mem ht]; exact (hC t ht).trans (le_max_left C 0)
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact le_max_right C 0
    have hcont : Continuous (fun t : ℝ ↦ ∫ τ in t..T, w₀ τ) := by
      have hsymm : (fun t : ℝ ↦ ∫ τ in t..T, w₀ τ) = fun t : ℝ ↦ - ∫ τ in T..t, w₀ τ := by
        ext t; exact intervalIntegral.integral_symm (μ := volume) (f := w₀) T t
      rw [hsymm]; exact (intervalIntegral.continuous_primitive hw₀_int T).neg
    refine hcont.continuousOn.congr fun t ht ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.2] at hτ
    exact (Set.indicator_of_mem (s := Set.Icc 0 T) ⟨ht.1.trans hτ.1, hτ.2⟩ w).symm

lemma trajectory_add_smul {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z v : PiecewiseContOn n T) (α τ : ℝ) :
    trajectory x₀ (z + α • v) τ = trajectory x₀ z τ + α • trajectory 0 v τ := by
  rw [trajectory_def, trajectory_def, trajectory_def, zero_add]
  have h1 : (∫ σ in (0 : ℝ)..τ, (z + α • v) σ) = ∫ σ in (0 : ℝ)..τ, (z σ + (α • v) σ) :=
    intervalIntegral.integral_congr fun σ _ ↦ PiecewiseContOn.add_apply z (α • v) σ
  have h2 : (∫ σ in (0 : ℝ)..τ, (z σ + (α • v) σ)) =
      (∫ σ in (0 : ℝ)..τ, z σ) + α • ∫ σ in (0 : ℝ)..τ, v σ := by
    rw [intervalIntegral.integral_add (piecewiseContOn_intervalIntegrable_all z 0 τ)
      (piecewiseContOn_intervalIntegrable_all (α • v) 0 τ)]
    congr 1
    rw [intervalIntegral.integral_congr (fun σ _ ↦ PiecewiseContOn.smul_apply α v σ),
      intervalIntegral.integral_smul]
  change x₀ + ∫ σ in (0 : ℝ)..τ, (z + α • v) σ =
    (x₀ + ∫ σ in (0 : ℝ)..τ, z σ) + α • ∫ σ in (0 : ℝ)..τ, v σ
  rw [h1, h2]; abel

lemma integral_inner_trajectory_zero_eq {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (v : PiecewiseContOn n T) {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hw_meas : AEStronglyMeasurable w volume)
    (hw_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ‖w t‖ ≤ C)
    {F : Finset ℝ} (hw_cont : ∀ t ∈ Set.Ioo 0 T \ (F : Set ℝ), ContinuousAt w t) :
    ∫ t in (0 : ℝ)..T, inner ℝ (w t) (trajectory 0 v t) =
      ∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T, w τ) (v t) := by
  let w₀ : ℝ → EuclideanSpace ℝ (Fin n) := Set.indicator (Set.Icc 0 T) w
  obtain ⟨C, hC⟩ := hw_bdd
  have hw₀_meas : AEStronglyMeasurable w₀ volume := hw_meas.indicator measurableSet_Icc
  have hw₀_bdd : ∀ t : ℝ, ‖w₀ t‖ ≤ max C 0 := fun t ↦ by
    dsimp only [w₀]; by_cases ht : t ∈ Set.Icc 0 T
    · rw [Set.indicator_of_mem ht]; exact (hC t ht).trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact le_max_right C 0
  have hw₀_int : ∀ a b : ℝ, IntervalIntegrable w₀ volume a b :=
    intervalIntegrable_of_bound_all w₀ hw₀_meas ⟨max C 0, hw₀_bdd⟩
  let p : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ - ∫ τ in t..T, w₀ τ
  have hp_symm : ∀ t : ℝ, p t = ∫ τ in T..t, w₀ τ := fun t ↦ by
    dsimp [p]; rw [intervalIntegral.integral_symm (μ := volume) (f := w₀) T t, neg_neg]
  have hp_cont : ContinuousOn p (Set.Icc 0 T) :=
    (intervalIntegral.continuous_primitive hw₀_int T).continuousOn.congr fun t _ ↦ hp_symm t
  obtain ⟨Dv, hDv⟩ := v.exists_finset_continuousOn
  have hdp : ∀ t ∈ Set.Ioo 0 T \ ((F ∪ Dv : Finset ℝ) : Set ℝ), HasDerivAt p (w₀ t) t := by
    intro t ht
    have hF_not : t ∉ (F : Set ℝ) := fun h ↦
      ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left Dv h))
    have hcont_w₀ : ContinuousAt w₀ t :=
      (hw_cont t ⟨ht.1, hF_not⟩).congr_of_eventuallyEq
        (Eventually.mono (Icc_mem_nhds ht.1.1 ht.1.2) fun _ hτ ↦ Set.indicator_of_mem hτ w)
    exact (intervalIntegral.integral_hasDerivAt_right (hw₀_int T t)
      hw₀_meas.stronglyMeasurableAtFilter hcont_w₀).congr_of_eventuallyEq
      (Eventually.of_forall hp_symm)
  have hdy : ∀ t ∈ Set.Ioo 0 T \ ((F ∪ Dv : Finset ℝ) : Set ℝ),
      HasDerivAt (trajectory 0 v) (v t) t := by
    intro t ht
    have ht_Dv : t ∉ (Dv : Set ℝ) := fun h ↦
      ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F h))
    have hcont_v : ContinuousAt v t := by
      have hopen : IsOpen (Set.Ioo 0 T \ (Dv : Set ℝ)) := isOpen_Ioo.sdiff Dv.finite_toSet.isClosed
      have hsub : Set.Ioo 0 T \ (Dv : Set ℝ) ⊆ Set.Icc 0 T \ (Dv : Set ℝ) :=
        fun τ hτ ↦ ⟨Set.Ioo_subset_Icc_self hτ.1, hτ.2⟩
      exact (hDv t (hsub ⟨ht.1, ht_Dv⟩)).continuousAt
        (Filter.mem_of_superset (hopen.mem_nhds ⟨ht.1, ht_Dv⟩) hsub)
    exact (intervalIntegral.integral_hasDerivAt_right
      (piecewiseContOn_intervalIntegrable_all v 0 t)
      (piecewiseContOn_aestronglyMeasurable v).stronglyMeasurableAtFilter
      hcont_v).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by rw [trajectory_def, zero_add])
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset hT
    (continuousOn_trajectory 0 v) hp_cont (piecewiseContOn_intervalIntegrable_all v 0 T)
    (hw₀_int 0 T) hdy hdp
  have hpT : p T = 0 := by simp [p]
  rw [hpT, trajectory_zero, inner_zero_left, inner_zero_right, sub_zero] at hibp
  obtain ⟨Cp, hCp⟩ := (isCompact_Icc.image_of_continuousOn hp_cont).isBounded.exists_norm_le
  obtain ⟨Cv, hCv⟩ := v.exists_norm_le
  obtain ⟨Cy, hCy⟩ := continuous_bdd_on_Icc (continuous_trajectory 0 v) T
  have hint1 : IntervalIntegrable (fun t ↦ inner ℝ (p t) (v t)) volume 0 T :=
    intervalIntegrable_of_bound_Icc hT _
      (continuous_inner.comp_aestronglyMeasurable₂
        ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
          (hp_cont.aestronglyMeasurable measurableSet_Icc))
        (piecewiseContOn_aestronglyMeasurable v))
      (max Cp 0 * max Cv 0) (fun t ht ↦ by
        rw [Set.indicator_of_mem ht]
        exact (norm_inner_le_norm (p t) (v t)).trans (mul_le_mul
          ((hCp _ ⟨t, ht, rfl⟩).trans (le_max_left Cp 0))
          ((hCv t).trans (le_max_left Cv 0)) (norm_nonneg _) (le_max_right Cp 0))) |>.congr
      fun t ht ↦ by rw [uIoc_of_le hT] at ht; rw [Set.indicator_of_mem (Set.Ioc_subset_Icc_self ht)]
  have hint2 : IntervalIntegrable (fun t ↦ inner ℝ (w₀ t) (trajectory 0 v t)) volume 0 T :=
    intervalIntegrable_of_bound_Icc hT _
      (continuous_inner.comp_aestronglyMeasurable₂ hw₀_meas
        (continuous_trajectory 0 v).aestronglyMeasurable)
      (max C 0 * max Cy 0) (fun t ht ↦
        (norm_inner_le_norm (w₀ t) (trajectory 0 v t)).trans
          (mul_le_mul (hw₀_bdd t) ((hCy t ht).trans (le_max_left Cy 0))
            (norm_nonneg _) (le_max_right C 0)))
  rw [intervalIntegral.integral_add hint1 hint2] at hibp
  have hneg : ∫ t in (0 : ℝ)..T, inner ℝ (-p t) (v t) =
      - ∫ t in (0 : ℝ)..T, inner ℝ (p t) (v t) := by
    simp_rw [inner_neg_left, intervalIntegral.integral_neg]
  have hlhs : ∫ t in (0 : ℝ)..T, inner ℝ (w₀ t) (trajectory 0 v t) =
      ∫ t in (0 : ℝ)..T, inner ℝ (w t) (trajectory 0 v t) :=
    intervalIntegral.integral_congr_ae (uIoc_of_le hT ▸ Eventually.of_forall fun t ht ↦ by
      dsimp only [w₀]; rw [Set.indicator_of_mem (Set.Ioc_subset_Icc_self ht)])
  have hrhs : ∫ t in (0 : ℝ)..T, inner ℝ (-p t) (v t) =
      ∫ t in (0 : ℝ)..T, inner ℝ (∫ τ in t..T, w τ) (v t) := by
    refine intervalIntegral.integral_congr_ae (uIoc_of_le hT ▸ Eventually.of_forall fun t ht ↦ ?_)
    have ht_icc := Set.Ioc_subset_Icc_self ht
    have hint_eq : -p t = ∫ τ in t..T, w τ := by
      dsimp [p]; rw [neg_neg]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht_icc.2] at hτ
      exact Set.indicator_of_mem (s := Set.Icc 0 T) ⟨ht_icc.1.trans hτ.1, hτ.2⟩ w
    rw [hint_eq]
  linarith

lemma contDiff_s_coord {n m l : ℕ}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (i : Fin m) :
    ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
      (s q.1 q.2 i : ℝ)) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp hs

private lemma gradient_s_coord_eq {n m l : ℕ}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin l)) :
    gradient (fun y ↦ (s y c i : ℝ)) x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
          (s q.1 q.2 i : ℝ)) (x, c)).comp (ContinuousLinearMap.inl ℝ
            (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l)))) ∧
    gradient (fun c' ↦ (s x c' i : ℝ)) c =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))).symm
        ((fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
          (s q.1 q.2 i : ℝ)) (x, c)).comp (ContinuousLinearMap.inr ℝ
            (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l)))) := by
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → ℝ := fun q ↦ (s q.1 q.2 i : ℝ)
  have hd : HasFDerivAt f (fderiv ℝ f (x, c)) (x, c) :=
    ((contDiff_s_coord hs i).differentiable (by norm_num) (x, c)).hasFDerivAt
  refine ⟨?_, ?_⟩
  · have hx_pair : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, c))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const c x)
    have hd1 : HasFDerivAt f (fderiv ℝ f (x, c)) ((fun y : EuclideanSpace ℝ (Fin n) ↦ (y, c)) x) :=
      hd
    have hx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y, c))
        ((fderiv ℝ f (x, c)).comp (ContinuousLinearMap.inl ℝ
          (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l)))) x := by
      refine (hd1.comp x hx_pair).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp
    rw [gradient, hx.fderiv]
  · have hc_pair : HasFDerivAt (fun c' : EuclideanSpace ℝ (Fin l) ↦ (x, c'))
        ((0 : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l)))) c :=
      (hasFDerivAt_const x c).prodMk (hasFDerivAt_id c)
    have hd2 : HasFDerivAt f (fderiv ℝ f (x, c))
        ((fun c' : EuclideanSpace ℝ (Fin l) ↦ (x, c')) c) := hd
    have hc : HasFDerivAt (fun c' : EuclideanSpace ℝ (Fin l) ↦ f (x, c'))
        ((fderiv ℝ f (x, c)).comp (ContinuousLinearMap.inr ℝ
          (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l)))) c := by
      refine (hd2.comp c hc_pair).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp
    rw [gradient, hc.fderiv]

lemma continuous_grad_s {n m l : ℕ}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (i : Fin m) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
      gradient (fun y ↦ s y q.2 i) q.1) ∧
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
      gradient (fun c' ↦ s q.1 c' i) q.2) := by
  have hfd := (contDiff_s_coord hs i).continuous_fderiv (by norm_num)
  refine ⟨?_, ?_⟩
  · have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
        gradient (fun y ↦ s y q.2 i) q.1) =
        fun q ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          ((fderiv ℝ (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
            (s r.1 r.2 i : ℝ)) q).comp (ContinuousLinearMap.inl ℝ
              (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l)))) := by
      funext q; exact (gradient_s_coord_eq hs i q.1 q.2).1
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)) ℝ).continuous₂.comp₂
        hfd continuous_const)
  · have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
        gradient (fun c' ↦ s q.1 c' i) q.2) =
        fun q ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))).symm
          ((fderiv ℝ (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
            (s r.1 r.2 i : ℝ)) q).comp (ContinuousLinearMap.inr ℝ
              (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l)))) := by
      funext q; exact (gradient_s_coord_eq hs i q.1 q.2).2
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin l))
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)) ℝ).continuous₂.comp₂
        hfd continuous_const)

lemma hasDerivAt_s_coord_line {n m l : ℕ}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (i : Fin m)
    (x dx : EuclideanSpace ℝ (Fin n)) (c dc : EuclideanSpace ℝ (Fin l)) (α : ℝ) :
    HasDerivAt (fun α' : ℝ ↦ s (x + α' • dx) (c + α' • dc) i)
      (inner ℝ (gradient (fun y ↦ s y (c + α • dc) i) (x + α • dx)) dx +
        inner ℝ (gradient (fun c' ↦ s (x + α • dx) c' i) (c + α • dc)) dc) α := by
  have hx_line : HasDerivAt (fun α' : ℝ ↦ x + α' • dx) dx α := by
    simpa using ((hasDerivAt_id α).smul_const dx).const_add x
  have hc_line : HasDerivAt (fun α' : ℝ ↦ c + α' • dc) dc α := by
    simpa using ((hasDerivAt_id α).smul_const dc).const_add c
  have hpair : HasDerivAt (fun α' : ℝ ↦ (x + α' • dx, c + α' • dc)) (dx, dc) α :=
    hx_line.prodMk hc_line
  have hcomp := ((contDiff_s_coord hs i).differentiable (by norm_num)
    (x + α • dx, c + α • dc)).hasFDerivAt.comp_hasDerivAt α hpair
  refine hcomp.congr_deriv ?_
  have hsplit : (dx, dc) =
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l)) dx +
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l)) dc := by
    ext <;> simp
  rw [hsplit, map_add, (gradient_s_coord_eq hs i (x + α • dx) (c + α • dc)).1,
    (gradient_s_coord_eq hs i (x + α • dx) (c + α • dc)).2,
    InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

end Helpers

/-! ### Optimal Unit-Sphere Element $\psi_i^*(x, z)$ and Support-Function Gradients -/

section PsiStarAndSupportGrad

/-- Unit-sphere maximizer $\psi_i^*(x, z) \in S_1$ achieving
$\ell_i(\psi_i^*(x, z), x, z) = h_i(x, z)$ when $h_i(x, z) > 0$, and defaulting to $\psi_0 \in S_1$
when $h_i(x, z) = 0$. -/
noncomputable def psiStar {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (ψ₀ : ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < hCoord hm A aBar i x z then
    if 0 < z i - inner ℝ (rowVec A i) x then 1 else -1
  else ψ₀

/-- Definitional unfolding of `psiStar`. -/
theorem psiStar_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (ψ₀ : ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    psiStar hm A aBar ψ₀ i x z =
      if 0 < hCoord hm A aBar i x z then
        if 0 < z i - inner ℝ (rowVec A i) x then 1 else -1
      else ψ₀ := rfl

/-- When $|\psi_0| = 1$, `psiStar` lies on the unit sphere $S_1$ ($|\psi_i^*(x, z)| = 1$). -/
theorem abs_psiStar_eq_one {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) {ψ₀ : ℝ} (hψ₀ : |ψ₀| = 1) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) : |psiStar hm A aBar ψ₀ i x z| = 1 := by
  rw [psiStar_def]; split_ifs <;> simp [hψ₀]

theorem abs_psiStar_le {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (ψ₀ : ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    |psiStar hm A aBar ψ₀ i x z| ≤ max 1 |ψ₀| := by
  rw [psiStar_def]; split_ifs
  · rw [abs_one]; exact le_max_left 1 |ψ₀|
  · rw [abs_neg, abs_one]; exact le_max_left 1 |ψ₀|
  · exact le_max_right 1 |ψ₀|

lemma hCoord_pos_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    0 < hCoord hm A aBar i x z ↔
      filippovRadius hm aBar i x < |z i - inner ℝ (rowVec A i) x| := by
  have hr := filippovRadius_nonneg hm haBar i x
  rw [hCoord_def, lt_max_iff]
  exact ⟨by rintro (h | h) <;> linarith, fun h ↦ Or.inr (sub_pos.mpr h)⟩

/-- Attainment of $h_i(x, z)$ by $\psi_i^*(x, z)$ whenever $h_i(x, z) > 0$ and
$\overline{a}_k \ge 0$. -/
theorem ellCoord_psiStar_eq_hCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (ψ₀ : ℝ) (i : Fin n)
    {x z : EuclideanSpace ℝ (Fin n)} (hi : 0 < hCoord hm A aBar i x z) :
    ellCoord hm A aBar i (psiStar hm A aBar ψ₀ i x z) x z = hCoord hm A aBar i x z := by
  have hlt := (hCoord_pos_iff hm A haBar i x z).mp hi
  have hne : z i - inner ℝ (rowVec A i) x ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hlt; linarith [filippovRadius_nonneg hm haBar i x]
  by_cases hu : 0 < z i - inner ℝ (rowVec A i) x
  · have hpsi : psiStar hm A aBar ψ₀ i x z = 1 := by
      rw [psiStar_def, ite_eq_left hi, ite_eq_left hu]
    rw [hpsi, ellCoord_def, hCoord_def, max_eq_right (sub_nonneg.mpr hlt.le), abs_one, mul_one,
      mul_one, one_mul, abs_of_pos hu]; ring
  · have hpsi : psiStar hm A aBar ψ₀ i x z = -1 := by
      rw [psiStar_def, ite_eq_left hi, ite_eq_right hu]
    rw [hpsi, ellCoord_def, hCoord_def, max_eq_right (sub_nonneg.mpr hlt.le), abs_neg, abs_one,
      mul_one, abs_of_neg (lt_of_le_of_ne (not_lt.mp hu) hne)]; ring

/-- Uniqueness of the unit-sphere maximizer achieving $\ell_i(\psi, x, z) = h_i(x, z)$ when
$h_i(x, z) > 0$ and $\overline{a}_k \ge 0$. -/
theorem eq_psiStar_of_ellCoord_eq_hCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (ψ₀ : ℝ) (i : Fin n)
    {x z : EuclideanSpace ℝ (Fin n)} (hi : 0 < hCoord hm A aBar i x z)
    {ψ : ℝ} (hψ : |ψ| = 1) (hell : ellCoord hm A aBar i ψ x z = hCoord hm A aBar i x z) :
    ψ = psiStar hm A aBar ψ₀ i x z := by
  have hlt := (hCoord_pos_iff hm A haBar i x z).mp hi
  have hne : z i - inner ℝ (rowVec A i) x ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hlt; linarith [filippovRadius_nonneg hm haBar i x]
  rw [ellCoord_def, hCoord_def, hψ, mul_one, max_eq_right (sub_nonneg.mpr hlt.le)] at hell
  have hprod : (z i - inner ℝ (rowVec A i) x) * ψ = |z i - inner ℝ (rowVec A i) x| := by linarith
  by_cases hu : 0 < z i - inner ℝ (rowVec A i) x
  · rw [psiStar_def, ite_eq_left hi, ite_eq_left hu]
    rw [abs_of_pos hu] at hprod; exact mul_left_cancel₀ hu.ne' (hprod.trans (mul_one _).symm)
  · rw [psiStar_def, ite_eq_left hi, ite_eq_right hu]
    rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hu) hne)] at hprod
    have hneg_u : 0 < -(z i - inner ℝ (rowVec A i) x) :=
      neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hu) hne)
    have hprod' : (-(z i - inner ℝ (rowVec A i) x)) * (-ψ) =
        -(z i - inner ℝ (rowVec A i) x) := by linarith
    have hneg_psi : -ψ = 1 := mul_left_cancel₀ hneg_u.ne' (hprod'.trans (mul_one _).symm)
    linarith

/-- Existence and uniqueness of $\psi \in S_1$ ($|\psi| = 1$) achieving
$\ell_i(\psi, x, z) = h_i(x, z)$ when $h_i(x, z) > 0$ and $\overline{a}_k \ge 0$. -/
theorem existsUnique_ellCoord_eq_hCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n)
    {x z : EuclideanSpace ℝ (Fin n)} (hi : 0 < hCoord hm A aBar i x z) :
    ∃! ψ : ℝ, |ψ| = 1 ∧ ellCoord hm A aBar i ψ x z = hCoord hm A aBar i x z :=
  ⟨psiStar hm A aBar 1 i x z,
    ⟨abs_psiStar_eq_one hm A aBar (by norm_num) i x z,
      ellCoord_psiStar_eq_hCoord hm A haBar 1 i hi⟩,
    fun _ ⟨hψ, hell⟩ ↦ eq_psiStar_of_ellCoord_eq_hCoord hm A haBar 1 i hi hψ hell⟩

/-- Continuous piecewise-linear representation of $h_i(x, z) \psi_i^*(x, z)$ when
$\overline{a}_k \ge 0$. -/
theorem hCoord_mul_psiStar_eq {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (ψ₀ : ℝ) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    hCoord hm A aBar i x z * psiStar hm A aBar ψ₀ i x z =
      max 0 ((z i - inner ℝ (rowVec A i) x) - filippovRadius hm aBar i x) -
        max 0 (-(z i - inner ℝ (rowVec A i) x) - filippovRadius hm aBar i x) := by
  let u : ℝ := z i - inner ℝ (rowVec A i) x
  let r : ℝ := filippovRadius hm aBar i x
  have hr := filippovRadius_nonneg hm haBar i x
  by_cases hi : 0 < hCoord hm A aBar i x z
  · have hlt := (hCoord_pos_iff hm A haBar i x z).mp hi
    have hne : u ≠ 0 := fun h0 ↦ by dsimp [u] at h0; rw [h0, abs_zero] at hlt; linarith
    by_cases hu : 0 < u
    · have hpsi : psiStar hm A aBar ψ₀ i x z = 1 := by
        rw [psiStar_def, ite_eq_left hi, ite_eq_left hu]
      rw [abs_of_pos hu] at hlt
      have hm1 : max 0 (u - r) = u - r := max_eq_right (by linarith)
      have hm2 : max 0 (-u - r) = 0 := max_eq_left (by linarith)
      rw [hpsi, mul_one, hCoord_def]
      change max 0 (|u| - r) = max 0 (u - r) - max 0 (-u - r)
      rw [abs_of_pos hu, hm1, hm2, sub_zero]
    · have hpsi : psiStar hm A aBar ψ₀ i x z = -1 := by
        rw [psiStar_def, ite_eq_left hi, ite_eq_right hu]
      have hneg : u < 0 := lt_of_le_of_ne (not_lt.mp hu) hne
      rw [abs_of_neg hneg] at hlt
      have hm1 : max 0 (u - r) = 0 := max_eq_left (by linarith)
      have hm2 : max 0 (-u - r) = -u - r := max_eq_right (by linarith)
      rw [hpsi, hCoord_def]
      change max 0 (|u| - r) * -1 = max 0 (u - r) - max 0 (-u - r)
      rw [abs_of_neg hneg, hm1, hm2]; ring
  · have hle : |u| ≤ r := by
      by_contra hgt; push Not at hgt; exact hi ((hCoord_pos_iff hm A haBar i x z).mpr hgt)
    have h0 : hCoord hm A aBar i x z = 0 :=
      le_antisymm (not_lt.mp hi) (hCoord_nonneg hm A aBar i x z)
    rw [h0, zero_mul]
    have habs := abs_le.mp hle
    rw [max_eq_left (by linarith [habs.2]), max_eq_left (by linarith [habs.1]), sub_self]

lemma continuous_uCoord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      q.2 i - inner ℝ (rowVec A i) q.1) := by
  let E := EuclideanSpace ℝ (Fin n)
  have h1 : Continuous (fun q : E × E ↦ q.2 i) :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp
      (continuous_snd : Continuous (Prod.snd : E × E → E))
  have h2 : Continuous (fun q : E × E ↦ inner ℝ (rowVec A i) q.1) :=
    (continuous_const : Continuous (fun _ : E × E ↦ rowVec A i)).inner
      (continuous_fst : Continuous (Prod.fst : E × E → E))
  exact h1.sub h2

lemma continuous_hCoord_mul_psiStar {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (i : Fin n) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hCoord hm A aBar i q.1 q.2 * psiStar hm A aBar ψ₀ i q.1 q.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hCoord hm A aBar i q.1 q.2 * psiStar hm A aBar ψ₀ i q.1 q.2) =
      fun q ↦ max 0 ((q.2 i - inner ℝ (rowVec A i) q.1) - filippovRadius hm aBar i q.1) -
        max 0 (-(q.2 i - inner ℝ (rowVec A i) q.1) - filippovRadius hm aBar i q.1) := by
    ext q; exact hCoord_mul_psiStar_eq hm A haBar ψ₀ i q.1 q.2
  rw [heq]
  let E := EuclideanSpace ℝ (Fin n)
  have hu := continuous_uCoord A i
  have hr : Continuous (fun q : E × E ↦ filippovRadius hm aBar i q.1) :=
    (continuous_filippovRadius hm aBar i).comp
      (continuous_fst : Continuous (Prod.fst : E × E → E))
  exact (continuous_const.max (hu.sub hr)).sub (continuous_const.max (hu.neg.sub hr))

/-- Spatial gradient $\frac{\partial c(F_i(x), \psi)}{\partial x}$ of the support function of
$F_i(x)$ when all coordinates $x_j \neq 0$. -/
noncomputable def supportGradX {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (ψ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if h : (i : ℕ) < m then
    ψ • rowVec A i +
      (aBar ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h (Nat.min_eq_left hm).symm)
        (Nat.min_le_left m n)⟩ * |ψ|) •
        WithLp.toLp 2 (fun j ↦ ODE.scalarSgn (x j))
  else
    ψ • rowVec A i

/-- Definitional unfolding of `supportGradX`. -/
theorem supportGradX_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (ψ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    supportGradX hm A aBar i ψ x =
      if h : (i : ℕ) < m then
        ψ • rowVec A i + (aBar ⟨i, h⟩ * |ψ|) • WithLp.toLp 2 (fun j ↦ ODE.scalarSgn (x j))
      else
        ψ • rowVec A i := rfl

/-- Evaluation of `supportGradX` on switched coordinates $i < m$. -/
theorem supportGradX_lt {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) {i : Fin n} (hi : (i : ℕ) < m) (ψ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    supportGradX hm A aBar i ψ x =
      ψ • rowVec A i + (aBar ⟨i, hi⟩ * |ψ|) • WithLp.toLp 2 (fun j ↦ ODE.scalarSgn (x j)) := by
  rw [supportGradX_def, dite_eq_left hi]

/-- Evaluation of `supportGradX` on unswitched coordinates $m \le i$. -/
theorem supportGradX_ge {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) {i : Fin n} (hi : m ≤ (i : ℕ)) (ψ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    supportGradX hm A aBar i ψ x = ψ • rowVec A i := by
  rw [supportGradX_def, dite_eq_right (not_lt.mpr hi)]

lemma norm_supportGradX_le {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (i : Fin n) (ψ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖supportGradX hm A aBar i ψ x‖ ≤
      |ψ| * ‖rowVec A i‖ +
        (if h : (i : ℕ) < m then |aBar ⟨i, h⟩| * |ψ| * Real.sqrt n else 0) := by
  have hsgn_norm : ‖(WithLp.toLp 2 (fun j : Fin n ↦ ODE.scalarSgn (x j)) :
      EuclideanSpace ℝ (Fin n))‖ ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n, ‖ODE.scalarSgn (x j)‖ ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (ODE.abs_scalarSgn_le_one (x j)) 2
      _ = (n : ℝ) := by simp
  rw [supportGradX_def]
  split_ifs with h
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_left hsgn_norm (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · rw [norm_smul, Real.norm_eq_abs, add_zero]

/-- Gradient of $x \mapsto c(F_i(x), \psi)$ at any point $x$ with $x_j \neq 0$ for all $j$,
when $\overline{a}_k \ge 0$. -/
theorem hasGradientAt_supportFun1D_filippovCoord {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k)
    (i : Fin n) (ψ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ j : Fin n, x j ≠ 0) :
    HasGradientAt (fun y ↦ supportFun1D (filippovCoord hm A aBar i y) ψ)
      (supportGradX hm A aBar i ψ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y ↦ supportFun1D (filippovCoord hm A aBar i y) ψ) =
      fun y ↦ ψ * inner ℝ (rowVec A i) y + filippovRadius hm aBar i y * |ψ| := by
    ext y; exact supportFun1D_filippovCoord hm A haBar i y ψ
  rw [hfun]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ * inner ℝ (rowVec A i) y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (ψ • rowVec A i)) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (ψ • rowVec A i)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)
  by_cases hi : (i : ℕ) < m
  · rw [supportGradX_lt hm A aBar hi ψ x]
    let π : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
    have hcoord_deriv : ∀ j : Fin n,
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ |y j|) (ODE.scalarSgn (x j) • π j) x := by
      intro j
      have habs_deriv : HasDerivAt abs (ODE.scalarSgn (x j)) (x j) := by
        rcases lt_or_gt_of_ne (hx j) with hneg | hpos
        · rw [ODE.scalarSgn_of_neg hneg]
          exact (hasDerivAt_neg (x j)).congr_of_eventuallyEq
            (Eventually.mono (Iio_mem_nhds hneg) fun _ hu ↦ abs_of_neg hu)
        · rw [ODE.scalarSgn_of_pos hpos]
          exact (hasDerivAt_id (x j)).congr_of_eventuallyEq
            (Eventually.mono (Ioi_mem_nhds hpos) fun _ hu ↦ abs_of_pos hu)
      exact habs_deriv.comp_hasFDerivAt x (π j).hasFDerivAt
    have hsum_deriv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |y j|)
        (∑ j : Fin n, ODE.scalarSgn (x j) • π j) x := by
      simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hcoord_deriv j
    have hdual_eq : (∑ j : Fin n, ODE.scalarSgn (x j) • π j) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (WithLp.toLp 2 (fun j ↦ ODE.scalarSgn (x j))) := by
      ext v; simp [π, PiLp.inner_apply, mul_comm]
    rw [hdual_eq] at hsum_deriv
    have hrad_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ filippovRadius hm aBar i y * |ψ|) =
        fun y ↦ (aBar ⟨i, hi⟩ * |ψ|) * ∑ j : Fin n, |y j| := by
      ext y; rw [filippovRadius_lt hm aBar hi y, l1Norm_def]; ring
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ filippovRadius hm aBar i y * |ψ|)
        ((aBar ⟨i, hi⟩ * |ψ|) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (WithLp.toLp 2 (fun j ↦ ODE.scalarSgn (x j)))) x := by
      rw [hrad_eq]; exact hsum_deriv.const_mul (aBar ⟨i, hi⟩ * |ψ|)
    convert h1.add h2 using 1; simp only [map_add, map_smul]
  · have hge : m ≤ (i : ℕ) := not_lt.mp hi
    rw [supportGradX_ge hm A aBar hge ψ x]
    have hfun0 : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ψ * inner ℝ (rowVec A i) y + filippovRadius hm aBar i y * |ψ|) =
        fun y ↦ ψ * inner ℝ (rowVec A i) y := by
      ext y; rw [filippovRadius_ge hm aBar hge y, zero_mul, add_zero]
    rw [hfun0]; exact h1

/-- Unconditional directional derivative of $\alpha \mapsto \frac{1}{2} h_i(x + \alpha \, dx,
z + \alpha \, dz)^2$ at $\alpha = 0$ when $h_i(x, z) = 0$. -/
theorem hasDerivAt_half_hCoord_sq_comp_of_eq_zero {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (i : Fin n)
    (x z dx dz : EuclideanSpace ℝ (Fin n)) (h0 : hCoord hm A aBar i x z = 0) :
    HasDerivAt
      (fun α : ℝ ↦ (1 / 2 : ℝ) * hCoord hm A aBar i (x + α • dx) (z + α • dz) ^ 2)
      0 0 := by
  rw [hasDerivAt_iff_tendsto]
  obtain ⟨K, hK⟩ := lipschitzWith_hCoord hm A aBar i
  let C : ℝ := (K : ℝ) * max ‖dx‖ ‖dz‖
  refine squeeze_zero_norm (a := fun α : ℝ ↦ (1 / 2 : ℝ) * C ^ 2 * |α|) (fun α ↦ ?_) ?_
  · by_cases hα : α = 0
    · subst hα; simp
    · simp only [zero_smul, add_zero, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      have hdist : dist (x + α • dx, z + α • dz) (x, z) ≤ max ‖dx‖ ‖dz‖ * |α| := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left,
          norm_smul, norm_smul, Real.norm_eq_abs, ← mul_max_of_nonneg _ _ (abs_nonneg α),
          mul_comm |α| _]
      have hlip := hK.dist_le_mul (x + α • dx, z + α • dz) (x, z)
      change |hCoord hm A aBar i (x + α • dx) (z + α • dz) - hCoord hm A aBar i x z| ≤
        (K : ℝ) * dist (x + α • dx, z + α • dz) (x, z) at hlip
      rw [h0, sub_zero, abs_of_nonneg (hCoord_nonneg hm A aBar i _ _)] at hlip
      have hh_le : hCoord hm A aBar i (x + α • dx) (z + α • dz) ≤ C * |α| :=
        hlip.trans ((mul_le_mul_of_nonneg_left hdist K.2).trans_eq (mul_assoc _ _ _).symm)
      have hsq_le : hCoord hm A aBar i (x + α • dx) (z + α • dz) ^ 2 ≤ C ^ 2 * |α| ^ 2 :=
        (pow_le_pow_left₀ (hCoord_nonneg hm A aBar i _ _) hh_le 2).trans_eq (by ring)
      rw [abs_of_nonneg (by positivity)]
      have habs_pos : 0 < |α| := abs_pos.mpr hα
      calc |α|⁻¹ * |(1 / 2 : ℝ) * hCoord hm A aBar i (x + α • dx) (z + α • dz) ^ 2|
          = |α|⁻¹ * ((1 / 2 : ℝ) * hCoord hm A aBar i (x + α • dx) (z + α • dz) ^ 2) := by
              congr 1; exact abs_of_nonneg (by positivity)
        _ ≤ |α|⁻¹ * ((1 / 2 : ℝ) * (C ^ 2 * |α| ^ 2)) := by gcongr
        _ = (1 / 2 : ℝ) * C ^ 2 * |α| := by field_simp [habs_pos.ne']
  · have htend : Tendsto (fun α : ℝ ↦ (1 / 2 : ℝ) * C ^ 2 * |α|) (𝓝 (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * C ^ 2 * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using htend

/-- Directional derivative of $\alpha \mapsto \frac{1}{2} h_i(x + \alpha \, dx, z + \alpha \, dz)^2$
at $\alpha = 0$ when $h_i(x, z) > 0$, $\overline{a}_k \ge 0$, and $x_j \neq 0$ for all $j$. -/
theorem hasDerivAt_half_hCoord_sq_comp_of_pos {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (i : Fin n) {x z : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < hCoord hm A aBar i x z) (hx : ∀ j : Fin n, x j ≠ 0)
    (dx dz : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt
      (fun α : ℝ ↦ (1 / 2 : ℝ) * hCoord hm A aBar i (x + α • dx) (z + α • dz) ^ 2)
      (hCoord hm A aBar i x z *
        (psiStar hm A aBar ψ₀ i x z * dz i -
          inner ℝ (supportGradX hm A aBar i (psiStar hm A aBar ψ₀ i x z) x) dx)) 0 := by
  let ψ : ℝ := psiStar hm A aBar ψ₀ i x z
  have hlt := (hCoord_pos_iff hm A haBar i x z).mp hpos
  have hne0 : z i - inner ℝ (rowVec A i) x ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hlt; linarith [filippovRadius_nonneg hm haBar i x]
  have hψ_abs : |ψ| = 1 := by dsimp [ψ]; rw [psiStar_def]; split_ifs <;> simp
  have hsign0 : 0 < (z i - inner ℝ (rowVec A i) x) * ψ := by
    by_cases hu : 0 < z i - inner ℝ (rowVec A i) x
    · have hψ1 : ψ = 1 := by dsimp [ψ]; rw [psiStar_def]; simp [hpos, hu]
      rw [hψ1, mul_one]; exact hu
    · have hψ1 : ψ = -1 := by dsimp [ψ]; rw [psiStar_def]; simp [hpos, hu]
      rw [hψ1]; linarith [lt_of_le_of_ne (not_lt.mp hu) hne0]
  have hgap0 : 0 < (z i - inner ℝ (rowVec A i) x) * ψ - filippovRadius hm aBar i x := by
    have habs_eq : |z i - inner ℝ (rowVec A i) x| = (z i - inner ℝ (rowVec A i) x) * ψ := by
      rw [← mul_one |z i - inner ℝ (rowVec A i) x|, ← hψ_abs, ← abs_mul, abs_of_pos hsign0]
    linarith
  let Δ : ℝ → ℝ := fun α ↦ (z i + α * dz i) - inner ℝ (rowVec A i) (x + α • dx)
  have hΔ_cont : Continuous Δ := by
    have heq : Δ = fun α ↦ (z i + α * dz i) -
        (inner ℝ (rowVec A i) x + α * inner ℝ (rowVec A i) dx) := by
      ext α; simp [Δ, inner_add_right, real_inner_smul_right]
    rw [heq]; fun_prop
  have hr_cont : Continuous (fun α : ℝ ↦ filippovRadius hm aBar i (x + α • dx)) :=
    (continuous_filippovRadius hm aBar i).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hev1 : ∀ᶠ α : ℝ in 𝓝 0, 0 < Δ α * ψ :=
    (hΔ_cont.mul continuous_const).tendsto 0 |>.eventually
      (lt_mem_nhds (by simpa [Δ] using hsign0))
  have hev2 : ∀ᶠ α : ℝ in 𝓝 0, 0 < Δ α * ψ - filippovRadius hm aBar i (x + α • dx) :=
    ((hΔ_cont.mul continuous_const).sub hr_cont).tendsto 0 |>.eventually
      (lt_mem_nhds (by simpa [Δ] using hgap0))
  let g : ℝ → ℝ := fun α ↦
    (z i + α * dz i) * ψ - supportFun1D (filippovCoord hm A aBar i (x + α • dx)) ψ
  have hev_eq : (fun α : ℝ ↦ hCoord hm A aBar i (x + α • dx) (z + α • dz)) =ᶠ[𝓝 0] g := by
    filter_upwards [hev1, hev2] with α h1 h2
    have habs_α : |Δ α| = Δ α * ψ := by
      rw [← mul_one |Δ α|, ← hψ_abs, ← abs_mul, abs_of_pos h1]
    rw [hCoord_def]; change max 0 (|Δ α| - filippovRadius hm aBar i (x + α • dx)) = g α
    dsimp only [g]
    rw [max_eq_right (by linarith : 0 ≤ |Δ α| - filippovRadius hm aBar i (x + α • dx)),
      habs_α, supportFun1D_filippovCoord hm A haBar i (x + α • dx) ψ, hψ_abs, mul_one]
    dsimp [Δ]; ring
  have hg_deriv : HasDerivAt g (ψ * dz i - inner ℝ (supportGradX hm A aBar i ψ x) dx) 0 := by
    have hlin1 : HasDerivAt (fun α : ℝ ↦ (z i + α * dz i) * ψ) (ψ * dz i) 0 := by
      simpa [mul_comm] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (dz i)).const_add (z i)).mul_const ψ
    have hx_line : HasDerivAt (fun α : ℝ ↦ x + α • dx) dx 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x
    have hfd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ supportFun1D (filippovCoord hm A aBar i y) ψ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (supportGradX hm A aBar i ψ x))
        ((fun α : ℝ ↦ x + α • dx) 0) := by
      simpa using (hasGradientAt_supportFun1D_filippovCoord hm A haBar i ψ hx).hasFDerivAt
    have hsup : HasDerivAt (fun α : ℝ ↦ supportFun1D (filippovCoord hm A aBar i (x + α • dx)) ψ)
        (inner ℝ (supportGradX hm A aBar i ψ x) dx) 0 := by
      refine (hfd.comp_hasDerivAt 0 hx_line).congr_deriv ?_; simp
    exact hlin1.sub hsup
  exact (((hg_deriv.congr_of_eventuallyEq hev_eq).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by
    simp only [zero_smul, add_zero, Nat.cast_ofNat]; ring)

/-- Directional derivative of $\alpha \mapsto \frac{1}{2} h_i(x + \alpha \, dx, z + \alpha \, dz)^2$
at $\alpha = 0$ whenever $\overline{a}_k \ge 0$ and $x_j \neq 0$ for all $j$. -/
theorem hasDerivAt_half_hCoord_sq_comp {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (i : Fin n) {x z : EuclideanSpace ℝ (Fin n)} (hx : ∀ j : Fin n, x j ≠ 0)
    (dx dz : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt
      (fun α : ℝ ↦ (1 / 2 : ℝ) * hCoord hm A aBar i (x + α • dx) (z + α • dz) ^ 2)
      (hCoord hm A aBar i x z *
        (psiStar hm A aBar ψ₀ i x z * dz i -
          inner ℝ (supportGradX hm A aBar i (psiStar hm A aBar ψ₀ i x z) x) dx)) 0 := by
  rcases eq_or_lt_of_le (hCoord_nonneg hm A aBar i x z) with h0 | hpos
  · rw [← h0, zero_mul]
    exact hasDerivAt_half_hCoord_sq_comp_of_eq_zero hm A aBar i x z dx dz h0.symm
  · exact hasDerivAt_half_hCoord_sq_comp_of_pos hm A haBar ψ₀ i hpos hx dx dz

end PsiStarAndSupportGrad

end Papers.arxiv_2204_11266
