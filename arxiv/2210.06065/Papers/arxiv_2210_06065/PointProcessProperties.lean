module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, "Matern Cluster Process with Holes at the Cluster Centers", arXiv:2210.06065
   (v1), https://arxiv.org/abs/2210.06065. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticGeometry.GeneratingFunctional
public import Papers.arxiv_2210_06065.Defs
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Laplace

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Cox-Process Realization, PGFLs, and Distributional Properties for 3D MCP and MCP-H

Formalization of the point-process construction and distributional properties in Sections II and IV
of Seyed Mohammad Azimi-Abarghouyi and Harpreet S. Dhillon, *Matérn Cluster Process with Holes at
the Cluster Centers* (`arXiv:2210.06065v1`), under standard Lean axioms:

* **Shell-decomposed Poisson Markov kernel (`locallyFinitePoissonKernel`)**: samples independent
  finite Poisson point measures on the spherical shells `radialShellSet n` and superposes them via
  `Measure.sum`, realizing `Measure.poissonLaw` on every locally finite directing intensity
  measure on `E3 := EuclideanSpace ℝ (Fin 3)`.
* **Canonical Cox-process realization (`mcpProcessLaw`, `mcphSelfHoleProcessLaw`,
  `mcphExactProcessLaw`)**: establishes local finiteness, atomlessness (`NullSingletonClass`), and
  Giry measurability of `mcpDirectingMeasure`, `mcphSelfHoleDirectingMeasure`, and
  `mcphExactDirectingMeasure`, proving `ProbabilityTheory.IsCoxProcess` for 3D MCP, self-hole 3D
  MCP-H, and exact thinned 3D MCP-H along with a concrete non-degenerate parameter witness.
* **Callback-free Laplace functionals & exact-vs-self-hole domination**: exposes closed-form
  Laplace functionals (`mcpProcessLaw_laplaceFunctional_eq`,
  `mcphSelfHoleProcessLaw_laplaceFunctional_eq`), the ball-count test function
  `ballCountLaplaceTest`, the 3D spherical integral reduction `integral_radial_three`, and direct
  domination of exact thinned MCP-H void probabilities and PGFLs by the self-hole bound
  (`exact_mcph_voidProb_ge_mcphUpper_voidProb`, `exact_mcph_tprodPts_pgfl_ge_mcphUpper`).
* **Full `[0, 1]`-valued PGFLs via `PointConfig.tprodPts` & erratum disproofs (Section IV-B)**:
  proves the exact product-functional PGFL identities
  `tprodPts_pgfl_mcpProcessLaw_eq_mcpPgflClosedForm` and
  `tprodPts_pgfl_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm` (and their Laplace-functional
  equivalents) for all measurable $v : \mathbb{R}^3 \to [0, 1]$, unit-test normalization, and
  compiling counterexamples (`radial_pdf_without_jacobian_ne_one`,
  `pgfl_without_jacobian_ne_one`, `pgfl_nonradial_counterexample`) showing that omitting the 3D
  spherical Jacobian $(4\pi\|\mathbf{y}\|^2)^{-1}$ violates unit normalization and that even with
  the spherical Jacobian, substituting the marginal radial PDF fails on non-radial tests.

## Main declarations

* `Papers.«arxiv-2210.06065».locallyFinitePoissonKernel`,
  `Papers.«arxiv-2210.06065».laplaceFunctional_locallyFinitePoissonKernel`,
  `Papers.«arxiv-2210.06065».locallyFinitePoissonKernel_eq_poissonLaw`.
* `Papers.«arxiv-2210.06065».isLocallyFiniteMeasure_mcpDirectingMeasure`,
  `Papers.«arxiv-2210.06065».isLocallyFiniteMeasure_mcphSelfHoleDirectingMeasure`,
  `Papers.«arxiv-2210.06065».isLocallyFiniteMeasure_mcphExactDirectingMeasure`,
  `Papers.«arxiv-2210.06065».nullSingletonClass_mcpDirectingMeasure`,
  `Papers.«arxiv-2210.06065».nullSingletonClass_mcphSelfHoleDirectingMeasure`,
  `Papers.«arxiv-2210.06065».nullSingletonClass_mcphExactDirectingMeasure`.
* `Papers.«arxiv-2210.06065».measurable_mcpDirectingMeasure`,
  `Papers.«arxiv-2210.06065».measurable_mcphSelfHoleDirectingMeasure`,
  `Papers.«arxiv-2210.06065».measurable_mcphExactDirectingMeasure`.
* `Papers.«arxiv-2210.06065».mcpProcessLaw`, `Papers.«arxiv-2210.06065».mcphSelfHoleProcessLaw`,
  `Papers.«arxiv-2210.06065».mcphExactProcessLaw`,
  `Papers.«arxiv-2210.06065».isCoxProcess_mcpProcessLaw`,
  `Papers.«arxiv-2210.06065».isCoxProcess_mcphSelfHoleProcessLaw`,
  `Papers.«arxiv-2210.06065».isCoxProcess_mcphExactProcessLaw`,
  `Papers.«arxiv-2210.06065».exists_nondegenerate_mcp_and_mcph_coxProcess`.
* `Papers.«arxiv-2210.06065».mcpProcessLaw_laplaceFunctional_eq`,
  `Papers.«arxiv-2210.06065».mcphSelfHoleProcessLaw_laplaceFunctional_eq`,
  `Papers.«arxiv-2210.06065».ballCountLaplaceTest`,
  `Papers.«arxiv-2210.06065».measurable_ballCountLaplaceTest`,
  `Papers.«arxiv-2210.06065».one_sub_expNeg_ballCountLaplaceTest`,
  `Papers.«arxiv-2210.06065».expNeg_ofReal_eq`,
  `Papers.«arxiv-2210.06065».integral_radial_three`.
* `Papers.«arxiv-2210.06065».ae_toMeasure_ofMeasure_mcpProcessLaw`,
  `Papers.«arxiv-2210.06065».ae_toMeasure_ofMeasure_mcphSelfHoleProcessLaw`,
  `Papers.«arxiv-2210.06065».ae_toMeasure_ofMeasure_mcphExactProcessLaw`,
  `Papers.«arxiv-2210.06065».laplaceFunctional_mcpProcessLaw_eq_mcpPgflClosedForm`,
  `Papers.«arxiv-2210.06065».laplaceFunctional_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm`,
  `Papers.«arxiv-2210.06065».tprodPts_pgfl_mcpProcessLaw_eq_mcpPgflClosedForm`,
  `Papers.«arxiv-2210.06065».tprodPts_pgfl_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm`,
  `Papers.«arxiv-2210.06065».exact_mcph_tprodPts_pgfl_ge_mcphUpper`,
  `Papers.«arxiv-2210.06065».exact_mcph_voidProb_ge_mcphUpper_voidProb`,
  `Papers.«arxiv-2210.06065».mcpPgflClosedForm_one`,
  `Papers.«arxiv-2210.06065».mcphUpperPgflClosedForm_one`.
* `Papers.«arxiv-2210.06065».radial_pdf_without_jacobian_ne_one`,
  `Papers.«arxiv-2210.06065».pgfl_without_jacobian_ne_one`,
  `Papers.«arxiv-2210.06065».pgfl_nonradial_counterexample`.

## Source correspondence

* `MCPHole_Arxiv.tex` (`arXiv:2210.06065v1`):
  - Section II (`Spatial Model`, lines 187–199): `locallyFinitePoissonKernel`,
    `mcpProcessLaw`, `mcphSelfHoleProcessLaw`, `mcphExactProcessLaw`,
    `isCoxProcess_mcpProcessLaw`, `isCoxProcess_mcphSelfHoleProcessLaw`,
    `isCoxProcess_mcphExactProcessLaw`.
  - Section IV-A (`Contact Distance Distribution`, Eqs. (10)–(22), lines 315–393):
    `mcpProcessLaw_laplaceFunctional_eq`, `mcphSelfHoleProcessLaw_laplaceFunctional_eq`,
    `ballCountLaplaceTest`, `integral_radial_three`,
    `exact_mcph_voidProb_ge_mcphUpper_voidProb`.
  - Section IV-B (`Probability Generating Functional`, Definition 2, Eqs. (23)–(24),
    lines 404–419): `tprodPts_pgfl_mcpProcessLaw_eq_mcpPgflClosedForm`,
    `tprodPts_pgfl_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm`,
    `laplaceFunctional_mcpProcessLaw_eq_mcpPgflClosedForm`,
    `laplaceFunctional_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm`,
    `exact_mcph_tprodPts_pgfl_ge_mcphUpper`, `mcpPgflClosedForm_one`,
    `mcphUpperPgflClosedForm_one`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2210_06065

noncomputable section

/-! ### 1. Shell-Decomposed Poisson Markov Kernel on `E3` -/

private def shellPoissonPieceLaw (μ : Measure E3) (n : ℕ) :
    ProbabilityMeasure (Measure E3) :=
  ⟨(μ.restrict (radialShellSet n)).finitePoissonLawOf, inferInstance⟩

/-- Markov kernel sampling a Poisson point measure on `E3` with intensity `μ` by taking
independent finite-intensity Poisson samples on the spherical shells `radialShellSet n` and
superposing them via `Measure.sum`. -/
def locallyFinitePoissonKernel : Kernel (Measure E3) (Measure E3) where
  toFun μ := (Measure.infinitePi fun n : ℕ ↦
    (μ.restrict (radialShellSet n)).finitePoissonLawOf).map Measure.sum
  measurable' := by
    have hpiece (n : ℕ) : Measurable fun μ : Measure E3 ↦ shellPoissonPieceLaw μ n :=
      (Measure.measurable_finitePoissonLawOf.comp
        (Measure.measurable_restrict_const (measurableSet_radialShellSet n))).subtype_mk
    exact (Measure.measurable_map _ Measure.measurable_sum).comp
      (TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval hpiece))

/-- Evaluation formula for `locallyFinitePoissonKernel`. -/
theorem locallyFinitePoissonKernel_apply (μ : Measure E3) :
    locallyFinitePoissonKernel μ =
      (Measure.infinitePi fun n : ℕ ↦
        (μ.restrict (radialShellSet n)).finitePoissonLawOf).map Measure.sum := by
  rw [locallyFinitePoissonKernel]
  rfl

/-- `locallyFinitePoissonKernel` is a Markov kernel on `Measure E3`. -/
instance instIsMarkovKernelLocallyFinitePoissonKernel :
    IsMarkovKernel locallyFinitePoissonKernel where
  isProbabilityMeasure μ := ⟨by
    rw [locallyFinitePoissonKernel_apply,
      Measure.map_apply Measure.measurable_sum MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Countable superposition of shell restrictions recovers any measure `μ` on `E3`. -/
theorem sum_restrict_radialShellSet (μ : Measure E3) :
    (Measure.sum fun n : ℕ ↦ μ.restrict (radialShellSet n)) = μ := by
  ext s hs
  rw [Measure.sum_apply _ hs]
  simp_rw [Measure.restrict_apply hs]
  rw [← measure_iUnion
    (fun _ _ h ↦ (pairwise_disjoint_radialShellSet h).mono inter_subset_right inter_subset_right)
    (fun n ↦ hs.inter (measurableSet_radialShellSet n)),
    ← Set.inter_iUnion, iUnion_radialShellSet, Set.inter_univ]

/-- Laplace functional of `locallyFinitePoissonKernel μ` for any locally finite measure `μ` on `E3`
and measurable test function `f : E3 → ℝ≥0∞`. -/
theorem laplaceFunctional_locallyFinitePoissonKernel (μ : Measure E3)
    [IsLocallyFiniteMeasure μ] {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    (locallyFinitePoissonKernel μ).laplaceFunctional id f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ) : ℝ≥0∞) := by
  let pieces := fun n : ℕ ↦ (μ.restrict (radialShellSet n)).finitePoissonLawOf
  have hL (n : ℕ) :
      (Measure.infinitePi pieces).laplaceFunctional (fun ξ ↦ ξ n) f =
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
          ∂(μ.restrict (radialShellSet n))) : ℝ≥0∞) := by
    have : IsFiniteMeasure (μ.restrict (radialShellSet n)) :=
      isFiniteMeasure_restrict.mpr (isBounded_radialShellSet n).measure_lt_top.ne
    calc
      _ = (pieces n).laplaceFunctional id f := by
        simpa only [Measure.laplaceFunctional_def, Function.comp_apply, id_eq] using
          (measurePreserving_eval_infinitePi pieces n).lintegral_comp
            (Measure.measurable_expNeg_lintegral measurable_id hf)
      _ = _ := Measure.laplaceFunctional_finitePoissonLawOf _ hf
  have hsum := (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
    (fun n ↦ measurable_pi_apply n) hf hL
  rw [sum_restrict_radialShellSet] at hsum
  rw [locallyFinitePoissonKernel_apply,
    Measure.laplaceFunctional_map _ Measure.measurable_sum measurable_id hf]
  exact hsum

/-- On every locally finite measure `μ` on `E3`, `locallyFinitePoissonKernel μ` coincides with
`μ.poissonLaw`. -/
theorem locallyFinitePoissonKernel_eq_poissonLaw (μ : Measure E3)
    [IsLocallyFiniteMeasure μ] :
    locallyFinitePoissonKernel μ = μ.poissonLaw := by
  have h1 : (locallyFinitePoissonKernel μ).map id = locallyFinitePoissonKernel μ := Measure.map_id
  have h2 : μ.poissonLaw.map id = μ.poissonLaw := Measure.map_id
  rw [← h1, ← h2]
  exact Measure.map_eq_of_laplaceFunctional_eq aemeasurable_id aemeasurable_id fun _ hf ↦
    (laplaceFunctional_locallyFinitePoissonKernel μ hf).trans
      (Measure.laplaceFunctional_poissonLaw μ hf).symm

/-! ### 2. Local Finiteness, Atomlessness, Measurability, and Cox-Process Realization -/

private lemma measure_sum_ball_lt_top_of_le_ball {R c : ℝ} {K : E3 → Set E3}
    (hK : ∀ x : E3, K x ⊆ Metric.ball x R) (ω : PointConfig E3) (x₀ : E3) :
    (Measure.sum fun x : ω.pts ↦ ENNReal.ofReal c • volume.restrict (K x.1))
      (Metric.ball x₀ 1) < ∞ := by
  classical
  rw [Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
  let S : Set E3 := ω.pts ∩ Metric.ball x₀ (max R 0 + 1)
  have hSfin : S.Finite := ω.finite_inter Metric.isBounded_ball
  let F : Finset ω.pts := hSfin.toFinset.subtype (· ∈ ω.pts)
  have hsupp : ∀ x : ω.pts, x ∉ F →
      (ENNReal.ofReal c • volume.restrict (K x.1)) (Metric.ball x₀ 1) = 0 := by
    intro x hx
    simp only [F, Finset.mem_subtype, Set.Finite.mem_toFinset, S, Set.mem_inter_iff,
      x.2, true_and] at hx
    have hdisj : Disjoint (K x.1) (Metric.ball x₀ 1) := by
      rw [Set.disjoint_left]
      intro y hyK hy0
      have hyR : dist y x.1 < R := Metric.mem_ball.mp (hK x.1 hyK)
      have hy1 : dist y x₀ < 1 := Metric.mem_ball.mp hy0
      apply hx
      rw [Metric.mem_ball]
      calc dist x.1 x₀ ≤ dist x.1 y + dist y x₀ := dist_triangle _ _ _
        _ = dist y x.1 + dist y x₀ := by rw [dist_comm]
        _ < max R 0 + 1 := add_lt_add (lt_of_lt_of_le hyR (le_max_left R 0)) hy1
    simp [Measure.restrict_apply Metric.isOpen_ball.measurableSet, hdisj.symm.inter_eq]
  rw [tsum_eq_sum hsupp]
  refine ENNReal.sum_lt_top.mpr fun x _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top)

/-- For every locally finite parent configuration `ω`, `mcpDirectingMeasure M₁ R ω` is locally
finite on `E3`. -/
theorem isLocallyFiniteMeasure_mcpDirectingMeasure (M₁ R : ℝ) (ω : PointConfig E3) :
    IsLocallyFiniteMeasure (mcpDirectingMeasure M₁ R ω) := by
  refine ⟨fun x₀ ↦ ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, ?_⟩⟩
  rw [mcpDirectingMeasure_def]
  simpa only [mcpOffspringKernel_def] using
    measure_sum_ball_lt_top_of_le_ball (fun _ ↦ Subset.rfl) ω x₀

/-- For every locally finite parent configuration `ω`, `mcphSelfHoleDirectingMeasure M₂ R r₀ ω`
is locally finite on `E3`. -/
theorem isLocallyFiniteMeasure_mcphSelfHoleDirectingMeasure (M₂ R r₀ : ℝ) (ω : PointConfig E3) :
    IsLocallyFiniteMeasure (mcphSelfHoleDirectingMeasure M₂ R r₀ ω) := by
  refine ⟨fun x₀ ↦ ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, ?_⟩⟩
  rw [mcphSelfHoleDirectingMeasure_def]
  simp only [mcphSelfHoleKernel_def]
  exact measure_sum_ball_lt_top_of_le_ball (R := R)
    (c := M₂ / ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)))
    (K := fun x ↦ Metric.ball x R \ Metric.ball x r₀) (fun _ ↦ Set.sdiff_subset) ω x₀

/-- For every locally finite parent configuration `ω`, `mcphExactDirectingMeasure M₂ R r₀ ω`
is locally finite on `E3`. -/
theorem isLocallyFiniteMeasure_mcphExactDirectingMeasure (M₂ R r₀ : ℝ) (ω : PointConfig E3) :
    IsLocallyFiniteMeasure (mcphExactDirectingMeasure M₂ R r₀ ω) := by
  have : IsLocallyFiniteMeasure (mcphSelfHoleDirectingMeasure M₂ R r₀ ω) :=
    isLocallyFiniteMeasure_mcphSelfHoleDirectingMeasure M₂ R r₀ ω
  refine ⟨fun x₀ ↦ ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, ?_⟩⟩
  exact lt_of_le_of_lt (mcphExactDirectingMeasure_le_selfHole M₂ R r₀ ω _)
    Metric.isBounded_ball.measure_lt_top

private lemma nullSingletonClass_sum_smul_restrict (c : ℝ≥0∞) (K : E3 → Set E3)
    (ω : PointConfig E3) :
    NullSingletonClass (Measure.sum fun x : ω.pts ↦ c • volume.restrict (K x.1)) where
  measure_singleton y := by
    rw [Measure.sum_apply _ (measurableSet_singleton y)]
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton y)]
    have h0 (x : ω.pts) : volume ({y} ∩ K x.1) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton y)
    simp [h0]

/-- `mcpDirectingMeasure M₁ R ω` assigns zero mass to every singleton in `E3`. -/
theorem nullSingletonClass_mcpDirectingMeasure (M₁ R : ℝ) (ω : PointConfig E3) :
    NullSingletonClass (mcpDirectingMeasure M₁ R ω) := by
  rw [mcpDirectingMeasure_def]
  simp_rw [mcpOffspringKernel_def]
  exact nullSingletonClass_sum_smul_restrict _ (fun x ↦ Metric.ball x R) ω

/-- `mcphSelfHoleDirectingMeasure M₂ R r₀ ω` assigns zero mass to every singleton in `E3`. -/
theorem nullSingletonClass_mcphSelfHoleDirectingMeasure (M₂ R r₀ : ℝ) (ω : PointConfig E3) :
    NullSingletonClass (mcphSelfHoleDirectingMeasure M₂ R r₀ ω) := by
  rw [mcphSelfHoleDirectingMeasure_def]
  simp_rw [mcphSelfHoleKernel_def]
  exact nullSingletonClass_sum_smul_restrict _ (fun x ↦ Metric.ball x R \ Metric.ball x r₀) ω

/-- `mcphExactDirectingMeasure M₂ R r₀ ω` assigns zero mass to every singleton in `E3`. -/
theorem nullSingletonClass_mcphExactDirectingMeasure (M₂ R r₀ : ℝ) (ω : PointConfig E3) :
    NullSingletonClass (mcphExactDirectingMeasure M₂ R r₀ ω) := by
  rw [mcphExactDirectingMeasure_def]
  simp_rw [mcphExactKernel_def]
  exact nullSingletonClass_sum_smul_restrict _
    (fun x ↦ Metric.ball x R \ ⋃ z ∈ ω.pts, Metric.ball z r₀) ω

private lemma measurable_volume_inter_ball {s : Set E3} (hs : MeasurableSet s) (R : ℝ) :
    Measurable fun x : E3 ↦ volume (s ∩ Metric.ball x R) := by
  let E : Set (E3 × E3) := (Prod.snd ⁻¹' s) ∩ {p : E3 × E3 | dist p.2 p.1 < R}
  have hE : MeasurableSet E :=
    (hs.preimage measurable_snd).inter
      (measurableSet_lt (by fun_prop) (measurable_const (a := R)))
  have heq : (fun x : E3 ↦ volume (s ∩ Metric.ball x R)) =
      fun x : E3 ↦ ∫⁻ y : E3, E.indicator 1 (x, y) ∂volume := by
    ext x
    have hsec : (fun y : E3 ↦ E.indicator (1 : E3 × E3 → ℝ≥0∞) (x, y)) =
        (s ∩ Metric.ball x R).indicator 1 := by
      ext y
      by_cases hy : y ∈ s ∩ Metric.ball x R
      · have hmem : (x, y) ∈ E := ⟨hy.1, Metric.mem_ball.mp hy.2⟩
        simp [hy, hmem]
      · have hnot : (x, y) ∉ E := fun h ↦ hy ⟨h.1, Metric.mem_ball.mpr h.2⟩
        simp [hy, hnot]
    rw [hsec, lintegral_indicator_one (hs.inter Metric.isOpen_ball.measurableSet)]
  rw [heq]
  exact (measurable_one.indicator hE).lintegral_prod_right'

private lemma measurable_volume_inter_annulus {s : Set E3} (hs : MeasurableSet s) (R r₀ : ℝ) :
    Measurable fun x : E3 ↦ volume (s ∩ (Metric.ball x R \ Metric.ball x r₀)) := by
  let E : Set (E3 × E3) :=
    (Prod.snd ⁻¹' s) ∩ ({p : E3 × E3 | dist p.2 p.1 < R} ∩ {p : E3 × E3 | ¬ dist p.2 p.1 < r₀})
  have hE : MeasurableSet E := (hs.preimage measurable_snd).inter
    ((measurableSet_lt (by fun_prop) (measurable_const (a := R))).inter
      (measurableSet_lt (by fun_prop) (measurable_const (a := r₀))).compl)
  have heq : (fun x : E3 ↦ volume (s ∩ (Metric.ball x R \ Metric.ball x r₀))) =
      fun x : E3 ↦ ∫⁻ y : E3, E.indicator 1 (x, y) ∂volume := by
    ext x
    have hsec : (fun y : E3 ↦ E.indicator (1 : E3 × E3 → ℝ≥0∞) (x, y)) =
        (s ∩ (Metric.ball x R \ Metric.ball x r₀)).indicator 1 := by
      ext y
      by_cases hy : y ∈ s ∩ (Metric.ball x R \ Metric.ball x r₀)
      · have hmem : (x, y) ∈ E := ⟨hy.1, Metric.mem_ball.mp hy.2.1, Metric.mem_ball.not.mp hy.2.2⟩
        simp [hy, hmem]
      · have hnot : (x, y) ∉ E := fun h ↦
          hy ⟨h.1, Metric.mem_ball.mpr h.2.1, Metric.mem_ball.not.mpr h.2.2⟩
        simp [hy, hnot]
    rw [hsec, lintegral_indicator_one
      (hs.inter (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet))]
  rw [heq]
  exact (measurable_one.indicator hE).lintegral_prod_right'

/-- Giry measurability of `mcpDirectingMeasure M₁ R : PointConfig E3 → Measure E3`. -/
@[fun_prop]
theorem measurable_mcpDirectingMeasure (M₁ R : ℝ) : Measurable (mcpDirectingMeasure M₁ R) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let g : E3 → ℝ≥0∞ := fun x ↦ mcpOffspringKernel M₁ R x s
  have hg : Measurable g := by
    have heq : g = fun x ↦ ENNReal.ofReal (M₁ / ((4 / 3) * Real.pi * R ^ 3)) *
        volume (s ∩ Metric.ball x R) := by
      ext x
      simp [g, mcpOffspringKernel_def, Measure.restrict_apply hs]
    rw [heq]
    exact measurable_const.mul (measurable_volume_inter_ball hs R)
  have heval : (fun ω : PointConfig E3 ↦ mcpDirectingMeasure M₁ R ω s) =
      fun ω : PointConfig E3 ↦ ∫⁻ x, g x ∂ω.toMeasure := by
    ext ω
    rw [mcpDirectingMeasure_def, Measure.sum_apply _ hs, PointConfig.lintegral_toMeasure _ hg]
  rw [heval]
  exact (Measure.measurable_lintegral hg).comp PointConfig.measurable_toMeasure

/-- Giry measurability of `mcphSelfHoleDirectingMeasure M₂ R r₀ : PointConfig E3 → Measure E3`. -/
@[fun_prop]
theorem measurable_mcphSelfHoleDirectingMeasure (M₂ R r₀ : ℝ) :
    Measurable (mcphSelfHoleDirectingMeasure M₂ R r₀) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let g : E3 → ℝ≥0∞ := fun x ↦ mcphSelfHoleKernel M₂ R r₀ x s
  have hg : Measurable g := by
    have heq : g = fun x ↦ ENNReal.ofReal (M₂ / ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))) *
        volume (s ∩ (Metric.ball x R \ Metric.ball x r₀)) := by
      ext x
      simp [g, mcphSelfHoleKernel_def, Measure.restrict_apply hs]
    rw [heq]
    exact measurable_const.mul (measurable_volume_inter_annulus hs R r₀)
  have heval : (fun ω : PointConfig E3 ↦ mcphSelfHoleDirectingMeasure M₂ R r₀ ω s) =
      fun ω : PointConfig E3 ↦ ∫⁻ x, g x ∂ω.toMeasure := by
    ext ω
    rw [mcphSelfHoleDirectingMeasure_def, Measure.sum_apply _ hs,
      PointConfig.lintegral_toMeasure _ hg]
  rw [heval]
  exact (Measure.measurable_lintegral hg).comp PointConfig.measurable_toMeasure

private lemma measurable_tsum_pts_e3 {g : E3 × E3 → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : PointConfig E3 × E3 ↦ ∑' z : p.1.pts, g (p.2, z.1) := by
  have hm : Measurable fun q : E3 × PointConfig E3 ↦ ∑' z : q.2.pts, g (q.1, z.1) := by
    have heq : (fun q : E3 × PointConfig E3 ↦ ∑' z : q.2.pts, g (q.1, z.1)) =
        fun q ↦ ∑' n : ℕ, ∑' z : ↑(q.2.pts ∩ radialShellSet n), g (q.1, z.1) := by
      ext ⟨y, ω⟩
      have hgy : Measurable fun z : E3 ↦ g (y, z) :=
        hg.comp (measurable_const.prodMk measurable_id)
      rw [← ω.lintegral_toMeasure hgy]
      have hiu := lintegral_iUnion (μ := ω.toMeasure) measurableSet_radialShellSet
        pairwise_disjoint_radialShellSet (fun z ↦ g (y, z))
      rw [iUnion_radialShellSet, Measure.restrict_univ] at hiu
      rw [hiu]
      refine tsum_congr fun n ↦ ?_
      rw [← ω.toMeasure_window (measurableSet_radialShellSet n),
        PointConfig.lintegral_toMeasure _ hgy]
      exact (Equiv.subtypeEquivRight (α := E3) (p := (· ∈ (ω.window (radialShellSet n)).pts))
        (q := (· ∈ ω.pts ∩ radialShellSet n)) fun z ↦ by simp).tsum_eq
          fun z : ↑(ω.pts ∩ radialShellSet n) ↦ g (y, z.1)
    rw [heq]
    exact Measurable.tsum fun n ↦
      measurable_tsum_window_prod (isBounded_radialShellSet n) (measurableSet_radialShellSet n) hg
  exact hm.comp measurable_swap

private lemma countable_pointConfig_pts (ω : PointConfig E3) : Countable ω.pts := by
  have hcov : ω.pts = ⋃ n : ℕ, ω.pts ∩ radialShellSet n := by
    rw [← Set.inter_iUnion, iUnion_radialShellSet, Set.inter_univ]
  have hcnt : ω.pts.Countable := hcov ▸
    Set.countable_iUnion fun n ↦ (ω.finite_inter (isBounded_radialShellSet n)).countable
  exact hcnt.to_subtype

/-- Giry measurability of `mcphExactDirectingMeasure M₂ R r₀ : PointConfig E3 → Measure E3`. -/
@[fun_prop]
theorem measurable_mcphExactDirectingMeasure (M₂ R r₀ : ℝ) :
    Measurable (mcphExactDirectingMeasure M₂ R r₀) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let c : ℝ := M₂ / ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))
  let gHole : E3 × E3 → ℝ≥0∞ := fun p ↦ if dist p.1 p.2 < r₀ then 1 else 0
  let gBall : E3 × E3 → ℝ≥0∞ := fun p ↦ if dist p.1 p.2 < R then 1 else 0
  have hgHole : Measurable gHole :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hgBall : Measurable gBall :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  let F : PointConfig E3 × E3 → ℝ≥0∞ := fun p ↦
    s.indicator 1 p.2 *
      (if (∑' z : p.1.pts, gHole (p.2, z.1)) = 0 then (1 : ℝ≥0∞) else 0) *
      (∑' x : p.1.pts, gBall (p.2, x.1))
  have hF : Measurable F := by
    have hm1 : Measurable fun p : PointConfig E3 × E3 ↦ s.indicator (1 : E3 → ℝ≥0∞) p.2 :=
      (measurable_one.indicator hs).comp measurable_snd
    have hm2 : Measurable fun p : PointConfig E3 × E3 ↦
        if (∑' z : p.1.pts, gHole (p.2, z.1)) = 0 then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite
        (measurableSet_eq_fun (measurable_tsum_pts_e3 hgHole) measurable_const)
        measurable_const measurable_const
    have hm3 : Measurable fun p : PointConfig E3 × E3 ↦ ∑' x : p.1.pts, gBall (p.2, x.1) :=
      measurable_tsum_pts_e3 hgBall
    exact (hm1.mul hm2).mul hm3
  have heval : (fun ω : PointConfig E3 ↦ mcphExactDirectingMeasure M₂ R r₀ ω s) =
      fun ω : PointConfig E3 ↦ ENNReal.ofReal c * ∫⁻ y : E3, F (ω, y) ∂volume := by
    ext ω
    have : Countable ω.pts := countable_pointConfig_pts ω
    have hUopen : IsOpen (⋃ z ∈ ω.pts, Metric.ball z r₀) :=
      isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    rw [mcphExactDirectingMeasure_def, Measure.sum_apply _ hs]
    simp_rw [mcphExactKernel_def, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    rw [ENNReal.tsum_mul_left]
    congr 1
    have hvol (x : ω.pts) :
        volume (s ∩ (Metric.ball x.1 R \ ⋃ z ∈ ω.pts, Metric.ball z r₀)) =
          ∫⁻ y : E3, (s ∩ (Metric.ball x.1 R \ ⋃ z ∈ ω.pts, Metric.ball z r₀)).indicator 1 y
            ∂volume :=
      (lintegral_indicator_one
        (hs.inter (Metric.isOpen_ball.measurableSet.diff hUopen.measurableSet))).symm
    simp_rw [hvol]
    rw [← lintegral_tsum fun x : ω.pts ↦
      (measurable_one.indicator
        (hs.inter (Metric.isOpen_ball.measurableSet.diff hUopen.measurableSet))).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [F]
    have hhole_iff : (∑' z : ω.pts, gHole (y, z.1)) = 0 ↔ y ∉ ⋃ z ∈ ω.pts, Metric.ball z r₀ := by
      rw [tsum_eq_zero_iff]
      simp only [gHole, ite_eq_right_iff, one_ne_zero, imp_false, Subtype.forall,
        Set.mem_iUnion, Metric.mem_ball, not_exists]
    by_cases hys : y ∈ s
    · by_cases hyU : y ∈ ⋃ z ∈ ω.pts, Metric.ball z r₀
      · have hne : (∑' z : ω.pts, gHole (y, z.1)) ≠ 0 := fun h ↦ hhole_iff.mp h hyU
        simp only [hne, ↓reduceIte, mul_zero, zero_mul]
        exact tsum_eq_zero_iff.mpr fun x ↦ by simp [hyU]
      · have hzero : (∑' z : ω.pts, gHole (y, z.1)) = 0 := hhole_iff.mpr hyU
        simp only [Set.indicator_of_mem hys, Pi.one_apply, hzero, ↓reduceIte, mul_one, one_mul]
        refine tsum_congr fun x ↦ ?_
        by_cases hyx : dist y x.1 < R
        · have hmem : y ∈ s ∩ (Metric.ball x.1 R \ ⋃ z ∈ ω.pts, Metric.ball z r₀) :=
            ⟨hys, Metric.mem_ball.mpr hyx, hyU⟩
          simp [gBall, hyx, hmem]
        · have hnot : y ∉ s ∩ (Metric.ball x.1 R \ ⋃ z ∈ ω.pts, Metric.ball z r₀) :=
            fun h ↦ hyx (Metric.mem_ball.mp h.2.1)
          simp [gBall, hyx, hnot]
    · simp only [Set.indicator_of_notMem hys, zero_mul]
      exact tsum_eq_zero_iff.mpr fun x ↦ by simp [hys]
  rw [heval]
  exact measurable_const.mul hF.lintegral_prod_right'

/-- Canonical joint law of the 3D Matérn cluster process `(Φ_p, Φ_M)` on
`PointConfig E3 × Measure E3`, pairing the homogeneous Poisson parent process
`parentPoissonLaw lamP` with conditionally independent Poisson clusters driven by
`mcpDirectingMeasure M₁ R`. -/
def mcpProcessLaw (lamP M₁ R : ℝ) : Measure (PointConfig E3 × Measure E3) :=
  (parentPoissonLaw lamP).compProd
    (locallyFinitePoissonKernel.comap (mcpDirectingMeasure M₁ R)
      (measurable_mcpDirectingMeasure M₁ R))

/-- Defining equation for `mcpProcessLaw`. -/
theorem mcpProcessLaw_def (lamP M₁ R : ℝ) :
    mcpProcessLaw lamP M₁ R =
      (parentPoissonLaw lamP).compProd
        (locallyFinitePoissonKernel.comap (mcpDirectingMeasure M₁ R)
          (measurable_mcpDirectingMeasure M₁ R)) := by
  rw [mcpProcessLaw]

/-- Canonical joint law of the self-hole 3D Matérn cluster process `(Φ_p, Φ_{M-H}^u)` on
`PointConfig E3 × Measure E3`, pairing `parentPoissonLaw lamP` with conditionally independent
Poisson clusters driven by `mcphSelfHoleDirectingMeasure M₂ R r₀`. -/
def mcphSelfHoleProcessLaw (lamP M₂ R r₀ : ℝ) :
    Measure (PointConfig E3 × Measure E3) :=
  (parentPoissonLaw lamP).compProd
    (locallyFinitePoissonKernel.comap (mcphSelfHoleDirectingMeasure M₂ R r₀)
      (measurable_mcphSelfHoleDirectingMeasure M₂ R r₀))

/-- Defining equation for `mcphSelfHoleProcessLaw`. -/
theorem mcphSelfHoleProcessLaw_def (lamP M₂ R r₀ : ℝ) :
    mcphSelfHoleProcessLaw lamP M₂ R r₀ =
      (parentPoissonLaw lamP).compProd
        (locallyFinitePoissonKernel.comap (mcphSelfHoleDirectingMeasure M₂ R r₀)
          (measurable_mcphSelfHoleDirectingMeasure M₂ R r₀)) := by
  rw [mcphSelfHoleProcessLaw]

/-- Canonical joint law of the exact thinned 3D Matérn cluster process with holes
`(Φ_p, Φ_{M-H})` on `PointConfig E3 × Measure E3`, pairing `parentPoissonLaw lamP` with
conditionally independent Poisson clusters driven by `mcphExactDirectingMeasure M₂ R r₀`. -/
def mcphExactProcessLaw (lamP M₂ R r₀ : ℝ) :
    Measure (PointConfig E3 × Measure E3) :=
  (parentPoissonLaw lamP).compProd
    (locallyFinitePoissonKernel.comap (mcphExactDirectingMeasure M₂ R r₀)
      (measurable_mcphExactDirectingMeasure M₂ R r₀))

/-- Defining equation for `mcphExactProcessLaw`. -/
theorem mcphExactProcessLaw_def (lamP M₂ R r₀ : ℝ) :
    mcphExactProcessLaw lamP M₂ R r₀ =
      (parentPoissonLaw lamP).compProd
        (locallyFinitePoissonKernel.comap (mcphExactDirectingMeasure M₂ R r₀)
          (measurable_mcphExactDirectingMeasure M₂ R r₀)) := by
  rw [mcphExactProcessLaw]

private instance instIsProbabilityMeasureParentPoissonLaw (lamP : ℝ) :
    IsProbabilityMeasure (parentPoissonLaw lamP) := by
  rw [parentPoissonLaw_def]
  infer_instance

private theorem isCoxProcess_compProd_locallyFinitePoisson
    {Λ : PointConfig E3 → Measure E3} (hΛ : Measurable Λ)
    (hlf : ∀ ω : PointConfig E3, IsLocallyFiniteMeasure (Λ ω)) (lamP : ℝ) :
    IsCoxProcess ((parentPoissonLaw lamP).compProd (locallyFinitePoissonKernel.comap Λ hΛ))
      Prod.snd (Λ ∘ Prod.fst) := by
  refine isCoxProcess_iff.mpr ⟨inferInstance, measurable_snd, hΛ.comp measurable_fst, ?_⟩
  intro h hh f hf
  have hmL : Measurable fun p : PointConfig E3 × Measure E3 ↦
      h (Λ p.1) * (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞) := by fun_prop
  have hmR : Measurable fun p : PointConfig E3 × Measure E3 ↦
      h (Λ p.1) * (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ p.1) : ℝ≥0∞) := by
    fun_prop
  simp only [Function.comp_apply]
  rw [Measure.lintegral_compProd hmL, Measure.lintegral_compProd hmR]
  refine lintegral_congr fun ω ↦ ?_
  dsimp only
  have := hlf ω
  have hlap := laplaceFunctional_locallyFinitePoissonKernel (Λ ω) hf
  rw [Measure.laplaceFunctional_def] at hlap
  simp only [id_eq] at hlap
  rw [lintegral_const_mul (h (Λ ω))
    (f := fun b : Measure E3 ↦ (ENNReal.expNeg (∫⁻ x, f x ∂b) : ℝ≥0∞))
    (Measure.measurable_expNeg_lintegral measurable_id hf),
    Kernel.comap_apply, hlap, lintegral_const, measure_univ, mul_one]

/-- The 3D Matérn cluster process `mcpProcessLaw lamP M₁ R` is a directed Cox process with
directing intensity measure `mcpDirectingMeasure M₁ R ∘ Prod.fst`. -/
theorem isCoxProcess_mcpProcessLaw (lamP M₁ R : ℝ) :
    IsCoxProcess (mcpProcessLaw lamP M₁ R) Prod.snd (mcpDirectingMeasure M₁ R ∘ Prod.fst) :=
  isCoxProcess_compProd_locallyFinitePoisson
    (measurable_mcpDirectingMeasure M₁ R) (isLocallyFiniteMeasure_mcpDirectingMeasure M₁ R) lamP

/-- The self-hole 3D Matérn cluster process `mcphSelfHoleProcessLaw lamP M₂ R r₀` is a directed Cox
process with directing intensity measure `mcphSelfHoleDirectingMeasure M₂ R r₀ ∘ Prod.fst`. -/
theorem isCoxProcess_mcphSelfHoleProcessLaw (lamP M₂ R r₀ : ℝ) :
    IsCoxProcess (mcphSelfHoleProcessLaw lamP M₂ R r₀) Prod.snd
      (mcphSelfHoleDirectingMeasure M₂ R r₀ ∘ Prod.fst) :=
  isCoxProcess_compProd_locallyFinitePoisson
    (measurable_mcphSelfHoleDirectingMeasure M₂ R r₀)
    (isLocallyFiniteMeasure_mcphSelfHoleDirectingMeasure M₂ R r₀) lamP

/-- The exact thinned 3D Matérn cluster process with holes `mcphExactProcessLaw lamP M₂ R r₀` is a
directed Cox process with directing intensity measure
`mcphExactDirectingMeasure M₂ R r₀ ∘ Prod.fst`. -/
theorem isCoxProcess_mcphExactProcessLaw (lamP M₂ R r₀ : ℝ) :
    IsCoxProcess (mcphExactProcessLaw lamP M₂ R r₀) Prod.snd
      (mcphExactDirectingMeasure M₂ R r₀ ∘ Prod.fst) :=
  isCoxProcess_compProd_locallyFinitePoisson
    (measurable_mcphExactDirectingMeasure M₂ R r₀)
    (isLocallyFiniteMeasure_mcphExactDirectingMeasure M₂ R r₀) lamP

private lemma ae_toMeasure_ofMeasure_compProd
    {Λ : PointConfig E3 → Measure E3} (hΛ : Measurable Λ)
    (hlf : ∀ ω : PointConfig E3, IsLocallyFiniteMeasure (Λ ω))
    (hns : ∀ ω : PointConfig E3, NullSingletonClass (Λ ω)) (lamP : ℝ) :
    ∀ᵐ p ∂((parentPoissonLaw lamP).compProd (locallyFinitePoissonKernel.comap Λ hΛ)),
      (PointConfig.ofMeasure p.2).toMeasure = p.2 := by
  let G : Set (Measure E3) :=
    {μ : Measure E3 | IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ ∀ x, μ {x} ≤ 1}
  have hG : MeasurableSet G := measurableSet_isSimpleLocallyFiniteIntegerValued
  have haeG : ∀ᵐ p ∂((parentPoissonLaw lamP).compProd (locallyFinitePoissonKernel.comap Λ hΛ)),
      p.2 ∈ G := by
    refine Measure.ae_compProd_of_ae_ae (hG.preimage measurable_snd) ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have := hlf ω
    have := hns ω
    rw [Kernel.comap_apply, locallyFinitePoissonKernel_eq_poissonLaw]
    exact ae_isSimpleLocallyFiniteIntegerValued_poissonLaw (Λ ω)
  filter_upwards [haeG] with p hp
  have : IsLocallyFiniteMeasure p.2 := hp.1
  exact PointConfig.toMeasure_ofMeasure hp.2.1 hp.2.2

/-- Almost every realization under `mcpProcessLaw lamP M₁ R` is simple, locally finite, and
integer-valued, so `(PointConfig.ofMeasure p.2).toMeasure = p.2` a.s. -/
theorem ae_toMeasure_ofMeasure_mcpProcessLaw (lamP M₁ R : ℝ) :
    ∀ᵐ p ∂mcpProcessLaw lamP M₁ R, (PointConfig.ofMeasure p.2).toMeasure = p.2 :=
  ae_toMeasure_ofMeasure_compProd (measurable_mcpDirectingMeasure M₁ R)
    (isLocallyFiniteMeasure_mcpDirectingMeasure M₁ R)
    (nullSingletonClass_mcpDirectingMeasure M₁ R) lamP

/-- Almost every realization under `mcphSelfHoleProcessLaw lamP M₂ R r₀` is simple, locally finite,
and integer-valued, so `(PointConfig.ofMeasure p.2).toMeasure = p.2` a.s. -/
theorem ae_toMeasure_ofMeasure_mcphSelfHoleProcessLaw (lamP M₂ R r₀ : ℝ) :
    ∀ᵐ p ∂mcphSelfHoleProcessLaw lamP M₂ R r₀, (PointConfig.ofMeasure p.2).toMeasure = p.2 :=
  ae_toMeasure_ofMeasure_compProd (measurable_mcphSelfHoleDirectingMeasure M₂ R r₀)
    (isLocallyFiniteMeasure_mcphSelfHoleDirectingMeasure M₂ R r₀)
    (nullSingletonClass_mcphSelfHoleDirectingMeasure M₂ R r₀) lamP

/-- Almost every realization under `mcphExactProcessLaw lamP M₂ R r₀` is simple, locally finite,
and integer-valued, so `(PointConfig.ofMeasure p.2).toMeasure = p.2` a.s. -/
theorem ae_toMeasure_ofMeasure_mcphExactProcessLaw (lamP M₂ R r₀ : ℝ) :
    ∀ᵐ p ∂mcphExactProcessLaw lamP M₂ R r₀, (PointConfig.ofMeasure p.2).toMeasure = p.2 :=
  ae_toMeasure_ofMeasure_compProd (measurable_mcphExactDirectingMeasure M₂ R r₀)
    (isLocallyFiniteMeasure_mcphExactDirectingMeasure M₂ R r₀)
    (nullSingletonClass_mcphExactDirectingMeasure M₂ R r₀) lamP

/-! ### 3. Shared Cluster-Cox Laplace Reduction & Full `[0, 1]` PGFL Theorems -/

private lemma volume_real_ball_three (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = (4 / 3) * Real.pi * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma volume_real_annulus_three (x : E3) {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ ≤ R) :
    volume.real (Metric.ball x R \ Metric.ball x r₀) = (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3) := by
  rw [Measure.real, measure_sdiff (Metric.ball_subset_ball hR) Metric.isOpen_ball.nullMeasurableSet
    measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball hR))
    measure_ball_lt_top.ne]
  have h1 := volume_real_ball_three x (hr₀.trans hR)
  have h2 := volume_real_ball_three x hr₀
  rw [Measure.real] at h1 h2
  rw [h1, h2]
  ring

/-- Conversion between `ENNReal.expNeg (ENNReal.ofReal x)` and `ENNReal.ofReal (Real.exp (-x))`
for nonnegative `x : ℝ`. -/
theorem expNeg_ofReal_eq {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal, ENNReal.expNeg_coe, ENNReal.ofReal]
  congr 1
  ext
  simp [Real.coe_toNNReal x hx, Real.coe_toNNReal _ (Real.exp_nonneg _)]

private lemma expNeg_antitone_ennreal {a b : ℝ≥0∞} (hab : a ≤ b) :
    (ENNReal.expNeg b : ℝ≥0∞) ≤ (ENNReal.expNeg a : ℝ≥0∞) := by
  by_cases htop : b = ∞
  · simp [htop]
  · have hfin : a ≠ ∞ := ne_top_of_le_ne_top htop hab
    rw [← ENNReal.coe_toNNReal htop, ← ENNReal.coe_toNNReal hfin,
      ENNReal.expNeg_coe, ENNReal.expNeg_coe, ENNReal.coe_le_coe]
    exact Real.toNNReal_le_toNNReal
      (Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr (ENNReal.toNNReal_mono htop hab))))

private lemma one_sub_expNeg_neg_log_ofReal {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (ENNReal.expNeg ((-ENNReal.log (ENNReal.ofReal t)).toENNReal) : ℝ≥0∞) =
      ENNReal.ofReal (1 - t) := by
  have ha : ENNReal.ofReal t ≤ 1 := ENNReal.ofReal_le_one.mpr ht1
  have h0 : (0 : EReal) ≤ -ENNReal.log (ENNReal.ofReal t) := by
    simpa using EReal.neg_le_neg_iff.mpr (ENNReal.log_le_zero_iff.mpr ha)
  rw [ENNReal.coe_expNeg, EReal.coe_toENNReal h0, neg_neg, ENNReal.exp_log,
    ENNReal.ofReal_sub 1 ht0, ENNReal.ofReal_one]

private lemma measurable_neg_log_ofReal {v : E3 → ℝ} (hv : Measurable v) :
    Measurable fun y : E3 ↦ (-ENNReal.log (ENNReal.ofReal (v y))).toENNReal :=
  EReal.continuous_toENNReal.measurable.comp
    (continuous_neg.measurable.comp (ENNReal.measurable_ofReal.comp hv).ennreal_log)

private lemma lintegral_clusterCox_laplace_eq
    {lamP M V : ℝ}
    {K : E3 → Set E3}
    (hK_inter : ∀ s : Set E3, MeasurableSet s → Measurable fun z : E3 ↦ volume (s ∩ K z))
    {Λ : PointConfig E3 → Measure E3} (hΛ : Measurable Λ)
    (hΛ_def : ∀ ω : PointConfig E3, Λ ω =
      Measure.sum fun x : ω.pts ↦ ENNReal.ofReal (M / V) • volume.restrict (K x.1))
    (hCox : IsCoxProcess ((parentPoissonLaw lamP).compProd (locallyFinitePoissonKernel.comap Λ hΛ))
      Prod.snd (Λ ∘ Prod.fst))
    {g : E3 → ℝ≥0∞} (hg : Measurable g) :
    ((parentPoissonLaw lamP).compProd (locallyFinitePoissonKernel.comap Λ hΛ)).laplaceFunctional
      Prod.snd g =
      (ENNReal.expNeg (ENNReal.ofReal lamP * ∫⁻ z : E3,
        1 - (ENNReal.expNeg (ENNReal.ofReal (M / V) *
          ∫⁻ y in K z, 1 - (ENNReal.expNeg (g y) : ℝ≥0∞)) : ℝ≥0∞) ∂volume) : ℝ≥0∞) := by
  rw [hCox.laplaceFunctional_eq hg]
  simp only [Function.comp_apply]
  have hm1 : Measurable fun μ : Measure E3 ↦
      (ENNReal.expNeg (∫⁻ y, 1 - (ENNReal.expNeg (g y) : ℝ≥0∞) ∂μ) : ℝ≥0∞) :=
    Measure.measurable_expNeg_lintegral measurable_id (by fun_prop)
  have hm : Measurable fun p : PointConfig E3 × Measure E3 ↦
      (ENNReal.expNeg (∫⁻ y, 1 - (ENNReal.expNeg (g y) : ℝ≥0∞) ∂Λ p.1) : ℝ≥0∞) :=
    hm1.comp (hΛ.comp measurable_fst)
  rw [Measure.lintegral_compProd hm]
  simp only [lintegral_const, measure_univ, mul_one]
  let h : E3 → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (M / V) * ∫⁻ y in K z, 1 - (ENNReal.expNeg (g y) : ℝ≥0∞)
  have hh : Measurable h := by
    let κ : Kernel E3 E3 :=
      { toFun := fun z ↦ ENNReal.ofReal (M / V) • volume.restrict (K z)
        measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
          have hmK : Measurable fun z : E3 ↦ ENNReal.ofReal (M / V) * volume (s ∩ K z) :=
            (measurable_const (a := ENNReal.ofReal (M / V))).mul (hK_inter s hs)
          simpa [Measure.restrict_apply hs] using hmK }
    have heq : h = fun z ↦ ∫⁻ y, 1 - (ENNReal.expNeg (g y) : ℝ≥0∞) ∂κ z := by
      ext z; simp [h, κ, lintegral_smul_measure]
    rw [heq]
    exact Measurable.lintegral_kernel (by fun_prop)
  have heq_dir (ω : PointConfig E3) :
      (∫⁻ y, 1 - (ENNReal.expNeg (g y) : ℝ≥0∞) ∂Λ ω) = ∫⁻ z, h z ∂ω.toMeasure := by
    rw [hΛ_def ω, lintegral_sum_measure, PointConfig.lintegral_toMeasure _ hh]
    refine tsum_congr fun x ↦ ?_
    simp [h, lintegral_smul_measure]
  simp_rw [heq_dir]
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure
    (Real.toNNReal lamP) (volume : Measure E3)
  rw [← Measure.laplaceFunctional_def, parentPoissonLaw_def,
    hprm.laplaceFunctional_eq_expNeg hh, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal]

/-- Callback-free Laplace functional of the 3D MCP `mcpProcessLaw lamP M₁ R` for any measurable
test function `g : E3 → ℝ≥0∞`. -/
theorem mcpProcessLaw_laplaceFunctional_eq (lamP M₁ R : ℝ) {g : E3 → ℝ≥0∞} (hg : Measurable g) :
    (mcpProcessLaw lamP M₁ R).laplaceFunctional Prod.snd g =
      (ENNReal.expNeg (ENNReal.ofReal lamP * ∫⁻ z : E3,
        1 - (ENNReal.expNeg (ENNReal.ofReal (M₁ / ((4 / 3) * Real.pi * R ^ 3)) *
          ∫⁻ y in Metric.ball z R, 1 - (ENNReal.expNeg (g y) : ℝ≥0∞)) : ℝ≥0∞) ∂volume) : ℝ≥0∞) :=
  lintegral_clusterCox_laplace_eq (fun _ hs ↦ measurable_volume_inter_ball hs R)
    (measurable_mcpDirectingMeasure M₁ R)
    (fun ω ↦ by rw [mcpDirectingMeasure_def]; simp [mcpOffspringKernel_def])
    (isCoxProcess_mcpProcessLaw lamP M₁ R) hg

/-- Callback-free Laplace functional of the self-hole 3D MCP-H `mcphSelfHoleProcessLaw lamP M₂ R r₀`
for any measurable test function `g : E3 → ℝ≥0∞`. -/
theorem mcphSelfHoleProcessLaw_laplaceFunctional_eq (lamP M₂ R r₀ : ℝ)
    {g : E3 → ℝ≥0∞} (hg : Measurable g) :
    (mcphSelfHoleProcessLaw lamP M₂ R r₀).laplaceFunctional Prod.snd g =
      (ENNReal.expNeg (ENNReal.ofReal lamP * ∫⁻ z : E3,
        1 - (ENNReal.expNeg (ENNReal.ofReal (M₂ / ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))) *
          ∫⁻ y in Metric.ball z R \ Metric.ball z r₀,
            1 - (ENNReal.expNeg (g y) : ℝ≥0∞)) : ℝ≥0∞) ∂volume) : ℝ≥0∞) :=
  lintegral_clusterCox_laplace_eq (fun _ hs ↦ measurable_volume_inter_annulus hs R r₀)
    (measurable_mcphSelfHoleDirectingMeasure M₂ R r₀)
    (fun ω ↦ by rw [mcphSelfHoleDirectingMeasure_def]; simp [mcphSelfHoleKernel_def])
    (isCoxProcess_mcphSelfHoleProcessLaw lamP M₂ R r₀) hg

private lemma lintegral_tprodPts_ennreal_eq_laplaceFunctional_of_ae
    {P : Measure (PointConfig E3 × Measure E3)}
    (hae : ∀ᵐ p ∂P, (PointConfig.ofMeasure p.2).toMeasure = p.2)
    {u : E3 → ℝ≥0∞} (hu_meas : Measurable u) (hu_le : ∀ y, u y ≤ 1) :
    ∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts u ∂P =
      P.laplaceFunctional Prod.snd (fun y ↦ (-ENNReal.log (u y)).toENNReal) := by
  rw [Measure.laplaceFunctional_def]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with p hp
  rw [PointConfig.tprodPts_eq_expNeg_lintegral_of_le_one (PointConfig.ofMeasure p.2)
    hu_meas hu_le, hp]

private lemma lintegral_tprodPts_eq_laplaceFunctional_of_ae
    {P : Measure (PointConfig E3 × Measure E3)}
    (hae : ∀ᵐ p ∂P, (PointConfig.ofMeasure p.2).toMeasure = p.2)
    {v : E3 → ℝ} (hv_meas : Measurable v) (hv_le : ∀ y, v y ≤ 1) :
    ∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts (fun y ↦ ENNReal.ofReal (v y)) ∂P =
      P.laplaceFunctional Prod.snd (fun y ↦ (-ENNReal.log (ENNReal.ofReal (v y))).toENNReal) :=
  lintegral_tprodPts_ennreal_eq_laplaceFunctional_of_ae hae
    (ENNReal.measurable_ofReal.comp hv_meas) (fun y ↦ ENNReal.ofReal_le_one.mpr (hv_le y))

private lemma lintegral_clusterCox_pgfl_of_kernel
    {lamP M V : ℝ} (hlam : 0 ≤ lamP) (hM : 0 ≤ M) (hV : 0 < V)
    {K : E3 → Set E3} (hK_meas : ∀ z : E3, MeasurableSet (K z))
    (hK_fin : ∀ z : E3, volume (K z) ≠ ∞)
    (hK_vol : ∀ z : E3, volume.real (K z) = V)
    (hK_inter : ∀ s : Set E3, MeasurableSet s → Measurable fun z : E3 ↦ volume (s ∩ K z))
    {Λ : PointConfig E3 → Measure E3} (hΛ : Measurable Λ)
    (hΛ_def : ∀ ω : PointConfig E3, Λ ω =
      Measure.sum fun x : ω.pts ↦ ENNReal.ofReal (M / V) • volume.restrict (K x.1))
    {P : Measure (PointConfig E3 × Measure E3)}
    (hP_def : P = (parentPoissonLaw lamP).compProd (locallyFinitePoissonKernel.comap Λ hΛ))
    (hCox : IsCoxProcess P Prod.snd (Λ ∘ Prod.fst))
    {v : E3 → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_le : ∀ y, v y ≤ 1)
    (hint : Integrable (fun z : E3 ↦
      1 - Real.exp (-M * (1 - V⁻¹ * ∫ y in K z, v y))) volume) :
    P.laplaceFunctional Prod.snd (fun y ↦ (-ENNReal.log (ENNReal.ofReal (v y))).toENNReal) =
      ENNReal.ofReal (Real.exp (-lamP * ∫ z : E3,
        1 - Real.exp (-M * (1 - V⁻¹ * ∫ y in K z, v y)))) := by
  have hf := measurable_neg_log_ofReal hv_meas
  rw [hP_def, lintegral_clusterCox_laplace_eq hK_inter hΛ hΛ_def (hP_def ▸ hCox) hf]
  have hinner (z : E3) :
      ENNReal.ofReal (M / V) *
        ∫⁻ y in K z, 1 - (ENNReal.expNeg ((-ENNReal.log (ENNReal.ofReal (v y))).toENNReal) : ℝ≥0∞) =
        ENNReal.ofReal (M * (1 - V⁻¹ * ∫ y in K z, v y)) := by
    simp_rw [one_sub_expNeg_neg_log_ofReal (hv_nonneg _) (hv_le _)]
    have hv_int : IntegrableOn v (K z) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hK_fin z)).mono' hv_meas.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hv_nonneg y)]; exact hv_le y)
    have hint_on : IntegrableOn (fun y ↦ 1 - v y) (K z) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hK_fin z)).sub hv_int
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_of_all _ fun y ↦ sub_nonneg.mpr (hv_le y)),
      ← ENNReal.ofReal_mul (by positivity),
      integral_sub (integrableOn_const (C := (1 : ℝ)) (hs := hK_fin z)) hv_int,
      setIntegral_const, smul_eq_mul, mul_one, hK_vol z]
    congr 1
    field_simp [hV.ne']
  simp_rw [hinner]
  have hnonneg (z : E3) : 0 ≤ 1 - Real.exp (-M * (1 - V⁻¹ * ∫ y in K z, v y)) := by
    rw [sub_nonneg, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    refine mul_nonneg hM (sub_nonneg.mpr ?_)
    have hv_int : IntegrableOn v (K z) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hK_fin z)).mono' hv_meas.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hv_nonneg y)]; exact hv_le y)
    have hv_leV : (∫ y in K z, v y) ≤ V := by
      calc (∫ y in K z, v y) ≤ ∫ _ in K z, (1 : ℝ) :=
            setIntegral_mono_on hv_int (integrableOn_const (C := (1 : ℝ)) (hs := hK_fin z))
              (hK_meas z) fun y _ ↦ hv_le y
        _ = V := by rw [setIntegral_const, smul_eq_mul, mul_one, hK_vol z]
    calc V⁻¹ * ∫ y in K z, v y ≤ V⁻¹ * V := mul_le_mul_of_nonneg_left hv_leV (by positivity)
      _ = 1 := inv_mul_cancel₀ hV.ne'
  have houter (z : E3) :
      1 - (ENNReal.expNeg (ENNReal.ofReal (M * (1 - V⁻¹ * ∫ y in K z, v y))) : ℝ≥0∞) =
        ENNReal.ofReal (1 - Real.exp (-M * (1 - V⁻¹ * ∫ y in K z, v y))) := by
    have harg : 0 ≤ M * (1 - V⁻¹ * ∫ y in K z, v y) := by
      have := hnonneg z; rw [sub_nonneg, Real.exp_le_one_iff] at this; linarith
    rw [expNeg_ofReal_eq harg, ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one,
      neg_mul]
  simp_rw [houter]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    ← ENNReal.ofReal_mul hlam,
    expNeg_ofReal_eq (mul_nonneg hlam (integral_nonneg hnonneg)), neg_mul]

/-- **3D MCP PGFL Laplace-Functional Theorem**: for any measurable test function `v : E3 → ℝ`
taking values in `[0, 1]`, the Laplace functional of `mcpProcessLaw lamP M₁ R` at
`y ↦ (-ENNReal.log (ENNReal.ofReal (v y))).toENNReal` equals
`ENNReal.ofReal (mcpPgflClosedForm lamP M₁ R v)`. -/
theorem laplaceFunctional_mcpProcessLaw_eq_mcpPgflClosedForm
    {lamP M₁ R : ℝ} (hlam : 0 ≤ lamP) (hM₁ : 0 ≤ M₁) (hR : 0 < R)
    {v : E3 → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_le : ∀ y, v y ≤ 1)
    (hint : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₁ * (1 - ((4 / 3) * Real.pi * R ^ 3)⁻¹ *
        ∫ y in Metric.ball z R, v y))) volume) :
    (mcpProcessLaw lamP M₁ R).laplaceFunctional Prod.snd
      (fun y ↦ (-ENNReal.log (ENNReal.ofReal (v y))).toENNReal) =
      ENNReal.ofReal (mcpPgflClosedForm lamP M₁ R v) := by
  rw [mcpPgflClosedForm_def]
  exact lintegral_clusterCox_pgfl_of_kernel hlam hM₁ (by positivity)
    (fun _ ↦ Metric.isOpen_ball.measurableSet) (fun _ ↦ measure_ball_lt_top.ne)
    (fun z ↦ volume_real_ball_three z hR.le) (fun _ hs ↦ measurable_volume_inter_ball hs R)
    (measurable_mcpDirectingMeasure M₁ R)
    (fun ω ↦ by rw [mcpDirectingMeasure_def]; simp [mcpOffspringKernel_def])
    (mcpProcessLaw_def lamP M₁ R) (isCoxProcess_mcpProcessLaw lamP M₁ R)
    hv_meas hv_nonneg hv_le hint

/-- **3D MCP-H Self-Hole PGFL Laplace-Functional Theorem**: for any measurable test function
`v : E3 → ℝ` taking values in `[0, 1]`, the Laplace functional of `mcphSelfHoleProcessLaw` at
`y ↦ (-ENNReal.log (ENNReal.ofReal (v y))).toENNReal` equals
`ENNReal.ofReal (mcphUpperPgflClosedForm lamP M₂ R r₀ v)`. -/
theorem laplaceFunctional_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm
    {lamP M₂ R r₀ : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 ≤ r₀) (hR : r₀ < R)
    {v : E3 → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_le : ∀ y, v y ≤ 1)
    (hint : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₂ * (1 - ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))⁻¹ *
        ∫ y in Metric.ball z R \ Metric.ball z r₀, v y))) volume) :
    (mcphSelfHoleProcessLaw lamP M₂ R r₀).laplaceFunctional Prod.snd
      (fun y ↦ (-ENNReal.log (ENNReal.ofReal (v y))).toENNReal) =
      ENNReal.ofReal (mcphUpperPgflClosedForm lamP M₂ R r₀ v) := by
  have hdiff_pos : 0 < R ^ 3 - r₀ ^ 3 := sub_pos.mpr (pow_lt_pow_left₀ hR hr₀ (by norm_num))
  rw [mcphUpperPgflClosedForm_def]
  exact lintegral_clusterCox_pgfl_of_kernel hlam hM₂ (by positivity)
    (fun _ ↦ Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
    (fun _ ↦ ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne)
    (fun z ↦ volume_real_annulus_three z hr₀ hR.le)
    (fun _ hs ↦ measurable_volume_inter_annulus hs R r₀)
    (measurable_mcphSelfHoleDirectingMeasure M₂ R r₀)
    (fun ω ↦ by rw [mcphSelfHoleDirectingMeasure_def]; simp [mcphSelfHoleKernel_def])
    (mcphSelfHoleProcessLaw_def lamP M₂ R r₀) (isCoxProcess_mcphSelfHoleProcessLaw lamP M₂ R r₀)
    hv_meas hv_nonneg hv_le hint

/-- **3D MCP Product-Functional PGFL Theorem**: for any measurable test function `v : E3 → ℝ`
taking values in `[0, 1]`, the expected configuration product
`∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts (fun y ↦ ENNReal.ofReal (v y)) ∂mcpProcessLaw`
equals `ENNReal.ofReal (mcpPgflClosedForm lamP M₁ R v)`. -/
theorem tprodPts_pgfl_mcpProcessLaw_eq_mcpPgflClosedForm
    {lamP M₁ R : ℝ} (hlam : 0 ≤ lamP) (hM₁ : 0 ≤ M₁) (hR : 0 < R)
    {v : E3 → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_le : ∀ y, v y ≤ 1)
    (hint : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₁ * (1 - ((4 / 3) * Real.pi * R ^ 3)⁻¹ *
        ∫ y in Metric.ball z R, v y))) volume) :
    ∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts (fun y ↦ ENNReal.ofReal (v y))
        ∂mcpProcessLaw lamP M₁ R =
      ENNReal.ofReal (mcpPgflClosedForm lamP M₁ R v) := by
  rw [lintegral_tprodPts_eq_laplaceFunctional_of_ae
    (ae_toMeasure_ofMeasure_mcpProcessLaw lamP M₁ R) hv_meas hv_le]
  exact laplaceFunctional_mcpProcessLaw_eq_mcpPgflClosedForm
    hlam hM₁ hR hv_meas hv_nonneg hv_le hint

/-- **3D MCP-H Self-Hole Product-Functional PGFL Theorem**: for any measurable test function
`v : E3 → ℝ` taking values in `[0, 1]`, the expected configuration product under
`mcphSelfHoleProcessLaw` equals `ENNReal.ofReal (mcphUpperPgflClosedForm lamP M₂ R r₀ v)`. -/
theorem tprodPts_pgfl_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm
    {lamP M₂ R r₀ : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 ≤ r₀) (hR : r₀ < R)
    {v : E3 → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_le : ∀ y, v y ≤ 1)
    (hint : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₂ * (1 - ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))⁻¹ *
        ∫ y in Metric.ball z R \ Metric.ball z r₀, v y))) volume) :
    ∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts (fun y ↦ ENNReal.ofReal (v y))
        ∂mcphSelfHoleProcessLaw lamP M₂ R r₀ =
      ENNReal.ofReal (mcphUpperPgflClosedForm lamP M₂ R r₀ v) := by
  rw [lintegral_tprodPts_eq_laplaceFunctional_of_ae
    (ae_toMeasure_ofMeasure_mcphSelfHoleProcessLaw lamP M₂ R r₀) hv_meas hv_le]
  exact laplaceFunctional_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm
    hlam hM₂ hr₀ hR hv_meas hv_nonneg hv_le hint

/-- **PGFL Comparison for Exact vs. Self-Hole MCP-H**: for any measurable `[0, 1]`-valued test
function `u : E3 → ℝ≥0∞`, the self-hole MCP-H PGFL lower-bounds the exact thinned MCP-H PGFL. -/
theorem exact_mcph_tprodPts_pgfl_ge_mcphUpper
    (lamP M₂ R r₀ : ℝ) {u : E3 → ℝ≥0∞} (hu_meas : Measurable u) (hu_le : ∀ y, u y ≤ 1) :
    ∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts u ∂mcphSelfHoleProcessLaw lamP M₂ R r₀ ≤
      ∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts u ∂mcphExactProcessLaw lamP M₂ R r₀ := by
  let f : E3 → ℝ≥0∞ := fun y ↦ (-ENNReal.log (u y)).toENNReal
  have hf : Measurable f :=
    EReal.continuous_toENNReal.measurable.comp (continuous_neg.measurable.comp hu_meas.ennreal_log)
  rw [lintegral_tprodPts_ennreal_eq_laplaceFunctional_of_ae
      (ae_toMeasure_ofMeasure_mcphSelfHoleProcessLaw lamP M₂ R r₀) hu_meas hu_le,
    lintegral_tprodPts_ennreal_eq_laplaceFunctional_of_ae
      (ae_toMeasure_ofMeasure_mcphExactProcessLaw lamP M₂ R r₀) hu_meas hu_le,
    (isCoxProcess_mcphSelfHoleProcessLaw lamP M₂ R r₀).laplaceFunctional_eq hf,
    (isCoxProcess_mcphExactProcessLaw lamP M₂ R r₀).laplaceFunctional_eq hf,
    mcphSelfHoleProcessLaw_def, mcphExactProcessLaw_def]
  simp only [Function.comp_apply]
  have hmSelf : Measurable fun p : PointConfig E3 × Measure E3 ↦
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
        ∂mcphSelfHoleDirectingMeasure M₂ R r₀ p.1) : ℝ≥0∞) :=
    (Measure.measurable_expNeg_lintegral measurable_id (by fun_prop)).comp
      ((measurable_mcphSelfHoleDirectingMeasure M₂ R r₀).comp measurable_fst)
  have hmExact : Measurable fun p : PointConfig E3 × Measure E3 ↦
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
        ∂mcphExactDirectingMeasure M₂ R r₀ p.1) : ℝ≥0∞) :=
    (Measure.measurable_expNeg_lintegral measurable_id (by fun_prop)).comp
      ((measurable_mcphExactDirectingMeasure M₂ R r₀).comp measurable_fst)
  rw [Measure.lintegral_compProd hmSelf, Measure.lintegral_compProd hmExact]
  simp only [lintegral_const, measure_univ, mul_one]
  refine lintegral_mono fun ω ↦ expNeg_antitone_ennreal ?_
  exact lintegral_mono' (mcphExactDirectingMeasure_le_selfHole M₂ R r₀ ω) le_rfl

/-- Unit-test normalization of `mcpPgflClosedForm` at `v ≡ 1`. -/
theorem mcpPgflClosedForm_one {lamP M₁ R : ℝ} (hR : 0 < R) :
    mcpPgflClosedForm lamP M₁ R (fun _ ↦ 1) = 1 := by
  have hvolR : (4 / 3) * Real.pi * R ^ 3 ≠ 0 := by positivity
  rw [mcpPgflClosedForm_def]
  simp only [setIntegral_const, smul_eq_mul, mul_one, volume_real_ball_three _ hR.le,
    inv_mul_cancel₀ hvolR, sub_self, mul_zero, Real.exp_zero, integral_zero]

/-- Unit-test normalization of `mcphUpperPgflClosedForm` at `v ≡ 1`. -/
theorem mcphUpperPgflClosedForm_one {lamP M₂ R r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    mcphUpperPgflClosedForm lamP M₂ R r₀ (fun _ ↦ 1) = 1 := by
  have hdiff_pos : 0 < R ^ 3 - r₀ ^ 3 := sub_pos.mpr (pow_lt_pow_left₀ hR hr₀ (by norm_num))
  have hvolAnn : (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3) ≠ 0 := by positivity
  rw [mcphUpperPgflClosedForm_def]
  simp only [setIntegral_const, smul_eq_mul, mul_one, volume_real_annulus_three _ hr₀ hR.le,
    inv_mul_cancel₀ hvolAnn, sub_self, mul_zero, Real.exp_zero, integral_zero]

/-! ### 4. Spherical Integral Reduction, Ball-Count Test & Exact Void-Probability Comparison -/

/-- **3D spherical integral reduction**: for any function `g : ℝ → ℝ`, integrating `z ↦ g ‖z‖`
against 3D Lebesgue measure on `E3 = EuclideanSpace ℝ (Fin 3)` equals
`4 * Real.pi * ∫ v in Ioi (0 : ℝ), g v * v ^ 2`. -/
theorem integral_radial_three (g : ℝ → ℝ) :
    ∫ z : E3, g ‖z‖ = 4 * Real.pi * ∫ v in Ioi (0 : ℝ), g v * v ^ 2 := by
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3) g]
  have hdim : Module.finrank ℝ E3 = 3 := by
    rw [finrank_euclideanSpace]; simp
  have hvol : volume.real (Metric.ball (0 : E3) 1) = (4 / 3) * Real.pi := by
    simpa using volume_real_ball_three (0 : E3) zero_le_one
  rw [hdim, hvol, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hconst : (3 : ℕ) * ((4 / 3) * Real.pi) = 4 * Real.pi := by norm_num; ring
  rw [hconst]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  simp [smul_eq_mul, mul_comm]

/-- Test function `ballCountLaplaceTest r θ` realizing the probability generating function
`G_N(θ) = E[θ ^ N]` of the point count inside `Metric.ball (0 : E3) r` via the Laplace functional,
including the void-probability endpoint `θ = 0` (`∞ · 1_{B(0, r)}`). -/
def ballCountLaplaceTest (r θ : ℝ) : E3 → ℝ≥0∞ :=
  (Metric.ball (0 : E3) r).indicator fun _ ↦
    if θ = 0 then ∞ else ENNReal.ofReal (-Real.log θ)

/-- Defining equation for `ballCountLaplaceTest`. -/
theorem ballCountLaplaceTest_def (r θ : ℝ) :
    ballCountLaplaceTest r θ =
      (Metric.ball (0 : E3) r).indicator fun _ ↦
        if θ = 0 then ∞ else ENNReal.ofReal (-Real.log θ) := by
  rw [ballCountLaplaceTest]

/-- Measurability of `ballCountLaplaceTest r θ`. -/
theorem measurable_ballCountLaplaceTest (r θ : ℝ) :
    Measurable (ballCountLaplaceTest r θ) := by
  rw [ballCountLaplaceTest_def]
  exact measurable_const.indicator Metric.isOpen_ball.measurableSet

/-- Simplification of `1 - expNeg (ballCountLaplaceTest r θ y)` for `θ ∈ [0, 1]`. -/
theorem one_sub_expNeg_ballCountLaplaceTest (r : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (fun y : E3 ↦ 1 - (ENNReal.expNeg (ballCountLaplaceTest r θ y) : ℝ≥0∞)) =
      (Metric.ball (0 : E3) r).indicator fun _ ↦ ENNReal.ofReal (1 - θ) := by
  ext y
  rw [ballCountLaplaceTest_def]
  by_cases hy : y ∈ Metric.ball (0 : E3) r
  · simp only [Set.indicator_of_mem hy]
    by_cases h0 : θ = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
      have hlog : 0 ≤ -Real.log θ := neg_nonneg.mpr (Real.log_nonpos hpos.le hθ1)
      rw [expNeg_ofReal_eq hlog, neg_neg, Real.exp_log hpos,
        ENNReal.ofReal_sub 1 hpos.le, ENNReal.ofReal_one]
  · simp [hy]

/-- **Void-Probability Lower Bound / Contact-CDF Upper Bound for Exact MCP-H**: since
`mcphExactDirectingMeasure M₂ R r₀ ω ≤ mcphSelfHoleDirectingMeasure M₂ R r₀ ω`, the self-hole
approximation has smaller or equal void probability on any measurable set `A` than the exact
thinned MCP-H process `mcphExactProcessLaw lamP M₂ R r₀`. -/
theorem exact_mcph_voidProb_ge_mcphUpper_voidProb
    (lamP M₂ R r₀ : ℝ) {A : Set E3} (hA : MeasurableSet A) :
    (mcphSelfHoleProcessLaw lamP M₂ R r₀).voidProb Prod.snd A ≤
      (mcphExactProcessLaw lamP M₂ R r₀).voidProb Prod.snd A := by
  rw [(isCoxProcess_mcphSelfHoleProcessLaw lamP M₂ R r₀).voidProb_eq hA,
    (isCoxProcess_mcphExactProcessLaw lamP M₂ R r₀).voidProb_eq hA,
    mcphSelfHoleProcessLaw_def, mcphExactProcessLaw_def]
  simp only [Function.comp_apply]
  have hmSelf : Measurable fun p : PointConfig E3 × Measure E3 ↦
      (ENNReal.expNeg (mcphSelfHoleDirectingMeasure M₂ R r₀ p.1 A) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (((Measure.measurable_coe hA).comp
        (measurable_mcphSelfHoleDirectingMeasure M₂ R r₀)).comp measurable_fst))
  have hmExact : Measurable fun p : PointConfig E3 × Measure E3 ↦
      (ENNReal.expNeg (mcphExactDirectingMeasure M₂ R r₀ p.1 A) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (((Measure.measurable_coe hA).comp
        (measurable_mcphExactDirectingMeasure M₂ R r₀)).comp measurable_fst))
  rw [Measure.lintegral_compProd hmSelf, Measure.lintegral_compProd hmExact]
  simp only [lintegral_const, measure_univ, mul_one]
  exact lintegral_mono fun ω ↦
    expNeg_antitone_ennreal (mcphExactDirectingMeasure_le_selfHole M₂ R r₀ ω A)

/-! ### 5. Compiled-Source Erratum Disproofs -/

/-- **Compiled Source Erratum Disproof**: integrating the 1D radial offspring density
`3 * ‖y‖ ^ 2 / R ^ 3` directly against 3D Lebesgue measure on `Metric.ball (0 : E3) 1` without
the spherical Jacobian `(4 * Real.pi * ‖y‖ ^ 2)⁻¹` yields `(12 / 5) * Real.pi ≠ 1` instead of
unit total probability `1`. -/
theorem radial_pdf_without_jacobian_ne_one :
    (∫ y in Metric.ball (0 : E3) 1, 3 * ‖y‖ ^ 2 / (1 : ℝ) ^ 3) = (12 / 5) * Real.pi ∧
      (12 / 5) * Real.pi ≠ 1 := by
  have heq : (∫ y in Metric.ball (0 : E3) 1, 3 * ‖y‖ ^ 2 / (1 : ℝ) ^ 3) =
      ∫ y : E3, (Set.Iio (1 : ℝ)).indicator (fun r ↦ 3 * r ^ 2 / (1 : ℝ) ^ 3) ‖y‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1; ext y
    by_cases hy : y ∈ Metric.ball (0 : E3) 1
    · have hyn : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      simp [hy, hyn]
    · have hyn : ¬ ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      simp [hy, hyn]
  rw [heq, integral_radial_three]
  have h1d : (∫ v in Ioi (0 : ℝ),
      (Set.Iio (1 : ℝ)).indicator (fun r ↦ 3 * r ^ 2 / (1 : ℝ) ^ 3) v * v ^ 2) =
      ∫ v in (0 : ℝ)..1, 3 * v ^ 4 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← integral_indicator measurableSet_Ioi,
      ← integral_indicator (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))]
    congr 1; ext v
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hv, Set.indicator_of_mem (Set.mem_Ioi.mpr hv.1),
        Set.indicator_of_mem (Set.mem_Iio.mpr hv.2)]
      ring
    · simp only [Set.mem_Ioo, not_and_or, not_lt] at hv
      rcases hv with hv0 | hv1
      · simp [not_lt.mpr hv0]
      · simp [not_lt.mpr hv1]
  rw [h1d]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (3 / 5) * t ^ 5) (3 * x ^ 4) x := by
    intro x _
    convert ((hasDerivAt_pow 5 x).const_mul (3 / 5 : ℝ)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 1)]
  norm_num
  refine ⟨by ring, ?_⟩
  have hpi := Real.two_le_pi
  linarith

/-- **Compiled Source Erratum Disproof**: integrating `mcpCondPdf 1 0 ‖y‖` over all of `E3`
without the spherical Jacobian `(4 * Real.pi * ‖y‖ ^ 2)⁻¹` gives `(12 / 5) * Real.pi`, so the
unnormalized PGFL integrand at `v ≡ 1` evaluates to `exp(-(1 - exp(-(1 - (12/5)π)))) ≠ 1`. -/
theorem pgfl_without_jacobian_ne_one :
    (∫ y : E3, mcpCondPdf 1 0 ‖y‖) = (12 / 5) * Real.pi ∧
      Real.exp (-1 * (1 - Real.exp (-1 * (1 - ∫ y : E3, mcpCondPdf 1 0 ‖y‖)))) ≠ 1 := by
  have heq : (∫ y : E3, mcpCondPdf 1 0 ‖y‖) =
      ∫ y in Metric.ball (0 : E3) 1, 3 * ‖y‖ ^ 2 / (1 : ℝ) ^ 3 := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1; ext y
    rw [mcpCondPdf_def]
    by_cases hy : y ∈ Metric.ball (0 : E3) 1
    · have hyn : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      simp [hy, norm_nonneg y, hyn]
    · have hyn : ¬ ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      simp [hy, hyn]
  rw [heq, radial_pdf_without_jacobian_ne_one.1]
  refine ⟨rfl, ?_⟩
  intro h1
  rw [Real.exp_eq_one_iff] at h1
  have hexp1 : Real.exp (-1 * (1 - (12 / 5) * Real.pi)) = 1 := by linarith
  rw [Real.exp_eq_one_iff] at hexp1
  have hpi := Real.two_le_pi
  linarith

/-- **Non-Radial PGFL Counterexample**: for the non-radial test function
`v(y) = if 0 < y 0 then 1 else 1 / 2` and cluster center `z = (10, 0, 0)` with `R = 1`, the true
3D uniform cluster average over `Metric.ball z 1` equals `1`, whereas integrating `v` against the
isotropic marginal density `mcpCondPdf 1 ‖z‖ ‖y‖ / (4 * Real.pi * ‖y‖ ^ 2)` over `E3` yields
`3 / 4 ≠ 1`. -/
theorem pgfl_nonradial_counterexample :
    let v : E3 → ℝ := fun y ↦ if 0 < y 0 then 1 else 1 / 2
    let z : E3 := EuclideanSpace.single 0 (10 : ℝ)
    ((4 / 3) * Real.pi * (1 : ℝ) ^ 3)⁻¹ * (∫ y in Metric.ball z 1, v y) = 1 ∧
      (∫ y : E3, v y * (mcpCondPdf 1 ‖z‖ ‖y‖ / (4 * Real.pi * ‖y‖ ^ 2))) = 3 / 4 ∧
      (1 : ℝ) ≠ 3 / 4 := by
  intro v z
  have hznorm : ‖z‖ = 10 := by simp [z]
  have hpart1 : ((4 / 3) * Real.pi * (1 : ℝ) ^ 3)⁻¹ * (∫ y in Metric.ball z 1, v y) = 1 := by
    have hcongr : (∫ y in Metric.ball z 1, v y) = ∫ _ in Metric.ball z 1, (1 : ℝ) := by
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
      have hdist : ‖y - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hcoord : |y 0 - z 0| ≤ ‖y - z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0
      have hz0 : z 0 = 10 := by simp [z]
      have hpos0 : 0 < y 0 := by linarith [(abs_lt.mp (hz0 ▸ hcoord.trans_lt hdist)).1]
      simp [v, hpos0]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, volume_real_ball_three z zero_le_one]
    exact inv_mul_cancel₀ (by positivity)
  let f : E3 → ℝ := fun y ↦ mcpCondPdf 1 ‖z‖ ‖y‖ / (4 * Real.pi * ‖y‖ ^ 2)
  have hf_int_eq : (∫ y : E3, f y) = 1 := by
    have hrad : (∫ y : E3, f y) =
        4 * Real.pi * ∫ r in Ioi (0 : ℝ), (mcpCondPdf 1 10 r / (4 * Real.pi * r ^ 2)) * r ^ 2 := by
      simpa [f, hznorm] using
        integral_radial_three (fun r ↦ mcpCondPdf 1 10 r / (4 * Real.pi * r ^ 2))
    rw [hrad, ← integral_const_mul]
    have hsimp : (∫ r in Ioi (0 : ℝ),
        4 * Real.pi * (mcpCondPdf 1 10 r / (4 * Real.pi * r ^ 2) * r ^ 2)) =
        ∫ r in Ioi (0 : ℝ), mcpCondPdf 1 10 r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hne1 : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      have hne2 : (r : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Set.mem_Ioi.mp hr).ne'
      calc 4 * Real.pi * (mcpCondPdf 1 10 r / (4 * Real.pi * r ^ 2) * r ^ 2)
          = mcpCondPdf 1 10 r * ((4 * Real.pi * r ^ 2) / (4 * Real.pi * r ^ 2)) := by ring
        _ = mcpCondPdf 1 10 r := by rw [div_self (mul_ne_zero hne1 hne2), mul_one]
    rw [hsimp]
    have hseg : (∫ r in Ioi (0 : ℝ), mcpCondPdf 1 10 r) =
        ∫ r in (9 : ℝ)..11, (3 / 40 : ℝ) * r * (r - 9) * (11 - r) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (9 : ℝ) ≤ 11),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← integral_indicator measurableSet_Ioi,
        ← integral_indicator (measurableSet_Ioo : MeasurableSet (Ioo (9 : ℝ) 11))]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (9 : ℝ))] with r hr9
      by_cases hmem : r ∈ Ioo (9 : ℝ) 11
      · have hpos : (0 : ℝ) < r := by linarith [hmem.1]
        have hlo : (10 - 1 : ℝ) ≤ r := by linarith [hmem.1]
        have hhi : r < 1 + 10 := by linarith [hmem.2]
        have hnle : ¬ (10 : ℝ) ≤ 1 := by norm_num
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos), Set.indicator_of_mem hmem]
        rw [mcpCondPdf_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnle h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hlo, hhi⟩))]
        ring
      · rw [Set.indicator_of_notMem hmem]
        by_cases hpos : r ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hpos, mcpCondPdf_def]
          have hnle : ¬ (10 : ℝ) ≤ 1 := by norm_num
          have hnot : ¬ ((10 - 1 : ℝ) ≤ r ∧ r < 1 + 10) := fun ⟨h1, h2⟩ ↦
            hmem ⟨lt_of_le_of_ne (by linarith) (Ne.symm hr9), by linarith⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnle h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        · rw [Set.indicator_of_notMem hpos]
    rw [hseg]
    let F : ℝ → ℝ := fun t ↦ (3 / 40) * (-(1 / 4) * t ^ 4 + (20 / 3) * t ^ 3 - (99 / 2) * t ^ 2)
    have hderiv : ∀ t ∈ uIcc (9 : ℝ) 11,
        HasDerivAt F ((3 / 40 : ℝ) * t * (t - 9) * (11 - t)) t := by
      intro t _
      have hd : HasDerivAt
          (fun x : ℝ ↦ -(1 / 4 : ℝ) * x ^ 4 + (20 / 3 : ℝ) * x ^ 3 - (99 / 2 : ℝ) * x ^ 2)
          (-(1 / 4 : ℝ) * (4 * t ^ 3) + (20 / 3 : ℝ) * (3 * t ^ 2) - (99 / 2 : ℝ) * (2 * t)) t := by
        have h4 := (hasDerivAt_pow 4 t).const_mul (-(1 / 4 : ℝ))
        have h3 := (hasDerivAt_pow 3 t).const_mul (20 / 3 : ℝ)
        have h2 := (hasDerivAt_pow 2 t).const_mul (99 / 2 : ℝ)
        convert (h4.add h3).sub h2 using 1
        ring
      convert hd.const_mul (3 / 40 : ℝ) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦
        (3 / 40 : ℝ) * t * (t - 9) * (11 - t)).intervalIntegrable 9 11)]
    dsimp only [F]
    norm_num
  have hf_meas : Measurable f := by
    have hpdf : Measurable fun r : ℝ ↦ mcpCondPdf 1 ‖z‖ r := by
      simp_rw [mcpCondPdf_def, hznorm]
      have hnle : ¬ (10 : ℝ) ≤ 1 := by norm_num
      simp only [hnle, ↓reduceIte]
      exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const)) (by fun_prop) measurable_const
    exact (hpdf.comp measurable_norm).div (by fun_prop)
  have hf_nonneg : ∀ y : E3, 0 ≤ f y := by
    intro y
    dsimp only [f]
    rw [mcpCondPdf_def, hznorm]
    have hnle : ¬ (10 : ℝ) ≤ 1 := by norm_num
    simp only [hnle, ↓reduceIte]
    split_ifs with hcond
    · have h1 : 0 ≤ 1 - 10 + ‖y‖ := by linarith [hcond.1]
      have h2 : 0 ≤ 1 + 10 - ‖y‖ := by linarith [hcond.2]
      positivity
    · simp
  have hf_int : Integrable f volume := by
    have hsupp : f = (Metric.ball (0 : E3) 11).indicator f := by
      ext y
      by_cases hy : y ∈ Metric.ball (0 : E3) 11
      · simp [hy]
      · have hyn : (11 : ℝ) ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have h0 : mcpCondPdf 1 ‖z‖ ‖y‖ = 0 := by
          rw [mcpCondPdf_def, hznorm]
          have hnle : ¬ (10 : ℝ) ≤ 1 := by norm_num
          have hnot : ¬ ((10 - 1 : ℝ) ≤ ‖y‖ ∧ ‖y‖ < 1 + 10) := fun h ↦ by linarith [h.2]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnle h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        simp [hy, f, h0]
    rw [hsupp, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
      hf_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nonneg y)]
    dsimp only [f]
    rw [mcpCondPdf_def, hznorm]
    have hnle : ¬ (10 : ℝ) ≤ 1 := by norm_num
    simp only [hnle, ↓reduceIte]
    split_ifs with hcond
    · have hlo : (9 : ℝ) ≤ ‖y‖ := by linarith [hcond.1]
      have hhi : ‖y‖ < 11 := by linarith [hcond.2]
      have hden_pos : 0 < 4 * Real.pi * ‖y‖ ^ 2 := by positivity
      rw [div_le_one hden_pos]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hprod : (1 - 10 + ‖y‖) * (1 + 10 - ‖y‖) ≤ 1 := by
        have hsq : 0 ≤ (‖y‖ - 10) ^ 2 := sq_nonneg _
        linarith
      have hnum_le : (3 / 4 : ℝ) * (‖y‖ * (1 - 10 + ‖y‖) * (1 + 10 - ‖y‖)) /
          ((1 : ℝ) ^ 3 * 10) ≤ 11 := by
        have h1 : ‖y‖ * ((1 - 10 + ‖y‖) * (1 + 10 - ‖y‖)) ≤ 11 * 1 :=
          mul_le_mul hhi.le hprod (by nlinarith) (by positivity)
        linarith
      have hden_ge : (11 : ℝ) ≤ 4 * Real.pi * ‖y‖ ^ 2 := by
        have hsq : (81 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith
        nlinarith
      exact hnum_le.trans hden_ge
    · norm_num
  have hv_meas : Measurable v :=
    Measurable.ite
      (measurableSet_lt measurable_const (Continuous.measurable (PiLp.continuous_apply 2 _ 0)))
      measurable_const measurable_const
  have hvf_int : Integrable (fun y : E3 ↦ v y * f y) volume := by
    refine hf_int.mono' (hv_meas.mul hf_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hf_nonneg y)]
    have hv_le1 : ‖v y‖ ≤ 1 := by
      dsimp only [v]
      split_ifs <;> norm_num
    calc ‖v y‖ * f y ≤ 1 * f y := mul_le_mul_of_nonneg_right hv_le1 (hf_nonneg y)
      _ = f y := one_mul _
  have hneg_eq : (∫ y : E3, v (-y) * f y) = ∫ y : E3, v y * f y := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure E3)).integral_comp
      (MeasurableEquiv.neg E3).measurableEmbedding (fun y : E3 ↦ v y * f y)
    simpa [f, norm_neg] using hcomp
  have hhyper : volume ({y : E3 | y 0 = 0} : Set E3) = 0 := by
    let φ : E3 →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ y 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let K : Submodule ℝ E3 := LinearMap.ker φ
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
      have h0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 0 := hmem
      simp at h0
    have hset : ({y : E3 | y 0 = 0} : Set E3) = (K : Set E3) := by ext y; rfl
    rw [hset]
    exact Measure.addHaar_submodule volume K hK_ne
  have hsum_ae : (fun y : E3 ↦ v y * f y + v (-y) * f y) =ᵐ[volume] fun y : E3 ↦ (3 / 2) * f y := by
    filter_upwards [compl_mem_ae_iff.mpr hhyper] with y hy
    rcases lt_or_gt_of_ne (hy : y 0 ≠ 0) with hlt | hgt
    · have hneg : 0 < (-y) 0 := by simp [hlt]
      simp only [v, not_lt.mpr hlt.le, ↓reduceIte, hneg]; ring
    · have hneg : ¬ 0 < (-y) 0 := by simp [hgt.le]
      simp only [v, hgt, ↓reduceIte, hneg]; ring
  have hvf_neg_int : Integrable (fun y : E3 ↦ v (-y) * f y) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure E3)).integrable_comp_emb
      (MeasurableEquiv.neg E3).measurableEmbedding (g := fun y : E3 ↦ v y * f y)
    have heq : (fun y : E3 ↦ v (-y) * f y) = (fun y : E3 ↦ v y * f y) ∘ Neg.neg := by
      ext y; simp [f, norm_neg]
    rw [heq]
    exact hcomp.mpr hvf_int
  have hpart2 : (∫ y : E3, v y * f y) = 3 / 4 := by
    have hadd : (∫ y : E3, v y * f y) + (∫ y : E3, v (-y) * f y) =
        ∫ y : E3, (3 / 2) * f y := by
      rw [← integral_add hvf_int hvf_neg_int]
      exact integral_congr_ae hsum_ae
    rw [hneg_eq, integral_const_mul, hf_int_eq, mul_one] at hadd
    linarith
  exact ⟨hpart1, hpart2, by norm_num⟩

/-! ### 6. Concrete Non-Degenerate Parameter Witness -/

/-- **Non-vacuity witness**: at concrete parameters `λ_p = 1`, `M₁ = 5`, `M₂ = 4`, `R = 2`,
`r₀ = 1`, `mcpProcessLaw`, `mcphSelfHoleProcessLaw`, and `mcphExactProcessLaw` are genuine
directed Cox processes with unit-normalized PGFLs and strictly positive directing cluster mass on
`Metric.ball 0 2`. -/
theorem exists_nondegenerate_mcp_and_mcph_coxProcess :
    ∃ (lamP M₁ M₂ R r₀ : ℝ), 0 < lamP ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < r₀ ∧ r₀ < R ∧
      IsCoxProcess (mcpProcessLaw lamP M₁ R) Prod.snd (mcpDirectingMeasure M₁ R ∘ Prod.fst) ∧
      IsCoxProcess (mcphSelfHoleProcessLaw lamP M₂ R r₀) Prod.snd
        (mcphSelfHoleDirectingMeasure M₂ R r₀ ∘ Prod.fst) ∧
      IsCoxProcess (mcphExactProcessLaw lamP M₂ R r₀) Prod.snd
        (mcphExactDirectingMeasure M₂ R r₀ ∘ Prod.fst) ∧
      mcpPgflClosedForm lamP M₁ R (fun _ ↦ 1) = 1 ∧
      mcphUpperPgflClosedForm lamP M₂ R r₀ (fun _ ↦ 1) = 1 ∧
      0 < mcpDirectingMeasure M₁ R (PointConfig.singleton 0) (Metric.ball 0 R) ∧
      0 < mcphSelfHoleDirectingMeasure M₂ R r₀ (PointConfig.singleton 0) (Metric.ball 0 R) ∧
      0 < mcphExactDirectingMeasure M₂ R r₀ (PointConfig.singleton 0) (Metric.ball 0 R) := by
  have hselfPos :
      0 < mcphSelfHoleDirectingMeasure 4 2 1 (PointConfig.singleton 0) (Metric.ball 0 2) := by
    rw [mcphSelfHoleDirectingMeasure_def, Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
    have hmem : (0 : E3) ∈ (PointConfig.singleton (0 : E3)).pts := by simp
    refine lt_of_lt_of_le ?_ (CompleteLattice.summable.le_tsum ⟨0, hmem⟩ (fun _ _ ↦ zero_le))
    rw [mcphSelfHoleKernel_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Set.inter_eq_right.mpr Set.sdiff_subset]
    have hpos : (0 : ℝ) < 4 / ((4 / 3) * Real.pi * (2 ^ 3 - 1 ^ 3)) := by positivity
    have hvol : volume (Metric.ball (0 : E3) 2 \ Metric.ball (0 : E3) 1) ≠ 0 := by
      intro h0
      have hr := volume_real_annulus_three (0 : E3) (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) ≤ 2)
      rw [Measure.real, h0, ENNReal.toReal_zero] at hr
      have hpi := Real.pi_pos
      linarith
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpos).ne' hvol
  have hexactEq :
      mcphExactDirectingMeasure 4 2 1 (PointConfig.singleton 0) (Metric.ball 0 2) =
        mcphSelfHoleDirectingMeasure 4 2 1 (PointConfig.singleton 0) (Metric.ball 0 2) := by
    rw [mcphExactDirectingMeasure_def, mcphSelfHoleDirectingMeasure_def,
      Measure.sum_apply _ Metric.isOpen_ball.measurableSet,
      Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
    refine tsum_congr fun x ↦ ?_
    have hx0 : x.1 = 0 := by simpa using x.2
    rw [mcphExactKernel_def, mcphSelfHoleKernel_def, hx0]
    have hunion : (⋃ z ∈ (PointConfig.singleton (0 : E3)).pts, Metric.ball z 1) =
        Metric.ball (0 : E3) 1 := by
      simp
    rw [hunion]
  refine ⟨1, 5, 4, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isCoxProcess_mcpProcessLaw 1 5 2, isCoxProcess_mcphSelfHoleProcessLaw 1 4 2 1,
    isCoxProcess_mcphExactProcessLaw 1 4 2 1,
    mcpPgflClosedForm_one (by norm_num), mcphUpperPgflClosedForm_one (by norm_num) (by norm_num),
    ?_, hselfPos, hexactEq ▸ hselfPos⟩
  rw [mcpDirectingMeasure_def, Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
  have hmem : (0 : E3) ∈ (PointConfig.singleton (0 : E3)).pts := by simp
  refine lt_of_lt_of_le ?_ (CompleteLattice.summable.le_tsum ⟨0, hmem⟩ (fun _ _ ↦ zero_le))
  rw [mcpOffspringKernel_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_self,
    EuclideanSpace.volume_ball_fin_three]
  have hpos : (0 : ℝ) < 5 / ((4 / 3) * Real.pi * 2 ^ 3) := by positivity
  have hvolpos : (0 : ℝ≥0∞) < ENNReal.ofReal 2 ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    positivity
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpos).ne' hvolpos.ne'

end

end Papers.arxiv_2210_06065
