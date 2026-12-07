module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v3),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00081.UnivariateRV

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multivariate Regular Variation for Independent Coordinates

Standard coordinate unit vectors on the Euclidean unit sphere $\mathbb{S}^{d-1}$, axis-supported
spectral probability measures and their half-space limit measure evaluations, and multivariate
regular variation for random vectors in $\mathbb{R}^d$ with independent regularly varying
coordinates in Section 3.3 of Julian Gerstenberg, Ralph Neininger, and Denis Spiegel, *On
solutions of the distributional Bellman equation* (`arXiv:2202.00081v3`), formalized in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2202_00081.posSphereVec`,
  `Papers.arxiv_2202_00081.negSphereVec`,
  `Papers.arxiv_2202_00081.posSphereVec_apply`,
  `Papers.arxiv_2202_00081.negSphereVec_apply`: signed standard coordinate unit vectors on
  $\mathbb{S}^{d-1}$ and their coordinate evaluations.
- `Papers.arxiv_2202_00081.axisSpectralMeasure`,
  `Papers.arxiv_2202_00081.isProbabilityMeasure_axisSpectralMeasure`,
  `Papers.arxiv_2202_00081.integral_axisSpectralMeasure`,
  `Papers.arxiv_2202_00081.mrvLimitMeasure_axisSpectralMeasure_Ioi`,
  `Papers.arxiv_2202_00081.mrvLimitMeasure_axisSpectralMeasure_Iio`: axis-supported spectral
  probability measure on $\mathbb{S}^{d-1}$, spherical integral formula, and polar limit measure
  evaluations on coordinate half-spaces $\{x \in \mathbb{R}^d \mid 1 < x_j\}$ and
  $\{x \in \mathbb{R}^d \mid x_j < -1\}$.
- `Papers.arxiv_2202_00081.tendsto_norm_piLp_div_of_indep`,
  `Papers.arxiv_2202_00081.tendsto_evalOnUnitDirection_of_indep`,
  `Papers.arxiv_2202_00081.isMultivariateRegularlyVarying_of_indep`: radial tail asymptotics,
  spherical test-function convergence, and polar multivariate regular variation for independent
  regularly varying coordinates.

## Source correspondence

- `on_solutions_to_distributional_bellmann_equations_arxiv.tex`
  (Section 3.3, `sec:regularly_varying_tails`, `arXiv:2202.00081v3`):
  - Radial norm tail asymptotic (`eq:betrag`): `tendsto_norm_piLp_div_of_indep`.
  - Axis spectral measure, spherical test-function limit, and multivariate regular variation of
    independent coordinate vectors: `axisSpectralMeasure`,
    `isProbabilityMeasure_axisSpectralMeasure`, `integral_axisSpectralMeasure`,
    `tendsto_evalOnUnitDirection_of_indep`, `isMultivariateRegularlyVarying_of_indep`.
  - Coordinate half-space evaluations of the limit measure:
    `mrvLimitMeasure_axisSpectralMeasure_Ioi`, `mrvLimitMeasure_axisSpectralMeasure_Iio`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_00081

/-! ### 1. Standard Coordinate Unit Vectors on the Euclidean Sphere -/

section SphereUnitVectors

/-- Standard positive coordinate unit vector $+e_j \in \mathbb{S}^{d-1}$. -/
noncomputable def posSphereVec {d : ℕ} (j : Fin d) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single j (1 : ℝ), by simp⟩

/-- Standard negative coordinate unit vector $-e_j \in \mathbb{S}^{d-1}$. -/
noncomputable def negSphereVec {d : ℕ} (j : Fin d) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨-EuclideanSpace.single j (1 : ℝ), by simp⟩

/-- Definitional unfolding of `posSphereVec` in $\mathbb{R}^d$. -/
lemma posSphereVec_def {d : ℕ} (j : Fin d) :
    (posSphereVec j : EuclideanSpace ℝ (Fin d)) = EuclideanSpace.single j (1 : ℝ) := rfl

/-- Definitional unfolding of `negSphereVec` in $\mathbb{R}^d$. -/
lemma negSphereVec_def {d : ℕ} (j : Fin d) :
    (negSphereVec j : EuclideanSpace ℝ (Fin d)) = -EuclideanSpace.single j (1 : ℝ) := rfl

/-- Coordinate evaluation of `posSphereVec j`. -/
@[simp]
lemma posSphereVec_apply {d : ℕ} (j i : Fin d) :
    (posSphereVec j : EuclideanSpace ℝ (Fin d)) i = if i = j then 1 else 0 := by
  simp [posSphereVec, PiLp.single_apply]

/-- Coordinate evaluation of `negSphereVec j`. -/
@[simp]
lemma negSphereVec_apply {d : ℕ} (j i : Fin d) :
    (negSphereVec j : EuclideanSpace ℝ (Fin d)) i = if i = j then -1 else 0 := by
  split_ifs with h <;> simp [negSphereVec, h]

end SphereUnitVectors

/-! ### 2. Axis Spectral Probability Measure and Half-Space Limit Measure Evaluations -/

section AxisSpectralMeasure

/-- Axis-supported spectral measure on $\mathbb{S}^{d-1}$ with weights
$q_j c_j / \sum_k c_k$ at $+e_j$ and $(1 - q_j) c_j / \sum_k c_k$ at $-e_j$. -/
noncomputable def axisSpectralMeasure (d : ℕ) (q c : Fin d → ℝ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ∑ j : Fin d,
    (ENNReal.ofReal (q j * c j / ∑ k, c k) • Measure.dirac (posSphereVec j) +
      ENNReal.ofReal ((1 - q j) * c j / ∑ k, c k) • Measure.dirac (negSphereVec j))

/-- Definitional unfolding of `axisSpectralMeasure`. -/
lemma axisSpectralMeasure_def (d : ℕ) (q c : Fin d → ℝ) :
    axisSpectralMeasure d q c =
      ∑ j : Fin d,
        (ENNReal.ofReal (q j * c j / ∑ k, c k) • Measure.dirac (posSphereVec j) +
          ENNReal.ofReal ((1 - q j) * c j / ∑ k, c k) • Measure.dirac (negSphereVec j)) := rfl

private lemma axisSpectralMeasure_weights_nonneg {d : ℕ} {q c : Fin d → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (hc0 : ∀ j, 0 ≤ c j) (j : Fin d) :
    0 ≤ q j * c j / ∑ k, c k ∧ 0 ≤ (1 - q j) * c j / ∑ k, c k := by
  have hsum : 0 ≤ ∑ k : Fin d, c k := Finset.sum_nonneg fun k _ ↦ hc0 k
  exact ⟨div_nonneg (mul_nonneg (hq0 j) (hc0 j)) hsum,
    div_nonneg (mul_nonneg (sub_nonneg.mpr (hq1 j)) (hc0 j)) hsum⟩

/-- Under $q_j \in [0, 1]$, $c_j \ge 0$, and $\sum_j c_j > 0$, `axisSpectralMeasure d q c` is a
probability measure on $\mathbb{S}^{d-1}$. -/
theorem isProbabilityMeasure_axisSpectralMeasure {d : ℕ} {q c : Fin d → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (hc0 : ∀ j, 0 ≤ c j)
    (hc_pos : 0 < ∑ j : Fin d, c j) :
    IsProbabilityMeasure (axisSpectralMeasure d q c) := by
  refine ⟨?_⟩
  rw [axisSpectralMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  have hterm : ∀ j : Fin d,
      (ENNReal.ofReal (q j * c j / ∑ k, c k) • Measure.dirac (posSphereVec j) +
        ENNReal.ofReal ((1 - q j) * c j / ∑ k, c k) • Measure.dirac (negSphereVec j)) Set.univ =
      ENNReal.ofReal (c j / ∑ k, c k) := fun j ↦ by
    obtain ⟨hw1, hw2⟩ := axisSpectralMeasure_weights_nonneg hq0 hq1 hc0 j
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add hw1 hw2]
    congr 1
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (hc0 j) hc_pos.le,
    ← Finset.sum_div, div_self hc_pos.ne', ENNReal.ofReal_one]

/-- Integration of a bounded continuous spherical function against `axisSpectralMeasure d q c`. -/
theorem integral_axisSpectralMeasure {d : ℕ} {q c : Fin d → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (hc0 : ∀ j, 0 ≤ c j)
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ) :
    ∫ θ, f θ ∂axisSpectralMeasure d q c =
      ∑ j : Fin d,
        ((q j * c j / ∑ k, c k) * f (posSphereVec j) +
          ((1 - q j) * c j / ∑ k, c k) * f (negSphereVec j)) := by
  let μ : Fin d → Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := fun j ↦
    ENNReal.ofReal (q j * c j / ∑ k, c k) • Measure.dirac (posSphereVec j) +
      ENNReal.ofReal ((1 - q j) * c j / ∑ k, c k) • Measure.dirac (negSphereVec j)
  have hfin : IsFiniteMeasure (Measure.sum μ) :=
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.add_lt_top.mpr
          ⟨by simp [ENNReal.ofReal_lt_top], by simp [ENNReal.ofReal_lt_top]⟩⟩
  have hint : ∀ (w : ℝ) (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      Integrable f (ENNReal.ofReal w • Measure.dirac θ₀) := fun w θ₀ ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal w • Measure.dirac θ₀) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    exact Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun θ ↦ f.norm_coe_le_norm θ)
  have hint_sum : Integrable f (Measure.sum μ) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun θ ↦ f.norm_coe_le_norm θ)
  rw [axisSpectralMeasure_def, ← Measure.sum_fintype, integral_sum_measure hint_sum, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨hw1, hw2⟩ := axisSpectralMeasure_weights_nonneg hq0 hq1 hc0 j
  dsimp only [μ]
  rw [integral_add_measure (hint _ _) (hint _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hw1,
    ENNReal.toReal_ofReal hw2]

private lemma lintegral_axisSpectralMeasure {d : ℕ} (q c : Fin d → ℝ)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ, g θ ∂axisSpectralMeasure d q c =
      ∑ j : Fin d,
        (ENNReal.ofReal (q j * c j / ∑ k, c k) * g (posSphereVec j) +
          ENNReal.ofReal ((1 - q j) * c j / ∑ k, c k) * g (negSphereVec j)) := by
  rw [axisSpectralMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hg, lintegral_dirac' _ hg, smul_eq_mul, smul_eq_mul]

private lemma mrvLimitMeasure_axisSpectralMeasure_apply {d : ℕ} {q c : Fin d → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (hc0 : ∀ j, 0 ≤ c j)
    (hc_pos : 0 < ∑ j : Fin d, c j) (α : ℝ)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    mrvLimitMeasure α (axisSpectralMeasure d q c) B =
      ∑ j : Fin d,
        (ENNReal.ofReal (q j * c j / ∑ k, c k) *
            radialMeasure α {r : ℝ | 0 < r ∧ polarMap d (r, posSphereVec j) ∈ B} +
          ENNReal.ofReal ((1 - q j) * c j / ∑ k, c k) *
            radialMeasure α {r : ℝ | 0 < r ∧ polarMap d (r, negSphereVec j) ∈ B}) := by
  have : IsProbabilityMeasure (axisSpectralMeasure d q c) :=
    isProbabilityMeasure_axisSpectralMeasure hq0 hq1 hc0 hc_pos
  have : SigmaFinite (radialMeasure α) := sigmaFinite_radialMeasure α
  let E : Set (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (polarMap d ⁻¹' B) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
  have hE : MeasurableSet E :=
    ((measurable_polarMap d) hB).inter (measurableSet_Ioi.prod MeasurableSet.univ)
  rw [mrvLimitMeasure_eq_prod_Ioi α (axisSpectralMeasure d q c) hB,
    Measure.prod_apply_symm hE,
    lintegral_axisSpectralMeasure q c (measurable_measure_prodMk_right hE)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpre_p : (fun r ↦ (r, posSphereVec j)) ⁻¹' E =
      {r : ℝ | 0 < r ∧ polarMap d (r, posSphereVec j) ∈ B} := by
    ext r; simp [E, and_comm]
  have hpre_n : (fun r ↦ (r, negSphereVec j)) ⁻¹' E =
      {r : ℝ | 0 < r ∧ polarMap d (r, negSphereVec j) ∈ B} := by
    ext r; simp [E, and_comm]
  rw [hpre_p, hpre_n]

private lemma polarMap_posSphereVec_apply {d : ℕ} (r : ℝ) (k j : Fin d) :
    (polarMap d (r, posSphereVec k)) j = if j = k then r else 0 := by
  change (r • (posSphereVec k : EuclideanSpace ℝ (Fin d))) j = _
  simp [posSphereVec_apply]

private lemma polarMap_negSphereVec_apply {d : ℕ} (r : ℝ) (k j : Fin d) :
    (polarMap d (r, negSphereVec k)) j = if j = k then -r else 0 := by
  change (r • (negSphereVec k : EuclideanSpace ℝ (Fin d))) j = _
  simp [negSphereVec_apply]

/-- The upper coordinate half-space $\{x \in \mathbb{R}^d \mid 1 < x_j\}$ has null frontier under
`mrvLimitMeasure α (axisSpectralMeasure d q c)`. -/
theorem mrvLimitMeasure_axisSpectralMeasure_frontier_Ioi {d : ℕ} {q c : Fin d → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (hc0 : ∀ j, 0 ≤ c j)
    (hc_pos : 0 < ∑ j : Fin d, c j) (α : ℝ) (j : Fin d) :
    mrvLimitMeasure α (axisSpectralMeasure d q c)
      (frontier {x : EuclideanSpace ℝ (Fin d) | 1 < x j}) = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < x j}
  let F : Set (EuclideanSpace ℝ (Fin d)) := {x | x j = 1}
  have hB_open : IsOpen B :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
  have hF_closed : IsClosed F :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const
  have hfront_sub : frontier B ⊆ F := by
    rw [hB_open.frontier_eq]
    rintro x ⟨hx_cl, hx_not⟩
    have hx_le : 1 ≤ x j :=
      (isClosed_le continuous_const
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)).closure_subset_iff.mpr
        (fun _ hw ↦ le_of_lt hw) hx_cl
    exact le_antisymm (not_lt.mp hx_not) hx_le
  refine measure_mono_null hfront_sub ?_
  rw [mrvLimitMeasure_axisSpectralMeasure_apply hq0 hq1 hc0 hc_pos α hF_closed.measurableSet]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hp : {r : ℝ | 0 < r ∧ polarMap d (r, posSphereVec k) ∈ F} ⊆ ({1} : Set ℝ) := by
    rintro r ⟨hr, hmem⟩
    simp only [F, polarMap_posSphereVec_apply, Set.mem_ofPred_eq] at hmem
    rw [Set.mem_singleton_iff]; split_ifs at hmem <;> linarith
  have hn : {r : ℝ | 0 < r ∧ polarMap d (r, negSphereVec k) ∈ F} = ∅ := by
    ext r; simp only [F, polarMap_negSphereVec_apply, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hr; split_ifs <;> linarith
  rw [measure_mono_null hp (radialMeasure_singleton α 1), hn, measure_empty, mul_zero, mul_zero,
    add_zero]

/-- The lower coordinate half-space $\{x \in \mathbb{R}^d \mid x_j < -1\}$ has null frontier under
`mrvLimitMeasure α (axisSpectralMeasure d q c)`. -/
theorem mrvLimitMeasure_axisSpectralMeasure_frontier_Iio {d : ℕ} {q c : Fin d → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (hc0 : ∀ j, 0 ≤ c j)
    (hc_pos : 0 < ∑ j : Fin d, c j) (α : ℝ) (j : Fin d) :
    mrvLimitMeasure α (axisSpectralMeasure d q c)
      (frontier {x : EuclideanSpace ℝ (Fin d) | x j < -1}) = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | x j < -1}
  let F : Set (EuclideanSpace ℝ (Fin d)) := {x | x j = -1}
  have hB_open : IsOpen B :=
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const
  have hF_closed : IsClosed F :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const
  have hfront_sub : frontier B ⊆ F := by
    rw [hB_open.frontier_eq]
    rintro x ⟨hx_cl, hx_not⟩
    have hx_le : x j ≤ -1 :=
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
        continuous_const).closure_subset_iff.mpr
        (fun _ hw ↦ le_of_lt hw) hx_cl
    exact le_antisymm hx_le (not_lt.mp hx_not)
  refine measure_mono_null hfront_sub ?_
  rw [mrvLimitMeasure_axisSpectralMeasure_apply hq0 hq1 hc0 hc_pos α hF_closed.measurableSet]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hp : {r : ℝ | 0 < r ∧ polarMap d (r, posSphereVec k) ∈ F} = ∅ := by
    ext r; simp only [F, polarMap_posSphereVec_apply, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hr; split_ifs <;> linarith
  have hn : {r : ℝ | 0 < r ∧ polarMap d (r, negSphereVec k) ∈ F} ⊆ ({1} : Set ℝ) := by
    rintro r ⟨hr, hmem⟩
    simp only [F, polarMap_negSphereVec_apply, Set.mem_ofPred_eq] at hmem
    rw [Set.mem_singleton_iff]; split_ifs at hmem <;> linarith
  rw [hp, measure_empty, measure_mono_null hn (radialMeasure_singleton α 1), mul_zero, mul_zero,
    add_zero]

/-- Evaluation of `mrvLimitMeasure α (axisSpectralMeasure d q c)` on the upper coordinate
half-space $\{x \in \mathbb{R}^d \mid 1 < x_j\}$. -/
theorem mrvLimitMeasure_axisSpectralMeasure_Ioi {d : ℕ} {q c : Fin d → ℝ} {α : ℝ}
    (hα : 0 < α) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (hc0 : ∀ j, 0 ≤ c j)
    (hc_pos : 0 < ∑ j : Fin d, c j) (j : Fin d) :
    (mrvLimitMeasure α (axisSpectralMeasure d q c)).real
      {x : EuclideanSpace ℝ (Fin d) | 1 < x j} = q j * c j / ∑ k : Fin d, c k := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < x j}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)).measurableSet
  rw [measureReal_def, mrvLimitMeasure_axisSpectralMeasure_apply hq0 hq1 hc0 hc_pos α hB_meas]
  have hp : ∀ k : Fin d, {r : ℝ | 0 < r ∧ polarMap d (r, posSphereVec k) ∈ B} =
      if k = j then Set.Ioi (1 : ℝ) else ∅ := fun k ↦ by
    ext r; simp only [B, polarMap_posSphereVec_apply, Set.mem_ofPred_eq]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte, Set.mem_Ioi]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨zero_lt_one.trans h, h⟩⟩
    · simp [Ne.symm hkj, hkj]
  have hn : ∀ k : Fin d, {r : ℝ | 0 < r ∧ polarMap d (r, negSphereVec k) ∈ B} = ∅ := fun k ↦ by
    ext r; simp only [B, polarMap_negSphereVec_apply, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hr; split_ifs <;> linarith
  simp_rw [hp, hn]
  have hrad1 : radialMeasure α (Set.Ioi (1 : ℝ)) = 1 := by
    rw [radialMeasure_Ioi hα zero_lt_one, Real.one_rpow, ENNReal.ofReal_one]
  have hsum : (∑ k : Fin d, (ENNReal.ofReal (q k * c k / ∑ m, c m) *
      radialMeasure α (if k = j then Set.Ioi (1 : ℝ) else ∅) +
      ENNReal.ofReal ((1 - q k) * c k / ∑ m, c m) * radialMeasure α ∅)) =
      ENNReal.ofReal (q j * c j / ∑ m, c m) := by
    rw [Finset.sum_eq_single j]
    · simp [hrad1]
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum, ENNReal.toReal_ofReal (axisSpectralMeasure_weights_nonneg hq0 hq1 hc0 j).1]

/-- Evaluation of `mrvLimitMeasure α (axisSpectralMeasure d q c)` on the lower coordinate
half-space $\{x \in \mathbb{R}^d \mid x_j < -1\}$. -/
theorem mrvLimitMeasure_axisSpectralMeasure_Iio {d : ℕ} {q c : Fin d → ℝ} {α : ℝ}
    (hα : 0 < α) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (hc0 : ∀ j, 0 ≤ c j)
    (hc_pos : 0 < ∑ j : Fin d, c j) (j : Fin d) :
    (mrvLimitMeasure α (axisSpectralMeasure d q c)).real
      {x : EuclideanSpace ℝ (Fin d) | x j < -1} = (1 - q j) * c j / ∑ k : Fin d, c k := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | x j < -1}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const).measurableSet
  rw [measureReal_def, mrvLimitMeasure_axisSpectralMeasure_apply hq0 hq1 hc0 hc_pos α hB_meas]
  have hp : ∀ k : Fin d, {r : ℝ | 0 < r ∧ polarMap d (r, posSphereVec k) ∈ B} = ∅ := fun k ↦ by
    ext r; simp only [B, polarMap_posSphereVec_apply, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hr; split_ifs <;> linarith
  have hn : ∀ k : Fin d, {r : ℝ | 0 < r ∧ polarMap d (r, negSphereVec k) ∈ B} =
      if k = j then Set.Ioi (1 : ℝ) else ∅ := fun k ↦ by
    ext r; simp only [B, polarMap_negSphereVec_apply, Set.mem_ofPred_eq]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte, neg_lt_neg_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨zero_lt_one.trans h, h⟩⟩
    · simp [Ne.symm hkj, hkj]
  simp_rw [hp, hn]
  have hrad1 : radialMeasure α (Set.Ioi (1 : ℝ)) = 1 := by
    rw [radialMeasure_Ioi hα zero_lt_one, Real.one_rpow, ENNReal.ofReal_one]
  have hsum : (∑ k : Fin d, (ENNReal.ofReal (q k * c k / ∑ m, c m) * radialMeasure α ∅ +
      ENNReal.ofReal ((1 - q k) * c k / ∑ m, c m) *
        radialMeasure α (if k = j then Set.Ioi (1 : ℝ) else ∅))) =
      ENNReal.ofReal ((1 - q j) * c j / ∑ m, c m) := by
    rw [Finset.sum_eq_single j]
    · simp [hrad1]
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum, ENNReal.toReal_ofReal (axisSpectralMeasure_weights_nonneg hq0 hq1 hc0 j).2]

end AxisSpectralMeasure

/-! ### 3. Independent-Coordinate Radial and Multivariate Regular Variation -/

section IndependentCoordinates

private lemma tendsto_rpow_mul_slowlyVarying_div {α r : ℝ} (hr : 0 < r) {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) :
    Tendsto (fun x ↦ ((r * x) ^ (-α) * L (r * x)) / (x ^ (-α) * L x))
      atTop (𝓝 (r ^ (-α))) := by
  have hm := (tendsto_const_nhds (x := r ^ (-α))).mul (hL.tendsto_div hr)
  rw [mul_one] at hm
  refine hm.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.mul_rpow hr.le hx.le, mul_div_mul_comm,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx (-α)).ne']

private lemma tendsto_measureReal_abs_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < |X ω|}) atTop (𝓝 0) := by
  let s : ℝ → Set Ω := fun x ↦ {ω | x < |X ω|}
  have hs_meas : ∀ x : ℝ, NullMeasurableSet (s x) P := fun x ↦
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)).nullMeasurableSet
  have hs_anti : Antitone s := fun x y hxy ω hω ↦ lt_of_le_of_lt hxy hω
  have hs_fin : ∃ x : ℝ, P (s x) ≠ ∞ := ⟨0, measure_ne_top P _⟩
  have hs_inter : (⋂ x : ℝ, s x) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, s, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact ⟨|X ω|, le_rfl⟩
  have ht := tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
  rw [hs_inter, measure_empty] at ht
  simpa [Function.comp_def, measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

private lemma tendsto_abs_tail_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {α : ℝ} {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) {X : Ω → ℝ} (hX : Measurable X) {q c : ℝ}
    (hpos : Tendsto (fun x ↦ P.real {ω | x < X ω} / (x ^ (-α) * L x)) atTop (𝓝 (q * c)))
    (hneg : Tendsto (fun x ↦ P.real {ω | X ω < -x} / (x ^ (-α) * L x)) atTop (𝓝 ((1 - q) * c)))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x ↦ P.real {ω | r * x < |X ω|} / (x ^ (-α) * L x))
      atTop (𝓝 (r ^ (-α) * c)) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (-α) * L x
  have h1 : Tendsto (fun y ↦ P.real {ω | y < |X ω|} / g y) atTop (𝓝 c) := by
    have hadd := hpos.add hneg
    rw [show q * c + (1 - q) * c = c by ring] at hadd
    refine hadd.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    have hdisj : Disjoint {ω | y < X ω} {ω | X ω < -y} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2; linarith
    have hunion : {ω | y < |X ω|} = {ω | y < X ω} ∪ {ω | X ω < -y} := by
      ext ω; simp [lt_abs, lt_neg]
    dsimp only
    rw [hunion, measureReal_union hdisj (measurableSet_lt hX measurable_const), add_div]
  have h1r := h1.comp (tendsto_id.const_mul_atTop hr)
  have hprod := (tendsto_rpow_mul_slowlyVarying_div (α := α) hr hL).mul h1r
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_id.const_mul_atTop hr).eventually hL.eventually_pos] with x hx hLrx
  have hgrx : g (r * x) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos (mul_pos hr hx) (-α)) hLrx).ne'
  dsimp only [Function.comp_apply, id_eq, g]
  rw [mul_comm]
  exact div_mul_div_cancel₀ hgrx

private lemma tendsto_pair_abs_tail_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {R : Fin d → Ω → ℝ}
    (hR_meas : ∀ j, Measurable (R j)) (hR_indep : iIndepFun R P)
    {α : ℝ} {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L) {q c : Fin d → ℝ}
    (hR_pos : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | x < R j ω} / (x ^ (-α) * L x)) atTop (𝓝 (q j * c j)))
    (hR_neg : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | R j ω < -x} / (x ^ (-α) * L x)) atTop (𝓝 ((1 - q j) * c j)))
    {j k : Fin d} (hjk : j ≠ k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x ↦ P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|}) /
      (x ^ (-α) * L x)) atTop (𝓝 0) := by
  have h1 := tendsto_abs_tail_div hL (hR_meas j) (hR_pos j) (hR_neg j) ha
  have h2 := (tendsto_measureReal_abs_gt_zero P (hR_meas k)).comp (tendsto_id.const_mul_atTop hb)
  have hprod := h1.mul h2
  rw [mul_zero] at hprod
  refine hprod.congr fun x ↦ ?_
  have hS : MeasurableSet {y : ℝ | a * x < |y|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hT : MeasurableSet {y : ℝ | b * x < |y|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hinter_meas : P ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|}) =
      P {ω | a * x < |R j ω|} * P {ω | b * x < |R k ω|} :=
    (hR_indep.indepFun hjk).measure_inter_preimage_eq_mul
      {y : ℝ | a * x < |y|} {y : ℝ | b * x < |y|} hS hT
  have hinter : P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|}) =
      P.real {ω | a * x < |R j ω|} * P.real {ω | b * x < |R k ω|} := by
    simp only [measureReal_def, hinter_meas, ENNReal.toReal_mul]
  dsimp only [Function.comp_apply, id_eq]
  rw [hinter, div_mul_eq_mul_div]

private lemma measureReal_biUnion_bonferroni {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) [IsFiniteMeasure P] (S : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ S, MeasurableSet (A i)) :
    ∑ j ∈ S, P.real (A j) -
        ∑ j ∈ S, ∑ k ∈ S, (if j = k then 0 else P.real (A j ∩ A k)) ≤
      P.real (⋃ j ∈ S, A j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hA_i : MeasurableSet (A i) := hA i (Finset.mem_insert_self i S)
    have hA_S : ∀ j ∈ S, MeasurableSet (A j) := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have hU_S : MeasurableSet (⋃ j ∈ S, A j) := Finset.measurableSet_biUnion S hA_S
    have hunion_eq : (⋃ j ∈ insert i S, A j) = A i ∪ ⋃ j ∈ S, A j := by
      ext ω
      simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨j, rfl | hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, hj, h⟩
      · rintro (h | ⟨j, hj, h⟩)
        · exact ⟨i, Or.inl rfl, h⟩
        · exact ⟨j, Or.inr hj, h⟩
    have hU := measureReal_union_add_inter (μ := P) (s := A i) hU_S (h₂ := measure_ne_top P _)
    rw [hunion_eq]
    have hinter_le : P.real (A i ∩ ⋃ j ∈ S, A j) ≤ ∑ j ∈ S, P.real (A i ∩ A j) := by
      rw [Set.inter_iUnion₂]
      exact measureReal_biUnion_finset_le S (fun j ↦ A i ∩ A j)
    have hsum_A : ∑ j ∈ insert i S, P.real (A j) = P.real (A i) + ∑ j ∈ S, P.real (A j) :=
      Finset.sum_insert hi
    have hsum_inter :
        ∑ j ∈ S, P.real (A i ∩ A j) +
          ∑ j ∈ S, ∑ k ∈ S, (if j = k then 0 else P.real (A j ∩ A k)) ≤
        ∑ j ∈ insert i S, ∑ k ∈ insert i S, (if j = k then 0 else P.real (A j ∩ A k)) := by
      rw [Finset.sum_insert hi]
      have hfirst : (∑ k ∈ insert i S, if i = k then 0 else P.real (A i ∩ A k)) =
          ∑ k ∈ S, P.real (A i ∩ A k) := by
        rw [Finset.sum_insert hi]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right (ne_of_mem_of_not_mem hk hi).symm]
      have hsecond : ∑ j ∈ S, ∑ k ∈ S, (if j = k then 0 else P.real (A j ∩ A k)) ≤
          ∑ j ∈ S, ∑ k ∈ insert i S, (if j = k then 0 else P.real (A j ∩ A k)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.sum_insert hi]
        have hnonneg : 0 ≤ if j = i then 0 else P.real (A j ∩ A i) := by
          split_ifs <;> [exact le_rfl; exact measureReal_nonneg]
        exact le_add_of_nonneg_left hnonneg
      rw [hfirst]
      exact add_le_add le_rfl hsecond
    linarith [ih hA_S]

private lemma sum_erase_le_card_mul {d : ℕ} (j : Fin d) (f : Fin d → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ k ∈ Finset.univ.erase j, f k ≤ b) :
    ∑ k ∈ Finset.univ.erase j, f k ≤ (d : ℝ) * b := by
  have hcard : ((Finset.univ.erase j).card : ℝ) ≤ d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_le.mpr (Nat.sub_le d 1)
  exact (Finset.sum_le_sum hf).trans (by simpa using mul_le_mul_of_nonneg_right hcard hb)

private lemma norm_gt_imp_exists_pair {d : ℕ} [NeZero d] (v : EuclideanSpace ℝ (Fin d))
    {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrv : r < ‖v‖) (hbound : ∀ j : Fin d, |v j| ≤ (1 - δ) * r) :
    ∃ j k : Fin d, j ≠ k ∧
      (1 / √(d : ℝ)) * r < |v j| ∧ (√(1 - (1 - δ) ^ 2) / √(d : ℝ)) * r < |v k| := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsq_lt : r ^ 2 < ∑ j : Fin d, (v j) ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]; exact sq_lt_sq' (by linarith) hrv
  by_contra! hno
  by_cases hall : ∀ j : Fin d, |v j| ≤ (1 / √(d : ℝ)) * r
  · have hterm : ∀ j : Fin d, (v j) ^ 2 ≤ r ^ 2 / (d : ℝ) := fun j ↦ by
      rw [← sq_abs]
      calc |v j| ^ 2 ≤ (1 / √(d : ℝ) * r) ^ 2 :=
            (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hall j)
        _ = r ^ 2 / (√(d : ℝ)) ^ 2 := by ring
        _ = r ^ 2 / (d : ℝ) := by rw [Real.sq_sqrt hd_pos.le]
    have hsum_le : ∑ j : Fin d, (v j) ^ 2 ≤ r ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hterm j).trans (by simp [mul_div_cancel₀ _ hd_pos.ne'])
    linarith
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hj₀_sq : (v j₀) ^ 2 ≤ (1 - δ) ^ 2 * r ^ 2 := by
      rw [← sq_abs]
      have hle := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by linarith) hr.le)).mpr (hbound j₀)
      linarith
    have hrem_pos : 0 < 1 - (1 - δ) ^ 2 := by nlinarith
    have hk_sq : ∀ k ∈ Finset.univ.erase j₀,
        (v k) ^ 2 ≤ (1 - (1 - δ) ^ 2) * r ^ 2 / (d : ℝ) := fun k hk ↦ by
      rw [← sq_abs]
      calc |v k| ^ 2 ≤ (√(1 - (1 - δ) ^ 2) / √(d : ℝ) * r) ^ 2 :=
            (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
              (hno j₀ k (Finset.ne_of_mem_erase hk).symm hj₀)
        _ = (√(1 - (1 - δ) ^ 2)) ^ 2 / (√(d : ℝ)) ^ 2 * r ^ 2 := by ring
        _ = (1 - (1 - δ) ^ 2) * r ^ 2 / (d : ℝ) := by
            rw [Real.sq_sqrt hrem_pos.le, Real.sq_sqrt hd_pos.le]; ring
    have hsum_le : ∑ k : Fin d, (v k) ^ 2 ≤ r ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (v k) ^ 2) (Finset.mem_univ j₀)]
      have hrem := sum_erase_le_card_mul j₀ (fun k ↦ (v k) ^ 2) (by positivity) hk_sq
      calc (v j₀) ^ 2 + ∑ k ∈ Finset.univ.erase j₀, (v k) ^ 2
          ≤ (1 - δ) ^ 2 * r ^ 2 + (d : ℝ) * ((1 - (1 - δ) ^ 2) * r ^ 2 / (d : ℝ)) :=
            add_le_add hj₀_sq hrem
        _ = r ^ 2 := by field_simp [hd_pos.ne']; ring
    linarith

private lemma dist_posSphereVec_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    {s ε x : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hx : 0 < x)
    (hvj : s * x < v j) (hv_other : ∀ k, k ≠ j → |v k| ≤ ε * x) (hv_ne : v ≠ 0) :
    dist (⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (posSphereVec j) ≤
      √((d : ℝ) ^ 2 * (ε / s) ^ 4 + (d : ℝ) * (ε / s) ^ 2) := by
  let θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]⟩
  change dist θ (posSphereVec j) ≤ _
  rw [Subtype.dist_eq, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hsx : 0 < s * x := mul_pos hs hx
  have hvj_le : v j ≤ ‖v‖ :=
    (le_abs_self (v j)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
  have hnorm_pos : 0 < ‖v‖ := hsx.trans (hvj.trans_le hvj_le)
  have hnorm_sq : (s * x) ^ 2 ≤ ‖v‖ ^ 2 :=
    (sq_le_sq₀ hsx.le hnorm_pos.le).mpr (hvj.trans_le hvj_le).le
  have hrem_sum : ∑ m ∈ Finset.univ.erase j, (v m) ^ 2 ≤ (d : ℝ) * (ε * x) ^ 2 :=
    sum_erase_le_card_mul j (fun m ↦ (v m) ^ 2) (by positivity) fun m hm ↦ by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hε hx.le)).mpr
        (hv_other m (Finset.ne_of_mem_erase hm))
  have hj_diff : 0 ≤ 1 - ‖v‖⁻¹ * v j := by rw [sub_nonneg, inv_mul_le_one₀ hnorm_pos]; exact hvj_le
  have hj_le : 1 - ‖v‖⁻¹ * v j ≤ (d : ℝ) * (ε / s) ^ 2 := by
    have hmul : (1 - ‖v‖⁻¹ * v j) * ‖v‖ ^ 2 ≤ (d : ℝ) * (ε * x) ^ 2 := by
      have h1 : (1 - ‖v‖⁻¹ * v j) * ‖v‖ ^ 2 = (‖v‖ - v j) * ‖v‖ := by field_simp [hnorm_pos.ne']
      have h2 : (‖v‖ - v j) * ‖v‖ ≤ (‖v‖ - v j) * (‖v‖ + v j) :=
        mul_le_mul_of_nonneg_left (by linarith [hsx.trans hvj]) (sub_nonneg.mpr hvj_le)
      have h3 : (‖v‖ - v j) * (‖v‖ + v j) = ∑ m ∈ Finset.univ.erase j, (v m) ^ 2 := by
        have hsq := EuclideanSpace.real_norm_sq_eq v
        rw [← Finset.add_sum_erase Finset.univ (fun m ↦ (v m) ^ 2) (Finset.mem_univ j)] at hsq
        linarith
      exact h1.symm ▸ (h2.trans (h3.symm ▸ hrem_sum))
    calc 1 - ‖v‖⁻¹ * v j
        ≤ ((d : ℝ) * (ε * x) ^ 2) / ‖v‖ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hnorm_pos)).mpr hmul
      _ ≤ ((d : ℝ) * (ε * x) ^ 2) / (s * x) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hsx) hnorm_sq
      _ = (d : ℝ) * (ε / s) ^ 2 := by field_simp [hs.ne', hx.ne']
  have hterm_j : ((θ : EuclideanSpace ℝ (Fin d)) j -
      (posSphereVec j : EuclideanSpace ℝ (Fin d)) j) ^ 2 ≤ (d : ℝ) ^ 2 * (ε / s) ^ 4 := by
    simp only [θ, PiLp.smul_apply, smul_eq_mul, posSphereVec_apply, ↓reduceIte]
    rw [← neg_sub, neg_sq]
    calc (1 - ‖v‖⁻¹ * v j) ^ 2
        ≤ ((d : ℝ) * (ε / s) ^ 2) ^ 2 := (sq_le_sq₀ hj_diff (by positivity)).mpr hj_le
      _ = (d : ℝ) ^ 2 * (ε / s) ^ 4 := by ring
  have hterm_other : ∑ k ∈ Finset.univ.erase j,
      ((θ : EuclideanSpace ℝ (Fin d)) k -
        (posSphereVec j : EuclideanSpace ℝ (Fin d)) k) ^ 2 ≤ (d : ℝ) * (ε / s) ^ 2 :=
    sum_erase_le_card_mul j _ (by positivity) fun k hk ↦ by
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      simp only [θ, PiLp.smul_apply, smul_eq_mul, posSphereVec_apply, hkj, ↓reduceIte, sub_zero]
      have hvk_sq : (v k) ^ 2 ≤ (ε * x) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hε hx.le)).mpr (hv_other k hkj)
      calc (‖v‖⁻¹ * v k) ^ 2 = (v k) ^ 2 / ‖v‖ ^ 2 := by ring
        _ ≤ (ε * x) ^ 2 / (s * x) ^ 2 :=
            div_le_div₀ (by positivity) hvk_sq (sq_pos_of_pos hsx) hnorm_sq
        _ = (ε / s) ^ 2 := by field_simp [hs.ne', hx.ne']
  exact add_le_add hterm_j hterm_other

private lemma dist_negSphereVec_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    {s ε x : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hx : 0 < x)
    (hvj : v j < -(s * x)) (hv_other : ∀ k, k ≠ j → |v k| ≤ ε * x) (hv_ne : v ≠ 0) :
    dist (⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (negSphereVec j) ≤
      √((d : ℝ) ^ 2 * (ε / s) ^ 4 + (d : ℝ) * (ε / s) ^ 2) := by
  have hneg := dist_posSphereVec_le (-v) j hs hε hx (by simp; linarith)
    (fun k hk ↦ by simpa using hv_other k hk) (neg_ne_zero.mpr hv_ne)
  refine le_trans (le_of_eq ?_) hneg
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1
  simp only [negSphereVec_def, posSphereVec_def, norm_neg, smul_neg, sub_neg_eq_add]
  abel

/-- Radial Euclidean norm tail asymptotic for a random vector in $\mathbb{R}^d$ with independent
regularly varying coordinates. -/
theorem tendsto_norm_piLp_div_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {R : Fin d → Ω → ℝ}
    (hR_meas : ∀ j, Measurable (R j)) (hR_indep : iIndepFun R P)
    {α : ℝ} (hα : 0 < α) {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    {q c : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c j) (hc_pos : 0 < ∑ j : Fin d, c j)
    (hR_pos : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | x < R j ω} / (x ^ (-α) * L x)) atTop (𝓝 (q j * c j)))
    (hR_neg : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | R j ω < -x} / (x ^ (-α) * L x)) atTop (𝓝 ((1 - q j) * c j))) :
    Tendsto (fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (fun j ↦ R j ω)‖} / (x ^ (-α) * L x))
      atTop (𝓝 (∑ j : Fin d, c j)) := by
  let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ WithLp.toLp 2 (fun j ↦ R j ω)
  let g : ℝ → ℝ := fun x ↦ x ^ (-α) * L x
  let C : ℝ := ∑ j : Fin d, c j
  have _ := hα; have _ := hq0; have _ := hq1; have _ := hc0; have _ := hc_pos
  have h_lower : Tendsto (fun x ↦ (∑ j : Fin d, P.real {ω | x < |R j ω|} -
      ∑ j : Fin d, ∑ k : Fin d,
        (if j = k then 0 else P.real ({ω | x < |R j ω|} ∩ {ω | x < |R k ω|}))) / g x)
      atTop (𝓝 C) := by
    have hsum1 : Tendsto (fun x ↦ ∑ j : Fin d, P.real {ω | x < |R j ω|} / g x) atTop (𝓝 C) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ by
        simpa [g] using tendsto_abs_tail_div hL (hR_meas j) (hR_pos j) (hR_neg j) one_pos
    have hsum2 : Tendsto (fun x ↦ ∑ j : Fin d, ∑ k : Fin d,
        (if j = k then 0 else P.real ({ω | x < |R j ω|} ∩ {ω | x < |R k ω|})) / g x)
        atTop (𝓝 0) := by
      have h : Tendsto (fun x ↦ ∑ j : Fin d, ∑ k : Fin d,
          (if j = k then 0 else P.real ({ω | x < |R j ω|} ∩ {ω | x < |R k ω|})) / g x)
          atTop (𝓝 (∑ _ : Fin d, ∑ _ : Fin d, (0 : ℝ))) :=
        tendsto_finsetSum Finset.univ fun j _ ↦
          tendsto_finsetSum Finset.univ fun k _ ↦ by
            by_cases hjk : j = k
            · subst hjk; simp
            · simp only [hjk, ↓reduceIte]
              simpa [g] using tendsto_pair_abs_tail_div hR_meas hR_indep hL hR_pos hR_neg hjk
                one_pos one_pos
      simpa using h
    have hsub := hsum1.sub hsum2
    rw [sub_zero] at hsub
    refine hsub.congr fun x ↦ ?_
    simp_rw [← Finset.sum_div, sub_div]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ (-α) * C) 0 :=
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))).mul
      continuousAt_const
  obtain ⟨δ₁, hδ₁, hδ₁_dist⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let δ : ℝ := min (1 / 2) (δ₁ / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hδ₁)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_lt : (1 - δ) ^ (-α) * C < C + ε / 2 := by
    have hd := hδ₁_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact
      (min_le_right _ _).trans_lt (half_lt_self hδ₁))
    rw [Real.dist_eq, sub_zero, Real.one_rpow, one_mul] at hd
    linarith [(abs_lt.mp hd).2]
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let a : ℝ := 1 / √(d : ℝ)
  let b : ℝ := √(1 - (1 - δ) ^ 2) / √(d : ℝ)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := div_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr hd_pos)
  have h_upper : Tendsto (fun x ↦ (∑ j : Fin d, P.real {ω | (1 - δ) * x < |R j ω|} +
      ∑ j : Fin d, ∑ k : Fin d,
        (if j = k then 0 else P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|}))) / g x)
      atTop (𝓝 ((1 - δ) ^ (-α) * C)) := by
    have hsum1 : Tendsto (fun x ↦ ∑ j : Fin d, P.real {ω | (1 - δ) * x < |R j ω|} / g x)
        atTop (𝓝 ((1 - δ) ^ (-α) * C)) := by
      have h := tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_abs_tail_div hL (hR_meas j) (hR_pos j) (hR_neg j) h1δ_pos
      simpa only [← Finset.mul_sum] using h
    have hsum2 : Tendsto (fun x ↦ ∑ j : Fin d, ∑ k : Fin d,
        (if j = k then 0 else P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|})) / g x)
        atTop (𝓝 0) := by
      have h : Tendsto (fun x ↦ ∑ j : Fin d, ∑ k : Fin d,
          (if j = k then 0 else P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|})) / g x)
          atTop (𝓝 (∑ _ : Fin d, ∑ _ : Fin d, (0 : ℝ))) :=
        tendsto_finsetSum Finset.univ fun j _ ↦
          tendsto_finsetSum Finset.univ fun k _ ↦ by
            by_cases hjk : j = k
            · subst hjk; simp
            · simp only [hjk, ↓reduceIte]
              simpa [g] using tendsto_pair_abs_tail_div hR_meas hR_indep hL hR_pos hR_neg hjk
                ha_pos hb_pos
      simpa using h
    have hadd := hsum1.add hsum2
    rw [add_zero] at hadd
    refine hadd.congr fun x ↦ ?_
    simp_rw [← Finset.sum_div, add_div]
  obtain ⟨X, hX⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <| hL.eventually_pos.and <|
      (h_lower.eventually (Ioo_mem_nhds (sub_lt_self C hε) (lt_add_of_pos_right C hε))).and
        (h_upper.eventually (gt_mem_nhds (show (1 - δ) ^ (-α) * C < C + ε by linarith)))
  refine ⟨X, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hLx, ⟨hlow_lt, _⟩, hupp_lt⟩ := hX x hx
  have hgx_pos : 0 < g x := mul_pos (Real.rpow_pos_of_pos hx0 (-α)) hLx
  have hbonf : (∑ j : Fin d, P.real {ω | x < |R j ω|} -
      ∑ j : Fin d, ∑ k : Fin d,
        (if j = k then 0 else P.real ({ω | x < |R j ω|} ∩ {ω | x < |R k ω|}))) / g x ≤
      P.real {ω | x < ‖V ω‖} / g x := by
    refine div_le_div_of_nonneg_right ?_ hgx_pos.le
    refine (measureReal_biUnion_bonferroni P Finset.univ (fun j ↦ {ω | x < |R j ω|})
      (fun j _ ↦ measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hR_meas j)))).trans (measureReal_mono ?_)
    rintro ω hω
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨j, _, hj⟩ := hω
    exact hj.trans_le (by simpa [V, Real.norm_eq_abs] using PiLp.norm_apply_le (V ω) j)
  have hcov : P.real {ω | x < ‖V ω‖} / g x ≤
      (∑ j : Fin d, P.real {ω | (1 - δ) * x < |R j ω|} +
      ∑ j : Fin d, ∑ k : Fin d,
        (if j = k then 0 else P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|}))) / g x := by
    refine div_le_div_of_nonneg_right ?_ hgx_pos.le
    let S₁ : Set Ω := ⋃ j : Fin d, {ω | (1 - δ) * x < |R j ω|}
    let S₂ : Set Ω := ⋃ j : Fin d, ⋃ k : Fin d,
      (if j = k then ∅ else {ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|})
    have hsub : {ω | x < ‖V ω‖} ⊆ S₁ ∪ S₂ := by
      intro ω hω
      by_cases h1 : ∃ j : Fin d, (1 - δ) * x < |R j ω|
      · exact Or.inl (Set.mem_iUnion.mpr h1)
      · push Not at h1
        obtain ⟨j, k, hjk, hj, hk⟩ := norm_gt_imp_exists_pair (V ω) hx0 hδ0 hδ1 hω h1
        refine Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩)
        rw [ite_eq_right hjk]
        exact ⟨hj, hk⟩
    have hS₁ : P.real S₁ ≤ ∑ j : Fin d, P.real {ω | (1 - δ) * x < |R j ω|} :=
      measureReal_iUnion_fintype_le _
    have hS₂ : P.real S₂ ≤ ∑ j : Fin d, ∑ k : Fin d,
        (if j = k then 0 else P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|})) := by
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs <;> simp
    exact (measureReal_mono hsub).trans ((measureReal_union_le S₁ S₂).trans (add_le_add hS₁ hS₂))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_posAxisDom_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {R : Fin d → Ω → ℝ}
    (hR_meas : ∀ j, Measurable (R j)) (hR_indep : iIndepFun R P)
    {α : ℝ} {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L) {w : Fin d → ℝ}
    (hR_pos : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | x < R j ω} / (x ^ (-α) * L x)) atTop (𝓝 (w j)))
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (j : Fin d) :
    Tendsto (fun x ↦ P.real {ω | s * x < R j ω ∧ ∀ k, k ≠ j → |R k ω| ≤ ε * x} /
      (x ^ (-α) * L x)) atTop (𝓝 (s ^ (-α) * w j)) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (-α) * L x
  let A : ℝ → Set Ω := fun x ↦ {ω | s * x < R j ω ∧ ∀ k, k ≠ j → |R k ω| ≤ ε * x}
  have hmain : Tendsto (fun x ↦ P.real {ω | s * x < R j ω} / g x)
      atTop (𝓝 (s ^ (-α) * w j)) := by
    have hprod := (tendsto_rpow_mul_slowlyVarying_div (α := α) hs hL).mul
      ((hR_pos j).comp (tendsto_id.const_mul_atTop hs))
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_id.const_mul_atTop hs).eventually hL.eventually_pos] with x hx hLsx
    have hgsx : g (s * x) ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos (mul_pos hs hx) (-α)) hLsx).ne'
    dsimp only [Function.comp_apply, id_eq, g]
    rw [mul_comm]
    exact div_mul_div_cancel₀ hgsx
  have herr : Tendsto (fun x ↦
      (∑ k ∈ Finset.univ.erase j,
        P.real ({ω | s * x < R j ω} ∩ {ω | ε * x < |R k ω|})) / g x) atTop (𝓝 0) := by
    have hsum : Tendsto (fun x ↦ ∑ k ∈ Finset.univ.erase j,
        P.real ({ω | s * x < R j ω} ∩ {ω | ε * x < |R k ω|}) / g x)
        atTop (𝓝 (∑ _ ∈ Finset.univ.erase j, (0 : ℝ))) :=
      tendsto_finsetSum (Finset.univ.erase j) fun k hk ↦ by
        have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
        have h2 := (tendsto_measureReal_abs_gt_zero P (hR_meas k)).comp
          (tendsto_id.const_mul_atTop hε)
        have hprod := hmain.mul h2
        rw [mul_zero] at hprod
        refine hprod.congr fun x ↦ ?_
        have hinter_meas : P ({ω | s * x < R j ω} ∩ {ω | ε * x < |R k ω|}) =
            P {ω | s * x < R j ω} * P {ω | ε * x < |R k ω|} :=
          (hR_indep.indepFun hjk).measure_inter_preimage_eq_mul
            {y : ℝ | s * x < y} {y : ℝ | ε * x < |y|}
            measurableSet_Ioi (isOpen_lt continuous_const continuous_abs).measurableSet
        have hinter : P.real ({ω | s * x < R j ω} ∩ {ω | ε * x < |R k ω|}) =
            P.real {ω | s * x < R j ω} * P.real {ω | ε * x < |R k ω|} := by
          simp only [measureReal_def, hinter_meas, ENNReal.toReal_mul]
        dsimp only [Function.comp_apply, id_eq, g]
        rw [hinter, div_mul_eq_mul_div]
    have hsum0 : Tendsto (fun x ↦ ∑ k ∈ Finset.univ.erase j,
        P.real ({ω | s * x < R j ω} ∩ {ω | ε * x < |R k ω|}) / g x) atTop (𝓝 0) := by
      simpa using hsum
    exact hsum0.congr fun x ↦ (Finset.sum_div _ _ _).symm
  have hsub_lim : Tendsto (fun x ↦
      (P.real {ω | s * x < R j ω} -
        ∑ k ∈ Finset.univ.erase j, P.real ({ω | s * x < R j ω} ∩ {ω | ε * x < |R k ω|})) / g x)
      atTop (𝓝 (s ^ (-α) * w j)) := by
    have h := hmain.sub herr
    rw [sub_zero] at h
    exact h.congr fun x ↦ (sub_div _ _ _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_lim hmain ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx0 hLx
    have hgx : 0 < g x := mul_pos (Real.rpow_pos_of_pos hx0 (-α)) hLx
    refine div_le_div_of_nonneg_right ?_ hgx.le
    have hsub : {ω | s * x < R j ω} ⊆ A x ∪ ⋃ k ∈ Finset.univ.erase j,
        ({ω | s * x < R j ω} ∩ {ω | ε * x < |R k ω|}) := by
      intro ω hω
      by_cases hall : ∀ k, k ≠ j → |R k ω| ≤ ε * x
      · exact Or.inl ⟨hω, hall⟩
      · push Not at hall
        obtain ⟨k, hkj, hk⟩ := hall
        exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) ⟨hω, hk⟩)
    have hU_le : P.real (⋃ k ∈ Finset.univ.erase j,
        ({ω | s * x < R j ω} ∩ {ω | ε * x < |R k ω|})) ≤
        ∑ k ∈ Finset.univ.erase j, P.real ({ω | s * x < R j ω} ∩ {ω | ε * x < |R k ω|}) :=
      measureReal_biUnion_finset_le _ _
    have hmono := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl hU_le))
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx0 hLx
    have hgx : 0 < g x := mul_pos (Real.rpow_pos_of_pos hx0 (-α)) hLx
    exact div_le_div_of_nonneg_right (measureReal_mono fun _ h ↦ h.1) hgx.le

private lemma measurable_evalOnUnitDirection {d : ℕ} [NeZero d]
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ) :
    Measurable (evalOnUnitDirection f) := by
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := posSphereVec 0
  have heq : evalOnUnitDirection f =
      fun v ↦ if v = 0 then 0 else f (unitDir θ₀ v) := by
    ext v
    by_cases hv : v = 0
    · simp [hv]
    · simp [hv, evalOnUnitDirection_eq_comp_unitDir θ₀ f hv]
  rw [heq]
  exact Measurable.ite (MeasurableSet.singleton 0) measurable_const
    (f.continuous.measurable.comp (measurable_unitDir θ₀))

private lemma abs_evalOnUnitDirection_le {d : ℕ}
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    |evalOnUnitDirection f v| ≤ ‖f‖ := by
  by_cases hv : v = 0
  · rw [hv, evalOnUnitDirection_zero, abs_zero]; exact norm_nonneg f
  · rw [evalOnUnitDirection_of_ne_zero f hv]; exact f.norm_coe_le_norm _

private lemma abs_setIntegral_sub_const_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {F : Ω → ℝ} (hF : Integrable F P)
    {S : Set Ω} (hS : MeasurableSet S) (c₀ η : ℝ) (hbound : ∀ ω ∈ S, |F ω - c₀| ≤ η) :
    |∫ ω in S, F ω ∂P - c₀ * P.real S| ≤ η * P.real S := by
  have hsub : ∫ ω in S, F ω ∂P - c₀ * P.real S = ∫ ω in S, (F ω - c₀) ∂P := by
    rw [integral_sub hF.integrableOn (integrable_const c₀).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm]
  rw [hsub]
  calc |∫ ω in S, (F ω - c₀) ∂P|
      ≤ ∫ ω in S, |F ω - c₀| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ in S, η ∂P := setIntegral_mono_on
        (hF.sub (integrable_const c₀)).abs.integrableOn
        (integrable_const η).integrableOn hS hbound
    _ = η * P.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma integrable_finset_sum_indicator {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {F : Ω → ℝ} (hF : Integrable F P) (S : Finset ι)
    (A : ι → Set Ω) (hA : ∀ i ∈ S, MeasurableSet (A i)) :
    Integrable (∑ i ∈ S, (A i).indicator F) P ∧
      ∫ ω, (∑ i ∈ S, (A i).indicator F) ω ∂P = ∑ i ∈ S, ∫ ω in A i, F ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hAi : MeasurableSet (A i) := hA i (Finset.mem_insert_self i S)
    obtain ⟨hint_S, heq_S⟩ := ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨(hF.indicator hAi).add hint_S, ?_⟩
    rw [Pi.add_def, integral_add (hF.indicator hAi) hint_S, integral_indicator hAi, heq_S]

private lemma tendsto_setIntegral_evalOnUnitDirection_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {R : Fin d → Ω → ℝ}
    (hR_meas : ∀ j, Measurable (R j)) (hR_indep : iIndepFun R P)
    {α : ℝ} (hα : 0 < α) {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    {q c : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c j) (hc_pos : 0 < ∑ j : Fin d, c j)
    (hR_pos : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | x < R j ω} / (x ^ (-α) * L x)) atTop (𝓝 (q j * c j)))
    (hR_neg : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | R j ω < -x} / (x ^ (-α) * L x)) atTop (𝓝 ((1 - q j) * c j)))
    (s : ℝ) (hs : 0 < s)
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ) :
    Tendsto
      (fun x ↦
        (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (fun j ↦ R j ω)‖},
          evalOnUnitDirection f (WithLp.toLp 2 (fun j ↦ R j ω)) ∂P) /
          (x ^ (-α) * L x))
      atTop (𝓝 (s ^ (-α) * (∑ j : Fin d, c j) * ∫ θ, f θ ∂axisSpectralMeasure d q c)) := by
  let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ WithLp.toLp 2 (fun j ↦ R j ω)
  let g : ℝ → ℝ := fun x ↦ x ^ (-α) * L x
  let C : ℝ := ∑ j : Fin d, c j
  let F : Ω → ℝ := fun ω ↦ evalOnUnitDirection f (V ω)
  have hV_meas : Measurable V :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hR_meas)
  have hF_meas : Measurable F := (measurable_evalOnUnitDirection f).comp hV_meas
  have hF_bound : ∀ ω, |F ω| ≤ ‖f‖ := fun ω ↦ abs_evalOnUnitDirection_le f (V ω)
  have hF_int : Integrable F P :=
    Integrable.of_bound hF_meas.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun ω ↦ hF_bound ω)
  have h_target_eq : s ^ (-α) * C * ∫ θ, f θ ∂axisSpectralMeasure d q c =
      ∑ j : Fin d, (s ^ (-α) * (q j * c j) * f (posSphereVec j) +
        s ^ (-α) * ((1 - q j) * c j) * f (negSphereVec j)) := by
    rw [integral_axisSpectralMeasure hq0 hq1 hc0 f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hq : C * (q j * c j / C) = q j * c j := mul_div_cancel₀ _ hc_pos.ne'
    have h1q : C * ((1 - q j) * c j / C) = (1 - q j) * c j := mul_div_cancel₀ _ hc_pos.ne'
    calc s ^ (-α) * C * ((q j * c j / C) * f (posSphereVec j) +
            ((1 - q j) * c j / C) * f (negSphereVec j))
        = s ^ (-α) * (C * (q j * c j / C)) * f (posSphereVec j) +
            s ^ (-α) * (C * ((1 - q j) * c j / C)) * f (negSphereVec j) := by ring
      _ = s ^ (-α) * (q j * c j) * f (posSphereVec j) +
            s ^ (-α) * ((1 - q j) * c j) * f (negSphereVec j) := by rw [hq, h1q]
  rw [h_target_eq, Metric.tendsto_atTop]
  intro ε_tol hε_tol
  let η : ℝ := (ε_tol / 3) / (s ^ (-α) * C + 1)
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  have hcont_pos : ∀ j : Fin d, ∃ δ > 0, ∀ θ, dist θ (posSphereVec j) < δ →
      |f θ - f (posSphereVec j)| < η := fun j ↦
    Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := posSphereVec j)) η hη
  have hcont_neg : ∀ j : Fin d, ∃ δ > 0, ∀ θ, dist θ (negSphereVec j) < δ →
      |f θ - f (negSphereVec j)| < η := fun j ↦
    Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := negSphereVec j)) η hη
  choose δp hδp_pos hδp using hcont_pos
  choose δn hδn_pos hδn using hcont_neg
  let δ_sph : ℝ := min (Finset.univ.inf' Finset.univ_nonempty δp)
    (Finset.univ.inf' Finset.univ_nonempty δn)
  have hδ_sph : 0 < δ_sph := lt_min
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδp_pos j)
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδn_pos j)
  let r₀ : ℝ := min (1 / 2) (δ_sph / (2 * ((d : ℝ) + 1)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (div_pos hδ_sph (by positivity))
  let ε : ℝ := s * r₀
  have hε_pos : 0 < ε := mul_pos hs hr₀_pos
  have hε_lt_s : ε < s := by
    calc ε = s * r₀ := rfl
      _ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le
      _ < s := by linarith
  have hsphere_bound : √((d : ℝ) ^ 2 * (ε / s) ^ 4 + (d : ℝ) * (ε / s) ^ 2) < δ_sph := by
    rw [mul_div_cancel_left₀ _ hs.ne']
    have hsq : (d : ℝ) ^ 2 * r₀ ^ 4 + (d : ℝ) * r₀ ^ 2 ≤ (((d : ℝ) + 1) * r₀) ^ 2 := by
      have hr4 : r₀ ^ 4 ≤ r₀ ^ 2 := by
        have hr2 : r₀ ^ 2 ≤ 1 := by nlinarith [min_le_left (1 / 2) (δ_sph / (2 * ((d : ℝ) + 1)))]
        nlinarith [sq_nonneg r₀]
      have h1 : (d : ℝ) ^ 2 * r₀ ^ 4 ≤ (d : ℝ) ^ 2 * r₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hr4 (sq_nonneg _)
      have h2 : (d : ℝ) * r₀ ^ 2 ≤ (2 * (d : ℝ) + 1) * r₀ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    calc √((d : ℝ) ^ 2 * r₀ ^ 4 + (d : ℝ) * r₀ ^ 2)
        ≤ √((((d : ℝ) + 1) * r₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ((d : ℝ) + 1) * r₀ := Real.sqrt_sq (by positivity)
      _ ≤ ((d : ℝ) + 1) * (δ_sph / (2 * ((d : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ_sph / 2 := by field_simp
      _ < δ_sph := half_lt_self hδ_sph
  let Ap : Fin d → ℝ → Set Ω := fun j x ↦ {ω | s * x < R j ω ∧ ∀ k, k ≠ j → |R k ω| ≤ ε * x}
  let An : Fin d → ℝ → Set Ω :=
    fun j x ↦ {ω | R j ω < -(s * x) ∧ ∀ k, k ≠ j → |R k ω| ≤ ε * x}
  let E : ℝ → Set Ω := fun x ↦ {ω | s * x < ‖V ω‖}
  let U : ℝ → Set Ω := fun x ↦ (⋃ j : Fin d, Ap j x) ∪ (⋃ j : Fin d, An j x)
  let B : ℝ → Set Ω := fun x ↦ E x \ U x
  have hAp_meas : ∀ j x, MeasurableSet (Ap j x) := fun j x ↦ by
    have heq : Ap j x =
        {ω | s * x < R j ω} ∩ ⋂ k ∈ Finset.univ.erase j, {ω | |R k ω| ≤ ε * x} := by
      ext ω; simp [Ap]
    rw [heq]
    exact (measurableSet_lt measurable_const (hR_meas j)).inter
      (MeasurableSet.biInter (Finset.univ.erase j).countable_toSet fun k _ ↦
        measurableSet_le (continuous_abs.measurable.comp (hR_meas k)) measurable_const)
  have hAn_meas : ∀ j x, MeasurableSet (An j x) := fun j x ↦ by
    have heq : An j x =
        {ω | R j ω < -(s * x)} ∩ ⋂ k ∈ Finset.univ.erase j, {ω | |R k ω| ≤ ε * x} := by
      ext ω; simp [An]
    rw [heq]
    exact (measurableSet_lt (hR_meas j) measurable_const).inter
      (MeasurableSet.biInter (Finset.univ.erase j).countable_toSet fun k _ ↦
        measurableSet_le (continuous_abs.measurable.comp (hR_meas k)) measurable_const)
  have hE_meas : ∀ x, MeasurableSet (E x) := fun x ↦ measurableSet_lt measurable_const hV_meas.norm
  have hU_meas : ∀ x, MeasurableSet (U x) := fun x ↦
    (MeasurableSet.iUnion fun j ↦ hAp_meas j x).union (MeasurableSet.iUnion fun j ↦ hAn_meas j x)
  have hB_meas : ∀ x, MeasurableSet (B x) := fun x ↦ (hE_meas x).diff (hU_meas x)
  have hAp_lim : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real (Ap j x) / g x) atTop (𝓝 (s ^ (-α) * (q j * c j))) :=
    tendsto_posAxisDom_div hR_meas hR_indep hL hR_pos hs hε_pos
  have hAn_lim : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real (An j x) / g x) atTop (𝓝 (s ^ (-α) * ((1 - q j) * c j))) := by
    have hneg_meas : ∀ j, Measurable (-R j) := fun j ↦ (hR_meas j).neg
    have hneg_indep : iIndepFun (-R) P := hR_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
    have hneg_pos : ∀ j : Fin d,
        Tendsto (fun x ↦ P.real {ω | x < (-R) j ω} / (x ^ (-α) * L x))
          atTop (𝓝 ((1 - q j) * c j)) := fun j ↦ by simpa [lt_neg] using hR_neg j
    intro j
    simpa [An, lt_neg] using tendsto_posAxisDom_div hneg_meas hneg_indep hL hneg_pos hs hε_pos j
  have hE_lim : Tendsto (fun x ↦ P.real (E x) / g x) atTop (𝓝 (s ^ (-α) * C)) := by
    have hn := (tendsto_norm_piLp_div_of_indep hR_meas hR_indep hα hL hq0 hq1 hc0 hc_pos
      hR_pos hR_neg).comp (tendsto_id.const_mul_atTop hs)
    have hprod := (tendsto_rpow_mul_slowlyVarying_div (α := α) hs hL).mul hn
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_id.const_mul_atTop hs).eventually hL.eventually_pos] with x hx hLsx
    have hgsx : g (s * x) ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos (mul_pos hs hx) (-α)) hLsx).ne'
    dsimp only [Function.comp_apply, id_eq, E, V, g]
    rw [mul_comm]
    exact div_mul_div_cancel₀ hgsx
  have hcont_δ : ContinuousAt (fun δ : ℝ ↦ ((1 - δ) ^ (-α) - 1) * (s ^ (-α) * C) + δ) 0 :=
    (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))).sub
      continuousAt_const).mul continuousAt_const |>.add continuousAt_id
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_dist⟩ :=
    Metric.continuousAt_iff.mp hcont_δ ((ε_tol / 3) / M) (div_pos (by positivity) hM)
  let δ : ℝ := min (1 / 2) (δ₁ / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hδ₁)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_bound : ((1 - δ) ^ (-α) - 1) * (s ^ (-α) * C) + δ < (ε_tol / 3) / M := by
    have hd := hδ₁_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact
      (min_le_right _ _).trans_lt (half_lt_self hδ₁))
    simpa [Real.dist_eq] using (abs_lt.mp hd).2
  have h1δs_pos : 0 < (1 - δ) * s := mul_pos (by linarith) hs
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ge1 : (1 : ℝ) ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos d)
  let a : ℝ := s / √(d : ℝ)
  let b : ℝ := min ε (s * √(1 - (1 - δ) ^ 2) / √(d : ℝ))
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := lt_min hε_pos
    (div_pos (mul_pos hs (Real.sqrt_pos.mpr (by nlinarith))) (Real.sqrt_pos.mpr hd_pos))
  have hB_lim : ∀ᶠ x in atTop, P.real (B x) / g x < (ε_tol / 3) / M := by
    have hann : Tendsto (fun x ↦
        (∑ j : Fin d, P.real {ω | (1 - δ) * s * x < |R j ω| ∧ |R j ω| ≤ s * x}) / g x)
        atTop (𝓝 (((1 - δ) ^ (-α) - 1) * (s ^ (-α) * C))) := by
      have hterm : ∀ j : Fin d, Tendsto (fun x ↦
          P.real {ω | (1 - δ) * s * x < |R j ω| ∧ |R j ω| ≤ s * x} / g x)
          atTop (𝓝 (((1 - δ) ^ (-α) - 1) * (s ^ (-α) * c j))) := fun j ↦ by
        have hsub := (tendsto_abs_tail_div hL (hR_meas j) (hR_pos j) (hR_neg j) h1δs_pos).sub
          (tendsto_abs_tail_div hL (hR_meas j) (hR_pos j) (hR_neg j) hs)
        rw [Real.mul_rpow (by linarith) hs.le,
          show (1 - δ) ^ (-α) * s ^ (-α) * c j - s ^ (-α) * c j =
            ((1 - δ) ^ (-α) - 1) * (s ^ (-α) * c j) by ring] at hsub
        refine hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx0 ↦ ?_)
        have hsx := mul_pos hs hx0
        have hlt : (1 - δ) * s * x < s * x := by nlinarith
        have hunion : {ω | (1 - δ) * s * x < |R j ω|} =
            {ω | s * x < |R j ω|} ∪ {ω | (1 - δ) * s * x < |R j ω| ∧ |R j ω| ≤ s * x} := by
          ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]
          constructor
          · intro h
            rcases lt_or_ge (s * x) |R j ω| with hsx' | hsx'
            · exact Or.inl hsx'
            · exact Or.inr ⟨h, hsx'⟩
          · rintro (h | ⟨h, _⟩) <;> [exact hlt.trans h; exact h]
        have hdisj : Disjoint {ω | s * x < |R j ω|}
            {ω | (1 - δ) * s * x < |R j ω| ∧ |R j ω| ≤ s * x} :=
          Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
        have hm2 : MeasurableSet {ω | (1 - δ) * s * x < |R j ω| ∧ |R j ω| ≤ s * x} :=
          (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hR_meas j))).inter
            (measurableSet_le (continuous_abs.measurable.comp (hR_meas j)) measurable_const)
        dsimp only
        rw [hunion, measureReal_union hdisj hm2, add_div, add_sub_cancel_left]
      have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
      exact hsum.congr fun x ↦ (Finset.sum_div _ _ _).symm
    have hpair : Tendsto (fun x ↦ (∑ j : Fin d, ∑ k : Fin d,
        (if j = k then 0 else P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|}))) / g x)
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun x ↦ ∑ j : Fin d, ∑ k : Fin d,
          (if j = k then 0 else P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|})) / g x)
          atTop (𝓝 (∑ _ : Fin d, ∑ _ : Fin d, (0 : ℝ))) :=
        tendsto_finsetSum Finset.univ fun j _ ↦
          tendsto_finsetSum Finset.univ fun k _ ↦ by
            by_cases hjk : j = k
            · subst hjk; simp
            · simp only [hjk, ↓reduceIte]
              simpa [g] using tendsto_pair_abs_tail_div hR_meas hR_indep hL hR_pos hR_neg hjk
                ha_pos hb_pos
      have hsum0 : Tendsto (fun x ↦ ∑ j : Fin d, ∑ k : Fin d,
          (if j = k then 0 else P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|})) / g x)
          atTop (𝓝 0) := by simpa using hsum
      exact hsum0.congr fun x ↦ by simp_rw [← Finset.sum_div]
    have htot := hann.add hpair
    rw [add_zero] at htot
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
      htot.eventually (gt_mem_nhds
        (show ((1 - δ) ^ (-α) - 1) * (s ^ (-α) * C) < (ε_tol / 3) / M by linarith))] with
      x hx0 hLx hlt
    have hgx : 0 < g x := mul_pos (Real.rpow_pos_of_pos hx0 (-α)) hLx
    refine lt_of_le_of_lt ?_ hlt
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hgx.le
    let S₁ : Set Ω := ⋃ j : Fin d, {ω | (1 - δ) * s * x < |R j ω| ∧ |R j ω| ≤ s * x}
    let S₂ : Set Ω := ⋃ j : Fin d, ⋃ k : Fin d,
      (if j = k then ∅ else {ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|})
    have hsub : B x ⊆ S₁ ∪ S₂ := by
      rintro ω ⟨hEx, hnotU⟩
      simp only [E, Set.mem_ofPred_eq] at hEx
      by_cases hbig : ∃ j : Fin d, s * x < |R j ω|
      · obtain ⟨j, hj⟩ := hbig
        have hnotAp : ω ∉ Ap j x := fun h ↦ hnotU (Or.inl (Set.mem_iUnion.mpr ⟨j, h⟩))
        have hnotAn : ω ∉ An j x := fun h ↦ hnotU (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))
        have hex_k : ∃ k, k ≠ j ∧ ε * x < |R k ω| := by
          rcases lt_or_ge (R j ω) 0 with hj_neg | hj_nonneg
          · rw [abs_of_neg hj_neg] at hj
            by_contra! hall
            exact hnotAn ⟨by linarith, hall⟩
          · rw [abs_of_nonneg hj_nonneg] at hj
            by_contra! hall
            exact hnotAp ⟨hj, hall⟩
        obtain ⟨k, hkj, hk⟩ := hex_k
        refine Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩)
        rw [ite_eq_right hkj.symm]
        have ha_le : a * x ≤ s * x := by
          dsimp [a]; rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
          exact le_mul_of_one_le_right (mul_pos hs hx0).le hd_ge1
        exact ⟨ha_le.trans_lt hj, (mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le).trans_lt hk⟩
      · push Not at hbig
        by_cases hann_mem : ∃ j : Fin d, (1 - δ) * s * x < |R j ω|
        · obtain ⟨j, hj⟩ := hann_mem
          exact Or.inl (Set.mem_iUnion.mpr ⟨j, hj, hbig j⟩)
        · push Not at hann_mem
          obtain ⟨j, k, hjk, hj, hk⟩ := norm_gt_imp_exists_pair (V ω) (mul_pos hs hx0) hδ0 hδ1
            hEx (fun j ↦ by simpa [mul_assoc] using hann_mem j)
          refine Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩)
          rw [ite_eq_right hjk]
          have ha_eq : a * x = (1 / √(d : ℝ)) * (s * x) := by dsimp [a]; ring
          have hb_le : b * x ≤ (√(1 - (1 - δ) ^ 2) / √(d : ℝ)) * (s * x) := by
            calc b * x ≤ (s * √(1 - (1 - δ) ^ 2) / √(d : ℝ)) * x :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le
              _ = (√(1 - (1 - δ) ^ 2) / √(d : ℝ)) * (s * x) := by ring
          exact ⟨ha_eq ▸ hj, hb_le.trans_lt hk⟩
    have hS₁ : P.real S₁ ≤
        ∑ j : Fin d, P.real {ω | (1 - δ) * s * x < |R j ω| ∧ |R j ω| ≤ s * x} :=
      measureReal_iUnion_fintype_le _
    have hS₂ : P.real S₂ ≤ ∑ j : Fin d, ∑ k : Fin d,
        (if j = k then 0 else P.real ({ω | a * x < |R j ω|} ∩ {ω | b * x < |R k ω|})) := by
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs <;> simp
    exact (measureReal_mono hsub).trans ((measureReal_union_le S₁ S₂).trans (add_le_add hS₁ hS₂))
  let S_approx : ℝ → ℝ := fun x ↦
    ∑ j : Fin d, (f (posSphereVec j) * P.real (Ap j x) + f (negSphereVec j) * P.real (An j x))
  have hS_lim : Tendsto (fun x ↦ S_approx x / g x) atTop
      (𝓝 (∑ j : Fin d, (s ^ (-α) * (q j * c j) * f (posSphereVec j) +
        s ^ (-α) * ((1 - q j) * c j) * f (negSphereVec j)))) := by
    have hsum := tendsto_finsetSum Finset.univ fun j _ ↦
      ((tendsto_const_nhds (x := f (posSphereVec j))).mul (hAp_lim j)).add
        ((tendsto_const_nhds (x := f (negSphereVec j))).mul (hAn_lim j))
    have hlim_eq : (∑ j : Fin d, (f (posSphereVec j) * (s ^ (-α) * (q j * c j)) +
        f (negSphereVec j) * (s ^ (-α) * ((1 - q j) * c j)))) =
        ∑ j : Fin d, (s ^ (-α) * (q j * c j) * f (posSphereVec j) +
          s ^ (-α) * ((1 - q j) * c j) * f (negSphereVec j)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlim_eq] at hsum
    refine hsum.congr fun x ↦ ?_
    dsimp only [S_approx]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_div, mul_div_assoc, mul_div_assoc]
  obtain ⟨X, hX⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <| hL.eventually_pos.and <|
      hB_lim.and <|
        (hE_lim.eventually (gt_mem_nhds (show s ^ (-α) * C < s ^ (-α) * C + 1 by linarith))).and
        (eventually_atTop.mpr (Metric.tendsto_atTop.mp hS_lim (ε_tol / 3) (by positivity)))
  refine ⟨X, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hLx, hBx, hEx_lim, hSx⟩ := hX x hx
  have hgx : 0 < g x := mul_pos (Real.rpow_pos_of_pos hx0 (-α)) hLx
  have hU_sub : U x ⊆ E x := by
    rintro ω' (h | h) <;> obtain ⟨j, hj, _⟩ := Set.mem_iUnion.mp h <;>
      dsimp only [E, Set.mem_ofPred_eq]
    · exact hj.trans_le ((le_abs_self (R j ω')).trans
        (by simpa [V, Real.norm_eq_abs] using PiLp.norm_apply_le (V ω') j))
    · have hj' : s * x < -R j ω' := by linarith
      exact hj'.trans_le ((neg_le_abs (R j ω')).trans
        (by simpa [V, Real.norm_eq_abs] using PiLp.norm_apply_le (V ω') j))
  have hint_decomp : (∫ ω in E x, F ω ∂P) = (∫ ω in B x, F ω ∂P) +
      ∑ j : Fin d, (∫ ω in Ap j x, F ω ∂P) + ∑ j : Fin d, (∫ ω in An j x, F ω ∂P) := by
    have hind : (E x).indicator F = (B x).indicator F +
        ∑ j : Fin d, (Ap j x).indicator F + ∑ j : Fin d, (An j x).indicator F := by
      ext ω
      simp only [Pi.add_apply, Finset.sum_apply]
      by_cases hωE : ω ∈ E x
      · by_cases hωU : ω ∈ U x
        · have hωB : ω ∉ B x := fun h ↦ h.2 hωU
          rcases hωU with hωp | hωn
          · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hωp
            have hnot_p : ∀ j, j ≠ j₀ → ω ∉ Ap j x := fun j hjk hj ↦ by
              linarith [hj₀.1, hj.2 j₀ (Ne.symm hjk), mul_lt_mul_of_pos_right hε_lt_s hx0,
                le_abs_self (R j₀ ω)]
            have hnot_n : ∀ j, ω ∉ An j x := fun j hj ↦ by
              by_cases hjk : j = j₀
              · subst hjk; linarith [hj₀.1, hj.1, mul_pos hs hx0]
              · linarith [hj₀.1, hj.2 j₀ (Ne.symm hjk), mul_lt_mul_of_pos_right hε_lt_s hx0,
                  le_abs_self (R j₀ ω)]
            rw [Set.indicator_of_mem hωE, Set.indicator_of_notMem hωB,
              Finset.sum_eq_single j₀ (fun j _ hjk ↦ Set.indicator_of_notMem (hnot_p j hjk) F)
                (fun h ↦ absurd (Finset.mem_univ j₀) h),
              Set.indicator_of_mem hj₀,
              Finset.sum_eq_zero (fun j _ ↦ Set.indicator_of_notMem (hnot_n j) F),
              zero_add, add_zero]
          · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hωn
            have hnot_n : ∀ j, j ≠ j₀ → ω ∉ An j x := fun j hjk hj ↦ by
              linarith [hj₀.1, hj.2 j₀ (Ne.symm hjk), mul_lt_mul_of_pos_right hε_lt_s hx0,
                neg_le_abs (R j₀ ω)]
            have hnot_p : ∀ j, ω ∉ Ap j x := fun j hj ↦ by
              by_cases hjk : j = j₀
              · subst hjk; linarith [hj₀.1, hj.1, mul_pos hs hx0]
              · linarith [hj₀.1, hj.2 j₀ (Ne.symm hjk), mul_lt_mul_of_pos_right hε_lt_s hx0,
                  neg_le_abs (R j₀ ω)]
            rw [Set.indicator_of_mem hωE, Set.indicator_of_notMem hωB,
              Finset.sum_eq_zero (fun j _ ↦ Set.indicator_of_notMem (hnot_p j) F),
              Finset.sum_eq_single j₀ (fun j _ hjk ↦ Set.indicator_of_notMem (hnot_n j hjk) F)
                (fun h ↦ absurd (Finset.mem_univ j₀) h),
              Set.indicator_of_mem hj₀, zero_add, zero_add]
        · have hωB : ω ∈ B x := ⟨hωE, hωU⟩
          rw [Set.indicator_of_mem hωE, Set.indicator_of_mem hωB,
            Finset.sum_eq_zero (fun j _ ↦ Set.indicator_of_notMem
              (fun h ↦ hωU (Or.inl (Set.mem_iUnion.mpr ⟨j, h⟩))) F),
            Finset.sum_eq_zero (fun j _ ↦ Set.indicator_of_notMem
              (fun h ↦ hωU (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))) F),
            add_zero, add_zero]
      · have hωB : ω ∉ B x := fun h ↦ hωE h.1
        have hωU : ω ∉ U x := fun h ↦ hωE (hU_sub h)
        rw [Set.indicator_of_notMem hωE, Set.indicator_of_notMem hωB,
          Finset.sum_eq_zero (fun j _ ↦ Set.indicator_of_notMem
            (fun h ↦ hωU (Or.inl (Set.mem_iUnion.mpr ⟨j, h⟩))) F),
          Finset.sum_eq_zero (fun j _ ↦ Set.indicator_of_notMem
            (fun h ↦ hωU (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))) F),
          add_zero, add_zero]
    obtain ⟨hint_p, heq_p⟩ := integrable_finset_sum_indicator P hF_int Finset.univ (fun j ↦ Ap j x)
      (fun j _ ↦ hAp_meas j x)
    obtain ⟨hint_n, heq_n⟩ := integrable_finset_sum_indicator P hF_int Finset.univ (fun j ↦ An j x)
      (fun j _ ↦ hAn_meas j x)
    have hind_pt : ∀ ω, (E x).indicator F ω =
        (B x).indicator F ω + (∑ j : Fin d, (Ap j x).indicator F) ω +
          (∑ j : Fin d, (An j x).indicator F) ω :=
      fun ω ↦ by simpa only [Pi.add_apply] using congr_fun hind ω
    have hadd1 := integral_add ((hF_int.indicator (hB_meas x)).add hint_p) hint_n
    have hadd2 := integral_add (hF_int.indicator (hB_meas x)) hint_p
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [← integral_indicator (hE_meas x)]
    simp_rw [hind_pt]
    rw [hadd1, hadd2, integral_indicator (hB_meas x), heq_p, heq_n]
  have hB_int : |∫ ω in B x, F ω ∂P| ≤ M * P.real (B x) := by
    have h := abs_setIntegral_sub_const_le P hF_int (hB_meas x) 0 M
      (fun ω _ ↦ by simpa [M] using (hF_bound ω).trans (le_add_of_nonneg_right zero_le_one))
    simpa only [zero_mul, sub_zero] using h
  have hAp_int : ∀ j : Fin d,
      |∫ ω in Ap j x, F ω ∂P - f (posSphereVec j) * P.real (Ap j x)| ≤ η * P.real (Ap j x) := by
    intro j
    refine abs_setIntegral_sub_const_le P hF_int (hAp_meas j x) (f (posSphereVec j)) η ?_
    rintro ω ⟨hvj, hv_other⟩
    have hv_ne : V ω ≠ 0 := fun h0 ↦ by
      have h0j : V ω j = 0 := by simp [h0]
      dsimp [V] at h0j; linarith [mul_pos hs hx0]
    have hdist := (dist_posSphereVec_le (V ω) j hs hε_pos.le hx0 hvj hv_other hv_ne).trans_lt
      hsphere_bound
    have hδ_le : δ_sph ≤ δp j := (min_le_left _ _).trans (Finset.inf'_le δp (Finset.mem_univ j))
    have hF_eq : F ω = f ⟨‖V ω‖⁻¹ • V ω, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]⟩ :=
      evalOnUnitDirection_of_ne_zero f hv_ne
    rw [hF_eq]
    exact (hδp j _ (hdist.trans_le hδ_le)).le
  have hAn_int : ∀ j : Fin d,
      |∫ ω in An j x, F ω ∂P - f (negSphereVec j) * P.real (An j x)| ≤ η * P.real (An j x) := by
    intro j
    refine abs_setIntegral_sub_const_le P hF_int (hAn_meas j x) (f (negSphereVec j)) η ?_
    rintro ω ⟨hvj, hv_other⟩
    have hv_ne : V ω ≠ 0 := fun h0 ↦ by
      have h0j : V ω j = 0 := by simp [h0]
      dsimp [V] at h0j; linarith [mul_pos hs hx0]
    have hdist := (dist_negSphereVec_le (V ω) j hs hε_pos.le hx0 hvj hv_other hv_ne).trans_lt
      hsphere_bound
    have hδ_le : δ_sph ≤ δn j := (min_le_right _ _).trans (Finset.inf'_le δn (Finset.mem_univ j))
    have hF_eq : F ω = f ⟨‖V ω‖⁻¹ • V ω, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]⟩ :=
      evalOnUnitDirection_of_ne_zero f hv_ne
    rw [hF_eq]
    exact (hδn j _ (hdist.trans_le hδ_le)).le
  have hsum_meas : ∑ j : Fin d, (P.real (Ap j x) + P.real (An j x)) ≤ P.real (E x) := by
    have hdisj_pn : Disjoint (⋃ j : Fin d, Ap j x) (⋃ j : Fin d, An j x) := by
      rw [Set.disjoint_iUnion_left]; intro j; rw [Set.disjoint_iUnion_right]; intro k
      refine Set.disjoint_left.mpr fun ω hjp hkn ↦ ?_
      by_cases hjk : j = k
      · subst hjk; linarith [hjp.1, hkn.1, mul_pos hs hx0]
      · linarith [hjp.1, hkn.2 j hjk, mul_lt_mul_of_pos_right hε_lt_s hx0, le_abs_self (R j ω)]
    have hdisj_p : Pairwise fun j k : Fin d ↦ Disjoint (Ap j x) (Ap k x) := fun j k hjk ↦
      Set.disjoint_left.mpr fun ω hj hk ↦ by
        linarith [hj.1, hk.2 j hjk, mul_lt_mul_of_pos_right hε_lt_s hx0, le_abs_self (R j ω)]
    have hdisj_n : Pairwise fun j k : Fin d ↦ Disjoint (An j x) (An k x) := fun j k hjk ↦
      Set.disjoint_left.mpr fun ω hj hk ↦ by
        linarith [hj.1, hk.2 j hjk, mul_lt_mul_of_pos_right hε_lt_s hx0, neg_le_abs (R j ω)]
    calc ∑ j : Fin d, (P.real (Ap j x) + P.real (An j x))
        = (∑ j : Fin d, P.real (Ap j x)) + (∑ j : Fin d, P.real (An j x)) :=
          Finset.sum_add_distrib
      _ = P.real (⋃ j : Fin d, Ap j x) + P.real (⋃ j : Fin d, An j x) := by
          rw [measureReal_iUnion_fintype hdisj_p (fun j ↦ hAp_meas j x),
            measureReal_iUnion_fintype hdisj_n (fun j ↦ hAn_meas j x)]
      _ = P.real (U x) :=
          (measureReal_union hdisj_pn (MeasurableSet.iUnion fun j ↦ hAn_meas j x)).symm
      _ ≤ P.real (E x) := measureReal_mono hU_sub
  have hdiff_int : |∫ ω in E x, F ω ∂P - S_approx x| ≤ M * P.real (B x) + η * P.real (E x) := by
    have heq : ∫ ω in E x, F ω ∂P - S_approx x = (∫ ω in B x, F ω ∂P) +
        ∑ j : Fin d, ((∫ ω in Ap j x, F ω ∂P - f (posSphereVec j) * P.real (Ap j x)) +
          (∫ ω in An j x, F ω ∂P - f (negSphereVec j) * P.real (An j x))) := by
      rw [hint_decomp]; dsimp only [S_approx]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    rw [heq]
    calc |(∫ ω in B x, F ω ∂P) +
          ∑ j : Fin d, ((∫ ω in Ap j x, F ω ∂P - f (posSphereVec j) * P.real (Ap j x)) +
            (∫ ω in An j x, F ω ∂P - f (negSphereVec j) * P.real (An j x)))|
        ≤ |∫ ω in B x, F ω ∂P| +
          ∑ j : Fin d, (|∫ ω in Ap j x, F ω ∂P - f (posSphereVec j) * P.real (Ap j x)| +
            |∫ ω in An j x, F ω ∂P - f (negSphereVec j) * P.real (An j x)|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ abs_add_le _ _)))
      _ ≤ M * P.real (B x) + ∑ j : Fin d, (η * P.real (Ap j x) + η * P.real (An j x)) :=
          add_le_add hB_int (Finset.sum_le_sum fun j _ ↦ add_le_add (hAp_int j) (hAn_int j))
      _ = M * P.real (B x) + η * ∑ j : Fin d, (P.real (Ap j x) + P.real (An j x)) := by
          simp_rw [← mul_add, ← Finset.mul_sum]
      _ ≤ M * P.real (B x) + η * P.real (E x) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_meas hη.le)
  have h1 : |(∫ ω in E x, F ω ∂P) / g x - S_approx x / g x| ≤
      M * (P.real (B x) / g x) + η * (P.real (E x) / g x) := by
    rw [← sub_div, abs_div, abs_of_pos hgx, div_le_iff₀ hgx]
    exact hdiff_int.trans_eq (by field_simp [hgx.ne'])
  have h2 : M * (P.real (B x) / g x) < ε_tol / 3 :=
    (mul_lt_mul_of_pos_left hBx hM).trans_eq (mul_div_cancel₀ _ hM.ne')
  have h3 : η * (P.real (E x) / g x) < ε_tol / 3 :=
    (mul_lt_mul_of_pos_left hEx_lim hη).trans_eq (div_mul_cancel₀ _ (by positivity))
  rw [Real.dist_eq] at hSx ⊢
  calc |(∫ ω in E x, F ω ∂P) / g x -
        ∑ j : Fin d, (s ^ (-α) * (q j * c j) * f (posSphereVec j) +
          s ^ (-α) * ((1 - q j) * c j) * f (negSphereVec j))|
      ≤ |(∫ ω in E x, F ω ∂P) / g x - S_approx x / g x| +
        |S_approx x / g x -
          ∑ j : Fin d, (s ^ (-α) * (q j * c j) * f (posSphereVec j) +
            s ^ (-α) * ((1 - q j) * c j) * f (negSphereVec j))| := abs_sub_le _ _ _
    _ < (M * (P.real (B x) / g x) + η * (P.real (E x) / g x)) + ε_tol / 3 :=
        add_lt_add_of_le_of_lt h1 hSx
    _ < ε_tol := by linarith

/-- Spherical test-function convergence for a random vector in $\mathbb{R}^d$ with independent
regularly varying coordinates. -/
theorem tendsto_evalOnUnitDirection_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {R : Fin d → Ω → ℝ}
    (hR_meas : ∀ j, Measurable (R j)) (hR_indep : iIndepFun R P)
    {α : ℝ} (hα : 0 < α) {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    {q c : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c j) (hc_pos : 0 < ∑ j : Fin d, c j)
    (hR_pos : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | x < R j ω} / (x ^ (-α) * L x)) atTop (𝓝 (q j * c j)))
    (hR_neg : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | R j ω < -x} / (x ^ (-α) * L x)) atTop (𝓝 ((1 - q j) * c j)))
    (s : ℝ) (hs : 0 < s)
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ) :
    Tendsto
      (fun x ↦
        (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (fun j ↦ R j ω)‖},
          evalOnUnitDirection f (WithLp.toLp 2 (fun j ↦ R j ω)) ∂P) /
          P.real {ω | x < ‖WithLp.toLp 2 (fun j ↦ R j ω)‖})
      atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂axisSpectralMeasure d q c)) := by
  let C : ℝ := ∑ j : Fin d, c j
  have hnum := tendsto_setIntegral_evalOnUnitDirection_div hR_meas hR_indep hα hL hq0 hq1 hc0
    hc_pos hR_pos hR_neg s hs f
  have hden := tendsto_norm_piLp_div_of_indep hR_meas hR_indep hα hL hq0 hq1 hc0 hc_pos
    hR_pos hR_neg
  have hdiv := hnum.div hden hc_pos.ne'
  have hlim_eq : s ^ (-α) * C * (∫ θ, f θ ∂axisSpectralMeasure d q c) / C =
      s ^ (-α) * ∫ θ, f θ ∂axisSpectralMeasure d q c := by
    dsimp only [C]; field_simp [hc_pos.ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx0 hLx
  have hgx : (x ^ (-α) * L x) ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hx0 (-α)) hLx).ne'
  dsimp only [Pi.div_def]
  rw [div_div_div_cancel_right₀ hgx]

/-- Multivariate regular variation of a random vector in $\mathbb{R}^d$ with independent
regularly varying coordinates. -/
theorem isMultivariateRegularlyVarying_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {R : Fin d → Ω → ℝ}
    (hR_meas : ∀ j, Measurable (R j)) (hR_indep : iIndepFun R P)
    {α : ℝ} (hα : 0 < α) {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    {q c : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c j) (hc_pos : 0 < ∑ j : Fin d, c j)
    (hR_pos : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | x < R j ω} / (x ^ (-α) * L x)) atTop (𝓝 (q j * c j)))
    (hR_neg : ∀ j : Fin d,
      Tendsto (fun x ↦ P.real {ω | R j ω < -x} / (x ^ (-α) * L x)) atTop (𝓝 ((1 - q j) * c j))) :
    IsMultivariateRegularlyVarying P (fun ω ↦ WithLp.toLp 2 (fun j ↦ R j ω)) α := by
  let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ WithLp.toLp 2 (fun j ↦ R j ω)
  let g : ℝ → ℝ := fun x ↦ x ^ (-α) * L x
  let C : ℝ := ∑ j : Fin d, c j
  have hnorm := tendsto_norm_piLp_div_of_indep hR_meas hR_indep hα hL hq0 hq1 hc0 hc_pos
    hR_pos hR_neg
  have hg_pos : ∀ᶠ x in atTop, 0 < g x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx0 hLx
    exact mul_pos (Real.rpow_pos_of_pos hx0 (-α)) hLx
  have hRV : Asymptotics.IsRegularlyVarying (fun x ↦ P.real {ω | x < ‖V ω‖}) (-α) := by
    refine ⟨?_, fun r hr ↦ ?_⟩
    · filter_upwards [hg_pos, hnorm.eventually (lt_mem_nhds hc_pos)] with x hgx hx
      exact (div_pos_iff_of_pos_right hgx).mp hx
    · have h1 := hnorm.comp (tendsto_id.const_mul_atTop hr)
      have hdiv := (h1.mul (tendsto_rpow_mul_slowlyVarying_div (α := α) hr hL)).div
        hnorm hc_pos.ne'
      rw [mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hg_pos, (tendsto_id.const_mul_atTop hr).eventually hg_pos,
        hnorm.eventually (lt_mem_nhds hc_pos)] with x hgx hgrx hfx
      have hV_ne : P.real {ω | x < ‖V ω‖} ≠ 0 := ((div_pos_iff_of_pos_right hgx).mp hfx).ne'
      dsimp only [Function.comp_apply, id_eq] at hgrx
      dsimp only [Pi.mul_def, Pi.div_def, Function.comp_apply, id_eq, V, g]
      rcases mul_ne_zero_iff.mp hgx.ne' with ⟨hxα, hLx'⟩
      rcases mul_ne_zero_iff.mp hgrx.ne' with ⟨hrxα, hLrx'⟩
      field_simp [hxα, hLx', hrxα, hLrx', hV_ne]
  exact ⟨hα, hRV, axisSpectralMeasure d q c,
    isProbabilityMeasure_axisSpectralMeasure hq0 hq1 hc0 hc_pos,
    tendsto_evalOnUnitDirection_of_indep hR_meas hR_indep hα hL hq0 hq1 hc0 hc_pos hR_pos hR_neg⟩

end IndependentCoordinates

end Papers.arxiv_2202_00081
