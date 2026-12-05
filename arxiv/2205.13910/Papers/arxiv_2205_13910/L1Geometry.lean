module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2205_13910.Defs
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Density
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.L1Ball
import TauCeti.Probability.Distributions.Dirichlet.ReferenceMeasure

/-!
# Geometry and Uniform Measures on the $\ell_1$-Ball and $\ell_1$-Sphere

Definitions and basic measure-theoretic properties of the unit $\ell_1$-ball $B_1^d$,
the unit $\ell_1$-sphere $\partial B_1^d$, the uniform probability measure on $B_1^d$,
and the surface area measure and uniform probability measure on $\partial B_1^d$, building on the
canonical closed $\ell_1$-ball `Optimization.l1Ball` and norm `Convex.lpNorm`.

## Main declarations

- `l1OpenBall`, `l1Sphere`: open unit $\ell_1$-ball and unit $\ell_1$-sphere.
- `volume_l1Ball_one`, `volume_l1Sphere`, `volume_l1OpenBall`:
  exact Lebesgue volumes $\mathrm{Vol}_d(B_1^d) = 2^d / d!$.
- `uniformL1BallMeasure`, `isProbabilityMeasure_uniformL1BallMeasure`,
  `uniformL1BallMeasure_map_neg`: uniform probability measure on $B_1^d$.
- `orthantSign`, `orthantSignIsometryEquiv`, `l1FacetChart`:
  orthant sign reflections and affine facet charts of $\partial B_1^d$.
- `l1SphereSurfaceMeasure`, `l1SphereSurfaceMeasure_univ`,
  `l1SphereSurfaceMeasure_univ_div_volume_l1OpenBall`:
  $(d-1)$-dimensional surface area measure on $\partial B_1^d$ with total area
  $2^d \sqrt{d} / (d-1)!$ and ratio $d^{3/2}$ to $\mathrm{Vol}_d(B_1^d)$.
- `uniformL1SphereMeasure`, `uniformL1SphereMeasure_eq_average_dirichlet`,
  `isProbabilityMeasure_uniformL1SphereMeasure`, `ae_coord_ne_zero_uniformL1SphereMeasure`,
  `ae_mem_l1Sphere_uniformL1SphereMeasure`, `uniformL1SphereMeasure_map_neg`:
  uniform probability measure on $\partial B_1^d$.

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Section 1 (Notation: $B_1^d$ and $\partial B_1^d$), Section 2 (Intuition:
  $\mathrm{Vol}_{d-1}(\partial B_1^d) / \mathrm{Vol}_d(B_1^d) = d^{3/2}$).

## Formalization Notes

None.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### $\ell_1$-Ball and $\ell_1$-Sphere -/

/-- The open unit $\ell_1$-ball $B_1^d = \{x \in \mathbb{R}^d : \|x\|_1 < 1\}$. -/
def l1OpenBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Convex.lpNorm 1 x < 1}

/-- The unit $\ell_1$-sphere $\partial B_1^d = \{x \in \mathbb{R}^d : \|x\|_1 = 1\}$. -/
def l1Sphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Convex.lpNorm 1 x = 1}

@[simp]
theorem mem_l1OpenBall_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ l1OpenBall d ↔ Convex.lpNorm 1 x < 1 := by
  rfl

@[simp]
theorem mem_l1Sphere_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ l1Sphere d ↔ Convex.lpNorm 1 x = 1 := by
  rfl

theorem isOpen_l1OpenBall : IsOpen (l1OpenBall d) :=
  isOpen_lt (continuous_lpNorm 1) continuous_const

theorem measurableSet_l1OpenBall : MeasurableSet (l1OpenBall d) :=
  isOpen_l1OpenBall.measurableSet

theorem isClosed_l1Sphere : IsClosed (l1Sphere d) :=
  isClosed_eq (continuous_lpNorm 1) continuous_const

theorem measurableSet_l1Sphere : MeasurableSet (l1Sphere d) :=
  isClosed_l1Sphere.measurableSet

theorem l1OpenBall_subset_l1Ball_one : l1OpenBall d ⊆ Optimization.l1Ball (1 : ℝ) := by
  intro x hx
  rw [Optimization.mem_l1Ball_iff, ← Convex.lpNorm_one_eq]
  exact (mem_l1OpenBall_iff.mp hx).le

theorem l1Sphere_subset_l1Ball_one : l1Sphere d ⊆ Optimization.l1Ball (1 : ℝ) := by
  intro x hx
  rw [Optimization.mem_l1Ball_iff, ← Convex.lpNorm_one_eq]
  exact (mem_l1Sphere_iff.mp hx).le

theorem neg_mem_l1OpenBall_iff {x : EuclideanSpace ℝ (Fin d)} :
    -x ∈ l1OpenBall d ↔ x ∈ l1OpenBall d := by
  simp [l1OpenBall]

theorem neg_mem_l1Sphere_iff {x : EuclideanSpace ℝ (Fin d)} :
    -x ∈ l1Sphere d ↔ x ∈ l1Sphere d := by
  simp [l1Sphere]

theorem zero_mem_l1OpenBall : (0 : EuclideanSpace ℝ (Fin d)) ∈ l1OpenBall d := by
  simp [l1OpenBall]

theorem convex_l1OpenBall : Convex ℝ (l1OpenBall d) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_l1OpenBall_iff] at hx hy ⊢
  calc
    Convex.lpNorm 1 (a • x + b • y)
        ≤ Convex.lpNorm 1 (a • x) + Convex.lpNorm 1 (b • y) := Convex.lpNorm_add_le le_rfl _ _
    _ = |a| * Convex.lpNorm 1 x + |b| * Convex.lpNorm 1 y := by
      rw [Convex.lpNorm_smul le_rfl, Convex.lpNorm_smul le_rfl]
    _ = a * Convex.lpNorm 1 x + b * Convex.lpNorm 1 y := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * 1 + b * 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        subst hab
        simpa using hy
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
          (mul_le_mul_of_nonneg_left hy.le hb)
    _ = 1 := by linarith

theorem isCompact_l1Ball_one : IsCompact (Optimization.l1Ball (d := Fin d) 1) := by
  refine Metric.isCompact_of_isClosed_isBounded (Optimization.isClosed_l1Ball 1) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← Convex.lpNorm_two_eq]
  rw [Optimization.mem_l1Ball_iff, ← Convex.lpNorm_one_eq] at hx
  exact le_trans (Convex.lpNorm_le_of_le le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) x) hx

theorem isCompact_l1Sphere : IsCompact (l1Sphere d) :=
  isCompact_l1Ball_one.of_isClosed_subset isClosed_l1Sphere l1Sphere_subset_l1Ball_one

theorem volume_l1Ball_one (d : ℕ) :
    volume (Optimization.l1Ball (d := Fin d) 1) =
      ENNReal.ofReal ((2 : ℝ) ^ d / (d.factorial : ℝ)) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' TauCeti.l1Ball (Fin d) =
      Optimization.l1Ball (1 : ℝ) := by
    ext x
    simp [TauCeti.mem_l1Ball, Optimization.mem_l1Ball_iff]
  have hms : MeasurableSet (TauCeti.l1Ball (Fin d)) :=
    (TauCeti.isClosed_l1Ball (ι := Fin d)).measurableSet
  rw [← hpre, hmp.measure_preimage hms.nullMeasurableSet, TauCeti.volume_l1Ball, Fintype.card_fin]

theorem volume_l1Sphere (d : ℕ) : volume (l1Sphere d) = 0 := by
  have hsub : l1Sphere d ⊆ frontier (Optimization.l1Ball (d := Fin d) 1) := by
    intro x hx
    change x ∈ closure (Optimization.l1Ball (d := Fin d) 1) \
      interior (Optimization.l1Ball (d := Fin d) 1)
    refine ⟨subset_closure (l1Sphere_subset_l1Ball_one hx), fun hmem ↦ ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem
    obtain ⟨ε, hε, hball⟩ := hmem
    have hx_norm_pos : 0 < ‖x‖ := by
      have hne : x ≠ 0 := by
        intro h0
        have : Convex.lpNorm 1 x = 0 := by simp [h0]
        linarith [mem_l1Sphere_iff.mp hx]
      exact norm_pos_iff.mpr hne
    set t : ℝ := 1 + ε / (2 * ‖x‖)
    have ht_gt : 1 < t := by
      dsimp [t]
      linarith [div_pos hε (mul_pos two_pos hx_norm_pos)]
    have htx_ball : t • x ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub_eq : t • x - x = (t - 1) • x := by rw [sub_smul, one_smul]
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht_gt)]
      have h1 : t - 1 = ε / (2 * ‖x‖) := by dsimp [t]; ring
      rw [h1]
      have h2 : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp [hx_norm_pos.ne']
      linarith
    have htx_mem : Convex.lpNorm 1 (t • x) ≤ 1 := by
      have h := hball htx_ball
      rwa [Optimization.mem_l1Ball_iff, ← Convex.lpNorm_one_eq] at h
    rw [Convex.lpNorm_smul le_rfl, abs_of_pos (lt_trans zero_lt_one ht_gt),
      mem_l1Sphere_iff.mp hx, mul_one] at htx_mem
    linarith
  have hzero : volume (frontier (Optimization.l1Ball (d := Fin d) 1)) = 0 :=
    (Optimization.convex_l1Ball (d := Fin d) 1).addHaar_frontier volume
  exact measure_mono_null hsub hzero

theorem volume_l1OpenBall (d : ℕ) :
    volume (l1OpenBall d) = ENNReal.ofReal ((2 : ℝ) ^ d / (d.factorial : ℝ)) := by
  have hdiff : Optimization.l1Ball (d := Fin d) 1 = l1OpenBall d ∪ l1Sphere d := by
    ext x
    simp only [Optimization.mem_l1Ball_iff, ← Convex.lpNorm_one_eq, mem_union, mem_l1OpenBall_iff,
      mem_l1Sphere_iff]
    exact le_iff_lt_or_eq
  have hdisj : Disjoint (l1OpenBall d) (l1Sphere d) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (ne_of_lt hx1) hx2
  rw [← volume_l1Ball_one d, hdiff, measure_union hdisj measurableSet_l1Sphere,
    volume_l1Sphere d, add_zero]

/-- The uniform probability measure on the open unit $\ell_1$-ball $B_1^d$. -/
noncomputable def uniformL1BallMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (l1OpenBall d))⁻¹ • volume.restrict (l1OpenBall d)

theorem uniformL1BallMeasure_def (d : ℕ) :
    uniformL1BallMeasure d = (volume (l1OpenBall d))⁻¹ • volume.restrict (l1OpenBall d) := by
  rfl

theorem isProbabilityMeasure_uniformL1BallMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformL1BallMeasure d) := by
  constructor
  rw [uniformL1BallMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d / (d.factorial : ℝ) := by positivity
  have hne0 : volume (l1OpenBall d) ≠ 0 := by
    rw [volume_l1OpenBall d]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hnetop : volume (l1OpenBall d) ≠ ⊤ := by
    rw [volume_l1OpenBall d]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.inv_mul_cancel hne0 hnetop

theorem ae_mem_l1OpenBall_uniformL1BallMeasure :
    ∀ᵐ x ∂uniformL1BallMeasure d, x ∈ l1OpenBall d := by
  rw [ae_iff, uniformL1BallMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_l1OpenBall]
  change (volume (l1OpenBall d))⁻¹ * volume ((l1OpenBall d)ᶜ ∩ l1OpenBall d) = 0
  rw [Set.compl_inter_self, measure_empty, mul_zero]

theorem uniformL1BallMeasure_map_neg :
    (uniformL1BallMeasure d).map (fun x ↦ -x) = uniformL1BallMeasure d := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) ⁻¹' l1OpenBall d = l1OpenBall d := by
    ext x; exact neg_mem_l1OpenBall_iff
  rw [uniformL1BallMeasure, Measure.map_smul _ measurable_neg.aemeasurable]
  congr 1
  ext s hs
  rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs]
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) ⁻¹' (s ∩ l1OpenBall d) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) ⁻¹' s ∩ l1OpenBall d := by
    rw [Set.preimage_inter, hpre]
  rw [← h1, hmp.measure_preimage (hs.inter measurableSet_l1OpenBall).nullMeasurableSet]

theorem integral_uniformL1BallMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, f x ∂uniformL1BallMeasure d =
      ((d.factorial : ℝ) / (2 : ℝ) ^ d) • ∫ x in l1OpenBall d, f x := by
  rw [uniformL1BallMeasure, integral_smul_measure, volume_l1OpenBall d]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d / (d.factorial : ℝ) := by positivity
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, inv_div]

/-! ### Surface Measure and Uniform Probability Measure on the $\ell_1$-Sphere $\partial B_1^d$ -/

/-- Sign-flip reflection on `EuclideanSpace ℝ (Fin d)` corresponding to an orthant
$\sigma \in \{\mathrm{false}, \mathrm{true}\}^d$. -/
noncomputable def orthantSign (σ : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (if σ i then (1 : ℝ) else -1) * x i)

theorem orthantSign_def (σ : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    orthantSign σ x = WithLp.toLp 2 (fun i ↦ (if σ i then (1 : ℝ) else -1) * x i) := by
  rfl

@[simp]
theorem orthantSign_apply (σ : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    orthantSign σ x i = (if σ i then (1 : ℝ) else -1) * x i := by
  rfl

@[simp]
theorem orthantSign_orthantSign (σ : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    orthantSign σ (orthantSign σ x) = x := by
  ext i
  cases h : σ i <;> simp [h]

theorem orthantSign_isometry (σ : Fin d → Bool) : Isometry (orthantSign σ) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, orthantSign_apply, Real.norm_eq_abs, sq_abs]
  cases σ i
  · simp; ring
  · simp

/-- `orthantSign σ` packaged as a linear isometry equivalence on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def orthantSignIsometryEquiv (σ : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) where
  toFun := orthantSign σ
  invFun := orthantSign σ
  left_inv := orthantSign_orthantSign σ
  right_inv := orthantSign_orthantSign σ
  isometry_toFun := orthantSign_isometry σ

@[simp]
theorem orthantSignIsometryEquiv_apply (σ : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    orthantSignIsometryEquiv σ x = orthantSign σ x := by
  rfl

@[simp]
theorem orthantSignIsometryEquiv_symm (σ : Fin d → Bool) :
    (orthantSignIsometryEquiv σ).symm = orthantSignIsometryEquiv σ := by
  rfl

theorem measurable_orthantSign (σ : Fin d → Bool) : Measurable (orthantSign σ) :=
  (orthantSign_isometry σ).continuous.measurable

@[simp]
theorem lpNorm_orthantSign (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) : Convex.lpNorm p (orthantSign σ x) = Convex.lpNorm p x := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp only [Convex.lpNorm_top_eq]
    congr 1; ext i; cases h : σ i <;> simp [h]
  · have hp_ge1 : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_ge1
    rw [← ENNReal.ofReal_toReal hp_top, Convex.lpNorm_ofReal_eq_sum hp_pos,
      Convex.lpNorm_ofReal_eq_sum hp_pos]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : σ i <;> simp [h]

theorem neg_eq_orthantSign_not (σ : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    -(orthantSign σ x) = orthantSign (fun i ↦ !(σ i)) x := by
  ext i
  cases h : σ i <;> simp [h]

/-- Affine parametrization of the $\sigma$-orthant facet of $\partial B_1^d$ from the
$(d-1)$-dimensional Dirichlet chart region. -/
noncomputable def l1FacetChart (d : ℕ) [NeZero d] (σ : Fin d → Bool)
    (y : {i : Fin d // i ≠ 0} → ℝ) : EuclideanSpace ℝ (Fin d) :=
  orthantSign σ (TauCeti.Probability.dirichletChart (0 : Fin d) y)

theorem l1FacetChart_def (d : ℕ) [NeZero d] (σ : Fin d → Bool)
    (y : {i : Fin d // i ≠ 0} → ℝ) :
    l1FacetChart d σ y = orthantSign σ (TauCeti.Probability.dirichletChart (0 : Fin d) y) := by
  rfl

theorem continuous_l1FacetChart (d : ℕ) [NeZero d] (σ : Fin d → Bool) :
    Continuous (l1FacetChart d σ) :=
  (orthantSign_isometry σ).continuous.comp (TauCeti.Probability.continuous_dirichletChart (i₀ := 0))

theorem measurable_l1FacetChart (d : ℕ) [NeZero d] (σ : Fin d → Bool) :
    Measurable (l1FacetChart d σ) :=
  (continuous_l1FacetChart d σ).measurable

/-- The $(d-1)$-dimensional surface area measure $\mathrm{d}S$ on $\partial B_1^d$, obtained by
summing the Jacobian-weighted ($\sqrt{d}$) Lebesgue pushforwards over all $2^d$ facets.
In `IntegrationByParts.lean` this measure is proved to coincide with
`μHE[d - 1].restrict (l1Sphere d)`. -/
noncomputable def l1SphereSurfaceMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  if hd : d = 0 then 0
  else
    have : NeZero d := ⟨hd⟩
    ENNReal.ofReal (Real.sqrt d) •
      ∑ σ : Fin d → Bool,
        (volume.restrict (TauCeti.Probability.dirichletChartRegion (0 : Fin d))).map
          (l1FacetChart d σ)

theorem l1SphereSurfaceMeasure_of_neZero (d : ℕ) [NeZero d] :
    l1SphereSurfaceMeasure d =
      ENNReal.ofReal (Real.sqrt d) •
        ∑ σ : Fin d → Bool,
          (volume.restrict (TauCeti.Probability.dirichletChartRegion (0 : Fin d))).map
            (l1FacetChart d σ) := by
  rw [l1SphereSurfaceMeasure]
  simp [NeZero.ne d]

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private theorem gamma_fin_card_eq_factorial {d : ℕ} (hd : 0 < d) :
    Real.Gamma (∑ _i : Fin d, (1 : ℝ)) = ((d - 1).factorial : ℝ) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hd1 : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
    have : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    exact_mod_cast this
  rw [hd1, Real.Gamma_nat_eq_factorial]

private theorem dirichletChartPDF_ones_eq {d : ℕ} [NeZero d] (hd : 0 < d)
    (y : {i : Fin d // i ≠ 0} → ℝ) :
    TauCeti.Probability.dirichletChartPDF (fun _ : Fin d ↦ (1 : ℝ)) 0 y =
      (TauCeti.Probability.dirichletChartRegion (0 : Fin d)).indicator
        (fun _ ↦ ENNReal.ofReal ((d - 1).factorial : ℝ)) y := by
  by_cases hy : y ∈ TauCeti.Probability.dirichletChartRegion (0 : Fin d)
  · rw [TauCeti.Probability.dirichletChartPDF_of_mem _ hy, Set.indicator_of_mem hy]
    have hgam := gamma_fin_card_eq_factorial hd
    simp only [Real.Gamma_one, Finset.prod_const_one, div_one, sub_self, Real.rpow_zero,
      mul_one]
    rw [hgam]
  · rw [TauCeti.Probability.dirichletChartPDF_of_notMem _ hy, Set.indicator_of_notMem hy]

/-- Total surface area of $\partial B_1^d$:
$\mathrm{Vol}_{d-1}(\partial B_1^d) = 2^d \sqrt{d} / (d - 1)!$. -/
theorem l1SphereSurfaceMeasure_univ (hd : 0 < d) :
    l1SphereSurfaceMeasure d Set.univ =
      ENNReal.ofReal ((2 : ℝ) ^ d * Real.sqrt d / ((d - 1).factorial : ℝ)) := by
  have : NeZero d := ⟨hd.ne'⟩
  have h1 : ∫⁻ y, TauCeti.Probability.dirichletChartPDF (fun _ : Fin d ↦ (1 : ℝ)) 0 y = 1 :=
    TauCeti.Probability.lintegral_dirichletChartPDF_eq_one (fun _ ↦ zero_lt_one) 0
  have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := by positivity
  have hvol_reg : volume (TauCeti.Probability.dirichletChartRegion (0 : Fin d)) =
      ENNReal.ofReal (((d - 1).factorial : ℝ)⁻¹) := by
    have h2 : ENNReal.ofReal ((d - 1).factorial : ℝ) *
        volume (TauCeti.Probability.dirichletChartRegion (0 : Fin d)) = 1 := by
      calc
        ENNReal.ofReal ((d - 1).factorial : ℝ) *
            volume (TauCeti.Probability.dirichletChartRegion (0 : Fin d))
            = ∫⁻ y, (TauCeti.Probability.dirichletChartRegion (0 : Fin d)).indicator
                (fun _ ↦ ENNReal.ofReal ((d - 1).factorial : ℝ)) y := by
          rw [lintegral_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion 0),
            lintegral_const, Measure.restrict_apply_univ]
        _ = 1 := by
          simp_rw [← dirichletChartPDF_ones_eq hd]
          exact h1
    rw [ENNReal.ofReal_inv_of_pos hfac_pos]
    have hne0 : ENNReal.ofReal ((d - 1).factorial : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hfac_pos).ne'
    calc
      volume (TauCeti.Probability.dirichletChartRegion (0 : Fin d))
          = (ENNReal.ofReal ((d - 1).factorial : ℝ))⁻¹ *
              (ENNReal.ofReal ((d - 1).factorial : ℝ) *
                volume (TauCeti.Probability.dirichletChartRegion (0 : Fin d))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
      _ = (ENNReal.ofReal ((d - 1).factorial : ℝ))⁻¹ := by rw [h2, mul_one]
  rw [l1SphereSurfaceMeasure_of_neZero d, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  have hterm : ∀ σ : Fin d → Bool,
      ((volume.restrict (TauCeti.Probability.dirichletChartRegion (0 : Fin d))).map
        (l1FacetChart d σ)) Set.univ = ENNReal.ofReal (((d - 1).factorial : ℝ)⁻¹) := fun σ ↦ by
    rw [Measure.map_apply (measurable_l1FacetChart d σ) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, hvol_reg]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- Surface-area-to-volume ratio of the unit $\ell_1$-ball (`neurips_submission.tex:219`):
$\mathrm{Vol}_{d-1}(\partial B_1^d) / \mathrm{Vol}_d(B_1^d) = d^{3/2}$. -/
theorem l1SphereSurfaceMeasure_univ_div_volume_l1OpenBall (hd : 0 < d) :
    (l1SphereSurfaceMeasure d Set.univ).toReal / (volume (l1OpenBall d)).toReal =
      (d : ℝ) ^ (3 / 2 : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [l1SphereSurfaceMeasure_univ hd, volume_l1OpenBall d,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hfac : (d : ℝ) * ((d - 1).factorial : ℝ) = (d.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred hd.ne'
  have hpow : (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) * Real.sqrt d := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hpow]
  have h2pow : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hfac_ne : ((d - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfac_d_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  field_simp [h2pow, hfac_ne, hfac_d_ne]
  rw [← hfac]; ring

/-- The uniform probability measure on the unit $\ell_1$-sphere $\partial B_1^d$. -/
noncomputable def uniformL1SphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (l1SphereSurfaceMeasure d Set.univ)⁻¹ • l1SphereSurfaceMeasure d

theorem uniformL1SphereMeasure_def (d : ℕ) :
    uniformL1SphereMeasure d =
      (l1SphereSurfaceMeasure d Set.univ)⁻¹ • l1SphereSurfaceMeasure d := by
  rfl

/-- `uniformL1SphereMeasure d` equals the uniform average over all $2^d$ orthant sign reflections
of the flat Dirichlet$(1, \dots, 1)$ distribution on the standard simplex. -/
theorem uniformL1SphereMeasure_eq_average_dirichlet (hd : 0 < d) :
    uniformL1SphereMeasure d =
      ((2 : ℝ≥0∞) ^ d)⁻¹ •
        ∑ σ : Fin d → Bool,
          (TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map (orthantSign σ) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hdir : TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ)) =
      ENNReal.ofReal ((d - 1).factorial : ℝ) •
        (volume.restrict (TauCeti.Probability.dirichletChartRegion (0 : Fin d))).map
          (TauCeti.Probability.dirichletChart (0 : Fin d)) := by
    rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
      (fun _ ↦ zero_lt_one) 0]
    have hwd : (volume : Measure ({i : Fin d // i ≠ 0} → ℝ)).withDensity
        (TauCeti.Probability.dirichletChartPDF (fun _ : Fin d ↦ (1 : ℝ)) 0) =
        ENNReal.ofReal ((d - 1).factorial : ℝ) •
          volume.restrict (TauCeti.Probability.dirichletChartRegion (0 : Fin d)) := by
      ext s hs
      rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
      simp_rw [dirichletChartPDF_ones_eq hd]
      rw [lintegral_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion 0),
        Measure.restrict_restrict (TauCeti.Probability.measurableSet_dirichletChartRegion 0),
        lintegral_const, Measure.restrict_apply_univ, Set.inter_comm]
    rw [hwd, Measure.map_smul _ TauCeti.Probability.measurable_dirichletChart.aemeasurable]
  have hmap : ∀ σ : Fin d → Bool,
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map (orthantSign σ) =
        ENNReal.ofReal ((d - 1).factorial : ℝ) •
          (volume.restrict (TauCeti.Probability.dirichletChartRegion (0 : Fin d))).map
            (l1FacetChart d σ) := fun σ ↦ by
    rw [hdir, Measure.map_smul _ (measurable_orthantSign σ).aemeasurable,
      Measure.map_map (measurable_orthantSign σ) (TauCeti.Probability.measurable_dirichletChart)]
    rfl
  simp_rw [hmap, ← Finset.smul_sum, smul_smul]
  rw [uniformL1SphereMeasure, l1SphereSurfaceMeasure_univ hd, l1SphereSurfaceMeasure_of_neZero d,
    smul_smul]
  congr 1
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ d * Real.sqrt d / ((d - 1).factorial : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [← ENNReal.ofReal_inv_of_pos hpos1, ← ENNReal.ofReal_mul (by positivity)]
  have h2pow : ((2 : ℝ≥0∞) ^ d)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [h2pow, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hsqrt_pos.ne']

theorem isProbabilityMeasure_uniformL1SphereMeasure (hd : 0 < d) :
    IsProbabilityMeasure (uniformL1SphereMeasure d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one
  constructor
  rw [uniformL1SphereMeasure_eq_average_dirichlet hd, smul_apply, smul_eq_mul,
    finset_sum_measure_apply]
  have hterm : ∀ σ : Fin d → Bool,
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map (orthantSign σ))
        Set.univ = 1 := fun σ ↦ by
    rw [Measure.map_apply (measurable_orthantSign σ) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  exact ENNReal.inv_mul_cancel (by simp : (2 : ℝ≥0∞) ^ d ≠ 0) (by simp)

theorem ae_coord_ne_zero_uniformL1SphereMeasure (hd : 0 < d) :
    ∀ᵐ ζ ∂uniformL1SphereMeasure d, ∀ i : Fin d, ζ i ≠ 0 := by
  rw [ae_iff, uniformL1SphereMeasure_eq_average_dirichlet hd, smul_apply, smul_eq_mul,
    finset_sum_measure_apply]
  have h0 : ∀ σ : Fin d → Bool,
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map (orthantSign σ))
        {ζ | ¬∀ i : Fin d, ζ i ≠ 0} = 0 := by
    intro σ
    have hms : MeasurableSet {ζ : EuclideanSpace ℝ (Fin d) | ¬∀ i : Fin d, ζ i ≠ 0} := by
      have h1 : {ζ : EuclideanSpace ℝ (Fin d) | ¬∀ i : Fin d, ζ i ≠ 0} =
          ⋃ i : Fin d, {ζ : EuclideanSpace ℝ (Fin d) | ζ i = 0} := by
        ext ζ; simp
      rw [h1]
      exact MeasurableSet.iUnion fun i ↦
        (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).measurableSet
    rw [Measure.map_apply (measurable_orthantSign σ) hms]
    have hsub : orthantSign σ ⁻¹' {ζ | ¬∀ i : Fin d, ζ i ≠ 0} ⊆
        {x : EuclideanSpace ℝ (Fin d) | ¬∀ i : Fin d, 0 < x i} := by
      intro x hx hpos
      apply hx
      intro i
      have hi : 0 < x i := hpos i
      cases h : σ i <;> simp [orthantSign_apply, h, hi.ne']
    exact measure_mono_null hsub (ae_iff.mp TauCeti.Probability.ae_pos_dirichletMeasure)
  change ((2 : ℝ≥0∞) ^ d)⁻¹ *
      ∑ σ : Fin d → Bool,
        ((TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map (orthantSign σ))
          {ζ | ¬∀ i : Fin d, ζ i ≠ 0} = 0
  rw [Finset.sum_eq_zero fun σ _ ↦ h0 σ, mul_zero]

theorem ae_mem_l1Sphere_uniformL1SphereMeasure (hd : 0 < d) :
    ∀ᵐ ζ ∂uniformL1SphereMeasure d, ζ ∈ l1Sphere d := by
  rw [ae_iff, uniformL1SphereMeasure_eq_average_dirichlet hd, smul_apply, smul_eq_mul,
    finset_sum_measure_apply]
  have h0 : ∀ σ : Fin d → Bool,
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map (orthantSign σ))
        (l1Sphere d)ᶜ = 0 := by
    intro σ
    rw [Measure.map_apply (measurable_orthantSign σ) measurableSet_l1Sphere.compl]
    have hae : ∀ᵐ x ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ)),
        orthantSign σ x ∈ l1Sphere d := by
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure,
        TauCeti.Probability.ae_sum_eq_one_dirichletMeasure] with x hpos hsum
      rw [mem_l1Sphere_iff, lpNorm_orthantSign, Convex.lpNorm_one_eq]
      have habs : ∀ i : Fin d, |x i| = x i := fun i ↦ abs_of_pos (hpos i)
      simp_rw [habs]
      exact hsum
    exact ae_iff.mp hae
  change ((2 : ℝ≥0∞) ^ d)⁻¹ *
      ∑ σ : Fin d → Bool,
        ((TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map (orthantSign σ))
          (l1Sphere d)ᶜ = 0
  rw [Finset.sum_eq_zero fun σ _ ↦ h0 σ, mul_zero]

theorem uniformL1SphereMeasure_map_neg (hd : 0 < d) :
    (uniformL1SphereMeasure d).map (fun x ↦ -x) = uniformL1SphereMeasure d := by
  rw [uniformL1SphereMeasure_eq_average_dirichlet hd,
    Measure.map_smul _ measurable_neg.aemeasurable]
  congr 1
  ext s hs
  rw [Measure.map_apply measurable_neg hs, finset_sum_measure_apply, finset_sum_measure_apply]
  have hterm : ∀ σ : Fin d → Bool,
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map (orthantSign σ))
        ((fun x ↦ -x) ⁻¹' s) =
      ((TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map
        (orthantSign (fun i ↦ !(σ i)))) s := fun σ ↦ by
    rw [Measure.map_apply (measurable_orthantSign σ) (measurable_neg hs),
      Measure.map_apply (measurable_orthantSign _) hs]
    congr 1
    ext x
    simp [neg_eq_orthantSign_not]
  simp_rw [hterm]
  let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun σ i ↦ !(σ i)
      invFun := fun σ i ↦ !(σ i)
      left_inv := fun σ ↦ by ext i; exact Bool.not_not (σ i)
      right_inv := fun σ ↦ by ext i; exact Bool.not_not (σ i) }
  exact Equiv.sum_comp e (fun σ : Fin d → Bool ↦
    ((TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).map (orthantSign σ)) s)

end

end Papers.arxiv_2205_13910
