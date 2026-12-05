module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.Analysis.Fourier.SpectralBarron.CosineModes
public import PaperLib.Analysis.Sobolev.HDivSpace
public import Papers.arxiv_2206_07474.RademacherRules

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Unit Hypercube Lipschitz Geometry, Surface Measure, Probability Measures, and Facet Normals

Domain geometry, uniform Lipschitz boundary regularity (`MeasureTheory.IsBoundedLipschitzDomain`),
polyhedral facet stratification, total surface measure $2d$, uniform interior and boundary
probability measures, and facet-wise outer unit normal identification for the unit hypercube
$\Omega = (0, 1)^d$ ($\overline{\Omega} = [0, 1]^d$) in `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2206_07474.unitCubeOpens`, `Papers.arxiv_2206_07474.unitOpenCubeOpens`,
  `Papers.arxiv_2206_07474.unitCubeInteriorProbMeasure`: open unit hypercube $(0, 1)^d$ as an
  `Opens (EuclideanSpace ℝ (Fin d))`, open/closed polyhedron bridges, convexity, closure/frontier
  identities, Lebesgue volume $1$, and uniform interior probability measure.
- `Papers.arxiv_2206_07474.isBoundedLipschitzDomain_of_isLipschitzDomainWith_image`,
  `Papers.arxiv_2206_07474.isBoundedLipschitzDomain_of_ball_subset_of_subset_ball`,
  `Papers.arxiv_2206_07474.isBoundedLipschitzDomain_unitCubeOpens`: uniform Euclidean graph-chart
  bridge, bounded open convex Lipschitz regularity, and `IsBoundedLipschitzDomain` on $(0, 1)^d$.
- `Papers.arxiv_2206_07474.euclideanSurfaceMeasure_unitCubeOpens_univ`,
  `Papers.arxiv_2206_07474.toReal_euclideanSurfaceMeasure_unitCubeOpens_univ`,
  `Papers.arxiv_2206_07474.unitCubeBoundaryProbMeasure`,
  `Papers.arxiv_2206_07474.instIsProbabilityMeasure_unitCubeBoundaryProbMeasure`,
  `Papers.arxiv_2206_07474.integral_unitCubeBoundaryProbMeasure_eq`: boundary surface measure $2d$
  and uniform boundary probability measure on $\partial(0, 1)^d$.
- `Papers.arxiv_2206_07474.unitCubeOuterNormal`,
  `Papers.arxiv_2206_07474.unitCubeOuterNormal_ae_eq_unitCubeNormal_on_facet`,
  `Papers.arxiv_2206_07474.inner_unitCubeOuterNormal_ae_eq_zero`,
  `Papers.arxiv_2206_07474.inner_gradient_sum_cos_unitCubeOuterNormal_ae_eq_zero`: Borel outer
  unit normal, facet-wise $\pm e_k$ identification, and Neumann benchmark verification.

## Source correspondence

Corresponds to `Error_MRM_SINUMv0.tex` (`arXiv:2206.07474v1`):
- Section 2.2 & Section 2.4 (`\label{theorem:main_N}`, lines 129, 170,
  248--275): Lipschitz domain hypothesis on $\Omega$, unit-cube domain $\Omega = (0, 1)^d$ with
  closure $[0, 1]^d$, and uniform interior/boundary sampling distributions.
- Section 4.2 (`\label{sec:rc_complexity}`, lines 566, 764--770):
  coordinate bounds $|x_j| \le 1$, $|n_j| \le 1$, and rectangular boundary normal structure.
- Section 5.2 (`\label{eq:elliptic_D}`, lines 861--930): unit-cube
  Dirichlet and homogeneous Neumann $\sum_{i=1}^d \cos(\pi x_i)$ benchmark geometry.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_07474
open Bornology Filter MeasureTheory Metric Module ProbabilityTheory Real Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Open Unit Hypercube `(0, 1)^d`, Closure, Polyhedron Bridges & Interior Measure -/
section UnitCubeGeometry

/-- Open unit hypercube $\Omega = (0, 1)^d \subseteq \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitCubeOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) := SpectralBarron.unitOpenCubeOpens d
/-- Alias `unitOpenCubeOpens` for `unitCubeOpens`. -/
abbrev unitOpenCubeOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) := unitCubeOpens d
/-- Definitional bridge from `unitCubeOpens` to `SpectralBarron.unitOpenCubeOpens`. -/
lemma unitCubeOpens_def (d : ℕ) : unitCubeOpens d = SpectralBarron.unitOpenCubeOpens d := by rfl
/-- Explicit set carrier `{x | ∀ k, 0 < x k ∧ x k < 1}` of `unitCubeOpens d`. -/
theorem coe_unitCubeOpens (d : ℕ) :
    (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∀ k : Fin d, 0 < x k ∧ x k < 1} := by rfl
/-- Coordinatewise membership characterization for `unitCubeOpens d`. -/
@[simp] theorem mem_unitCubeOpens_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeOpens d ↔ ∀ k : Fin d, 0 < x k ∧ x k < 1 := by exact Iff.rfl
/-- Identification of `unitClosedCube d` with `SpectralBarron.unitClosedCube d`. -/
theorem unitClosedCube_eq_spectralBarron (d : ℕ) :
    unitClosedCube d = SpectralBarron.unitClosedCube d := by
  rw [unitClosedCube_def, SpectralBarron.unitClosedCube_def]
/-- Identification of `(unitCubeOpens d : Set _)` with `TauCeti.openPolyhedron`. -/
theorem coe_unitCubeOpens_eq_openPolyhedron (d : ℕ) :
    (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) =
      TauCeti.openPolyhedron (TauCeti.unitCubeNormal d) (TauCeti.unitCubeThreshold d) := by
  rw [coe_unitCubeOpens, TauCeti.openPolyhedron_unitCube]
/-- Identification of `unitClosedCube d` with `TauCeti.closedPolyhedron`. -/
theorem unitClosedCube_eq_closedPolyhedron (d : ℕ) :
    unitClosedCube d =
      TauCeti.closedPolyhedron (TauCeti.unitCubeNormal d) (TauCeti.unitCubeThreshold d) := by
  rw [unitClosedCube_def, TauCeti.closedPolyhedron_unitCube]; rfl
/-- `unitClosedCube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitClosedCube (d : ℕ) : IsClosed (unitClosedCube d) := by
  rw [unitClosedCube_eq_spectralBarron]; exact SpectralBarron.isClosed_unitClosedCube d
/-- `unitClosedCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitClosedCube (d : ℕ) : IsCompact (unitClosedCube d) := by
  rw [unitClosedCube_eq_spectralBarron]; exact SpectralBarron.isCompact_unitClosedCube d
/-- `unitClosedCube d` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_unitClosedCube (d : ℕ) : Bornology.IsBounded (unitClosedCube d) :=
  (isCompact_unitClosedCube d).isBounded
/-- The midpoint `(1/2, ..., 1/2)` witnesses nonemptiness of `unitCubeOpens d`. -/
theorem nonempty_unitCubeOpens (d : ℕ) :
    (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  unitCubeOpens_def d ▸ SpectralBarron.nonempty_unitOpenCube d
/-- The open unit hypercube `(0, 1)^d` is contained in `[0, 1]^d`. -/
theorem unitCubeOpens_subset_unitClosedCube (d : ℕ) :
    (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitClosedCube d := by
  rw [unitCubeOpens_def, SpectralBarron.coe_unitOpenCubeOpens, unitClosedCube_eq_spectralBarron]
  exact SpectralBarron.unitOpenCube_subset_unitClosedCube d
/-- The open unit hypercube `(0, 1)^d` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_unitCubeOpens (d : ℕ) :
    Bornology.IsBounded (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) :=
  (isBounded_unitClosedCube d).subset (unitCubeOpens_subset_unitClosedCube d)
/-- The open unit hypercube `(0, 1)^d` is convex over `ℝ`. -/
theorem convex_unitCubeOpens (d : ℕ) :
    Convex ℝ (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) :=
  coe_unitCubeOpens_eq_openPolyhedron d ▸
    TauCeti.convex_openPolyhedron (TauCeti.unitCubeNormal d) (TauCeti.unitCubeThreshold d)
/-- The open unit hypercube `(0, 1)^d` is preconnected. -/
theorem isPreconnected_unitCubeOpens (d : ℕ) :
    IsPreconnected (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) :=
  (convex_unitCubeOpens d).isPreconnected
/-- The topological closure of `(0, 1)^d` equals `[0, 1]^d` (`unitClosedCube d`). -/
theorem closure_unitCubeOpens_eq (d : ℕ) :
    closure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) = unitClosedCube d := by
  rw [unitCubeOpens_def, SpectralBarron.coe_unitOpenCubeOpens, unitClosedCube_eq_spectralBarron]
  exact SpectralBarron.closure_unitOpenCube d
/-- The topological frontier of `(0, 1)^d` is contained in `[0, 1]^d` (`unitClosedCube d`). -/
theorem frontier_unitCubeOpens_subset_unitClosedCube (d : ℕ) :
    frontier (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitClosedCube d :=
  frontier_subset_closure.trans (closure_unitCubeOpens_eq d).subset
/-- Every point in `closure (unitCubeOpens d)` has coordinates bounded in absolute value by `1`. -/
theorem abs_coord_le_one_of_mem_closure_unitCubeOpens {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) : |x j| ≤ 1 :=
  abs_coord_le_one_of_mem_unitClosedCube ((closure_unitCubeOpens_eq d) ▸ hx) j
/-- The Lebesgue volume of `(0, 1)^d` is `1`. -/
@[simp] theorem volume_unitCubeOpens (d : ℕ) :
    volume (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) = 1 :=
  (unitCubeOpens_def d ▸ SpectralBarron.volume_unitOpenCube d)
/-- `volume.restrict (unitCubeOpens d)` is a Borel probability measure. -/
scoped instance instIsProbabilityMeasure_restrict_unitCubeOpens (d : ℕ) :
    IsProbabilityMeasure (volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))) where
  measure_univ := by simp
/-- Lebesgue measure restricted to `(0, 1)^d` equals the mapped product uniform measure. -/
theorem volume_restrict_unitCubeOpens_eq_map_pi (d : ℕ) :
    volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) =
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Icc (0 : ℝ) 1)).map
        (EuclideanSpace.equiv (Fin d) ℝ).symm := by
  rw [unitCubeOpens_def, SpectralBarron.coe_unitOpenCubeOpens]
  have hmp := (SpectralBarron.measurePreserving_ofLp_unitOpenCube d).symm
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hfn : ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.symm =
      ⇑(EuclideanSpace.equiv (Fin d) ℝ).symm := rfl
  rw [← hmp.map_eq, hfn, Measure.restrict_congr_set Ioo_ae_eq_Icc]
/-- Lebesgue measure restricted to `[0, 1]^d` equals the mapped product uniform measure. -/
theorem volume_restrict_unitClosedCube_eq_map_pi (d : ℕ) :
    volume.restrict (unitClosedCube d) =
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Icc (0 : ℝ) 1)).map
        (EuclideanSpace.equiv (Fin d) ℝ).symm := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) = unitClosedCube d := by
    ext x; simp only [mem_preimage, mem_univ_pi, mem_unitClosedCube_iff]; rfl
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (volume.restrict (unitClosedCube d))
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have hfn : ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.symm =
      ⇑(EuclideanSpace.equiv (Fin d) ℝ).symm := rfl
  rw [← (hmp.symm (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).map_eq, hfn]
/-- Lebesgue measure restricted to `(0, 1)^d` coincides with that on `[0, 1]^d`. -/
theorem volume_restrict_unitCubeOpens_eq_restrict_unitClosedCube (d : ℕ) :
    volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) =
      volume.restrict (unitClosedCube d) :=
  (volume_restrict_unitCubeOpens_eq_map_pi d).trans
    (volume_restrict_unitClosedCube_eq_map_pi d).symm
/-- The Lebesgue volume of `[0, 1]^d` is `1`. -/
@[simp] theorem volume_unitClosedCube (d : ℕ) : volume (unitClosedCube d) = 1 := by
  rw [← Measure.restrict_apply_univ, ← volume_restrict_unitCubeOpens_eq_restrict_unitClosedCube,
    Measure.restrict_apply_univ, volume_unitCubeOpens]
/-- The frontier $\partial(0, 1)^d$ has $d$-dimensional Lebesgue volume $0$. -/
@[simp] theorem volume_frontier_unitCubeOpens (d : ℕ) :
    volume (frontier (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  have h1 : (volume.restrict (unitClosedCube d))
      (frontier (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))) =
      volume (frontier (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [Measure.restrict_apply isClosed_frontier.measurableSet,
      inter_eq_left.mpr (frontier_unitCubeOpens_subset_unitClosedCube d)]
  have hdisj : frontier (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) ∩
      (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
    rw [(unitCubeOpens d).isOpen.frontier_eq]; exact sdiff_inter_self
  rw [← h1, ← volume_restrict_unitCubeOpens_eq_restrict_unitClosedCube,
    Measure.restrict_apply isClosed_frontier.measurableSet, hdisj, measure_empty]
/-- Uniform Lebesgue probability measure on the open unit hypercube `(0, 1)^d`. -/
def unitCubeInteriorProbMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))
/-- Definitional expansion of `unitCubeInteriorProbMeasure`. -/
lemma unitCubeInteriorProbMeasure_def (d : ℕ) :
    unitCubeInteriorProbMeasure d =
      volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) := by rfl
/-- `unitCubeInteriorProbMeasure d` is a Borel probability measure on `EuclideanSpace ℝ (Fin d)`. -/
scoped instance instIsProbabilityMeasure_unitCubeInteriorProbMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeInteriorProbMeasure d) := by
  rw [unitCubeInteriorProbMeasure_def]; infer_instance
/-- `unitCubeInteriorProbMeasure d` assigns measure `0` to `(unitCubeOpens d)ᶜ`. -/
theorem unitCubeInteriorProbMeasure_compl_unitCubeOpens (d : ℕ) :
    unitCubeInteriorProbMeasure d (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
  rw [unitCubeInteriorProbMeasure_def,
    Measure.restrict_apply (unitCubeOpens d).isOpen.measurableSet.compl, compl_inter_self,
    measure_empty]
/-- `unitCubeInteriorProbMeasure d` assigns measure `0` to `(unitClosedCube d)ᶜ`. -/
theorem unitCubeInteriorProbMeasure_compl_unitClosedCube (d : ℕ) :
    unitCubeInteriorProbMeasure d (unitClosedCube d)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (unitCubeOpens_subset_unitClosedCube d))
    (unitCubeInteriorProbMeasure_compl_unitCubeOpens d)
/-- Integrating against `unitCubeInteriorProbMeasure d` equals the set integral over `(0, 1)^d`. -/
theorem integral_unitCubeInteriorProbMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, g x ∂unitCubeInteriorProbMeasure d =
      ∫ x in (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))), g x := by
  rw [unitCubeInteriorProbMeasure_def]
end UnitCubeGeometry

/-! ### 2. `IsBoundedLipschitzDomain` for Bounded Open Convex Domains & `(0, 1)^d` -/
section ConvexLipschitzDomain

/-- Every bounded subset $\Omega \subseteq \mathbb{R}^d$ ($d > 0$) whose image under
`TauCeti.PDE.euclideanSplitEquiv hd` satisfies `Set.IsLipschitzDomainWith` is a bounded Lipschitz
domain in the sense of `MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem isBoundedLipschitzDomain_of_isLipschitzDomainWith_image {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ≥0} (hbdd : Bornology.IsBounded Ω)
    (hLD : (TauCeti.PDE.euclideanSplitEquiv hd '' Ω).IsLipschitzDomainWith L) :
    MeasureTheory.IsBoundedLipschitzDomain Ω := by
  let X := EuclideanSpace ℝ (Fin d); let E := EuclideanSpace ℝ (Fin (d - 1))
  let W := WithLp 2 (ℝ × E); let g : X ≃ₗᵢ[ℝ] W := TauCeti.PDE.euclideanSplitEquiv hd
  obtain ⟨hLD_open, hLD_at⟩ := (Set.isLipschitzDomainWith_iff (g '' Ω) L).mp hLD
  have hopen : IsOpen Ω := g.toHomeomorph.isOpen_image.mp hLD_open
  have hbddW : Bornology.IsBounded (g '' Ω) := g.isometry.lipschitzWith.isBounded_image hbdd
  let K : Set W := frontier (g '' Ω)
  have hK : IsCompact K :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hbddW.closure.subset frontier_subset_closure)
  have hLD_ex : ∀ x ∈ K, ∃ (e : W ≃ᵃⁱ[ℝ] W) (φ : E → ℝ) (a b : ℝ),
      e x = 0 ∧ (g '' Ω).IsLipschitzChartWith L e φ a b :=
    fun x hx ↦ (Set.isLipschitzDomainAtWith_iff (g '' Ω) L x).mp (hLD_at x hx)
  choose! e φ a b hex hchart using hLD_ex
  have hnhds : ∀ x ∈ K, e x ⁻¹' TauCeti.normalCylinder (a x / 2) (b x / 2) ∈ 𝓝 x := fun x hx ↦ by
    have ha := (hchart x hx).toIsLipschitzChart.height_pos
    have hb := (hchart x hx).toIsLipschitzChart.radius_pos
    exact ((hchart x hx).mono_radii (half_pos ha) (half_pos hb) (half_le_self ha.le)
      (half_le_self hb.le)).preimage_normalCylinder_mem_nhds (hex x hx)
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover _ hnhds
  rw [isBoundedLipschitzDomain_iff]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · refine ⟨hbdd, 1, 1, hasLipschitzBoundary_iff.mpr
      ⟨hd, zero_lt_one, zero_lt_one, hopen, fun z hz ↦ False.elim ?_⟩⟩
    have hpK : g z ∈ K := by
      rw [show K = g.toHomeomorph '' frontier Ω from (g.toHomeomorph.image_frontier Ω).symm]
      exact ⟨z, hz, rfl⟩
    simpa using hcover hpK
  · let a₀ : ℝ := t.inf' ht fun x ↦ a x / 2; let b₀ : ℝ := t.inf' ht fun x ↦ b x / 2
    have ha₀ : 0 < a₀ := (Finset.lt_inf'_iff ht).mpr fun x hx ↦
      half_pos (hchart x (htK x hx)).toIsLipschitzChart.height_pos
    have hb₀ : 0 < b₀ := (Finset.lt_inf'_iff ht).mpr fun x hx ↦
      half_pos (hchart x (htK x hx)).toIsLipschitzChart.radius_pos
    let M : ℝ := max (L : ℝ) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let r₀ : ℝ := min b₀ (a₀ / (2 * M + 2))
    have hr₀_pos : 0 < r₀ := lt_min hb₀ (div_pos ha₀ (by positivity))
    have hMr₀_le : (2 * M + 2) * r₀ ≤ a₀ :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ a₀ (by positivity))
    refine ⟨hbdd, r₀, M, hasLipschitzBoundary_iff.mpr
      ⟨hd, hr₀_pos, hM_pos, hopen, fun z hz ↦ ?_⟩⟩
    let p : W := g z
    have hpK : p ∈ K := by
      rw [show K = g.toHomeomorph '' frontier Ω from (g.toHomeomorph.image_frontier Ω).symm]
      exact ⟨z, hz, rfl⟩
    obtain ⟨x, hxt, hp_cyl⟩ := mem_iUnion₂.mp (hcover hpK)
    have hxK : x ∈ K := htK x hxt
    rw [mem_preimage, TauCeti.mem_normalCylinder] at hp_cyl
    have hf_lt : |(e x p).fst| < a x / 2 := abs_lt.mpr ⟨hp_cyl.1, hp_cyl.2.1⟩
    have hs_lt : ‖(e x p).snd‖ < b x / 2 := hp_cyl.2.2
    have ha₀_le : a₀ ≤ a x / 2 := Finset.inf'_le _ hxt
    have hb₀_le : b₀ ≤ b x / 2 := Finset.inf'_le _ hxt
    let e_p : W ≃ᵃⁱ[ℝ] W := (e x).trans (AffineIsometryEquiv.constVAdd ℝ W (-(e x p)))
    let ψ : E → ℝ := fun y ↦ φ x (y + (e x p).snd) - (e x p).fst
    have hc_p : Set.IsLipschitzChart (g '' Ω) e_p ψ L ((2 * M + 2) * r₀) r₀ :=
      (hchart x hxK).toIsLipschitzChart.trans_constVAdd (e x p)
        (by positivity : 0 < (2 * M + 2) * r₀) hr₀_pos
        (by linarith) (by linarith [min_le_left b₀ (a₀ / (2 * M + 2))])
    have hep_zero : e_p p = 0 := by simp [e_p]
    have hψ_zero : ψ 0 = 0 := by
      have heq := hc_p.fst_apply_eq_of_mem_frontier hpK
        (hep_zero ▸ TauCeti.zero_mem_normalCylinder (by positivity) hr₀_pos)
      rw [hep_zero] at heq; exact heq.symm
    let e_z : X ≃ᵃⁱ[ℝ] W := g.toAffineIsometryEquiv.trans e_p
    have hez_zero : e_z z = 0 := by simpa [e_z, p] using hep_zero
    let rot : X ≃ₗᵢ[ℝ] X := e_z.linearIsometryEquiv.trans g.symm
    let C : BoundaryGraphChart d := ⟨z, rot, ψ⟩
    have hg_toCoord : ∀ w : X, g (C.toCoord w) = e_p (g w) := fun w ↦ by
      have hv := e_z.map_vadd z (w - z)
      simp only [vadd_eq_add, sub_add_cancel, hez_zero, add_zero] at hv
      calc g (C.toCoord w) = g (rot (w - z)) := by rw [C.toCoord_apply]
        _ = g (g.symm (e_z.linearIsometryEquiv (w - z))) := rfl
        _ = e_z.linearIsometryEquiv (w - z) := g.apply_symm_apply _
        _ = e_z w := hv.symm
        _ = e_p (g w) := rfl
    have hcyl_iff : ∀ y : X,
        y ∈ boundaryCylinder d r₀ M ↔ g y ∈ TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ :=
      fun y ↦ by
        rw [mem_boundaryCylinder, TauCeti.mem_normalCylinder, TauCeti.PDE.fst_euclideanSplitEquiv,
          TauCeti.PDE.snd_euclideanSplitEquiv, abs_lt]; tauto
    refine ⟨C, rfl, hψ_zero, fun y₁ y₂ ↦ ?_, BoundaryGraphChart.matchesCylinder_iff.mpr ⟨?_, ?_⟩⟩
    · have hd_lip := hc_p.lipschitzWith.dist_le_mul y₁ y₂
      rw [Real.dist_eq, dist_eq_norm] at hd_lip
      exact hd_lip.trans (mul_le_mul_of_nonneg_right (le_max_left (L : ℝ) 1) (norm_nonneg _))
    · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      have hgy : e_p (g (C.fromCoord y)) = g y := by rw [← hg_toCoord, C.toCoord_fromCoord]
      refine ⟨fun ⟨hyΩ, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hlt⟩ ↦ ⟨?_, hyc⟩⟩
      · have hmem := (hc_p.mem_iff (x := g (C.fromCoord y))
          (by rwa [hgy, ← hcyl_iff])).mp ⟨C.fromCoord y, hyΩ, rfl⟩
        rwa [hgy, TauCeti.PDE.fst_euclideanSplitEquiv,
          TauCeti.PDE.snd_euclideanSplitEquiv] at hmem
      · have hlt' : ψ (g (C.fromCoord y) |> e_p).snd < (g (C.fromCoord y) |> e_p).fst := by
          rwa [hgy, TauCeti.PDE.fst_euclideanSplitEquiv, TauCeti.PDE.snd_euclideanSplitEquiv]
        exact g.injective.mem_set_image.mp
          ((hc_p.mem_iff (x := g (C.fromCoord y)) (by rwa [hgy, ← hcyl_iff])).mpr hlt')
    · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      have hfr_eq := hc_p.image_frontier_inter_normalCylinder
      have hgy : e_p (g (C.fromCoord y)) = g y := by rw [← hg_toCoord, C.toCoord_fromCoord]
      have hmem_fr : C.fromCoord y ∈ frontier Ω ↔ g (C.fromCoord y) ∈ K := by
        rw [show K = g.toHomeomorph '' frontier Ω from (g.toHomeomorph.image_frontier Ω).symm]
        exact g.injective.mem_set_image.symm
      refine ⟨fun ⟨hyF, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, heq⟩ ↦ ⟨?_, hyc⟩⟩
      · have hin : g y ∈ e_p '' K ∩ TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ :=
          ⟨⟨g (C.fromCoord y), hmem_fr.mp hyF, hgy⟩, (hcyl_iff y).mp hyc⟩
        rw [hfr_eq] at hin; have h1 : (g y).fst = ψ (g y).snd := hin.1
        rwa [TauCeti.PDE.fst_euclideanSplitEquiv, TauCeti.PDE.snd_euclideanSplitEquiv] at h1
      · have h1 : (g y).fst = ψ (g y).snd := by
          rwa [TauCeti.PDE.fst_euclideanSplitEquiv, TauCeti.PDE.snd_euclideanSplitEquiv]
        have hin : g y ∈ {w : W | w.fst = ψ w.snd} ∩
            TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ := ⟨h1, (hcyl_iff y).mp hyc⟩
        rw [← hfr_eq] at hin; rcases hin.1 with ⟨w, hwK, hw_eq⟩
        exact hmem_fr.mpr (e_p.injective (hw_eq.trans hgy.symm) ▸ hwK)
/-- Every open convex subset $\Omega \subseteq \mathbb{R}^d$ ($d > 0$) satisfying
`ball x₀ r ⊆ Ω ⊆ ball x₀ R` with `0 < r` is a bounded Lipschitz domain
(`MeasureTheory.IsBoundedLipschitzDomain Ω`). -/
theorem isBoundedLipschitzDomain_of_ball_subset_of_subset_ball {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ω) (hopen : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ Ω) (hΩR : Ω ⊆ Metric.ball x₀ R) :
    MeasureTheory.IsBoundedLipschitzDomain Ω := by
  let g := TauCeti.PDE.euclideanSplitEquiv hd
  have hball' : Metric.ball (g x₀) r ⊆ g '' Ω := fun w hw ↦
    ⟨g.symm w, hball (by rwa [mem_ball, ← g.isometry.dist_eq, g.apply_symm_apply]),
      g.apply_symm_apply w⟩
  have hΩR' : g '' Ω ⊆ Metric.ball (g x₀) R := by
    rintro _ ⟨x, hx, rfl⟩; rw [mem_ball, g.isometry.dist_eq]; exact hΩR hx
  exact isBoundedLipschitzDomain_of_isLipschitzDomainWith_image hd (isBounded_ball.subset hΩR)
    ((hconv.linear_image g.toLinearMap).isLipschitzDomainWith_three_mul_div
      (g.toHomeomorph.isOpenMap Ω hopen) hr hball' hΩR')
/-- For every dimension $d > 0$, the open unit hypercube $(0, 1)^d$ is a bounded Lipschitz domain
(`MeasureTheory.IsBoundedLipschitzDomain (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))`). -/
theorem isBoundedLipschitzDomain_unitCubeOpens {d : ℕ} (hd : 0 < d) :
    MeasureTheory.IsBoundedLipschitzDomain
      (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) := by
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (1 / 2 : ℝ)
  refine isBoundedLipschitzDomain_of_ball_subset_of_subset_ball hd (convex_unitCubeOpens d)
    (unitCubeOpens d).isOpen (x₀ := x₀) (r := 1 / 2) (R := √(d : ℝ) + 1) (by norm_num) ?_ ?_
  · intro x hx; rw [SetLike.mem_coe, mem_unitCubeOpens_iff]; intro k
    rw [mem_ball, dist_eq_norm] at hx
    have hk : |x k - 1 / 2| < 1 / 2 :=
      ((Real.norm_eq_abs ((x - x₀) k)).symm.trans_le (PiLp.norm_apply_le (x - x₀) k)).trans_lt hx
    rw [abs_lt] at hk; exact ⟨by linarith, by linarith⟩
  · intro x hx; rw [SetLike.mem_coe, mem_unitCubeOpens_iff] at hx
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin d, ‖(x - x₀) k‖ ^ 2 ≤ (d : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦ by
        rcases hx k with ⟨hx0, hx1⟩; change |x k - 1 / 2| ^ 2 ≤ 1
        have habs : |x k - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg (x k - 1 / 2)]).trans_eq (by simp)
    linarith [Real.sqrt_le_sqrt hsum]

end ConvexLipschitzDomain

/-! ### 3. Surface Measure `2 * d`, Boundary Probability Measure & Outer Normal on `(0, 1)^d` -/

section BoundaryMeasureAndNormal

/-- For $d > 0$, the $(d - 1)$-dimensional Euclidean Hausdorff surface measure of $\partial(0, 1)^d$
equals $2d$ (`2 * (d : ℝ≥0∞)`). -/
theorem euclideanSurfaceMeasure_unitCubeOpens_univ {d : ℕ} (hd : 0 < d) :
    TauCeti.PDE.euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))
      Set.univ = 2 * (d : ℝ≥0∞) := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ m =>
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ, coe_unitCubeOpens_eq_openPolyhedron]
    have hsum := TauCeti.euclideanHausdorffMeasure_frontier_openPolyhedron_eq_sum
      (TauCeti.norm_unitCubeNormal (m + 1)) (TauCeti.pairwise_ne_unitCubeNormal (m + 1))
      (TauCeti.unitCubeThreshold (m + 1))
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hsum
    rw [Nat.add_sub_cancel, hsum]
    simp only [TauCeti.euclideanHausdorffMeasure_polyhedronFacet_unitCube, Finset.sum_const,
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
/-- Real-valued total surface measure `(euclideanSurfaceMeasure (unitCubeOpens d) univ).toReal =
2 * d` for $d > 0$. -/
theorem toReal_euclideanSurfaceMeasure_unitCubeOpens_univ {d : ℕ} (hd : 0 < d) :
    (TauCeti.PDE.euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))
      Set.univ).toReal = 2 * (d : ℝ) := by
  rw [euclideanSurfaceMeasure_unitCubeOpens_univ hd]; simp
/-- Uniform Hausdorff probability measure $\frac{1}{2d}\,\mathcal{H}^{d-1}|_{\partial(0, 1)^d}$ on
the boundary of the unit hypercube $(0, 1)^d$ ($d > 0$). -/
def unitCubeBoundaryProbMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((2 * (d : ℝ≥0∞))⁻¹) •
    TauCeti.PDE.euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))
/-- Definitional expansion of `unitCubeBoundaryProbMeasure`. -/
lemma unitCubeBoundaryProbMeasure_def (d : ℕ) :
    unitCubeBoundaryProbMeasure d = ((2 * (d : ℝ≥0∞))⁻¹) •
      TauCeti.PDE.euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) := by
  rfl
/-- For nonzero dimension `[NeZero d]`, `unitCubeBoundaryProbMeasure d` is a Borel probability
measure on `EuclideanSpace ℝ (Fin d)`. -/
scoped instance instIsProbabilityMeasure_unitCubeBoundaryProbMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (unitCubeBoundaryProbMeasure d) where
  measure_univ := by
    have hd : 0 < d := NeZero.pos d
    rw [unitCubeBoundaryProbMeasure_def, smul_apply, smul_eq_mul,
      euclideanSurfaceMeasure_unitCubeOpens_univ hd]
    exact ENNReal.inv_mul_cancel (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d))
/-- Explicit positivity-hypothesis constructor for `IsProbabilityMeasure` on
`unitCubeBoundaryProbMeasure d` ($d > 0$). -/
theorem isProbabilityMeasure_unitCubeBoundaryProbMeasure {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (unitCubeBoundaryProbMeasure d) := by
  have : NeZero d := ⟨hd.ne'⟩; infer_instance
/-- `unitCubeBoundaryProbMeasure d` assigns measure `0` to the complement of
`frontier (unitCubeOpens d)`. -/
theorem unitCubeBoundaryProbMeasure_compl_frontier (d : ℕ) :
    unitCubeBoundaryProbMeasure d
      (frontier (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))ᶜ = 0 := by
  rw [unitCubeBoundaryProbMeasure_def, smul_apply,
    TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet.compl,
    compl_inter_self, measure_empty, smul_zero]
/-- `unitCubeBoundaryProbMeasure d` assigns measure `0` to the complement of `unitClosedCube d`. -/
theorem unitCubeBoundaryProbMeasure_compl_unitClosedCube (d : ℕ) :
    unitCubeBoundaryProbMeasure d (unitClosedCube d)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (frontier_unitCubeOpens_subset_unitClosedCube d))
    (unitCubeBoundaryProbMeasure_compl_frontier d)
/-- Expectation under `unitCubeBoundaryProbMeasure d` equals `(2 * d)⁻¹` times the boundary
surface integral with respect to `TauCeti.PDE.euclideanSurfaceMeasure (unitCubeOpens d)`. -/
theorem integral_unitCubeBoundaryProbMeasure_eq (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, g y ∂unitCubeBoundaryProbMeasure d = (2 * (d : ℝ))⁻¹ *
      ∫ y, g y ∂TauCeti.PDE.euclideanSurfaceMeasure
        (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [unitCubeBoundaryProbMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]; simp
/-- Borel-measurable outer unit normal vector field on `(0, 1)^d`, specializing
`TauCeti.outerNormalBorel` on `EuclideanSpace ℝ (Fin d)`. -/
abbrev unitCubeOuterNormal (d : ℕ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  TauCeti.outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))
/-- `unitCubeOuterNormal d` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_unitCubeOuterNormal (d : ℕ) : Measurable (unitCubeOuterNormal d) :=
  TauCeti.measurable_outerNormalBorel
/-- Pointwise Euclidean norm bound `‖unitCubeOuterNormal d y‖ ≤ 1` everywhere on `ℝ^d`. -/
theorem norm_unitCubeOuterNormal_le_one (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖unitCubeOuterNormal d y‖ ≤ 1 := by
  dsimp only [unitCubeOuterNormal]
  by_cases hy : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))
  · rw [TauCeti.outerNormalBorel_of_mem hy, TauCeti.norm_outerNormal hy]
  · rw [TauCeti.outerNormalBorel_of_notMem hy, norm_zero]; exact zero_le_one
/-- Pointwise coordinate bound `|unitCubeOuterNormal d y j| ≤ 1` everywhere on `ℝ^d`. -/
theorem abs_unitCubeOuterNormal_coord_le_one (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |unitCubeOuterNormal d y j| ≤ 1 :=
  (Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le (unitCubeOuterNormal d y) j).trans (norm_unitCubeOuterNormal_le_one d y))
/-- Almost everywhere with respect to $\mathcal{H}^{d-1}$ on each facet `polyhedronFacet` of
$[0, 1]^d$ ($d > 0$), `unitCubeOuterNormal d` agrees with the signed coordinate unit normal
`TauCeti.unitCubeNormal d i` (`+e_k` on $x_k = 1$ and `-e_k` on $x_k = 0$). -/
theorem unitCubeOuterNormal_ae_eq_unitCubeNormal_on_facet {d : ℕ} (hd : 0 < d)
    (i : Fin d ⊕ Fin d) :
    unitCubeOuterNormal d =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (TauCeti.polyhedronFacet (TauCeti.unitCubeNormal d) (TauCeti.unitCubeThreshold d) i)]
      fun _ ↦ TauCeti.unitCubeNormal d i := by
  let X := EuclideanSpace ℝ (Fin d)
  let ν := TauCeti.unitCubeNormal d; let c := TauCeti.unitCubeThreshold d
  let Ω : Set X := unitCubeOpens d
  have hΩ_poly : Ω = TauCeti.openPolyhedron ν c := coe_unitCubeOpens_eq_openPolyhedron d
  have hσ_fin : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    ⟨by rw [euclideanSurfaceMeasure_unitCubeOpens_univ hd]
        exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.natCast_lt_top d)⟩
  let U : Set X := ⋂ j : {j : Fin d ⊕ Fin d // j ≠ i}, {z : X | ⟪z, ν j.1⟫_ℝ < c j.1}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  let f : X → X := fun y ↦ unitCubeOuterNormal d y - ν i
  have hf_int : Integrable f (TauCeti.PDE.euclideanSurfaceMeasure Ω) := Integrable.of_bound
    ((measurable_unitCubeOuterNormal d).sub measurable_const).aestronglyMeasurable 2
    (Eventually.of_forall fun y ↦ (norm_sub_le _ _).trans <| by
      linarith [norm_unitCubeOuterNormal_le_one d y, TauCeti.norm_unitCubeNormal d i])
  have haeU : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, y ∈ U → f y = 0 := by
    refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf_int.locallyIntegrable.locallyIntegrableOn U) fun g hg hgc hsupp ↦ ?_
    set w : X := ∫ y, g y • f y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω
    suffices hw : ∀ v : X, ⟪v, w⟫_ℝ = 0 from inner_self_eq_zero.mp (hw w)
    intro v; let Φ : X → X := fun x ↦ g x • v
    have hΦ_c1 : ContDiff ℝ 1 Φ := (hg.of_le (by simp)).smul contDiff_const
    have hΦ_cpt : HasCompactSupport Φ := hgc.smul_right
    have hGG1 := (isBoundedLipschitzDomain_unitCubeOpens hd).hasLocallyFinitePerimeterOn
      |>.integral_trace_fderiv_eq_integral_inner_outerNormal hΦ_c1 hΦ_cpt (subset_univ _)
    have hrb_eq : ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens X) Ω,
          ⟪Φ y, TauCeti.outerNormal volume (⊤ : Opens X) Ω y⟫_ℝ
            ∂μHE[Module.finrank ℝ X - 1] =
        ∫ y, g y * ⟪v, unitCubeOuterNormal d y⟫_ℝ ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
      rw [finrank_euclideanSpace_fin, TauCeti.PDE.euclideanSurfaceMeasure_def]
      have h1 : ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens X) Ω,
            ⟪Φ y, TauCeti.outerNormal volume (⊤ : Opens X) Ω y⟫_ℝ ∂μHE[d - 1] =
          ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens X) Ω,
            ⟪Φ y, unitCubeOuterNormal d y⟫_ℝ ∂μHE[d - 1] :=
        setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y hy ↦ by
          dsimp only [unitCubeOuterNormal]; rw [TauCeti.outerNormalBorel_of_mem hy]
      have h2 : ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens X) Ω,
            ⟪Φ y, unitCubeOuterNormal d y⟫_ℝ ∂μHE[d - 1] =
          ∫ y in frontier Ω, ⟪Φ y, unitCubeOuterNormal d y⟫_ℝ ∂μHE[d - 1] :=
        (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          isClosed_frontier.measurableSet.nullMeasurableSet TauCeti.reducedBoundary_subset_frontier
          (.of_forall fun y hy ↦ by
            dsimp only [unitCubeOuterNormal]
            rw [TauCeti.outerNormalBorel_of_notMem hy.2, inner_zero_right])).symm
      rw [h1, h2]; exact setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ by
        dsimp only [Φ]; rw [real_inner_smul_left, real_inner_comm]
    have hGG2 := TauCeti.setIntegral_openPolyhedron_trace_fderiv_of_hasCompactSupport
      (TauCeti.norm_unitCubeNormal d) (TauCeti.pairwise_ne_unitCubeNormal d) c hΦ_c1 hΦ_cpt
    rw [← hΩ_poly, finrank_euclideanSpace_fin] at hGG2
    have hsum_eq :
        (∑ j : Fin d ⊕ Fin d, ∫ y in TauCeti.polyhedronFacet ν c j, ⟪Φ y, ν j⟫_ℝ ∂μHE[d - 1]) =
        ∫ y, g y * ⟪v, ν i⟫_ℝ ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
      rw [Finset.sum_eq_single i]
      · rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
        have hsub : TauCeti.polyhedronFacet ν c i ⊆ frontier Ω := hΩ_poly ▸ inter_subset_left
        have hsdiff : ∫ y in TauCeti.polyhedronFacet ν c i, ⟪Φ y, ν i⟫_ℝ ∂μHE[d - 1] =
            ∫ y in frontier Ω, ⟪Φ y, ν i⟫_ℝ ∂μHE[d - 1] :=
          (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            isClosed_frontier.measurableSet.nullMeasurableSet hsub (.of_forall fun y hy ↦ by
              obtain ⟨j, hj⟩ := mem_iUnion.mp
                ((TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet ν c).subset
                  (hΩ_poly ▸ hy.1))
              have hynotU : y ∉ U := fun hyU ↦
                (mem_iInter.mp hyU ⟨j, fun h ↦ hy.2 (h ▸ hj)⟩).ne hj.2
              simp [Φ, image_eq_zero_of_notMem_tsupport fun hs ↦ hynotU (hsupp hs)])).symm
        rw [hsdiff]; exact setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ by
          dsimp only [Φ]; rw [real_inner_smul_left]
      · intro j _ hji; refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        have hynotU : y ∉ U := fun hyU ↦ (mem_iInter.mp hyU ⟨j, hji⟩).ne hy.2
        simp [Φ, image_eq_zero_of_notMem_tsupport fun hs ↦ hynotU (hsupp hs)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hint_eq : ∫ y, g y * ⟪v, unitCubeOuterNormal d y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure Ω =
        ∫ y, g y * ⟪v, ν i⟫_ℝ ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
      rw [← hrb_eq, ← hGG1, hGG2, hsum_eq]
    obtain ⟨Cg, hCg⟩ := hgc.exists_bound_of_continuous hg.continuous
    have hCg0 : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0)
    have hgf_int : Integrable (fun y ↦ g y • f y) (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
      (hf_int.norm.const_mul Cg).mono'
        (hg.continuous.aestronglyMeasurable.smul hf_int.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCg y) (norm_nonneg _))
    have h1_int : Integrable (fun y ↦ g y * ⟪v, unitCubeOuterNormal d y⟫_ℝ)
        (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
      Integrable.of_bound
        (hg.continuous.measurable.mul ((innerSL ℝ v).continuous.measurable.comp
          (measurable_unitCubeOuterNormal d))).aestronglyMeasurable (Cg * ‖v‖)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul (hCg y) ((abs_real_inner_le_norm v _).trans
            (mul_le_of_le_one_right (norm_nonneg v) (norm_unitCubeOuterNormal_le_one d y)))
            (abs_nonneg _) hCg0)
    have h2_int : Integrable (fun y ↦ g y * ⟪v, ν i⟫_ℝ)
        (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
      (Integrable.of_bound hg.continuous.aestronglyMeasurable Cg
        (Eventually.of_forall hCg)).mul_const _
    have hcomp := (innerSL ℝ v).integral_comp_comm hgf_int
    change ∫ y, ⟪v, g y • f y⟫_ℝ ∂TauCeti.PDE.euclideanSurfaceMeasure Ω = ⟪v, w⟫_ℝ at hcomp
    have hsub_fn : (fun y ↦ ⟪v, g y • f y⟫_ℝ) =
        fun y ↦ g y * ⟪v, unitCubeOuterNormal d y⟫_ℝ - g y * ⟪v, ν i⟫_ℝ :=
      funext fun y ↦ by simp only [f, real_inner_smul_right, inner_sub_right, mul_sub]
    rw [← hcomp, hsub_fn, integral_sub h1_int h2_int, hint_eq, sub_self]
  let openFacet : Set X := TauCeti.openPolyhedronFacet ν c i
  have hopen_eq : openFacet = TauCeti.polyhedronFacet ν c i ∩ U := by
    ext y; simp only [openFacet, U, TauCeti.mem_openPolyhedronFacet_iff, mem_inter_iff,
      TauCeti.mem_polyhedronFacet_iff, mem_iInter, mem_ofPred_eq, Subtype.forall, and_assoc]
  have hmeas_open : MeasurableSet openFacet :=
    hopen_eq ▸ (TauCeti.measurableSet_polyhedronFacet ν c i).inter hU_open.measurableSet
  have hle_meas : (μHE[d - 1] : Measure X).restrict openFacet ≤
      TauCeti.PDE.euclideanSurfaceMeasure Ω := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact Measure.restrict_mono (fun y (hy : y ∈ openFacet) ↦ hΩ_poly ▸ hy.1) le_rfl
  have hae_open : unitCubeOuterNormal d =ᵐ[(μHE[d - 1] : Measure X).restrict openFacet]
      fun _ ↦ ν i := by
    filter_upwards [ae_mono hle_meas haeU, ae_restrict_mem hmeas_open] with y hy1 hy2
    exact sub_eq_zero.mp (hy1 ((hopen_eq ▸ hy2).2))
  have hset_ae : openFacet =ᵐ[(μHE[d - 1] : Measure X)] TauCeti.polyhedronFacet ν c i := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub_of : openFacet ⊆ TauCeti.polyhedronFacet ν c i := fun y hy ↦ ⟨hy.1, hy.2.1⟩
      rw [sdiff_eq_empty.mpr hsub_of, measure_empty]
    · simpa [openFacet, finrank_euclideanSpace_fin] using
        TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero
          (TauCeti.norm_unitCubeNormal d) (TauCeti.pairwise_ne_unitCubeNormal d) c i
  rwa [Measure.restrict_congr_set hset_ae] at hae_open
/-- If a vector field $F : \mathbb{R}^d \to \mathbb{R}^d$ ($d > 0$) has vanishing $k$-th coordinate
on the $k$-th pair of boundary hyperplanes $y_k \in \{0, 1\}$ of $\partial(0, 1)^d$, then its
normal component $\langle F(y), \nu(y) \rangle$ vanishes `euclideanSurfaceMeasure`-almost
everywhere on $\partial(0, 1)^d$. -/
theorem inner_unitCubeOuterNormal_ae_eq_zero {d : ℕ} (hd : 0 < d)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ (k : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ frontier (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) →
      (y k = 0 ∨ y k = 1) → F y k = 0) :
    (fun y ↦ ⟪F y, unitCubeOuterNormal d y⟫_ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))]
      0 := by
  let ν := TauCeti.unitCubeNormal d; let c := TauCeti.unitCubeThreshold d
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := unitCubeOpens d
  have hΩ_poly : Ω = TauCeti.openPolyhedron ν c := coe_unitCubeOpens_eq_openPolyhedron d
  have hfacet_ae : ∀ i : Fin d ⊕ Fin d,
      ∀ᵐ y ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (TauCeti.polyhedronFacet ν c i), ⟪F y, unitCubeOuterNormal d y⟫_ℝ = 0 := fun i ↦ by
    filter_upwards [unitCubeOuterNormal_ae_eq_unitCubeNormal_on_facet hd i,
      ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet ν c i)] with y hy_norm hy_mem
    have hy_fr : y ∈ frontier Ω := hΩ_poly ▸ hy_mem.1
    have hy_hyp : ⟪y, ν i⟫_ℝ = c i := hy_mem.2
    rw [hy_norm]; cases i with
    | inl k =>
      have hνi : TauCeti.unitCubeNormal d (Sum.inl k) = EuclideanSpace.single k 1 := rfl
      have hci : TauCeti.unitCubeThreshold d (Sum.inl k) = 1 := rfl
      dsimp only [ν, c] at hy_hyp
      rw [hνi, hci, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hy_hyp
      rw [hνi, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
        hF k y hy_fr (Or.inr hy_hyp)]
    | inr k =>
      have hνi : TauCeti.unitCubeNormal d (Sum.inr k) = -EuclideanSpace.single k 1 := rfl
      have hci : TauCeti.unitCubeThreshold d (Sum.inr k) = 0 := rfl
      dsimp only [ν, c] at hy_hyp
      rw [hνi, hci, inner_neg_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
        neg_eq_zero] at hy_hyp
      rw [hνi, inner_neg_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
        hF k y hy_fr (Or.inl hy_hyp), neg_zero]
  rw [Filter.EventuallyEq, ae_iff, TauCeti.PDE.euclideanSurfaceMeasure_def,
    Measure.restrict_apply' isClosed_frontier.measurableSet,
    show frontier Ω = ⋃ i, TauCeti.polyhedronFacet ν c i from
      hΩ_poly ▸ TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet ν c, inter_iUnion]
  refine measure_iUnion_null fun i ↦ ?_
  have hi := ae_iff.mp (hfacet_ae i)
  rwa [Measure.restrict_apply' (TauCeti.measurableSet_polyhedronFacet ν c i)] at hi
/-- Homogeneous Neumann boundary verification on $(0, 1)^d$ ($d > 0$) for the benchmark solution
$u(x) = \sum_{k=1}^d \cos(\pi x_k)$ (`Error_MRM_SINUMv0.tex`, Section 5.2, line 929):
$\langle \nabla u(y), \nu(y) \rangle = 0$ `euclideanSurfaceMeasure`-almost everywhere. -/
theorem inner_gradient_sum_cos_unitCubeOuterNormal_ae_eq_zero {d : ℕ} (hd : 0 < d) :
    (fun y ↦ ⟪∇ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin d, Real.cos (Real.pi * x k)) y,
      unitCubeOuterNormal d y⟫_ℝ) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))]
      0 := by
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ k : Fin d, Real.cos (Real.pi * x k)
  refine inner_unitCubeOuterNormal_ae_eq_zero hd fun k y _ hyk ↦ ?_
  have hfd : HasFDerivAt u (∑ m : Fin d, (-Real.sin (Real.pi * y m) * Real.pi) •
      EuclideanSpace.proj (𝕜 := ℝ) m) y :=
    HasFDerivAt.fun_sum fun m _ ↦ by
      have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.pi * x m)
          (Real.pi • EuclideanSpace.proj (𝕜 := ℝ) m) y :=
        ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt).const_mul Real.pi
      have hcos := (Real.hasDerivAt_cos (Real.pi * y m)).comp_hasFDerivAt y hlin
      have hfn : (Real.cos ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ Real.pi * x m) =
          fun x ↦ Real.cos (Real.pi * x m) := rfl
      rwa [hfn, smul_smul] at hcos
  have hlhs : (∇ u y) k = (fderiv ℝ u y) (EuclideanSpace.single k (1 : ℝ)) := by
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient, EuclideanSpace.inner_single_right]; simp
  rw [hlhs, hfd.fderiv, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · rcases hyk with h0 | h1 <;> simp [EuclideanSpace.proj, EuclideanSpace.single, *, Real.sin_pi]
  · intro m _ hmk; simp [EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single, Ne.symm hmk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

end BoundaryMeasureAndNormal
end Papers.arxiv_2206_07474
