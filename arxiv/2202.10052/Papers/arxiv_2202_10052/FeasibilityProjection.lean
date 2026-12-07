module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10052.PdmcGlobal

/-!
# Projection Methods for Union-Convex Feasibility Problems

Formalizes Section 5.3 (Methods of Averaged Projections, Alternating Relaxed Projections, and
Alternating Projections for union-convex feasibility problems) and Example
(with Figure ) of Jan Harold Alcantara and Ching-pei Lee, *Global convergence
and acceleration of projection methods for feasibility problems involving union convex sets*
(`arXiv:2202.10052v4`, `pm-lcp.tex`, lines 2950–3204 and
3619–3658), under standard Lean axioms.

## Main declarations

- Projection operators: `Papers.arxiv_2202_10052.mavepOp`,
  `Papers.arxiv_2202_10052.mavepClassicalOp`, `Papers.arxiv_2202_10052.marpOp`,
  `Papers.arxiv_2202_10052.mapOp`, `Papers.arxiv_2202_10052.mapClassicalOp`,
  `Papers.arxiv_2202_10052.inter_subset_fixedPoints_mavepOp`,
  `Papers.arxiv_2202_10052.inter_subset_fixedPoints_marpOp`,
  `Papers.arxiv_2202_10052.inter_subset_fixedPoints_mapOp`.
- Union-convex distance and subgradient calculus:
  `Papers.arxiv_2202_10052.infDist_iUnion_sq_eq_iInf`,
  `Papers.arxiv_2202_10052.metricProjSet_iUnion_eq_biUnion`,
  `Papers.arxiv_2202_10052.activeMinGrad_half_infDist_sq_eq`,
  `Papers.arxiv_2202_10052.half_infDist_sq_dc_decomp`,
  `Papers.arxiv_2202_10052.activeMaxGrad_moreauConj_eq`.
- Section 5.3.1 (MAveP): `Papers.arxiv_2202_10052.moreauYosidaResolvent_half_norm_sq`,
  `Papers.arxiv_2202_10052.proximalMap_half_norm_sq`,
  `Papers.arxiv_2202_10052.isRhoConvex_one_half_norm_sq`,
  `Papers.arxiv_2202_10052.pdmcOp_eq_mavepOp`,
  `Papers.arxiv_2202_10052.mavep_global_convergence`.
- Section 5.3.2 (MARP): `Papers.arxiv_2202_10052.fbOp_eq_marpOp`,
  `Papers.arxiv_2202_10052.marp_global_convergence`.
- Section 5.3.3 (MAP): `Papers.arxiv_2202_10052.psOp_eq_mapOp`,
  `Papers.arxiv_2202_10052.psOp_one_eq_mapClassicalOp`,
  `Papers.arxiv_2202_10052.map_relaxed_global_convergence`.
- Example  and Figure :
  `Papers.arxiv_2202_10052.posSlopeLine`, `Papers.arxiv_2202_10052.posSlopeLine_def`,
  `Papers.arxiv_2202_10052.nonnegXAxis`, `Papers.arxiv_2202_10052.nonnegXAxis_def`,
  `Papers.arxiv_2202_10052.nonnegYAxis`, `Papers.arxiv_2202_10052.nonnegYAxis_def`,
  `Papers.arxiv_2202_10052.example_acce_motive_geometry`,
  `Papers.arxiv_2202_10052.metricProjSet_nonnegAxes_diagonal`,
  `Papers.arxiv_2202_10052.example_acce_motive_map_and_coercive`.

## Source correspondence

- , , , ,
  : `mavepOp`, `mavepClassicalOp`, `mavepClassicalOp_eq_avg`, `marpOp`,
  `mapOp`, `mapClassicalOp`, `mapClassicalOp_eq_comp`, `inter_subset_fixedPoints_mavepOp`,
  `inter_subset_fixedPoints_marpOp`, `inter_subset_fixedPoints_mapOp`.
- , , ,
  : `infDist_iUnion_sq_eq_iInf`, `metricProjSet_iUnion_eq_biUnion`,
  `activeMinGrad_half_infDist_sq_eq`, `half_infDist_sq_dc_decomp`, `activeMaxGrad_moreauConj_eq`.
- Section 5.3.1 (`pm-lcp.tex` lines 2967–3050): `moreauYosidaResolvent_half_norm_sq`,
  `proximalMap_half_norm_sq`, `isRhoConvex_one_half_norm_sq`, `pdmcOp_eq_mavepOp`,
  `mavep_global_convergence`.
- Section 5.3.2 (`pm-lcp.tex` lines 3053–3142): `fbOp_eq_marpOp`, `marp_global_convergence`.
- Section 5.3.3 (`pm-lcp.tex` lines 3144–3204): `psOp_eq_mapOp`, `psOp_one_eq_mapClassicalOp`,
  `map_relaxed_global_convergence`.
- Example  and Figure  (`pm-lcp.tex` lines 3619–3658):
  `posSlopeLine`, `nonnegXAxis`, `nonnegYAxis`, `example_acce_motive_geometry`,
  `metricProjSet_nonnegAxes_diagonal`, `example_acce_motive_map_and_coercive`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal RealInnerProductSpace

section ProjectionOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relaxed method of averaged projections operator $T_{\mathrm{MAveP}}^{\lambda}$. -/
def mavepOp (S₁ S₂ : Set E) (lam : ℝ≥0) (w : E) : Set E :=
  ⋃ p₁ ∈ Metric.metricProjSet S₁ w, ⋃ p₂ ∈ Metric.metricProjSet S₂ w,
    {((1 - (lam : ℝ)) / (1 + (lam : ℝ))) • w + ((lam : ℝ) / (1 + (lam : ℝ))) • (p₁ + p₂)}

/-- Definitional unfolding of `mavepOp`. -/
theorem mavepOp_def (S₁ S₂ : Set E) (lam : ℝ≥0) (w : E) :
    mavepOp S₁ S₂ lam w =
      ⋃ p₁ ∈ Metric.metricProjSet S₁ w, ⋃ p₂ ∈ Metric.metricProjSet S₂ w,
        {((1 - (lam : ℝ)) / (1 + (lam : ℝ))) • w + ((lam : ℝ) / (1 + (lam : ℝ))) • (p₁ + p₂)} :=
  by rfl

@[simp, grind =]
theorem mem_mavepOp_iff {S₁ S₂ : Set E} {lam : ℝ≥0} {w z : E} :
    z ∈ mavepOp S₁ S₂ lam w ↔
      ∃ p₁ ∈ Metric.metricProjSet S₁ w, ∃ p₂ ∈ Metric.metricProjSet S₂ w,
        z = ((1 - (lam : ℝ)) / (1 + (lam : ℝ))) • w +
          ((lam : ℝ) / (1 + (lam : ℝ))) • (p₁ + p₂) := by
  simp only [mavepOp_def, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]

/-- Classical method of averaged projections operator $T_{\mathrm{MAveP}} =
T_{\mathrm{MAveP}}^1$. -/
def mavepClassicalOp (S₁ S₂ : Set E) (w : E) : Set E :=
  mavepOp S₁ S₂ 1 w

/-- Definitional unfolding of `mavepClassicalOp`. -/
theorem mavepClassicalOp_def (S₁ S₂ : Set E) (w : E) :
    mavepClassicalOp S₁ S₂ w = mavepOp S₁ S₂ 1 w := by rfl

/-- At $\lambda = 1$, `mavepClassicalOp` reduces to the midpoint average
$\frac{1}{2}(P_{S_1}(w) + P_{S_2}(w))$. -/
theorem mavepClassicalOp_eq_avg (S₁ S₂ : Set E) (w : E) :
    mavepClassicalOp S₁ S₂ w =
      ⋃ p₁ ∈ Metric.metricProjSet S₁ w, ⋃ p₂ ∈ Metric.metricProjSet S₂ w,
        {(1 / 2 : ℝ) • (p₁ + p₂)} := by
  ext z
  simp only [mavepClassicalOp_def, mem_mavepOp_iff, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, NNReal.coe_one, sub_self, zero_div, zero_smul, zero_add]
  norm_num

/-- Method of alternating relaxed projections operator $T_{\mathrm{MARP}}^{\lambda}$. -/
def marpOp (S₁ S₂ : Set E) (lam : ℝ≥0) (w : E) : Set E :=
  ⋃ p₁ ∈ Metric.metricProjSet S₁ w,
    ⋃ p₂ ∈ Metric.metricProjSet S₂ ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁),
      {(1 / (1 + (lam : ℝ))) • ((lam : ℝ) • p₂ + ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁))}

/-- Definitional unfolding of `marpOp`. -/
theorem marpOp_def (S₁ S₂ : Set E) (lam : ℝ≥0) (w : E) :
    marpOp S₁ S₂ lam w =
      ⋃ p₁ ∈ Metric.metricProjSet S₁ w,
        ⋃ p₂ ∈ Metric.metricProjSet S₂ ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁),
          {(1 / (1 + (lam : ℝ))) • ((lam : ℝ) • p₂ + ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁))} :=
  by rfl

@[simp, grind =]
theorem mem_marpOp_iff {S₁ S₂ : Set E} {lam : ℝ≥0} {w z : E} :
    z ∈ marpOp S₁ S₂ lam w ↔
      ∃ p₁ ∈ Metric.metricProjSet S₁ w,
        ∃ p₂ ∈ Metric.metricProjSet S₂ ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁),
          z = (1 / (1 + (lam : ℝ))) •
            ((lam : ℝ) • p₂ + ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁)) := by
  simp only [marpOp_def, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]

/-- Relaxed method of alternating projections operator $T_{\mathrm{MAP}}^{\lambda}$. -/
def mapOp (S₁ S₂ : Set E) (lam : ℝ≥0) (w : E) : Set E :=
  ⋃ p₁ ∈ Metric.metricProjSet S₁ w,
    Metric.metricProjSet S₂ ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁)

/-- Definitional unfolding of `mapOp`. -/
theorem mapOp_def (S₁ S₂ : Set E) (lam : ℝ≥0) (w : E) :
    mapOp S₁ S₂ lam w =
      ⋃ p₁ ∈ Metric.metricProjSet S₁ w,
        Metric.metricProjSet S₂ ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁) := by rfl

@[simp, grind =]
theorem mem_mapOp_iff {S₁ S₂ : Set E} {lam : ℝ≥0} {w z : E} :
    z ∈ mapOp S₁ S₂ lam w ↔
      ∃ p₁ ∈ Metric.metricProjSet S₁ w,
        z ∈ Metric.metricProjSet S₂ ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁) := by
  simp only [mapOp_def, Set.mem_iUnion, exists_prop]

/-- Classical method of alternating projections operator $T_{\mathrm{MAP}} = T_{\mathrm{MAP}}^1$. -/
def mapClassicalOp (S₁ S₂ : Set E) (w : E) : Set E :=
  mapOp S₁ S₂ 1 w

/-- Definitional unfolding of `mapClassicalOp`. -/
theorem mapClassicalOp_def (S₁ S₂ : Set E) (w : E) :
    mapClassicalOp S₁ S₂ w = mapOp S₁ S₂ 1 w := by rfl

/-- At $\lambda = 1$, `mapClassicalOp` reduces to the composition $P_{S_2} \circ P_{S_1}$. -/
theorem mapClassicalOp_eq_comp (S₁ S₂ : Set E) (w : E) :
    mapClassicalOp S₁ S₂ w = ⋃ p₁ ∈ Metric.metricProjSet S₁ w, Metric.metricProjSet S₂ p₁ := by
  ext z
  simp only [mapClassicalOp_def, mem_mapOp_iff, Set.mem_iUnion, exists_prop,
    NNReal.coe_one, sub_self, zero_smul, one_smul, zero_add]

/-- Every feasible point $w \in S_1 \cap S_2$ is a fixed point of `mavepOp S₁ S₂ lam`. -/
theorem inter_subset_fixedPoints_mavepOp (S₁ S₂ : Set E) (lam : ℝ≥0) :
    S₁ ∩ S₂ ⊆ SetValuedMap.fixedPoints (mavepOp S₁ S₂ lam) := by
  intro w ⟨hw₁, hw₂⟩
  rw [SetValuedMap.mem_fixedPoints_iff, mem_mavepOp_iff]
  refine ⟨w, Metric.self_mem_metricProjSet hw₁, w, Metric.self_mem_metricProjSet hw₂, ?_⟩
  have h1lam : (1 + (lam : ℝ)) ≠ 0 := by positivity
  rw [← two_smul ℝ w, smul_smul, ← add_smul]
  have hcoeff : (1 - (lam : ℝ)) / (1 + (lam : ℝ)) + (lam : ℝ) / (1 + (lam : ℝ)) * 2 = 1 := by
    field_simp [h1lam]; ring
  rw [hcoeff, one_smul]

/-- Every feasible point $w \in S_1 \cap S_2$ is a fixed point of `marpOp S₁ S₂ lam`. -/
theorem inter_subset_fixedPoints_marpOp (S₁ S₂ : Set E) (lam : ℝ≥0) :
    S₁ ∩ S₂ ⊆ SetValuedMap.fixedPoints (marpOp S₁ S₂ lam) := by
  intro w ⟨hw₁, hw₂⟩
  rw [SetValuedMap.mem_fixedPoints_iff, mem_marpOp_iff]
  have hcomb : (1 - (lam : ℝ)) • w + (lam : ℝ) • w = w := by
    rw [← add_smul, sub_add_cancel, one_smul]
  refine ⟨w, Metric.self_mem_metricProjSet hw₁, w,
    by rw [hcomb]; exact Metric.self_mem_metricProjSet hw₂, ?_⟩
  have h1lam : (1 + (lam : ℝ)) ≠ 0 := by positivity
  have hsum : (lam : ℝ) • w + w = ((lam : ℝ) + 1) • w := by rw [add_smul, one_smul]
  rw [hcomb, hsum, smul_smul]
  have hcoeff : 1 / (1 + (lam : ℝ)) * ((lam : ℝ) + 1) = 1 := by field_simp [h1lam]; ring
  rw [hcoeff, one_smul]

/-- Every feasible point $w \in S_1 \cap S_2$ is a fixed point of `mapOp S₁ S₂ lam`. -/
theorem inter_subset_fixedPoints_mapOp (S₁ S₂ : Set E) (lam : ℝ≥0) :
    S₁ ∩ S₂ ⊆ SetValuedMap.fixedPoints (mapOp S₁ S₂ lam) := by
  intro w ⟨hw₁, hw₂⟩
  rw [SetValuedMap.mem_fixedPoints_iff, mem_mapOp_iff]
  have hcomb : (1 - (lam : ℝ)) • w + (lam : ℝ) • w = w := by
    rw [← add_smul, sub_add_cancel, one_smul]
  exact ⟨w, Metric.self_mem_metricProjSet hw₁,
    by rw [hcomb]; exact Metric.self_mem_metricProjSet hw₂⟩

end ProjectionOperators

section UnionConvexCalculus
variable {E ιI : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Finite ιI] [Nonempty ιI]

private lemma mem_unpSet_of_closed_convex {R : Set E}
    (hR : R.Nonempty ∧ IsClosed R ∧ Convex ℝ R) (w : E) : w ∈ Metric.unpSet R := by
  rw [Metric.unpSet_eq_univ_of_isClosed_convex hR.1 hR.2.1 hR.2.2]; exact Set.mem_univ w

/-- Half squared distance to a finite union of nonempty closed convex sets equals the pointwise
minimum of the component half squared distances. -/
theorem infDist_iUnion_sq_eq_iInf {R : ιI → Set E}
    (hR : ∀ i, (R i).Nonempty ∧ IsClosed (R i) ∧ Convex ℝ (R i)) (w : E) :
    (1 / 2 : ℝ) * Metric.infDist w (⋃ i, R i) ^ 2 =
      ⨅ i, (1 / 2 : ℝ) * Metric.infDist w (R i) ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun i ↦ ?_
    have hle : Metric.infDist w (⋃ k, R k) ≤ Metric.infDist w (R i) :=
      Metric.infDist_le_infDist_of_subset (Set.subset_iUnion R i) (hR i).1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hle 2) (by positivity)
  · obtain ⟨p, hp⟩ := Optimization.nonempty_metricProjSet_iUnion_of_isClosed_convex hR w
    obtain ⟨hp_mem, hp_dist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hp_mem
    have hle_i₀ : Metric.infDist w (R i₀) ≤ Metric.infDist w (⋃ k, R k) := by
      rw [← hp_dist]; exact Metric.infDist_le_dist_of_mem hi₀
    exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i₀).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hle_i₀ 2) (by positivity))

/-- Metric projection onto a finite union of nonempty closed convex sets equals the union of the
single-valued component projections over the active minimum-distance indices. -/
theorem metricProjSet_iUnion_eq_biUnion {R : ιI → Set E}
    (hR : ∀ i, (R i).Nonempty ∧ IsClosed (R i) ∧ Convex ℝ (R i)) (w : E) :
    Metric.metricProjSet (⋃ i, R i) w =
      ⋃ (i : ιI) (_ : w ∈ Optimization.activeMinLocus
          (fun k z ↦ (1 / 2 : ℝ) * Metric.infDist z (R k) ^ 2) i),
        {Metric.nearestPointProj (R i) w} := by
  ext p
  simp only [Set.mem_iUnion, Optimization.mem_activeMinLocus_iff, Set.mem_singleton_iff,
    exists_prop]
  rw [Metric.mem_metricProjSet_iff_dist_eq_infDist]
  have hinf := infDist_iUnion_sq_eq_iInf hR w
  constructor
  · rintro ⟨hp_mem, hp_dist⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp_mem
    have hle1 : Metric.infDist w (⋃ k, R k) ≤ Metric.infDist w (R i) :=
      Metric.infDist_le_infDist_of_subset (Set.subset_iUnion R i) (hR i).1
    have hle2 : Metric.infDist w (R i) ≤ dist w p := Metric.infDist_le_dist_of_mem hi
    have hdist_eq : Metric.infDist w (R i) = Metric.infDist w (⋃ k, R k) :=
      le_antisymm (hp_dist ▸ hle2) hle1
    have hp_proj_i : p ∈ Metric.metricProjSet (R i) w :=
      Metric.mem_metricProjSet_iff_dist_eq_infDist.mpr ⟨hi, hp_dist.trans hdist_eq.symm⟩
    refine ⟨i, ?_, Metric.eq_nearestPointProj_of_mem_unpSet (mem_unpSet_of_closed_convex (hR i) w)
      hp_proj_i⟩
    rw [← hinf, hdist_eq]
  · rintro ⟨i, hi_act, rfl⟩
    have hunp := mem_unpSet_of_closed_convex (hR i) w
    have hsq_eq : Metric.infDist w (⋃ k, R k) ^ 2 = Metric.infDist w (R i) ^ 2 := by
      linarith [hinf.trans hi_act]
    have hdist_eq : Metric.infDist w (R i) = Metric.infDist w (⋃ k, R k) := by
      have h := congr_arg Real.sqrt hsq_eq.symm
      simpa only [Real.sqrt_sq Metric.infDist_nonneg] using h
    exact ⟨Set.mem_iUnion.mpr ⟨i, Metric.nearestPointProj_mem_of_mem_unpSet hunp⟩,
      (Metric.dist_nearestPointProj_of_mem_unpSet hunp).trans hdist_eq⟩

/-- Active-minimum gradient formula $f'(w) = w - P_{S_1}(w)$ for $f(w) = \frac{1}{2}
\mathrm{dist}(w, \bigcup_i R_i)^2$. -/
theorem activeMinGrad_half_infDist_sq_eq {R : ιI → Set E}
    (hR : ∀ i, (R i).Nonempty ∧ IsClosed (R i) ∧ Convex ℝ (R i)) (w : E) :
    activeMinGrad (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R i) z) w =
      (fun p ↦ w - p) '' Metric.metricProjSet (⋃ i, R i) w := by
  ext v
  simp only [mem_activeMinGrad_iff, Set.mem_image, metricProjSet_iUnion_eq_biUnion hR w,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Metric.nearestPointProj (R i) w, ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Difference-of-convex identity for the half squared distance to a union convex set:
$\frac{1}{2} \mathrm{dist}(w, \bigcup_j R_j)^2 = \frac{1}{2} \|w\|^2 -
\max_j \left(\frac{1}{2} \|w\|^2 - \frac{1}{2} \mathrm{dist}(w, R_j)^2\right)$. -/
theorem half_infDist_sq_dc_decomp {R : ιI → Set E}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j)) (w : E) :
    (1 / 2 : ℝ) * Metric.infDist w (⋃ j, R j) ^ 2 =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 -
        ⨆ j, ((1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2) := by
  rw [infDist_iUnion_sq_eq_iInf hR w]
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite
    (f := fun j ↦ (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2)
  obtain ⟨j₁, hj₁⟩ := exists_eq_ciSup_of_finite
    (f := fun j ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2)
  have hsup_eq :
      (⨆ j, ((1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2)) =
        (1 / 2 : ℝ) * ‖w‖ ^ 2 - ⨅ j, (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2 := by
    refine le_antisymm ?_ ?_
    · rw [← hj₁]
      exact sub_le_sub_left
        (ciInf_le (Set.Finite.bddBelow (Set.finite_range
          (fun j ↦ (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2))) j₁) _
    · rw [← hj₀]
      exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
        (fun j ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2))) j₀
  linarith

/-- Active-maximum gradient formula $h'(w) = P_{S_2}(w)$ for the Moreau conjugate potential
$h(w) = \max_j \left(\frac{1}{2} \|w\|^2 - \frac{1}{2} \mathrm{dist}(w, R_j)^2\right)$. -/
theorem activeMaxGrad_moreauConj_eq {R : ιI → Set E}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j)) (w : E) :
    activeMaxGrad
        (fun j z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist z (R j) ^ 2)
        (fun j z ↦ Metric.nearestPointProj (R j) z) w =
      Metric.metricProjSet (⋃ j, R j) w := by
  have hact_eq : ∀ j,
      w ∈ Optimization.activeMaxLocus
          (fun k z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist z (R k) ^ 2) j ↔
        w ∈ Optimization.activeMinLocus (fun k z ↦ (1 / 2 : ℝ) * Metric.infDist z (R k) ^ 2) j := by
    intro j
    rw [Optimization.mem_activeMaxLocus_iff, Optimization.mem_activeMinLocus_iff]
    have hdc := half_infDist_sq_dc_decomp hR w
    rw [infDist_iUnion_sq_eq_iInf hR w] at hdc
    constructor <;> intro h <;> linarith
  ext v
  simp only [mem_activeMaxGrad_iff, metricProjSet_iUnion_eq_biUnion hR w, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, hact_eq]

end UnionConvexCalculus

private lemma lipschitzWith_one_half_infDist_gradStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {R : Set E}
    (hR : R.Nonempty ∧ IsClosed R ∧ Convex ℝ R) {lam : ℝ≥0} (hlam_le : (lam : ℝ) ≤ 1) :
    LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • (x - Metric.nearestPointProj R x)) :=
  lipschitzWith_one_gradStep_of_convexOn
    (Optimization.convexOn_half_infDist_sq hR.1 hR.2.1 hR.2.2)
    (Optimization.hasLipschitzGrad_half_infDist_sq hR.1 hR.2.1 hR.2.2)
    lam.coe_nonneg (by linarith)

section MAveP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Proximal resolvent of $g(w) = \frac{1}{2} \|w\|^2$: $\mathrm{prox}_{\lambda g}(u) =
\left\{ \frac{1}{1 + \lambda} u \right\}$ for $\lambda > 0$. -/
theorem moreauYosidaResolvent_half_norm_sq {lam : ℝ≥0} (u : E) :
    TauCeti.moreauYosidaResolvent (fun w : E ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) lam u =
      {(1 / (1 + (lam : ℝ))) • u} := by
  have hfun : (fun w : E ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) =
      fun w : E ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal) := by ext w; ring_nf
  rw [hfun, TauCeti.moreauYosidaResolvent_half_norm_sq lam u, one_div]

/-- Single-valued proximal map of $g(w) = \frac{1}{2} \|w\|^2$:
$\mathrm{prox}_{\lambda g}(u) = \frac{1}{1 + \lambda} u$. -/
theorem proximalMap_half_norm_sq (lam : ℝ≥0) (u : E) :
    TauCeti.proximalMap (fun w : E ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) lam u =
      (1 / (1 + (lam : ℝ))) • u := by
  rw [TauCeti.proximalMap_def]
  have hres := moreauYosidaResolvent_half_norm_sq (lam := lam) u
  have hne : (TauCeti.moreauYosidaResolvent
      (fun w : E ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) lam u).Nonempty := by
    rw [hres]; exact Set.singleton_nonempty _
  split_ifs
  exact Set.mem_singleton_iff.mp (by rw [← hres]; exact hne.some_mem)

/-- $g(w) = \frac{1}{2} \|w\|^2$ is $1$-convex (`IsRhoConvex 1`). -/
theorem isRhoConvex_one_half_norm_sq :
    Optimization.IsRhoConvex 1 (fun w : E ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) := by
  rw [Optimization.isRhoConvex_iff]
  refine ⟨TauCeti.isProper_coe _, fun p hp q hq a b ha hb _hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, ← EReal.coe_sub, sub_self, EReal.coe_le_coe_iff] at hp hq ⊢
  nlinarith

private lemma isMinConvexAssump_mavep {ιI ιJ : Type*} [CompleteSpace E]
    {R₁ : ιI → Set E} {R₂ : ιJ → Set E}
    (hR₁ : ∀ i, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i))
    (hR₂ : ∀ j, (R₂ j).Nonempty ∧ IsClosed (R₂ j) ∧ Convex ℝ (R₂ j))
    (hcoerc : ∀ i j, Tendsto
      (fun w ↦ (1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2 +
        (1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2) (cocompact E) atTop) :
    IsMinConvexAssump
      (fun i w ↦ (1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2)
      (fun i w ↦ w - Metric.nearestPointProj (R₁ i) w)
      (fun _ ↦ 1)
      (fun _ : Fin 1 ↦ fun w ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal))
      1
      (fun j w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2)
      (fun j w ↦ Metric.nearestPointProj (R₂ j) w) := by
  rw [isMinConvexAssump_iff]
  refine ⟨fun i ↦ ⟨zero_lt_one,
      Optimization.hasLipschitzGrad_half_infDist_sq (hR₁ i).1 (hR₁ i).2.1 (hR₁ i).2.2⟩,
    fun _ ↦ ⟨?_, isRhoConvex_one_half_norm_sq, ?_⟩,
    fun j ↦ ?_, fun i _ j ↦ ?_⟩
  · have hdom : {w : E | (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal) ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
    rw [hdom]; exact isClosed_univ
  · exact ((continuous_const.mul (continuous_norm.pow 2) :
        Continuous fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)).continuousOn.congr fun w _ ↦
      EReal.toReal_coe _
  · have hg := Optimization.hasLipschitzGrad_half_norm_sq_sub_half_infDist_sq
      (hR₂ j).1 (hR₂ j).2.1 (hR₂ j).2.2
    exact ⟨Optimization.convexOn_half_norm_sq_sub_half_infDist_sq
        (hR₂ j).1 (hR₂ j).2.1 (hR₂ j).2.2,
      hg.hasFDerivAt, hg.continuous_grad⟩
  · have hsimp : (fun w : E ↦
        ((((1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2 -
            ((1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2) : ℝ) : EReal) +
          (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal))) =
      fun w : E ↦ (((1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2 +
        (1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2 : ℝ) : EReal) := by
      ext w; rw [← EReal.coe_add]; congr 1; ring
    rw [hsimp, EReal.tendsto_nhds_top_iff_real]
    intro M
    exact ((hcoerc i j).eventually (eventually_gt_atTop M)).mono fun w hw ↦
      EReal.coe_lt_coe_iff.mpr hw

/-- Exact operator identification between PDMC on the DC reformulation  and
`mavepOp` (, `pm-lcp.tex` lines 3021–3030). -/
theorem pdmcOp_eq_mavepOp {ιI ιJ : Type*} [CompleteSpace E] [Finite ιI] [Nonempty ιI]
    [Finite ιJ] [Nonempty ιJ] {R₁ : ιI → Set E} {R₂ : ιJ → Set E}
    (hR₁ : ∀ i, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i))
    (hR₂ : ∀ j, (R₂ j).Nonempty ∧ IsClosed (R₂ j) ∧ Convex ℝ (R₂ j))
    (lam : ℝ≥0) (w : E) :
    pdmcOp
        (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R₁ i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R₁ i) z)
        (fun _ : Fin 1 ↦ fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
        (fun j z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist z (R₂ j) ^ 2)
        (fun j z ↦ Metric.nearestPointProj (R₂ j) z) lam w =
      mavepOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam w := by
  have hiInf_g : (fun x : E ↦ ⨅ _ : Fin 1, (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) =
      fun x : E ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := by ext x; simp
  ext z
  rw [mem_pdmcOp_iff, mem_mavepOp_iff, activeMinGrad_half_infDist_sq_eq hR₁ w,
    activeMaxGrad_moreauConj_eq hR₂ w, hiInf_g]
  simp only [Set.mem_image, moreauYosidaResolvent_half_norm_sq, Set.mem_singleton_iff]
  have halg : ∀ p₁ p₂ : E,
      (1 / (1 + (lam : ℝ))) • (w - (lam : ℝ) • (w - p₁) + (lam : ℝ) • p₂) =
        ((1 - (lam : ℝ)) / (1 + (lam : ℝ))) • w + ((lam : ℝ) / (1 + (lam : ℝ))) • (p₁ + p₂) := by
    intro p₁ p₂
    have hstep : w - (lam : ℝ) • (w - p₁) + (lam : ℝ) • p₂ =
        (1 - (lam : ℝ)) • w + (lam : ℝ) • (p₁ + p₂) := by
      rw [smul_sub, sub_smul, one_smul, smul_add]; abel
    rw [hstep, smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  constructor
  · rintro ⟨_, ⟨p₁, hp₁, rfl⟩, p₂, hp₂, rfl⟩
    exact ⟨p₁, hp₁, p₂, hp₂, halg p₁ p₂⟩
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    exact ⟨w - p₁, ⟨p₁, hp₁, rfl⟩, p₂, hp₂, (halg p₁ p₂).symm⟩

/-- **Global convergence of MAveP** (`pm-lcp.tex` lines 3039–3050): for union convex sets
$S_1 = \bigcup_i R_i^{(1)}$ and $S_2 = \bigcup_j R_j^{(2)}$ in a finite-dimensional inner product
space with pairwise coercive squared distances and ANY step size $0 < \lambda \le 1$ (including
classical MAveP at $\lambda = 1$), every fixed-point sequence of `mavepOp S₁ S₂ lam` is bounded,
every cluster point belongs to $\mathrm{Fix}(T_{\mathrm{MAveP}}^{\lambda})$, and if
$T_{\mathrm{MAveP}}^{\lambda}$ is single-valued at a cluster point $w^*$ then $w_k \to w^*$. -/
theorem mavep_global_convergence {ιI ιJ : Type*} [FiniteDimensional ℝ E] [Finite ιI] [Nonempty ιI]
    [Finite ιJ] [Nonempty ιJ] {R₁ : ιI → Set E} {R₂ : ιJ → Set E}
    (hR₁ : ∀ i, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i))
    (hR₂ : ∀ j, (R₂ j).Nonempty ∧ IsClosed (R₂ j) ∧ Convex ℝ (R₂ j))
    (hcoerc : ∀ i j, Tendsto
      (fun w ↦ (1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2 +
        (1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2) (cocompact E) atTop)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ 1)
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (mavepOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (mavepOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam)) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        (mavepOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam wStar).Subsingleton → Tendsto w atTop (𝓝 wStar)) := by
  have hassump := isMinConvexAssump_mavep hR₁ hR₂ hcoerc
  have hconv_g : Convex ℝ
      {p : E × ℝ | (⨅ _ : Fin 1, (((1 / 2 : ℝ) * ‖p.1‖ ^ 2 : ℝ) : EReal)) ≤ (p.2 : EReal)} := by
    have h0 := Optimization.isRhoConvex_mono (ρ₁ := 0) (ρ₂ := 1) zero_le_one
      (isRhoConvex_one_half_norm_sq (E := E))
    have hepi := (Optimization.isRhoConvex_zero_iff_convex_epigraph.mp h0).2
    simpa only [ciInf_const] using hepi
  have hop_eq : mavepOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam =
      pdmcOp
        (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R₁ i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R₁ i) z)
        (fun _ : Fin 1 ↦ fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
        (fun j z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist z (R₂ j) ^ 2)
        (fun j z ↦ Metric.nearestPointProj (R₂ j) z) lam :=
    funext fun z ↦ (pdmcOp_eq_mavepOp hR₁ hR₂ lam z).symm
  have hlam_L : (lam : ℝ) ≤ (pdmcLipMax (fun _ : ιI ↦ (1 : ℝ)))⁻¹ := by simpa using hlam_le
  have hsub := bounded_and_cluster_mem_fixedPoints_of_pdmcOp_of_convex
    hassump.toBaseAssump hassump.isMinRhoConvex.isProper
    hassump.isMinRhoConvex.lowerSemicontinuous hconv_g hlam_pos hlam_L (hop_eq ▸ hw)
  have hf_nonexp : ∀ i, LipschitzWith 1
      (fun x ↦ x - (lam : ℝ) • (x - Metric.nearestPointProj (R₁ i) x)) := fun i ↦
    lipschitzWith_one_half_infDist_gradStep (hR₁ i) hlam_le
  have hh_nonexp : ∀ j, LipschitzWith 1 (Metric.nearestPointProj (R₂ j)) := fun j ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hg := Optimization.hasLipschitzGrad_half_norm_sq_sub_half_infDist_sq
        (hR₂ j).1 (hR₂ j).2.1 (hR₂ j).2.2
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hg.lipschitz x y
  refine ⟨hsub.1, fun wStar hwStar ↦ hop_eq.symm ▸ hsub.2 wStar hwStar,
    fun wStar hwStar hsingle ↦ ?_⟩
  exact (tendsto_of_pdmcOp_of_convex_g_le hassump hconv_g hlam_pos hlam_L hf_nonexp (hop_eq ▸ hw)
    hwStar (hop_eq ▸ hsingle) (Or.inl ⟨hh_nonexp, le_rfl⟩)).1

end MAveP

section MARP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact operator identification between forward–backward (`fbOp`) on
$\frac{1}{2}\mathrm{dist}(\cdot, S_1)^2 + \frac{1}{2}\mathrm{dist}(\cdot, S_2)^2$ and
`marpOp` (, `pm-lcp.tex` lines 3053–3113). -/
theorem fbOp_eq_marpOp {ιI ιJ : Type*} [CompleteSpace E] [Finite ιI] [Nonempty ιI]
    [Finite ιJ] [Nonempty ιJ] {R₁ : ιI → Set E} {R₂ : ιJ → Set E}
    (hR₁ : ∀ i, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i))
    (hR₂ : ∀ j, (R₂ j).Nonempty ∧ IsClosed (R₂ j) ∧ Convex ℝ (R₂ j))
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (w : E) :
    fbOp
        (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R₁ i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R₁ i) z)
        (fun j z ↦ (((1 / 2 : ℝ) * Metric.infDist z (R₂ j) ^ 2 : ℝ) : EReal)) lam w =
      marpOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam w := by
  have hiInf_g : (fun z : E ↦ ⨅ j, (((1 / 2 : ℝ) * Metric.infDist z (R₂ j) ^ 2 : ℝ) : EReal)) =
      fun z : E ↦ (((1 / 2 : ℝ) * Metric.infDist z (⋃ j, R₂ j) ^ 2 : ℝ) : EReal) := by
    ext z
    rw [infDist_iUnion_sq_eq_iInf hR₂ z]
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite
      (f := fun j ↦ (1 / 2 : ℝ) * Metric.infDist z (R₂ j) ^ 2)
    refine le_antisymm ?_ (le_iInf fun j ↦ EReal.coe_le_coe_iff.mpr
      (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j))
    rw [← hj₀]; exact iInf_le (fun j ↦ (((1 / 2 : ℝ) * Metric.infDist z (R₂ j) ^ 2 : ℝ) : EReal)) j₀
  have hproj₂ := Optimization.nonempty_metricProjSet_iUnion_of_isClosed_convex hR₂
  ext z
  rw [mem_fbOp_iff, mem_marpOp_iff, activeMinGrad_half_infDist_sq_eq hR₁ w, hiInf_g]
  simp only [Set.mem_image,
    Optimization.moreauYosidaResolvent_half_infDist_sq_eq_image_metricProjSet hproj₂ hlam_pos]
  have hstep : ∀ p₁ : E, w - (lam : ℝ) • (w - p₁) = (1 - (lam : ℝ)) • w + (lam : ℝ) • p₁ := by
    intro p₁; rw [smul_sub, sub_smul, one_smul]; abel
  have hout : ∀ p₁ p₂ : E,
      (1 / (1 + (lam : ℝ))) • ((lam : ℝ) • p₂ + ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁)) =
        ((lam : ℝ) / (1 + (lam : ℝ))) • p₂ +
          (1 / (1 + (lam : ℝ))) • ((1 - (lam : ℝ)) • w + (lam : ℝ) • p₁) := by
    intro p₁ p₂
    rw [smul_add, smul_smul, one_div_mul_eq_div]
  constructor
  · rintro ⟨_, ⟨p₁, hp₁, rfl⟩, p₂, hp₂, rfl⟩
    rw [hstep p₁] at hp₂ ⊢
    exact ⟨p₁, hp₁, p₂, hp₂, (hout p₁ p₂).symm⟩
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    refine ⟨w - p₁, ⟨p₁, hp₁, rfl⟩, p₂, by rwa [hstep p₁], ?_⟩
    rw [hstep p₁, hout p₁ p₂]

private lemma isMinConvexAssump_marp {ιI ιJ : Type*} [CompleteSpace E]
    {R₁ : ιI → Set E} {R₂ : ιJ → Set E}
    (hR₁ : ∀ i, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i))
    (hR₂ : ∀ j, (R₂ j).Nonempty ∧ IsClosed (R₂ j) ∧ Convex ℝ (R₂ j))
    (hcoerc : ∀ i j, Tendsto
      (fun w ↦ (1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2 +
        (1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2) (cocompact E) atTop) :
    IsMinConvexAssump
      (fun i w ↦ (1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2)
      (fun i w ↦ w - Metric.nearestPointProj (R₁ i) w)
      (fun _ ↦ 1)
      (fun j w ↦ (((1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2 : ℝ) : EReal))
      0 (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E) := by
  rw [isMinConvexAssump_iff]
  refine ⟨fun i ↦ ⟨zero_lt_one,
      Optimization.hasLipschitzGrad_half_infDist_sq (hR₁ i).1 (hR₁ i).2.1 (hR₁ i).2.2⟩,
    fun j ↦ ⟨?_, ?_, ?_⟩, fun _ ↦ ?_, fun i j k ↦ ?_⟩
  · have hdom : {w : E | (((1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2 : ℝ) : EReal) ≠ ⊤} =
        Set.univ := Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
    rw [hdom]; exact isClosed_univ
  · rw [Optimization.isRhoConvex_zero_iff_convex_epigraph]
    have hconv := Optimization.convexOn_half_infDist_sq (hR₂ j).1 (hR₂ j).2.1 (hR₂ j).2.2
    refine ⟨TauCeti.isProper_coe _, fun p hp q hq a b ha hb hab ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    have hcv := hconv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hcv
    nlinarith
  · have hcont := (Optimization.hasLipschitzGrad_half_infDist_sq
        (hR₂ j).1 (hR₂ j).2.1 (hR₂ j).2.2).continuous
    exact hcont.continuousOn.congr fun w _ ↦ EReal.toReal_coe _
  · refine ⟨convexOn_const 0 convex_univ, fun w ↦ ?_, continuous_const⟩
    change HasFDerivAt (fun _ : E ↦ (0 : ℝ)) (innerSL ℝ 0) w
    simpa using hasFDerivAt_const (0 : ℝ) w
  · have hsimp : (fun w : E ↦
        ((((1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2 - (0 : Fin 1 → E → ℝ) k w : ℝ) : EReal) +
          (((1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2 : ℝ) : EReal))) =
      fun w : E ↦ (((1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2 +
        (1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2 : ℝ) : EReal) := by
      ext w
      rw [← EReal.coe_add]
      simp only [Pi.zero_apply, sub_zero]
    rw [hsimp, EReal.tendsto_nhds_top_iff_real]
    intro M
    exact ((hcoerc i j).eventually (eventually_gt_atTop M)).mono fun w hw ↦
      EReal.coe_lt_coe_iff.mpr hw

/-- **Global convergence of MARP** (`pm-lcp.tex` lines 3117–3142): for union convex sets
$S_1 = \bigcup_i R_i^{(1)}$ and $S_2 = \bigcup_j R_j^{(2)}$ in a finite-dimensional inner product
space with pairwise coercive squared distances and step size $0 < \lambda < 1$, every fixed-point
sequence of `marpOp S₁ S₂ lam` is bounded, every cluster point belongs to
$\mathrm{Fix}(T_{\mathrm{MARP}}^{\lambda})$, and if $T_{\mathrm{MARP}}^{\lambda}$ is
single-valued at a cluster point $w^*$ then $w_k \to w^*$. -/
theorem marp_global_convergence {ιI ιJ : Type*} [FiniteDimensional ℝ E] [Finite ιI] [Nonempty ιI]
    [Finite ιJ] [Nonempty ιJ] {R₁ : ιI → Set E} {R₂ : ιJ → Set E}
    (hR₁ : ∀ i, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i))
    (hR₂ : ∀ j, (R₂ j).Nonempty ∧ IsClosed (R₂ j) ∧ Convex ℝ (R₂ j))
    (hcoerc : ∀ i j, Tendsto
      (fun w ↦ (1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2 +
        (1 / 2 : ℝ) * Metric.infDist w (R₂ j) ^ 2) (cocompact E) atTop)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < 1)
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (marpOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (marpOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam)) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        (marpOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam wStar).Subsingleton → Tendsto w atTop (𝓝 wStar)) := by
  have hassump := isMinConvexAssump_marp hR₁ hR₂ hcoerc
  have hop_eq : marpOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam =
      pdmcOp
        (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R₁ i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R₁ i) z)
        (fun j z ↦ (((1 / 2 : ℝ) * Metric.infDist z (R₂ j) ^ 2 : ℝ) : EReal))
        (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E) lam :=
    funext fun z ↦ (fbOp_eq_marpOp hR₁ hR₂ hlam_pos z).symm.trans (fbOp_def _ _ _ lam z)
  have hlam_L : (lam : ℝ) < (pdmcLipMax (fun _ : ιI ↦ (1 : ℝ)))⁻¹ := by simpa using hlam_lt
  have hlam_min : ((lam : ℝ) : EReal) <
      min (Optimization.rhoStepThreshold 0) (((pdmcLipMax (fun _ : ιI ↦ (1 : ℝ)))⁻¹ : ℝ) : EReal) :=
    lt_min (by rw [Optimization.rhoStepThreshold_of_nonneg le_rfl]; exact EReal.coe_lt_top _)
      (EReal.coe_lt_coe_iff.mpr hlam_L)
  have hsub := bounded_and_cluster_mem_fixedPoints_of_pdmcOp hassump hlam_pos hlam_min
    (hop_eq ▸ hw)
  have hf_nonexp : ∀ i, LipschitzWith 1
      (fun x ↦ x - (lam : ℝ) • (x - Metric.nearestPointProj (R₁ i) x)) := fun i ↦
    lipschitzWith_one_half_infDist_gradStep (hR₁ i) hlam_lt.le
  refine ⟨hsub.1, fun wStar hwStar ↦ hop_eq.symm ▸ hsub.2 wStar hwStar,
    fun wStar hwStar hsingle ↦ ?_⟩
  exact (tendsto_of_pdmcOp_of_h_eq_zero hassump hlam_pos hlam_L hf_nonexp (fun _ ↦ by simp) le_rfl
    (hop_eq ▸ hw) hwStar (hop_eq ▸ hsingle)).1

end MARP

section MAP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact operator identification between projected subgradient (`psOp`) on
$\frac{1}{2}\mathrm{dist}(\cdot, S_1)^2 + \delta_{S_2}$ and `mapOp`
(, `pm-lcp.tex` lines 3144–3157). -/
theorem psOp_eq_mapOp {ιI ιJ : Type*} [CompleteSpace E] [Finite ιI] [Nonempty ιI]
    {R₁ : ιI → Set E} {R₂ : ιJ → Set E}
    (hR₁ : ∀ i, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i))
    (hne₂ : (⋃ j, R₂ j).Nonempty) {lam : ℝ≥0} (hlam_pos : 0 < lam) (w : E) :
    psOp
        (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R₁ i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R₁ i) z) R₂ lam w =
      mapOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam w := by
  ext z
  rw [psOp_eq_metricProjSet hne₂ hlam_pos w, activeMinGrad_half_infDist_sq_eq hR₁ w, mem_mapOp_iff]
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  have hstep : ∀ p₁ : E, w - (lam : ℝ) • (w - p₁) = (1 - (lam : ℝ)) • w + (lam : ℝ) • p₁ := by
    intro p₁; rw [smul_sub, sub_smul, one_smul]; abel
  constructor
  · rintro ⟨_, ⟨p₁, hp₁, rfl⟩, hz⟩
    exact ⟨p₁, hp₁, by rwa [← hstep p₁]⟩
  · rintro ⟨p₁, hp₁, hz⟩
    exact ⟨w - p₁, ⟨p₁, hp₁, rfl⟩, by rwa [hstep p₁]⟩

/-- Specialization of `psOp_eq_mapOp` at $\lambda = 1$: `psOp ... 1 w` equals classical MAP
$P_{S_2} \circ P_{S_1}(w)$ (, `pm-lcp.tex` lines 3160–3165). -/
theorem psOp_one_eq_mapClassicalOp {ιI ιJ : Type*} [CompleteSpace E] [Finite ιI] [Nonempty ιI]
    {R₁ : ιI → Set E} {R₂ : ιJ → Set E}
    (hR₁ : ∀ i, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i))
    (hne₂ : (⋃ j, R₂ j).Nonempty) (w : E) :
    psOp
        (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R₁ i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R₁ i) z) R₂ 1 w =
      mapClassicalOp (⋃ i, R₁ i) (⋃ j, R₂ j) w :=
  (psOp_eq_mapOp hR₁ hne₂ one_pos w).trans (mapClassicalOp_def _ _ w).symm

/-- **Global and local linear convergence of relaxed MAP** (`pm-lcp.tex` lines 3170–3194): for
union convex sets $S_1 = \bigcup_i R_i^{(1)}$ and $S_2 = \bigcup_j R_j^{(2)}$ in a
finite-dimensional inner product space with $\frac{1}{2}\mathrm{dist}(\cdot, R_i^{(1)})^2$
coercive on each $R_j^{(2)}$ and step size $0 < \lambda < 1$:
1. Every fixed-point sequence of `mapOp S₁ S₂ lam` is bounded and all cluster points belong to
   $\mathrm{Fix}(T_{\mathrm{MAP}}^{\lambda})$.
2. If $T_{\mathrm{MAP}}^{\lambda}$ is single-valued at a cluster point $w^*$, then $w_k \to w^*$
   and eventually $w_k \in \bigcup_{j : w^* \in R_j^{(2)}} R_j^{(2)}$.
3. If in addition each projection $P_{R_i^{(1)}}$ is $\kappa_{ij}$-Lipschitz on $R_j^{(2)}$ with
   $\kappa_{ij} \in [0, 1)$, then the convergence $w_k \to w^*$ is locally $Q$-linear. -/
theorem map_relaxed_global_convergence {ιI ιJ : Type*} [FiniteDimensional ℝ E] [Finite ιI]
    [Nonempty ιI] [Finite ιJ] [Nonempty ιJ] {R₁ : ιI → Set E} {R₂ : ιJ → Set E}
    (hR₁ : ∀ i, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i))
    (hR₂ : ∀ j, (R₂ j).Nonempty ∧ IsClosed (R₂ j) ∧ Convex ℝ (R₂ j))
    (hcoerc : ∀ i j, Tendsto
      (fun w ↦ (((1 / 2 : ℝ) * Metric.infDist w (R₁ i) ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (R₂ j) w) (cocompact E) (𝓝 ⊤))
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < 1)
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (mapOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (mapOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam)) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        (mapOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam wStar).Subsingleton →
          Tendsto w atTop (𝓝 wStar) ∧
            (∃ N, ∀ k ≥ N, w k ∈ ⋃ (j : ιJ) (_ : wStar ∈ R₂ j), R₂ j) ∧
            ((∀ i j, ∃ κᵢⱼ ∈ Set.Ico (0 : ℝ) 1,
                LipschitzOnWith (Real.toNNReal κᵢⱼ) (Metric.nearestPointProj (R₁ i)) (R₂ j)) →
              ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N,
                ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖)) := by
  have hne₂ : (⋃ j, R₂ j).Nonempty :=
    let ⟨x, hx⟩ := (hR₂ (Classical.arbitrary ιJ)).1
    ⟨x, Set.mem_iUnion.mpr ⟨Classical.arbitrary ιJ, hx⟩⟩
  have hassump := isMinConvexAssump_charIndicator
    (fun i ↦ ⟨zero_lt_one,
      Optimization.hasLipschitzGrad_half_infDist_sq (hR₁ i).1 (hR₁ i).2.1 (hR₁ i).2.2⟩)
    hR₂ hcoerc
  have hps_eq : mapOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam =
      psOp
        (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R₁ i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R₁ i) z) R₂ lam :=
    funext fun z ↦ (psOp_eq_mapOp hR₁ hne₂ hlam_pos z).symm
  have hpdmc_eq : mapOp (⋃ i, R₁ i) (⋃ j, R₂ j) lam =
      pdmcOp
        (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R₁ i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R₁ i) z)
        (fun j ↦ VariationalAnalysis.charIndicator (R₂ j))
        (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E) lam :=
    hps_eq.trans (funext fun z ↦ (psOp_def _ _ _ lam z).trans (fbOp_def _ _ _ lam z))
  have hlam_L : (lam : ℝ) < (pdmcLipMax (fun _ : ιI ↦ (1 : ℝ)))⁻¹ := by simpa using hlam_lt
  have hlam_min : ((lam : ℝ) : EReal) <
      min (Optimization.rhoStepThreshold 0) (((pdmcLipMax (fun _ : ιI ↦ (1 : ℝ)))⁻¹ : ℝ) : EReal) :=
    lt_min (by rw [Optimization.rhoStepThreshold_of_nonneg le_rfl]; exact EReal.coe_lt_top _)
      (EReal.coe_lt_coe_iff.mpr hlam_L)
  have hsub := bounded_and_cluster_mem_fixedPoints_of_pdmcOp hassump hlam_pos hlam_min
    (hpdmc_eq ▸ hw)
  have hf_nonexp : ∀ i, LipschitzWith 1
      (fun x ↦ x - (lam : ℝ) • (x - Metric.nearestPointProj (R₁ i) x)) := fun i ↦
    lipschitzWith_one_half_infDist_gradStep (hR₁ i) hlam_lt.le
  refine ⟨hsub.1, fun wStar hwStar ↦ hpdmc_eq.symm ▸ hsub.2 wStar hwStar,
    fun wStar hwStar hsingle ↦ ?_⟩
  have hfull := tendsto_and_eventually_mem_biUnion_of_psOp hassump hlam_pos hlam_L hf_nonexp
    (hps_eq ▸ hw) hwStar (hps_eq ▸ hsingle)
  refine ⟨hfull.1, hfull.2, fun hκ ↦ ?_⟩
  have hstep_κ : ∀ i j, ∃ cᵢⱼ ∈ Set.Ico (0 : ℝ) 1,
      LipschitzOnWith (Real.toNNReal cᵢⱼ)
        (fun x ↦ x - (lam : ℝ) • (x - Metric.nearestPointProj (R₁ i) x)) (R₂ j) := fun i j ↦ by
    obtain ⟨κᵢⱼ, hκ_mem, hκ_lip⟩ := hκ i j
    refine ⟨(1 - (lam : ℝ)) + (lam : ℝ) * κᵢⱼ, ⟨by nlinarith [hκ_mem.1, lam.coe_nonneg],
      by nlinarith [hκ_mem.2, NNReal.coe_pos.mpr hlam_pos]⟩, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hproj_dist := hκ_lip.dist_le_mul x hx y hy
    rw [Real.coe_toNNReal κᵢⱼ hκ_mem.1, dist_eq_norm, dist_eq_norm] at hproj_dist
    rw [Real.coe_toNNReal _ (by nlinarith [hκ_mem.1, lam.coe_nonneg]), dist_eq_norm, dist_eq_norm]
    have hdiff : (x - (lam : ℝ) • (x - Metric.nearestPointProj (R₁ i) x)) -
          (y - (lam : ℝ) • (y - Metric.nearestPointProj (R₁ i) y)) =
        (1 - (lam : ℝ)) • (x - y) +
          (lam : ℝ) • (Metric.nearestPointProj (R₁ i) x - Metric.nearestPointProj (R₁ i) y) := by
      rw [smul_sub, smul_sub, sub_smul, one_smul, smul_sub, smul_sub]; abel
    rw [hdiff]
    calc ‖(1 - (lam : ℝ)) • (x - y) +
            (lam : ℝ) • (Metric.nearestPointProj (R₁ i) x - Metric.nearestPointProj (R₁ i) y)‖
        ≤ ‖(1 - (lam : ℝ)) • (x - y)‖ +
            ‖(lam : ℝ) • (Metric.nearestPointProj (R₁ i) x - Metric.nearestPointProj (R₁ i) y)‖ :=
          norm_add_le _ _
      _ = (1 - (lam : ℝ)) * ‖x - y‖ +
            (lam : ℝ) * ‖Metric.nearestPointProj (R₁ i) x - Metric.nearestPointProj (R₁ i) y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg lam.coe_nonneg]
      _ ≤ (1 - (lam : ℝ)) * ‖x - y‖ + (lam : ℝ) * (κᵢⱼ * ‖x - y‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hproj_dist lam.coe_nonneg) _
      _ = ((1 - (lam : ℝ)) + (lam : ℝ) * κᵢⱼ) * ‖x - y‖ := by ring
  exact (tendsto_qLinear_of_psOp hassump hlam_pos hlam_L hf_nonexp hstep_κ
    (hps_eq ▸ hw) hwStar (hps_eq ▸ hsingle)).2

end MAP

section ExampleAcceMotive

/-- Positive-slope line $S_1 = \{(x, y) \in \mathbb{R}^2 : y = m x + c\}$ from Example
 (`pm-lcp.tex` line 3634). -/
def posSlopeLine (m c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 1 = m * w 0 + c}

/-- Definitional unfolding of `posSlopeLine`. -/
theorem posSlopeLine_def (m c : ℝ) :
    posSlopeLine m c = {w : EuclideanSpace ℝ (Fin 2) | w 1 = m * w 0 + c} := by rfl

@[simp, grind =]
theorem mem_posSlopeLine_iff {m c : ℝ} {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ posSlopeLine m c ↔ w 1 = m * w 0 + c := by rfl

/-- Nonnegative $x$-axis $A = \{(a, 0) : a \ge 0\}$ from Example
(`pm-lcp.tex` line 3635). -/
def nonnegXAxis : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | 0 ≤ w 0 ∧ w 1 = 0}

/-- Definitional unfolding of `nonnegXAxis`. -/
theorem nonnegXAxis_def :
    nonnegXAxis = {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0 ∧ w 1 = 0} := by rfl

@[simp, grind =]
theorem mem_nonnegXAxis_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ nonnegXAxis ↔ 0 ≤ w 0 ∧ w 1 = 0 := by rfl

/-- Nonnegative $y$-axis $B = \{(0, b) : b \ge 0\}$ from Example
(`pm-lcp.tex` line 3635). -/
def nonnegYAxis : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 0 = 0 ∧ 0 ≤ w 1}

/-- Definitional unfolding of `nonnegYAxis`. -/
theorem nonnegYAxis_def :
    nonnegYAxis = {w : EuclideanSpace ℝ (Fin 2) | w 0 = 0 ∧ 0 ≤ w 1} := by rfl

@[simp, grind =]
theorem mem_nonnegYAxis_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ nonnegYAxis ↔ w 0 = 0 ∧ 0 ≤ w 1 := by rfl

/-- **Example 5.15 geometry**: `posSlopeLine m c`, `nonnegXAxis`, and
`nonnegYAxis` are nonempty, closed, and convex in $\mathbb{R}^2$. -/
theorem example_acce_motive_geometry (m c : ℝ) :
    ((posSlopeLine m c).Nonempty ∧ IsClosed (posSlopeLine m c) ∧ Convex ℝ (posSlopeLine m c)) ∧
      (nonnegXAxis.Nonempty ∧ IsClosed nonnegXAxis ∧ Convex ℝ nonnegXAxis) ∧
      (nonnegYAxis.Nonempty ∧ IsClosed nonnegYAxis ∧ Convex ℝ nonnegYAxis) := by
  have hp0 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hp1 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine ⟨⟨⟨WithLp.toLp 2 ![0, c], by simp [mem_posSlopeLine_iff]⟩, ?_, ?_⟩,
    ⟨⟨0, by simp [mem_nonnegXAxis_iff]⟩, ?_, ?_⟩,
    ⟨⟨0, by simp [mem_nonnegYAxis_iff]⟩, ?_, ?_⟩⟩
  · rw [posSlopeLine_def]
    exact isClosed_eq hp1 ((continuous_const.mul hp0).add continuous_const)
  · intro x hx y hy a b _ _ hab
    rw [mem_posSlopeLine_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hx, hy]; linear_combination c * hab
  · rw [nonnegXAxis_def]
    exact (isClosed_le continuous_const hp0).inter (isClosed_eq hp1 continuous_const)
  · intro x hx y hy a b ha hb _
    rw [mem_nonnegXAxis_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by rw [hx.2, hy.2]; ring⟩
  · rw [nonnegYAxis_def]
    exact (isClosed_eq hp0 continuous_const).inter (isClosed_le continuous_const hp1)
  · intro x hx y hy a b ha hb _
    rw [mem_nonnegYAxis_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by rw [hx.1, hy.1]; ring, by nlinarith [hx.2, hy.2]⟩

private lemma euclid2_dist_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- **Figure 1 multivaluedness locus** (, `pm-lcp.tex` lines 3622–3625): for
every point $w = (a, a)$ on the open positive diagonal ($a > 0$), the projection onto
$S_2 = A \cup B$ is the 2-element set $\{(a, 0), (0, a)\}$. -/
theorem metricProjSet_nonnegAxes_diagonal {w : EuclideanSpace ℝ (Fin 2)}
    (hw_pos : 0 < w 0) (hw_diag : w 0 = w 1) :
    Metric.metricProjSet (nonnegXAxis ∪ nonnegYAxis) w =
      {WithLp.toLp 2 ![w 0, 0], WithLp.toLp 2 ![0, w 1]} ∧
      (Metric.metricProjSet (nonnegXAxis ∪ nonnegYAxis) w).Nontrivial := by
  have heq : Metric.metricProjSet (nonnegXAxis ∪ nonnegYAxis) w =
      {WithLp.toLp 2 ![w 0, 0], WithLp.toLp 2 ![0, w 1]} := by
    ext p
    rw [Metric.mem_metricProjSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hpx_mem : WithLp.toLp 2 ![w 0, 0] ∈ nonnegXAxis ∪ nonnegYAxis :=
      Or.inl (mem_nonnegXAxis_iff.mpr ⟨hw_pos.le, rfl⟩)
    have hpy_mem : WithLp.toLp 2 ![0, w 1] ∈ nonnegXAxis ∪ nonnegYAxis :=
      Or.inr (mem_nonnegYAxis_iff.mpr ⟨rfl, hw_diag ▸ hw_pos.le⟩)
    have hd_px : dist w (WithLp.toLp 2 ![w 0, 0]) ^ 2 = w 0 ^ 2 := by
      rw [euclid2_dist_sq]; simp [hw_diag]
    have hd_py : dist w (WithLp.toLp 2 ![0, w 1]) ^ 2 = w 0 ^ 2 := by
      rw [euclid2_dist_sq]; simp [hw_diag]
    have hlow : ∀ q ∈ nonnegXAxis ∪ nonnegYAxis, w 0 ^ 2 ≤ dist w q ^ 2 := fun q hq ↦ by
      rw [euclid2_dist_sq]
      rcases hq with hqA | hqB
      · rw [mem_nonnegXAxis_iff] at hqA
        rw [hqA.2, sub_zero, ← hw_diag]; linarith [sq_nonneg (w 0 - q 0)]
      · rw [mem_nonnegYAxis_iff] at hqB
        rw [hqB.1, sub_zero]; linarith [sq_nonneg (w 1 - q 1)]
    constructor
    · rintro ⟨hp_mem, hp_min⟩
      have hsq_le : dist w p ^ 2 ≤ w 0 ^ 2 := by
        rw [← hd_px]; exact pow_le_pow_left₀ dist_nonneg (hp_min _ hpx_mem) 2
      rw [euclid2_dist_sq] at hsq_le
      rcases hp_mem with hpA | hpB
      · left; rw [mem_nonnegXAxis_iff] at hpA
        have h0 : (w 0 - p 0) ^ 2 ≤ 0 := by rw [hpA.2, sub_zero, ← hw_diag] at hsq_le; linarith
        have hp0 : p 0 = w 0 := by nlinarith [sq_nonneg (w 0 - p 0)]
        ext i; fin_cases i
        · exact hp0
        · exact hpA.2
      · right; rw [mem_nonnegYAxis_iff] at hpB
        have : (w 1 - p 1) ^ 2 ≤ 0 := by rw [hpB.1, sub_zero] at hsq_le; linarith
        have hp1 : p 1 = w 1 := by nlinarith [sq_nonneg (w 1 - p 1)]
        ext i; fin_cases i
        · exact hpB.1
        · exact hp1
    · rintro (rfl | rfl)
      · refine ⟨hpx_mem, fun q hq ↦ (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
        simpa [sq, hd_px] using hlow q hq
      · refine ⟨hpy_mem, fun q hq ↦ (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
        simpa [sq, hd_py] using hlow q hq
  refine ⟨heq, ?_⟩
  rw [heq]
  refine ⟨WithLp.toLp 2 ![w 0, 0], Set.mem_insert _ _,
    WithLp.toLp 2 ![0, w 1], Set.mem_insert_of_mem _ (Set.mem_singleton _), fun h ↦ ?_⟩
  have h0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
  simp only [Matrix.cons_val_zero] at h0; linarith

private lemma infDist_posSlopeLine_sq_ge (m c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (w 1 - m * w 0 - c) ^ 2 / (m ^ 2 + 1) ≤ Metric.infDist w (posSlopeLine m c) ^ 2 := by
  have hgeom := (example_acce_motive_geometry m c).1
  have hunp := mem_unpSet_of_closed_convex hgeom w
  set p := Metric.nearestPointProj (posSlopeLine m c) w
  have hp_mem : p ∈ posSlopeLine m c := Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hp_dist : dist w p = Metric.infDist w (posSlopeLine m c) :=
    Metric.dist_nearestPointProj_of_mem_unpSet hunp
  rw [← hp_dist, euclid2_dist_sq, div_le_iff₀ (by positivity : (0 : ℝ) < m ^ 2 + 1)]
  rw [mem_posSlopeLine_iff] at hp_mem
  have hident : w 1 - m * w 0 - c = (w 1 - p 1) - m * (w 0 - p 0) := by linarith
  rw [hident]
  nlinarith [sq_nonneg (m * (w 1 - p 1) + (w 0 - p 0))]

/-- **Example 5.15 MAP identification, confinement, and coercivity** (,
`pm-lcp.tex` lines 3632–3658): with $S_1 = \text{posSlopeLine}(m, c)$ ($m > 0$) and
$S_2 = A \cup B$ (`nonnegXAxis ∪ nonnegYAxis`):
1. `psOp` with $\lambda = 1$ coincides identically with classical MAP `mapClassicalOp S₁ S₂`.
2. Every fixed-point step $w_{k+1} \in T_{\mathrm{MAP}}(w_k)$ is confined to $A \cup B$.
3. The distance objective $\frac{1}{2}\mathrm{dist}(\cdot, S_1)^2 + \delta_R$ is coercive along
   `cocompact (EuclideanSpace ℝ (Fin 2))` for both $R = A$ and $R = B$. -/
theorem example_acce_motive_map_and_coercive {m : ℝ} (hm : 0 < m) (c : ℝ) :
    let R₁ : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ posSlopeLine m c
    let R₂ : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun j ↦ if j.1 = 0 then nonnegXAxis else nonnegYAxis
    (∀ w, psOp
        (fun i z ↦ (1 / 2 : ℝ) * Metric.infDist z (R₁ i) ^ 2)
        (fun i z ↦ z - Metric.nearestPointProj (R₁ i) z) R₂ 1 w =
      mapClassicalOp (posSlopeLine m c) (nonnegXAxis ∪ nonnegYAxis) w) ∧
    (∀ {w : ℕ → EuclideanSpace ℝ (Fin 2)},
      SetValuedMap.IsFixedPtSeq
        (mapClassicalOp (posSlopeLine m c) (nonnegXAxis ∪ nonnegYAxis)) w →
      ∀ k, w (k + 1) ∈ nonnegXAxis ∪ nonnegYAxis) ∧
    (∀ j : Fin 2, Tendsto
      (fun w ↦ (((1 / 2 : ℝ) * Metric.infDist w (posSlopeLine m c) ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (R₂ j) w)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 ⊤)) := by
  intro R₁ R₂
  have hgeom := example_acce_motive_geometry m c
  have hR₁ : ∀ i : Fin 1, (R₁ i).Nonempty ∧ IsClosed (R₁ i) ∧ Convex ℝ (R₁ i) := fun _ ↦ hgeom.1
  have hU₁ : (⋃ i : Fin 1, R₁ i) = posSlopeLine m c := by ext w; simp [R₁]
  have hU₂ : (⋃ j : Fin 2, R₂ j) = nonnegXAxis ∪ nonnegYAxis := by
    ext w; simp [R₂, Fin.exists_fin_two]
  have hne₂ : (⋃ j : Fin 2, R₂ j).Nonempty := by
    rw [hU₂]; exact ⟨0, Or.inl (mem_nonnegXAxis_iff.mpr ⟨le_rfl, rfl⟩)⟩
  refine ⟨fun w ↦ ?_, fun hw k ↦ ?_, fun j ↦ ?_⟩
  · rw [psOp_one_eq_mapClassicalOp hR₁ hne₂ w, hU₁, hU₂]
  · have hstep := SetValuedMap.isFixedPtSeq_iff.mp hw k
    rw [mapClassicalOp_eq_comp] at hstep
    obtain ⟨p₁, _, hp₂⟩ := Set.mem_iUnion₂.mp hstep
    exact Metric.metricProjSet_subset _ _ hp₂
  · rw [EReal.tendsto_nhds_top_iff_real]; intro M
    have hnorm_tend := tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))
    let r : ℝ := max (|c| / m + Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) / m + 1)
      (|c| + Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) + 1)
    refine (hnorm_tend.eventually (eventually_gt_atTop r)).mono fun w hw ↦ ?_
    by_cases hwR : w ∈ R₂ j
    · rw [VariationalAnalysis.charIndicator_of_mem hwR, add_zero, EReal.coe_lt_coe_iff]
      have hdist := infDist_posSlopeLine_sq_ge m c w
      have hrad_pos : 0 < 2 * (m ^ 2 + 1) * max M 0 + 1 :=
        add_pos_of_nonneg_of_pos
          (mul_nonneg (mul_nonneg two_pos.le (by positivity)) (le_max_right M 0)) one_pos
      have hsq_eq : Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) ^ 2 =
          2 * (m ^ 2 + 1) * max M 0 + 1 := Real.sq_sqrt hrad_pos.le
      have hM_le : M ≤ max M 0 := le_max_left M 0
      fin_cases j
      · have hwA : 0 ≤ w 0 ∧ w 1 = 0 := mem_nonnegXAxis_iff.mp hwR
        have hnorm_w : ‖w‖ = w 0 := by
          rw [EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hwA.2, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq hwA.1]
        have hr1 : |c| / m + Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) / m + 1 < w 0 := by
          rw [← hnorm_w]; exact (le_max_left _ _).trans_lt hw
        have hlin : Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) < m * w 0 + c := by
          have hmul : m * (|c| / m + Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) / m + 1) <
              m * w 0 := mul_lt_mul_of_pos_left hr1 hm
          have hdiv1 : m * (|c| / m) = |c| := mul_div_cancel₀ _ hm.ne'
          have hdiv2 : m * (Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) / m) =
              Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) := mul_div_cancel₀ _ hm.ne'
          linarith [neg_abs_le c]
        have hsq : 2 * (m ^ 2 + 1) * max M 0 + 1 < (w 1 - m * w 0 - c) ^ 2 := by
          rw [hwA.2, show 0 - m * w 0 - c = -(m * w 0 + c) by ring, neg_sq, ← hsq_eq]
          exact pow_lt_pow_left₀ hlin (Real.sqrt_nonneg _) (by norm_num)
        have hdiv : max M 0 < (1 / 2 : ℝ) * ((w 1 - m * w 0 - c) ^ 2 / (m ^ 2 + 1)) := by
          rw [div_mul_div_comm, one_mul, lt_div_iff₀ (by positivity)]
          linarith
        linarith [mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ 1 / 2)]
      · have hwB : w 0 = 0 ∧ 0 ≤ w 1 := mem_nonnegYAxis_iff.mp hwR
        have hnorm_w : ‖w‖ = w 1 := by
          rw [EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hwB.1, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.sqrt_sq hwB.2]
        have hr2 : |c| + Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) + 1 < w 1 := by
          rw [← hnorm_w]; exact (le_max_right _ _).trans_lt hw
        have hlin : Real.sqrt (2 * (m ^ 2 + 1) * max M 0 + 1) < w 1 - c := by
          linarith [le_abs_self c]
        have hsq : 2 * (m ^ 2 + 1) * max M 0 + 1 < (w 1 - m * w 0 - c) ^ 2 := by
          rw [hwB.1, mul_zero, sub_zero, ← hsq_eq]
          exact pow_lt_pow_left₀ hlin (Real.sqrt_nonneg _) (by norm_num)
        have hdiv : max M 0 < (1 / 2 : ℝ) * ((w 1 - m * w 0 - c) ^ 2 / (m ^ 2 + 1)) := by
          rw [div_mul_div_comm, one_mul, lt_div_iff₀ (by positivity)]
          linarith
        linarith [mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ 1 / 2)]
    · rw [VariationalAnalysis.charIndicator_of_notMem hwR, EReal.coe_add_top]
      exact EReal.coe_lt_top M

end ExampleAcceMotive

end Papers.arxiv_2202_10052

end
