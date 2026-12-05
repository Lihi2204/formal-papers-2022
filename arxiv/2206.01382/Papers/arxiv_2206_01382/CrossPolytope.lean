module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninh Pham, Tao Liu, "Falconn++: A
   Locality-sensitive Filtering Approach for Approximate Nearest Neighbor Search",
   arXiv:2206.01382, https://arxiv.org/abs/2206.01382. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01382.ExtremeOrderStats
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Cross-Polytope Collision Exponent (Lemma 1) and Falconn++ Refutations (`arXiv:2206.01382`)

This module proves:

* **Lemma 1 (`eq:FalconnProb`, Section 2.2, citing Andoni et al. [Falconn, Theorem 1])**:
  for unit vectors `x, q ∈ E` at Euclidean distance `r = ‖x - q‖ ∈ (0, 2)`, the cross-polytope
  LSH collision probability satisfies
  `lim_{D → ∞} (-ln Pr[h_D(x) = h_D(q)]) / ln D = 1 / (4 / r ^ 2 - 1)`
  (`crossPolytope_collision_exponent`, with both vector-hash and bucket-index versions), and
  consequently Falconn's asymptotic LSH exponent equals `falconnRho c r = (4 / (c ^ 2 * r ^ 2) - 1)
  / (4 / r ^ 2 - 1)` (`falconn_asymptotic_rho`).
* **Case-2 refutation of conditional bucket filtering (`thm:main` under `def:LSF`, Section 3.2)
  and the claimed Falconn++ exponent reduction (`ρ' < ρ`, Section 3.3)**:
  - Because `h_D(y) = h_D(q)` implies `⟪y, h_D(q)⟫ = max_{i : Fin D} |⟪y, r i⟫|` deterministically
    (`inner_eq_maxAbsInner_of_crossPolytopeHash_eq`), for `√2 ≤ r` the threshold `t(r, D) ≤ 0`
    never filters any point in the bucket (`falconnPlus_filter_vacuous_of_sqrt_two_le`, exact
    conditional survival probability `1` for every `D ≥ 1`).
  - For every `0 < r < 2`, `1 < c`, `c * r < 2`, and unit vectors `y, q` at distance `c * r`,
    the conditional survival probability `Pr[⟪y, h_D(q)⟫ ≥ t(r, D) | h_D(y) = h_D(q)]` converges
    to `1` as `D → ∞` (`tendsto_falconnPlus_condSurvival_one`), refuting `def:LSF`
    (`falconnPlus_refutes_lsf_far_bound`, `falconnPlus_refutes_isLSF_sphere`).
  - Consequently, the true asymptotic exponent of Falconn++ (cross-polytope LSH combined with
    threshold-`t` bucket filtering) equals `falconnRho c r`, strictly larger than the claimed
    `falconnPlusRho c r` (`falconnPlus_true_rho_eq_falconnRho`,
    `falconnPlus_refutes_exponent_improvement`).
* **Joint standing-hypothesis non-vacuity witnesses** (`exists_unit_vectors_at_distances`,
  `nonvacuity_witness_sub_sqrt_two`, `nonvacuity_witness_ge_sqrt_two`).
-/

public section

namespace Papers.arxiv_2206_01382

open MeasureTheory ProbabilityTheory Filter Real Set Cslib.Probability
open scoped NNReal ENNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Private Helpers for Gaussian Tail and Bivariate Lower Bounds -/

section Helpers

/-- Sub-Gaussian two-sided tail bound for `|⟪w, v⟫|` under `v ∼ stdGaussian E`. -/
private lemma measureReal_abs_inner_ge_le_two_exp {w : E} (hw : 0 < ‖w‖) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {v : E | t ≤ |⟪w, v⟫|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * ‖w‖ ^ 2)) := by
  have hmeas : MeasurableSet {z : ℝ | t ≤ |z|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hlaw : (stdGaussian E).map (fun v : E ↦ ⟪w, v⟫) = gaussianReal 0 (‖w‖₊ ^ 2) :=
    stdGaussian_map_inner w
  have hmap : gaussianReal 0 (‖w‖₊ ^ 2) = (gaussianReal 0 1).map (fun z : ℝ ↦ ‖w‖ * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  have hpre : (fun z : ℝ ↦ ‖w‖ * z) ⁻¹' {z : ℝ | t ≤ |z|} = {z : ℝ | t / ‖w‖ ≤ |z|} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hw, div_le_iff₀ hw]
    constructor <;> intro h <;> linarith
  have hinner_meas : Measurable (fun v : E ↦ ⟪w, v⟫) :=
    (continuous_const.inner continuous_id).measurable
  have heq : (stdGaussian E).real {v : E | t ≤ |⟪w, v⟫|} =
      (gaussianReal 0 1).real {z : ℝ | t / ‖w‖ ≤ |z|} := by
    change (stdGaussian E).real ((fun v : E ↦ ⟪w, v⟫) ⁻¹' {z : ℝ | t ≤ |z|}) = _
    rw [← map_measureReal_apply hinner_meas hmeas, hlaw, hmap,
      map_measureReal_apply (measurable_const_mul ‖w‖) hmeas, hpre]
  rw [heq]
  refine (measureReal_abs_ge_stdGaussian_le_two_exp (div_nonneg ht hw.le)).trans_eq ?_
  congr 2
  rw [div_pow]
  field_simp [hw.ne']

/-- Orthogonal sum/difference lower bound on the bivariate Gaussian quadrant
`{v | u < ⟪q, v⟫ ∧ u < ⟪x, v⟫}` for unit vectors `x, q` with `0 < ‖x - q‖ < 2`. -/
private lemma stdGaussian_bivariate_quadrant_ge {x q : E} {r : ℝ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hr0 : 0 < r) (hr2 : r < 2) (hdist : ‖x - q‖ = r) {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Ioi (2 * u / Real.sqrt (4 - r ^ 2) + 1)) *
        (gaussianReal 0 1).real (Icc (-(Real.sqrt (4 - r ^ 2) / r)) (Real.sqrt (4 - r ^ 2) / r)) ≤
      (stdGaussian E).real {v : E | u < ⟪q, v⟫ ∧ u < ⟪x, v⟫} := by
  have h4 : 0 < 4 - r ^ 2 := by nlinarith
  have hinner : ⟪x, q⟫ = 1 - r ^ 2 / 2 := by
    rw [inner_eq_one_sub_half_norm_sub_sq hx hq, hdist]
  have hnorm_add_sq : ‖q + x‖ ^ 2 = 4 - r ^ 2 := by
    rw [norm_add_sq_real, hq, hx, real_inner_comm, hinner]
    ring
  have hnorm_add : ‖q + x‖ = Real.sqrt (4 - r ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (q + x)), hnorm_add_sq]
  have hnorm_sub : ‖q - x‖ = r := by rw [norm_sub_rev, hdist]
  have hadd_pos : 0 < ‖q + x‖ := by rw [hnorm_add]; exact Real.sqrt_pos.2 h4
  have hsub_pos : 0 < ‖q - x‖ := by rw [hnorm_sub]; exact hr0
  set e₁ : E := ‖q + x‖⁻¹ • (q + x)
  set e₂ : E := ‖q - x‖⁻¹ • (q - x)
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hadd_pos),
      inv_mul_cancel₀ hadd_pos.ne']
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsub_pos),
      inv_mul_cancel₀ hsub_pos.ne']
  have horth : ⟪e₁, e₂⟫ = 0 := by
    dsimp [e₁, e₂]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hq, hx,
      real_inner_comm x q]
    ring
  have hq_decomp (v : E) : ⟪q, v⟫ = (‖q + x‖ / 2) * ⟪e₁, v⟫ + (‖q - x‖ / 2) * ⟪e₂, v⟫ := by
    dsimp [e₁, e₂]
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      inner_add_left, inner_sub_left]
    field_simp [hadd_pos.ne', hsub_pos.ne']
    ring
  have hx_decomp (v : E) : ⟪x, v⟫ = (‖q + x‖ / 2) * ⟪e₁, v⟫ - (‖q - x‖ / 2) * ⟪e₂, v⟫ := by
    dsimp [e₁, e₂]
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      inner_add_left, inner_sub_left]
    field_simp [hadd_pos.ne', hsub_pos.ne']
    ring
  set a : ℝ := 2 * u / Real.sqrt (4 - r ^ 2) + 1
  set b : ℝ := Real.sqrt (4 - r ^ 2) / r
  have hsub : (fun v : E ↦ (⟪e₁, v⟫, ⟪e₂, v⟫)) ⁻¹' (Ioi a ×ˢ Icc (-b) b) ⊆
      {v : E | u < ⟪q, v⟫ ∧ u < ⟪x, v⟫} := by
    intro v hv
    rcases hv with ⟨h1, h2⟩
    simp only [mem_Ioi] at h1
    simp only [mem_Icc] at h2
    have hmul1 : u + ‖q + x‖ / 2 < (‖q + x‖ / 2) * ⟪e₁, v⟫ := by
      have ha_eq : (‖q + x‖ / 2) * a = u + ‖q + x‖ / 2 := by
        dsimp [a]; rw [hnorm_add]; field_simp [(Real.sqrt_pos.2 h4).ne']
      rw [← ha_eq]
      exact mul_lt_mul_of_pos_left h1 (half_pos hadd_pos)
    have hmul2 : |(‖q - x‖ / 2) * ⟪e₂, v⟫| ≤ ‖q + x‖ / 2 := by
      rw [abs_mul, abs_of_pos (half_pos hsub_pos)]
      have hb_eq : (‖q - x‖ / 2) * b = ‖q + x‖ / 2 := by
        dsimp [b]; rw [hnorm_add, hnorm_sub]; field_simp [hr0.ne']
      rw [← hb_eq]
      exact mul_le_mul_of_nonneg_left (abs_le.2 h2) (half_pos hsub_pos).le
    have h2lo := (abs_le.1 hmul2).1
    have h2hi := (abs_le.1 hmul2).2
    refine ⟨?_, ?_⟩
    · rw [hq_decomp]; linarith
    · rw [hx_decomp]; linarith
  have hpair_meas : Measurable (fun v : E ↦ (⟪e₁, v⟫, ⟪e₂, v⟫)) :=
    (continuous_const.inner continuous_id).measurable.prodMk
      (continuous_const.inner continuous_id).measurable
  have hprod_law : (stdGaussian E).map (fun v : E ↦ (⟪e₁, v⟫, ⟪e₂, v⟫)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [stdGaussian_map_inner_prod horth]
    have h1 : ‖e₁‖₊ ^ 2 = (1 : ℝ≥0) := by apply NNReal.coe_injective; simp [he₁_norm]
    have h2 : ‖e₂‖₊ ^ 2 = (1 : ℝ≥0) := by apply NNReal.coe_injective; simp [he₂_norm]
    rw [h1, h2]
  have hprod_val : (stdGaussian E).real
      ((fun v : E ↦ (⟪e₁, v⟫, ⟪e₂, v⟫)) ⁻¹' (Ioi a ×ˢ Icc (-b) b)) =
      (gaussianReal 0 1).real (Ioi a) * (gaussianReal 0 1).real (Icc (-b) b) := by
    rw [← map_measureReal_apply hpair_meas (measurableSet_Ioi.prod measurableSet_Icc), hprod_law,
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rw [← hprod_val]
  exact measureReal_mono hsub

/-- Disjoint strict positive-maximum event at coordinate `i` for `(x, q)`. -/
private def strictPosMaxEvent {D : ℕ} (x q : E) (i : Fin D) : Set (Fin D → E) :=
  {r : Fin D → E | (0 < ⟪q, r i⟫ ∧ 0 < ⟪x, r i⟫) ∧
    ∀ j : Fin D, j ≠ i → |⟪q, r j⟫| < ⟪q, r i⟫ ∧ |⟪x, r j⟫| < ⟪x, r i⟫}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma strictPosMaxEvent_subset_bucket {D : ℕ} (hD : 0 < D) (x q : E) (i : Fin D) :
    strictPosMaxEvent x q i ⊆
      {r : Fin D → E | crossPolytopeBucket hD r x = crossPolytopeBucket hD r q} := by
  intro r hr
  rcases hr with ⟨⟨hq0, hx0⟩, hmax⟩
  have hi_q : crossPolytopeArgMax hD r q = i := by
    apply argMaxFin_eq_of_strictMax hD
    intro j hj
    rw [abs_of_pos hq0]
    exact (hmax j hj).1
  have hi_x : crossPolytopeArgMax hD r x = i := by
    apply argMaxFin_eq_of_strictMax hD
    intro j hj
    rw [abs_of_pos hx0]
    exact (hmax j hj).2
  exact crossPolytopeBucket_eq_of_argMax_of_nonneg hD hi_x hi_q hx0.le hq0.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma strictPosMaxEvent_pairwise_disjoint {D : ℕ} (x q : E) :
    Pairwise fun i₁ i₂ ↦ Disjoint (strictPosMaxEvent (D := D) x q i₁)
      (strictPosMaxEvent (D := D) x q i₂) := by
  intro i₁ i₂ hne
  rw [Set.disjoint_left]
  intro r hr₁ hr₂
  have h1 := (hr₁.2 i₂ hne.symm).1
  have h2 := (hr₂.2 i₁ hne).1
  linarith [le_abs_self ⟪q, r i₁⟫, le_abs_self ⟪q, r i₂⟫]

omit [FiniteDimensional ℝ E] in
private lemma measurableSet_strictPosMaxEvent {D : ℕ} (x q : E) (i : Fin D) :
    MeasurableSet (strictPosMaxEvent (D := D) x q i) := by
  have hm (u : E) (j : Fin D) : Measurable (fun r : Fin D → E ↦ ⟪u, r j⟫) :=
    (continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply j)
  have h1 : MeasurableSet {r : Fin D → E | 0 < ⟪q, r i⟫ ∧ 0 < ⟪x, r i⟫} :=
    (measurableSet_lt measurable_const (hm q i)).inter
      (measurableSet_lt measurable_const (hm x i))
  have h2 : MeasurableSet {r : Fin D → E | ∀ j : Fin D, j ≠ i →
      |⟪q, r j⟫| < ⟪q, r i⟫ ∧ |⟪x, r j⟫| < ⟪x, r i⟫} := by
    have heq : {r : Fin D → E | ∀ j : Fin D, j ≠ i →
        |⟪q, r j⟫| < ⟪q, r i⟫ ∧ |⟪x, r j⟫| < ⟪x, r i⟫} =
        ⋂ j : Fin D, ⋂ (_ : j ≠ i),
          ({r | |⟪q, r j⟫| < ⟪q, r i⟫} ∩ {r | |⟪x, r j⟫| < ⟪x, r i⟫}) := by
      ext r; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_lt (continuous_abs.measurable.comp (hm q j)) (hm q i)).inter
        (measurableSet_lt (continuous_abs.measurable.comp (hm x j)) (hm x i))
  exact h1.inter h2

/-- Exchangeability: every `strictPosMaxEvent x q i` has the same `crossPolytopeMeasure` mass. -/
private lemma measure_strictPosMaxEvent_eq {D : ℕ} (hD : 0 < D) (x q : E) (i : Fin D) :
    (crossPolytopeMeasure E D) (strictPosMaxEvent x q i) =
      (crossPolytopeMeasure E D) (strictPosMaxEvent x q ⟨0, hD⟩) := by
  let e : Fin D ≃ Fin D := Equiv.swap i ⟨0, hD⟩
  have hpres : (crossPolytopeMeasure E D).map (MeasurableEquiv.piCongrLeft (fun _ ↦ E) e) =
      crossPolytopeMeasure E D := by
    rw [crossPolytopeMeasure_eq_pi]
    exact Measure.pi_map_piCongrLeft e (fun _ : Fin D ↦ stdGaussian E)
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ ↦ E) e) ⁻¹' strictPosMaxEvent x q ⟨0, hD⟩ =
      strictPosMaxEvent x q i := by
    ext r
    simp only [Set.mem_preimage, strictPosMaxEvent, Set.mem_ofPred_eq,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eqRec_eq_cast, cast_eq]
    have hsymm0 : e.symm ⟨0, hD⟩ = i := by simp [e]
    rw [hsymm0]
    refine and_congr Iff.rfl ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · have hne : e j ≠ ⟨0, hD⟩ := fun heq ↦ hj (by
        have := congrArg e.symm heq
        simpa [e] using this)
      simpa using h (e j) hne
    · have hne : e.symm j ≠ i := fun heq ↦ hj (by
        have := congrArg e heq
        simpa [e] using this)
      exact h (e.symm j) hne
  conv_rhs => rw [← hpres]
  rw [Measure.map_apply (MeasurableEquiv.piCongrLeft (fun _ ↦ E) e).measurable
    (measurableSet_strictPosMaxEvent x q ⟨0, hD⟩), hpre]

/-- Rectangle lower bound for `crossPolytopeBucket` collision probability at threshold `u ≥ 0`. -/
private lemma crossPolytopeBucket_collision_ge_rect {D : ℕ} (hD : 0 < D) (x q : E)
    {u : ℝ} (hu : 0 ≤ u) :
    (D : ℝ) * ((stdGaussian E).real {v : E | u < ⟪q, v⟫ ∧ u < ⟪x, v⟫} *
        ((stdGaussian E).real {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u}) ^ (D - 1)) ≤
      measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeBucket hD) x q := by
  let i₀ : Fin D := ⟨0, hD⟩
  let A : Set E := {v : E | u < ⟪q, v⟫ ∧ u < ⟪x, v⟫}
  let B : Set E := {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u}
  let rect : Set (Fin D → E) := Set.pi Set.univ fun j : Fin D ↦ if j = i₀ then A else B
  have hrect_sub : rect ⊆ strictPosMaxEvent x q i₀ := by
    intro r hr
    have h0 : r i₀ ∈ A := by simpa [rect] using hr i₀ (Set.mem_univ i₀)
    refine ⟨⟨hu.trans_lt h0.1, hu.trans_lt h0.2⟩, fun j hj ↦ ?_⟩
    have hjB : r j ∈ B := by simpa [rect, hj] using hr j (Set.mem_univ j)
    exact ⟨hjB.1.trans_lt h0.1, hjB.2.trans_lt h0.2⟩
  have hrect_meas : (crossPolytopeMeasure E D) rect =
      stdGaussian E A * (stdGaussian E B) ^ (D - 1) := by
    rw [crossPolytopeMeasure_eq_pi, Measure.pi_pi]
    have hcard_other : (Finset.univ.erase i₀).card = D - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl]
    congr 1
    calc ∏ j ∈ Finset.univ.erase i₀, stdGaussian E (if j = i₀ then A else B)
        = ∏ _j ∈ Finset.univ.erase i₀, stdGaussian E B :=
          Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
      _ = (stdGaussian E B) ^ (D - 1) := by rw [Finset.prod_const, hcard_other]
  have hrect_real : (crossPolytopeMeasure E D).real rect =
      (stdGaussian E).real A * ((stdGaussian E).real B) ^ (D - 1) := by
    rw [measureReal_def, hrect_meas, ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def,
      ← measureReal_def]
  have hunion_sub : (⋃ i : Fin D, strictPosMaxEvent x q i) ⊆
      {r : Fin D → E | crossPolytopeBucket hD r x = crossPolytopeBucket hD r q} :=
    Set.iUnion_subset fun i ↦ strictPosMaxEvent_subset_bucket hD x q i
  have hunion_eq : (crossPolytopeMeasure E D) (⋃ i : Fin D, strictPosMaxEvent x q i) =
      (D : ℝ≥0∞) * (crossPolytopeMeasure E D) (strictPosMaxEvent x q i₀) := by
    rw [measure_iUnion (strictPosMaxEvent_pairwise_disjoint x q)
        (fun i ↦ measurableSet_strictPosMaxEvent x q i),
      tsum_fintype]
    simp_rw [measure_strictPosMaxEvent_eq hD x q]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (D : ℝ) * ((stdGaussian E).real A * ((stdGaussian E).real B) ^ (D - 1))
      = (D : ℝ) * (crossPolytopeMeasure E D).real rect := by rw [hrect_real]
    _ ≤ (D : ℝ) * (crossPolytopeMeasure E D).real (strictPosMaxEvent x q i₀) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hrect_sub) (Nat.cast_nonneg D)
    _ = (crossPolytopeMeasure E D).real (⋃ i : Fin D, strictPosMaxEvent x q i) := by
        rw [measureReal_def, measureReal_def, hunion_eq, ENNReal.toReal_mul,
          ENNReal.toReal_natCast]
    _ ≤ measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeBucket hD) x q :=
        measureReal_mono hunion_sub

end Helpers

/-! ### Section 2.2: Lemma 1 (Falconn Cross-Polytope Collision Exponent) -/

section FalconnLemmaOne

omit [BorelSpace E] in
/-- Bucket collision probability is always at most vector hash collision probability. -/
theorem crossPolytopeBucket_le_hash_collisionProb {D : ℕ} (hD : 0 < D) (x q : E) :
    measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeBucket hD) x q ≤
      measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) x q :=
  measureReal_mono fun _ h ↦ crossPolytopeHash_eq_of_bucket_eq hD h

/-- For EVERY `D > 0` and unit vectors `x, q` with `‖x - q‖ < 2`, the cross-polytope collision
probability is strictly positive (both for bucket index and for signed vector hash). -/
theorem crossPolytope_collisionProb_pos {D : ℕ} (hD : 0 < D) {x q : E} (hx : ‖x‖ = 1)
    (hq : ‖q‖ = 1) (hdist : ‖x - q‖ < 2) :
    0 < measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeBucket hD) x q ∧
      0 < measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) x q := by
  have hbucket_pos :
      0 < measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeBucket hD) x q := by
    rcases eq_or_lt_of_le (norm_nonneg (x - q)) with hzero | hpos
    · have hxq : x = q := sub_eq_zero.1 (norm_eq_zero.1 hzero.symm)
      rw [hxq, measureCollisionProb_self]
      exact zero_lt_one
    · set r : ℝ := ‖x - q‖
      -- Use `u = 4` so `4 * exp (-8) < 1`.
      have hquad4_pos : 0 < (stdGaussian E).real {v : E | (4 : ℝ) < ⟪q, v⟫ ∧ (4 : ℝ) < ⟪x, v⟫} := by
        have h1 : 0 < (gaussianReal 0 1).real (Ioi (2 * 4 / Real.sqrt (4 - r ^ 2) + 1)) := by
          have hpos_arg : 0 ≤ 2 * 4 / Real.sqrt (4 - r ^ 2) + 1 := by positivity
          exact lt_of_lt_of_le (by positivity) (measureReal_Ioi_stdGaussian_ge_div_exp hpos_arg)
        have hb_pos : 0 < Real.sqrt (4 - r ^ 2) / r := by
          have h4 : 0 < 4 - r ^ 2 := by nlinarith
          positivity
        have h2 : 0 < (gaussianReal 0 1).real
            (Icc (-(Real.sqrt (4 - r ^ 2) / r)) (Real.sqrt (4 - r ^ 2) / r)) := by
          refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
            (l := (-(Real.sqrt (4 - r ^ 2) / r) : ℝ))
            (r := (Real.sqrt (4 - r ^ 2) / r : ℝ))
            (EReal.coe_lt_coe_iff.2 (by linarith)) ?_
          intro z hz
          rw [EReal.preimage_coe_Ioo] at hz
          exact Ioo_subset_Icc_self hz
        exact (mul_pos h1 h2).trans_le
          (stdGaussian_bivariate_quadrant_ge hx hq hpos hdist rfl (by norm_num))
      have hbox4_pos : 0 < (stdGaussian E).real {v : E | |⟪q, v⟫| ≤ 4 ∧ |⟪x, v⟫| ≤ 4} := by
        have hm (w : E) : Measurable (fun v : E ↦ |⟪w, v⟫|) :=
          continuous_abs.measurable.comp (continuous_const.inner continuous_id).measurable
        have hmeas : MeasurableSet {v : E | |⟪q, v⟫| ≤ 4 ∧ |⟪x, v⟫| ≤ 4} :=
          (measurableSet_le (hm q) measurable_const).inter
            (measurableSet_le (hm x) measurable_const)
        have hcompl : {v : E | |⟪q, v⟫| ≤ 4 ∧ |⟪x, v⟫| ≤ 4}ᶜ ⊆
            {v : E | (4 : ℝ) ≤ |⟪q, v⟫|} ∪ {v : E | (4 : ℝ) ≤ |⟪x, v⟫|} := by
          intro v hv
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hv
          rcases hv with h | h
          · exact Or.inl h.le
          · exact Or.inr h.le
        have htail_q : (stdGaussian E).real {v : E | (4 : ℝ) ≤ |⟪q, v⟫|} ≤ 2 * Real.exp (-8) := by
          have h := measureReal_abs_inner_ge_le_two_exp (w := q) (by rw [hq]; exact zero_lt_one)
            (by norm_num : (0 : ℝ) ≤ 4)
          simpa [hq, show -((4 : ℝ) ^ 2) / 2 = -8 by norm_num] using h
        have htail_x : (stdGaussian E).real {v : E | (4 : ℝ) ≤ |⟪x, v⟫|} ≤ 2 * Real.exp (-8) := by
          have h := measureReal_abs_inner_ge_le_two_exp (w := x) (by rw [hx]; exact zero_lt_one)
            (by norm_num : (0 : ℝ) ≤ 4)
          simpa [hx, show -((4 : ℝ) ^ 2) / 2 = -8 by norm_num] using h
        have hexp8 : 4 * Real.exp (-8) < 1 := by
          rw [Real.exp_neg]
          have h8 : (8 : ℝ) < Real.exp 8 := by
            have := Real.add_one_lt_exp (show (8 : ℝ) ≠ 0 by norm_num)
            linarith
          have h4e : (4 : ℝ) * (Real.exp 8)⁻¹ < 1 := by
            rw [mul_inv_lt_iff₀ (Real.exp_pos 8), one_mul]
            linarith
          exact h4e
        have hc_le : (stdGaussian E).real {v : E | |⟪q, v⟫| ≤ 4 ∧ |⟪x, v⟫| ≤ 4}ᶜ ≤
            4 * Real.exp (-8) := by
          calc (stdGaussian E).real {v : E | |⟪q, v⟫| ≤ 4 ∧ |⟪x, v⟫| ≤ 4}ᶜ
              ≤ (stdGaussian E).real ({v : E | (4 : ℝ) ≤ |⟪q, v⟫|} ∪
                  {v : E | (4 : ℝ) ≤ |⟪x, v⟫|}) := measureReal_mono hcompl
            _ ≤ (stdGaussian E).real {v : E | (4 : ℝ) ≤ |⟪q, v⟫|} +
                  (stdGaussian E).real {v : E | (4 : ℝ) ≤ |⟪x, v⟫|} := measureReal_union_le _ _
            _ ≤ 2 * Real.exp (-8) + 2 * Real.exp (-8) := add_le_add htail_q htail_x
            _ = 4 * Real.exp (-8) := by ring
        rw [probReal_compl_eq_one_sub hmeas] at hc_le
        linarith
      have hrect := crossPolytopeBucket_collision_ge_rect hD x q (u := 4) (by norm_num)
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      exact lt_of_lt_of_le (mul_pos hDpos (mul_pos hquad4_pos (pow_pos hbox4_pos _))) hrect
  exact ⟨hbucket_pos, hbucket_pos.trans_le (crossPolytopeBucket_le_hash_collisionProb hD x q)⟩

/-- **Lemma 1 upper bound (`eq:FalconnProb`, Section 2.2)**: for unit `x, q` with
`‖x - q‖ = r ∈ (0, 2)` and any `ε > 0`, eventually for large `D`,
`measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) x q ≤
D ^ (-(1 / (4 / r ^ 2 - 1)) + ε)`. -/
theorem crossPolytope_collision_upper_bound {x q : E} {r ε : ℝ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hr0 : 0 < r) (hr2 : r < 2) (hdist : ‖x - q‖ = r) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ hD : 0 < D,
      measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) x q ≤
        (D : ℝ) ^ (-(1 / (4 / r ^ 2 - 1)) + ε) := by
  have h4 : 0 < 4 - r ^ 2 := by nlinarith
  have hnorm_add_sq : ‖q + x‖ ^ 2 = 4 - r ^ 2 := by
    rw [norm_add_sq_real, hq, hx, real_inner_comm, inner_eq_one_sub_half_norm_sub_sq hx hq, hdist]
    ring
  have hnorm_add_pos : 0 < ‖q + x‖ := by
    have : 0 < ‖q + x‖ ^ 2 := by rw [hnorm_add_sq]; exact h4
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at this; norm_num at this)
  set a : ℝ := 1 / (4 / r ^ 2 - 1)
  have ha_eq : a = 4 / (4 - r ^ 2) - 1 := by
    dsimp [a]
    have h4r : 4 / r ^ 2 - 1 = (4 - r ^ 2) / r ^ 2 := by field_simp [hr0.ne']
    rw [h4r]
    field_simp [hr0.ne', h4.ne']
    ring
  -- Choose `δ ∈ (0, 1)` so `4 * (1 - δ) ^ 2 / (4 - r ^ 2) - 1 > a - ε / 2`.
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ a - ε / 2 < 4 * (1 - δ) ^ 2 / (4 - r ^ 2) - 1 := by
    have hcont : Continuous (fun δ : ℝ ↦ 4 * (1 - δ) ^ 2 / (4 - r ^ 2) - 1) := by fun_prop
    have h0 : (fun δ : ℝ ↦ 4 * (1 - δ) ^ 2 / (4 - r ^ 2) - 1) 0 = a := by
      simp [ha_eq]
    have hlim : Tendsto (fun δ : ℝ ↦ 4 * (1 - δ) ^ 2 / (4 - r ^ 2) - 1) (𝓝 0) (𝓝 a) := by
      rw [← h0]; exact hcont.continuousAt
    have h1 := hlim.eventually (Ioi_mem_nhds (show a - ε / 2 < a by linarith))
    have h2 := tendsto_id.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    have hboth : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        a - ε / 2 < 4 * (1 - δ) ^ 2 / (4 - r ^ 2) - 1 ∧ δ < 1 :=
      (h1.and h2).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, ⟨hlt1, hlt2⟩, hδpos⟩ := (hboth.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδpos, hlt2, hlt1⟩
  obtain ⟨δ, hδ0, hδ1, hδ_exp⟩ := hδ_ex
  set fδ : ℝ := 4 * (1 - δ) ^ 2 / (4 - r ^ 2) - 1
  have hsuper_q := eventually_measureReal_maxAbsInner_le_rpow_neg (E := E) hq
    (sub_nonneg.2 hδ1.le) (by linarith) (a - ε + 1)
  have hsuper_x := eventually_measureReal_maxAbsInner_le_rpow_neg (E := E) hx
    (sub_nonneg.2 hδ1.le) (by linarith) (a - ε + 1)
  have hD_large : ∀ᶠ D : ℕ in atTop,
      2 * (D : ℝ) ^ (-fδ) ≤ (1 / 2) * (D : ℝ) ^ (-a + ε) ∧
      2 * (D : ℝ) ^ (-(a - ε + 1)) ≤ (1 / 2) * (D : ℝ) ^ (-a + ε) := by
    have hgap : 0 < fδ - (a - ε) := by linarith
    have h1 : Tendsto (fun D : ℕ ↦ 2 * (D : ℝ) ^ (-(fδ - (a - ε)))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop).const_mul 2
    have h2 : Tendsto (fun D : ℕ ↦ 2 * (D : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa using
        ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop).const_mul 2
    filter_upwards [eventually_gt_atTop 1,
      h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with D hD1 hb1 hb2
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD1)
    have hpow : 0 < (D : ℝ) ^ (-a + ε) := Real.rpow_pos_of_pos hDpos _
    constructor
    · have heq : 2 * (D : ℝ) ^ (-fδ) =
          (2 * (D : ℝ) ^ (-(fδ - (a - ε)))) * (D : ℝ) ^ (-a + ε) := by
        rw [mul_assoc, ← Real.rpow_add hDpos]; congr 2; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hb1.le hpow.le
    · have heq : 2 * (D : ℝ) ^ (-(a - ε + 1)) =
          (2 * (D : ℝ) ^ (-(1 : ℝ))) * (D : ℝ) ^ (-a + ε) := by
        rw [mul_assoc, ← Real.rpow_add hDpos]; congr 2; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hb2.le hpow.le
  filter_upwards [eventually_gt_atTop 1, hsuper_q, hsuper_x, hD_large] with
    D hD1 hsq hsx ⟨hb1, hb2⟩ hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD1)
  set sD : ℝ := Real.sqrt (2 * Real.log (D : ℝ))
  have hsD : 0 < sD := Real.sqrt_pos.2 (by positivity)
  set Eq_low : Set (Fin D → E) := {r_vec | maxAbsInner hD r_vec q ≤ (1 - δ) * sD}
  set Ex_low : Set (Fin D → E) := {r_vec | maxAbsInner hD r_vec x ≤ (1 - δ) * sD}
  set E_sum : Set (Fin D → E) := ⋃ i : Fin D, {r_vec | 2 * (1 - δ) * sD ≤ |⟪q + x, r_vec i⟫|}
  have hsub : {r_vec : Fin D → E | crossPolytopeHash hD r_vec x = crossPolytopeHash hD r_vec q} ⊆
      (Eq_low ∪ Ex_low) ∪ E_sum := by
    intro r_vec hcoll
    by_cases hq_low : r_vec ∈ Eq_low
    · exact Or.inl (Or.inl hq_low)
    · by_cases hx_low : r_vec ∈ Ex_low
      · exact Or.inl (Or.inr hx_low)
      · refine Or.inr ?_
        simp only [Eq_low, Ex_low, Set.mem_ofPred_eq, not_le] at hq_low hx_low
        simp only [E_sum, Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨crossPolytopeArgMax hD r_vec q, ?_⟩
        have hq_ge : (1 - δ) * sD < ⟪q, crossPolytopeHash hD r_vec q⟫ := by
          rw [inner_self_crossPolytopeHash]; exact hq_low
        have hx_ge : (1 - δ) * sD < ⟪x, crossPolytopeHash hD r_vec q⟫ := by
          rw [← hcoll, inner_self_crossPolytopeHash]; exact hx_low
        have hsum_ge : 2 * (1 - δ) * sD ≤ ⟪q + x, crossPolytopeHash hD r_vec q⟫ := by
          rw [inner_add_left]; linarith
        have habs_eq : |⟪q + x, crossPolytopeHash hD r_vec q⟫| =
            |⟪q + x, r_vec (crossPolytopeArgMax hD r_vec q)⟫| :=
          abs_inner_crossPolytopeHash hD r_vec (q + x) q
        rw [← habs_eq]
        exact hsum_ge.trans (le_abs_self _)
  have hsum_le : (crossPolytopeMeasure E D).real E_sum ≤ 2 * (D : ℝ) ^ (-fδ) := by
    calc (crossPolytopeMeasure E D).real E_sum
        ≤ ∑ i : Fin D, (crossPolytopeMeasure E D).real
            {r_vec | 2 * (1 - δ) * sD ≤ |⟪q + x, r_vec i⟫|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin D, 2 * Real.exp (-((2 * (1 - δ) * sD) ^ 2) / (2 * ‖q + x‖ ^ 2)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmeas : MeasurableSet {v : E | 2 * (1 - δ) * sD ≤ |⟪q + x, v⟫|} :=
            measurableSet_le measurable_const
              (continuous_abs.measurable.comp (continuous_const.inner continuous_id).measurable)
          have heval : (crossPolytopeMeasure E D).real
              {r_vec | 2 * (1 - δ) * sD ≤ |⟪q + x, r_vec i⟫|} =
              (stdGaussian E).real {v : E | 2 * (1 - δ) * sD ≤ |⟪q + x, v⟫|} := by
            have hp := measurePreserving_eval (fun _ : Fin D ↦ stdGaussian E) i
            exact hp.measureReal_preimage hmeas.nullMeasurableSet
          rw [heval]
          exact measureReal_abs_inner_ge_le_two_exp hnorm_add_pos (by nlinarith)
      _ = 2 * (D : ℝ) ^ (-fδ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsq : (2 * (1 - δ) * sD) ^ 2 / (2 * ‖q + x‖ ^ 2) =
              4 * (1 - δ) ^ 2 / (4 - r ^ 2) * Real.log (D : ℝ) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hnorm_add_sq]
            field_simp [h4.ne']
            ring
          rw [neg_div, hsq]
          have heq :
              (D : ℝ) * (2 * Real.exp (-(4 * (1 - δ) ^ 2 / (4 - r ^ 2) * Real.log (D : ℝ)))) =
              2 * ((D : ℝ) * Real.exp (-(4 * (1 - δ) ^ 2 / (4 - r ^ 2) * Real.log (D : ℝ)))) := by
            ring
          rw [heq]
          congr 1
          rw [Real.rpow_def_of_pos hDpos]
          conv_lhs => arg 1; rw [← Real.exp_log hDpos]
          rw [← Real.exp_add]
          congr 1
          dsimp [fδ]
          ring
  calc measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) x q
      ≤ (crossPolytopeMeasure E D).real ((Eq_low ∪ Ex_low) ∪ E_sum) := measureReal_mono hsub
    _ ≤ (crossPolytopeMeasure E D).real (Eq_low ∪ Ex_low) +
          (crossPolytopeMeasure E D).real E_sum := measureReal_union_le _ _
    _ ≤ ((crossPolytopeMeasure E D).real Eq_low + (crossPolytopeMeasure E D).real Ex_low) +
          (crossPolytopeMeasure E D).real E_sum :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ ((D : ℝ) ^ (-(a - ε + 1)) + (D : ℝ) ^ (-(a - ε + 1))) + 2 * (D : ℝ) ^ (-fδ) :=
        add_le_add (add_le_add (hsq hD) (hsx hD)) hsum_le
    _ = 2 * (D : ℝ) ^ (-(a - ε + 1)) + 2 * (D : ℝ) ^ (-fδ) := by ring
    _ ≤ (1 / 2) * (D : ℝ) ^ (-a + ε) + (1 / 2) * (D : ℝ) ^ (-a + ε) := add_le_add hb2 hb1
    _ = (D : ℝ) ^ (-a + ε) := by ring

/-- **Lemma 1 lower bound (`eq:FalconnProb`, Section 2.2)**: for unit `x, q` with
`‖x - q‖ = r ∈ (0, 2)` and any `ε > 0`, eventually for large `D`,
`D ^ (-(1 / (4 / r ^ 2 - 1)) - ε) ≤ measureCollisionProb ... (crossPolytopeBucket hD) x q`. -/
theorem crossPolytope_collision_lower_bound {x q : E} {r ε : ℝ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hr0 : 0 < r) (hr2 : r < 2) (hdist : ‖x - q‖ = r) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ hD : 0 < D,
      (D : ℝ) ^ (-(1 / (4 / r ^ 2 - 1)) - ε) ≤
        measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeBucket hD) x q := by
  have h4 : 0 < 4 - r ^ 2 := by nlinarith
  set a : ℝ := 1 / (4 / r ^ 2 - 1)
  have ha_eq : a = 4 / (4 - r ^ 2) - 1 := by
    dsimp [a]
    have h4r : 4 / r ^ 2 - 1 = (4 - r ^ 2) / r ^ 2 := by field_simp [hr0.ne']
    rw [h4r]
    field_simp [hr0.ne', h4.ne']
    ring
  -- Choose `δ > 0` so `4 * (1 + δ) ^ 2 / (4 - r ^ 2) - 1 < a + ε / 2`.
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ 4 * (1 + δ) ^ 2 / (4 - r ^ 2) - 1 < a + ε / 2 := by
    have hcont : Continuous (fun δ : ℝ ↦ 4 * (1 + δ) ^ 2 / (4 - r ^ 2) - 1) := by fun_prop
    have h0 : (fun δ : ℝ ↦ 4 * (1 + δ) ^ 2 / (4 - r ^ 2) - 1) 0 = a := by simp [ha_eq]
    have hlim : Tendsto (fun δ : ℝ ↦ 4 * (1 + δ) ^ 2 / (4 - r ^ 2) - 1) (𝓝 0) (𝓝 a) := by
      rw [← h0]; exact hcont.continuousAt
    have h1 := hlim.eventually (Iio_mem_nhds (show a < a + ε / 2 by linarith))
    have h1' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 4 * (1 + δ) ^ 2 / (4 - r ^ 2) - 1 < a + ε / 2 :=
      h1.filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, hlt, hδpos⟩ := (h1'.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδpos, hlt⟩
  obtain ⟨δ, hδ0, hδ_exp⟩ := hδ_ex
  set fδ : ℝ := 4 * (1 + δ) ^ 2 / (4 - r ^ 2) - 1
  set c₀ : ℝ := (gaussianReal 0 1).real
    (Icc (-(Real.sqrt (4 - r ^ 2) / r)) (Real.sqrt (4 - r ^ 2) / r))
  have hc₀ : 0 < c₀ := by
    have hb : 0 < Real.sqrt (4 - r ^ 2) / r := by positivity
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := (-(Real.sqrt (4 - r ^ 2) / r) : ℝ)) (r := (Real.sqrt (4 - r ^ 2) / r : ℝ))
      (EReal.coe_lt_coe_iff.2 (by linarith)) ?_
    intro z hz
    rw [EReal.preimage_coe_Ioo] at hz
    exact Ioo_subset_Icc_self hz
  -- Show `(D : ℝ) * (4 * D ^ (-(1 + δ) ^ 2)) → 0` so the box factor is eventually `≥ 1 / 2`.
  have hbox_ev : ∀ᶠ D : ℕ in atTop,
      4 * (D : ℝ) * Real.exp (-((1 + δ) ^ 2 * Real.log (D : ℝ))) ≤ 1 / 2 := by
    have hexp_pos : 0 < (1 + δ) ^ 2 - 1 := by nlinarith
    have h0 : Tendsto (fun D : ℕ ↦ 4 * (D : ℝ) ^ (-((1 + δ) ^ 2 - 1))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul 4
    filter_upwards [eventually_gt_atTop 1,
      h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with D hD1 hlt
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD1)
    have heq : 4 * (D : ℝ) * Real.exp (-((1 + δ) ^ 2 * Real.log (D : ℝ))) =
        4 * (D : ℝ) ^ (-((1 + δ) ^ 2 - 1)) := by
      rw [mul_assoc]
      congr 1
      rw [Real.rpow_def_of_pos hDpos]
      conv_lhs => arg 1; rw [← Real.exp_log hDpos]
      rw [← Real.exp_add]
      congr 1; ring
    rw [heq]
    exact hlt.le
  -- Show the subexponential prefactor beats `D ^ (-(a + ε - fδ))`.
  have hgap : 0 < a + ε - fδ := by linarith
  have hpre_ev : ∀ᶠ D : ℕ in atTop,
      (D : ℝ) ^ (-(a + ε - fδ)) ≤
        (1 / 2) * c₀ * (Real.exp (-3 / 2) /
          (((2 * (1 + δ) * Real.sqrt (2 * Real.log (D : ℝ)) / Real.sqrt (4 - r ^ 2) + 1) + 1) *
            Real.sqrt (2 * Real.pi))) *
          Real.exp (-(2 * (1 + δ) * Real.sqrt (2 * Real.log (D : ℝ)) / Real.sqrt (4 - r ^ 2) +
            1 / 2)) := by
    -- Take logs: LHS is `-(a + ε - fδ) * ln D`, RHS is `-O(√(ln D)) - O(ln ln D) - O(1)`.
    set K : ℝ := 2 * (1 + δ) / Real.sqrt (4 - r ^ 2)
    have hK : 0 < K := by positivity
    -- Bound the denominator `K * √(2 ln D) + 2 ≤ 2 * exp (K * √(2 ln D))` and compare exponents!
    have hlog_sub : Tendsto (fun D : ℕ ↦
        (2 * K * Real.sqrt (2 * Real.log (D : ℝ)) + 2 +
          Real.log (4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀)) /
          Real.log (D : ℝ)) atTop (𝓝 0) := by
      have hlog_top : Tendsto (fun D : ℕ ↦ Real.log (D : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hsqrt_div : Tendsto (fun D : ℕ ↦
          Real.sqrt (2 * Real.log (D : ℝ)) / Real.log (D : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ Real.sqrt 2 / Real.sqrt x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
        refine (h0.comp hlog_top).congr' ?_
        filter_upwards [eventually_gt_atTop 1] with D hD1
        have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD1)
        simp only [Function.comp_apply]
        rw [Real.sqrt_mul zero_le_two]
        have hsq : Real.sqrt (Real.log (D : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hlog).ne'
        field_simp [hsq, hlog.ne']
        rw [Real.sq_sqrt hlog.le]
      have h1 := hsqrt_div.const_mul (2 * K)
      have h2 := tendsto_const_nhds
        (x := 2 + Real.log (4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀))
        |>.div_atTop hlog_top
      have h3 := h1.add h2
      simp only [mul_zero, zero_add] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with D _
      ring
    filter_upwards [eventually_gt_atTop 1, hlog_sub.eventually (Iio_mem_nhds hgap)] with D hD1 hlt
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD1)
    have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD1)
    set x : ℝ := K * Real.sqrt (2 * Real.log (D : ℝ))
    have hx0 : 0 ≤ x := by positivity
    have hlin : 2 * x + 2 + Real.log (4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀) ≤
        (a + ε - fδ) * Real.log (D : ℝ) := by
      have h := (div_lt_iff₀ hlog).1 hlt
      dsimp [x]
      linarith
    have hdenom_le : x + 2 ≤ 2 * Real.exp x := by
      have := Real.add_one_le_exp x
      linarith
    have hCpos : 0 < 4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀ := by positivity
    have hmain : (D : ℝ) ^ (-(a + ε - fδ)) ≤
        (4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀)⁻¹ * Real.exp (-(2 * x + 2)) := by
      rw [Real.rpow_def_of_pos hDpos, ← Real.exp_log hCpos, ← Real.exp_neg, ← Real.exp_add,
        Real.exp_le_exp]
      linarith
    refine hmain.trans ?_
    have hrew_x : 2 * (1 + δ) * Real.sqrt (2 * Real.log (D : ℝ)) / Real.sqrt (4 - r ^ 2) = x := by
      dsimp [x, K]; ring
    rw [hrew_x]
    have hstep1 : Real.exp (-(2 * x + 2)) ≤ Real.exp (-x) * Real.exp (-(x + 1 / 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    have hstep2 : Real.exp (-x) ≤ 2 / (x + 2) := by
      rw [Real.exp_neg, le_div_iff₀ (by linarith)]
      have hinv : (x + 2) * (Real.exp x)⁻¹ ≤ 2 := by
        rw [mul_inv_le_iff₀ (Real.exp_pos x)]
        exact hdenom_le
      simpa [mul_comm] using hinv
    have hstep3 : (4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀)⁻¹ *
        (2 / (x + 2)) =
        (1 / 2) * c₀ * (Real.exp (-3 / 2) / ((x + 1 + 1) * Real.sqrt (2 * Real.pi))) := by
      have hexp32 : Real.exp (-3 / 2) = (Real.exp (3 / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp32]
      have hx2 : x + 2 ≠ 0 := by linarith
      have hx11 : x + 1 + 1 = x + 2 := by ring
      rw [hx11]
      have hπ : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hc₀.ne', hπ, (Real.exp_pos (3 / 2)).ne', hx2]
      ring
    calc (4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀)⁻¹ * Real.exp (-(2 * x + 2))
        ≤ (4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀)⁻¹ *
            (Real.exp (-x) * Real.exp (-(x + 1 / 2))) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ ≤ (4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀)⁻¹ *
            ((2 / (x + 2)) * Real.exp (-(x + 1 / 2))) := by
          gcongr
      _ = ((4 * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) / c₀)⁻¹ * (2 / (x + 2))) *
            Real.exp (-(x + 1 / 2)) := by ring
      _ = _ := by rw [hstep3]
  filter_upwards [eventually_gt_atTop 1, hbox_ev, hpre_ev] with D hD1 hbox hpre hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD1)
  set u : ℝ := (1 + δ) * Real.sqrt (2 * Real.log (D : ℝ))
  have hu0 : 0 ≤ u := by positivity
  -- Step 1: Lower bound box factor `((stdGaussian E).real {v | |⟪q, v⟫| ≤ u ∧ ...}) ^ (D-1) ≥ 1/2`.
  have hbox_ge : (1 / 2 : ℝ) ≤
      ((stdGaussian E).real {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u}) ^ (D - 1) := by
    have hm (w : E) : Measurable (fun v : E ↦ |⟪w, v⟫|) :=
      continuous_abs.measurable.comp (continuous_const.inner continuous_id).measurable
    have hmeas : MeasurableSet {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u} :=
      (measurableSet_le (hm q) measurable_const).inter
        (measurableSet_le (hm x) measurable_const)
    have hcompl : {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u}ᶜ ⊆
        {v : E | u ≤ |⟪q, v⟫|} ∪ {v : E | u ≤ |⟪x, v⟫|} := by
      intro v hv
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hv
      rcases hv with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    have hu_sq : -(u ^ 2) / 2 = -((1 + δ) ^ 2 * Real.log (D : ℝ)) := by
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have htail (w : E) (hw : ‖w‖ = 1) : (stdGaussian E).real {v : E | u ≤ |⟪w, v⟫|} ≤
        2 * Real.exp (-((1 + δ) ^ 2 * Real.log (D : ℝ))) := by
      have h := measureReal_abs_inner_ge_le_two_exp (w := w) (by rw [hw]; exact zero_lt_one) hu0
      simpa [hw, hu_sq] using h
    have hp_le : (stdGaussian E).real {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u}ᶜ ≤
        4 * Real.exp (-((1 + δ) ^ 2 * Real.log (D : ℝ))) := by
      calc (stdGaussian E).real {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u}ᶜ
          ≤ (stdGaussian E).real ({v : E | u ≤ |⟪q, v⟫|} ∪ {v : E | u ≤ |⟪x, v⟫|}) :=
            measureReal_mono hcompl
        _ ≤ (stdGaussian E).real {v : E | u ≤ |⟪q, v⟫|} +
              (stdGaussian E).real {v : E | u ≤ |⟪x, v⟫|} := measureReal_union_le _ _
        _ ≤ 2 * Real.exp (-((1 + δ) ^ 2 * Real.log (D : ℝ))) +
              2 * Real.exp (-((1 + δ) ^ 2 * Real.log (D : ℝ))) :=
            add_le_add (htail q hq) (htail x hx)
        _ = 4 * Real.exp (-((1 + δ) ^ 2 * Real.log (D : ℝ))) := by ring
    set p : ℝ := 4 * Real.exp (-((1 + δ) ^ 2 * Real.log (D : ℝ)))
    have h1mp : 1 - p ≤ (stdGaussian E).real {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u} := by
      rw [probReal_compl_eq_one_sub hmeas] at hp_le
      linarith
    have hp1 : p ≤ 1 := by
      have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1.le
      nlinarith [Real.exp_pos (-((1 + δ) ^ 2 * Real.log (D : ℝ)))]
    have hbern := one_add_mul_le_pow (a := -p) (by linarith) (D - 1)
    have hDsub : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le D 1
    have hlow : 1 / 2 ≤ 1 + ((D - 1 : ℕ) : ℝ) * (-p) := by
      have : ((D - 1 : ℕ) : ℝ) * p ≤ (D : ℝ) * p :=
        mul_le_mul_of_nonneg_right hDsub (by dsimp [p]; positivity)
      dsimp [p] at this ⊢
      linarith
    calc (1 / 2 : ℝ) ≤ (1 + (-p)) ^ (D - 1) := hlow.trans hbern
      _ = (1 - p) ^ (D - 1) := by ring
      _ ≤ ((stdGaussian E).real {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u}) ^ (D - 1) :=
          pow_le_pow_left₀ (by linarith) h1mp (D - 1)
  -- Step 2: Lower bound quadrant factor via `stdGaussian_bivariate_quadrant_ge` and Mills bound.
  set s_arg : ℝ := 2 * u / Real.sqrt (4 - r ^ 2) + 1
  have hs_arg0 : 0 ≤ s_arg := by positivity
  have hquad_ge : Real.exp (-3 / 2) / ((s_arg + 1) * Real.sqrt (2 * Real.pi)) *
      Real.exp (-(s_arg ^ 2) / 2) * c₀ ≤
      (stdGaussian E).real {v : E | u < ⟪q, v⟫ ∧ u < ⟪x, v⟫} := by
    exact (mul_le_mul_of_nonneg_right (measureReal_Ioi_stdGaussian_ge_div_exp hs_arg0)
      hc₀.le).trans (stdGaussian_bivariate_quadrant_ge hx hq hr0 hr2 hdist hu0)
  -- Step 3: Split `exp (-s_arg ^ 2 / 2)` into `D ^ (-(fδ + 1))` times subexponential factor.
  have hexp_split : Real.exp (-(s_arg ^ 2) / 2) =
      (D : ℝ) ^ (-(fδ + 1)) * Real.exp (-(2 * u / Real.sqrt (4 - r ^ 2) + 1 / 2)) := by
    rw [Real.rpow_def_of_pos hDpos, ← Real.exp_add]
    congr 1
    dsimp [s_arg, u, fδ]
    have hsq1 : Real.sqrt (4 - r ^ 2) ^ 2 = 4 - r ^ 2 := Real.sq_sqrt h4.le
    have hsq2 : Real.sqrt (2 * Real.log (D : ℝ)) ^ 2 = 2 * Real.log (D : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h1 : (2 * ((1 + δ) * Real.sqrt (2 * Real.log (D : ℝ))) / Real.sqrt (4 - r ^ 2)) ^ 2 / 2 =
        (4 * (1 + δ) ^ 2 / (4 - r ^ 2)) * Real.log (D : ℝ) := by
      rw [div_pow, mul_pow, mul_pow, hsq1, hsq2]
      field_simp [h4.ne']
      ring
    set t : ℝ := 2 * ((1 + δ) * Real.sqrt (2 * Real.log (D : ℝ))) / Real.sqrt (4 - r ^ 2)
    have ht_sq : (t + 1) ^ 2 / 2 = t ^ 2 / 2 + (t + 1 / 2) := by ring
    linarith
  -- Step 4: Multiply by `D` and combine with `hpre`.
  have hD_comb : (D : ℝ) * (D : ℝ) ^ (-(fδ + 1)) = (D : ℝ) ^ (-fδ) := by
    calc (D : ℝ) * (D : ℝ) ^ (-(fδ + 1))
        = (D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (-(fδ + 1)) := by rw [Real.rpow_one]
      _ = (D : ℝ) ^ (1 + -(fδ + 1)) := (Real.rpow_add hDpos _ _).symm
      _ = (D : ℝ) ^ (-fδ) := by ring_nf
  have hfinal_prod : (D : ℝ) ^ (-a - ε) = (D : ℝ) ^ (-fδ) * (D : ℝ) ^ (-(a + ε - fδ)) := by
    rw [← Real.rpow_add hDpos]; congr 1; ring
  have hrect := crossPolytopeBucket_collision_ge_rect hD x q hu0
  refine le_trans ?_ hrect
  calc (D : ℝ) ^ (-a - ε)
      = (D : ℝ) ^ (-fδ) * (D : ℝ) ^ (-(a + ε - fδ)) := hfinal_prod
    _ ≤ (D : ℝ) ^ (-fδ) * ((1 / 2) * c₀ * (Real.exp (-3 / 2) /
          ((s_arg + 1) * Real.sqrt (2 * Real.pi))) *
          Real.exp (-(2 * u / Real.sqrt (4 - r ^ 2) + 1 / 2))) := by
        have hs_eq : s_arg =
            2 * (1 + δ) * Real.sqrt (2 * Real.log (D : ℝ)) / Real.sqrt (4 - r ^ 2) + 1 := by
          dsimp [s_arg, u]; ring
        have hu_eq : 2 * u / Real.sqrt (4 - r ^ 2) =
            2 * (1 + δ) * Real.sqrt (2 * Real.log (D : ℝ)) / Real.sqrt (4 - r ^ 2) := by
          dsimp [u]; ring
        rw [hs_eq, hu_eq]
        exact mul_le_mul_of_nonneg_left hpre (Real.rpow_pos_of_pos hDpos _).le
    _ = (D : ℝ) * ((Real.exp (-3 / 2) / ((s_arg + 1) * Real.sqrt (2 * Real.pi)) *
          Real.exp (-(s_arg ^ 2) / 2) * c₀) * (1 / 2)) := by
        rw [hexp_split, ← hD_comb]; ring
    _ ≤ (D : ℝ) * ((stdGaussian E).real {v : E | u < ⟪q, v⟫ ∧ u < ⟪x, v⟫} *
          ((stdGaussian E).real {v : E | |⟪q, v⟫| ≤ u ∧ |⟪x, v⟫| ≤ u}) ^ (D - 1)) := by
        gcongr

/-- **Lemma 1 (`eq:FalconnProb`, Section 2.2, Andoni et al. [Falconn, Theorem 1])**:
for unit vectors `x, q ∈ E` at Euclidean distance `r = ‖x - q‖ ∈ (0, 2)`,
`lim_{D → ∞} (-ln Pr[h_D(x) = h_D(q)]) / ln D = 1 / (4 / r ^ 2 - 1)`. -/
theorem crossPolytope_collision_exponent {x q : E} {r : ℝ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hr0 : 0 < r) (hr2 : r < 2) (hdist : ‖x - q‖ = r) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        -Real.log (measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) x q) /
          Real.log (D : ℝ)
      else 0) atTop (𝓝 (1 / (4 / r ^ 2 - 1))) := by
  set a : ℝ := 1 / (4 / r ^ 2 - 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := crossPolytope_collision_upper_bound (E := E) hx hq hr0 hr2 hdist (half_pos hε)
  have hlo := crossPolytope_collision_lower_bound (E := E) hx hq hr0 hr2 hdist (half_pos hε)
  obtain ⟨N, hN⟩ := (eventually_gt_atTop 1 |>.and (hup.and hlo)).exists_forall_of_atTop
  refine ⟨N, fun D hDN ↦ ?_⟩
  obtain ⟨hD1, hu, hl⟩ := hN D hDN
  have hD : 0 < D := zero_lt_one.trans hD1
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD1)
  rw [dite_eq_left hD]
  set p : ℝ := measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) x q
  have hp_pos : 0 < p := (crossPolytope_collisionProb_pos hD hx hq (hdist.symm ▸ hr2)).2
  have hp_lo : (D : ℝ) ^ (-a - ε / 2) ≤ p :=
    (hl hD).trans (crossPolytopeBucket_le_hash_collisionProb hD x q)
  have hp_up : p ≤ (D : ℝ) ^ (-a + ε / 2) := hu hD
  have hlog_lo : (-a - ε / 2) * Real.log (D : ℝ) ≤ Real.log p := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hp_lo
    rwa [Real.log_rpow hDpos] at this
  have hlog_up : Real.log p ≤ (-a + ε / 2) * Real.log (D : ℝ) := by
    have := Real.log_le_log hp_pos hp_up
    rwa [Real.log_rpow hDpos] at this
  have h1 : a - ε / 2 ≤ -Real.log p / Real.log (D : ℝ) := by
    rw [le_div_iff₀ hlogD]; linarith
  have h2 : -Real.log p / Real.log (D : ℝ) ≤ a + ε / 2 := by
    rw [div_le_iff₀ hlogD]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Section 2.2 (line 383)**: Falconn's asymptotic LSH exponent on unit vectors at distances
`r` and `c * r` converges to `falconnRho c r = (4 / (c ^ 2 * r ^ 2) - 1) / (4 / r ^ 2 - 1)`. -/
theorem falconn_asymptotic_rho {x y q : E} {c r : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hq : ‖q‖ = 1)
    (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) (hdist_x : ‖x - q‖ = r)
    (hdist_y : ‖y - q‖ = c * r) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        lshExponent
          (measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) x q)
          (measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q)
      else 0) atTop (𝓝 (falconnRho c r)) := by
  have hr2 : r < 2 := by nlinarith
  have hcr0 : 0 < c * r := mul_pos (one_pos.trans hc) hr
  have hx_lim := crossPolytope_collision_exponent (E := E) hx hq hr hr2 hdist_x
  have hy_lim := crossPolytope_collision_exponent (E := E) hy hq hcr0 hcr hdist_y
  have h4cr : 0 < 4 / (c ^ 2 * r ^ 2) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]
    have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ hcr0.le (by positivity)).2 hcr
    nlinarith [mul_pow c r 2]
  have h4r : 0 < 4 / r ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (pow_pos hr 2)]; nlinarith
  have hden_ne : 1 / (4 / (c * r) ^ 2 - 1) ≠ 0 := by
    rw [mul_pow]; positivity
  have hquot := hx_lim.div hy_lim hden_ne
  have hlim_eq : (1 / (4 / r ^ 2 - 1)) / (1 / (4 / (c * r) ^ 2 - 1)) = falconnRho c r := by
    rw [mul_pow, falconnRho_eq_ratio]
    field_simp [h4r.ne', h4cr.ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with D hD1
  have hD : 0 < D := zero_lt_one.trans hD1
  have hlogD : Real.log (D : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hD1)).ne'
  simp only [Pi.div_apply, dite_eq_left hD]
  rw [lshExponent_eq_neg_log_div, div_div_div_cancel_right₀ hlogD]

end FalconnLemmaOne

/-! ### Case-2 Refutation of Falconn++ Conditional Bucket Filtering & Exponent Improvement -/

section CaseTwoRefutations

omit [BorelSpace E] in
/-- **Exact vacuity of Falconn++ bucket filtering for `√2 ≤ r` (all `D ≥ 1`)**:
when `√2 ≤ r`, the threshold `falconnThreshold r D = (1 - r ^ 2 / 2) * √(2 ln D) ≤ 0`, while every
point `y` in bucket `h_D(q)` satisfies `⟪y, h_D(q)⟫ = maxAbsInner hD r y ≥ 0`. Hence the filter
retains 100% of bucket members (`condSurvivalProb = 1`). -/
theorem falconnPlus_filter_vacuous_of_sqrt_two_le {D : ℕ} (hD : 0 < D) {r : ℝ}
    (hr : Real.sqrt 2 ≤ r) (y q : E) :
    falconnPlusSurvivalProb E hD r y q =
      measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q := by
  have ht_nonpos : falconnThreshold r D ≤ 0 := falconnThreshold_nonpos_of_sqrt_two_le hr D
  rw [falconnPlusSurvivalProb_eq_measureReal, measureCollisionProb]
  congr 1
  ext r_vec
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro hcoll
  rw [inner_eq_maxAbsInner_of_crossPolytopeHash_eq hD hcoll]
  exact ht_nonpos.trans (maxAbsInner_nonneg hD r_vec y)

/-- Corollary of `falconnPlus_filter_vacuous_of_sqrt_two_le`: for `√2 ≤ r`, `‖y‖ = ‖q‖ = 1`,
`‖y - q‖ < 2`, and EVERY `D > 0`, the conditional survival probability in bucket `h_D(q)` is
identically `1`. -/
theorem falconnPlus_condSurvival_eq_one_of_sqrt_two_le {D : ℕ} (hD : 0 < D) {r : ℝ}
    (hr : Real.sqrt 2 ≤ r) {y q : E} (hy : ‖y‖ = 1) (hq : ‖q‖ = 1) (hdist : ‖y - q‖ < 2) :
    condSurvivalProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
      (fun _ x v ↦ falconnThreshold r D ≤ ⟪x, v⟫) y q = 1 := by
  have hpos := (crossPolytope_collisionProb_pos hD hy hq hdist).2
  rw [condSurvivalProb_eq_div, ← falconnPlusSurvivalProb_eq_filtered,
    falconnPlus_filter_vacuous_of_sqrt_two_le hD hr y q, div_self hpos.ne']

/-- **General Case-2 refutation (Section 3.2 `thm:main` under `def:LSF`)**:
for EVERY `0 < r` and EVERY unit pair `y, q` with `‖y - q‖ < 2`, the conditional survival
probability `Pr[⟪y, h_D(q)⟫ ≥ t(r, D) | h_D(y) = h_D(q)]` converges to `1` as `D → ∞`. -/
theorem tendsto_falconnPlus_condSurvival_one {r : ℝ} (hr : 0 < r) {y q : E}
    (hy : ‖y‖ = 1) (hq : ‖q‖ = 1) (hdist : ‖y - q‖ < 2) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        condSurvivalProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
          (fun _ x v ↦ falconnThreshold r D ≤ ⟪x, v⟫) y q
      else 0) atTop (𝓝 1) := by
  by_cases hr2 : Real.sqrt 2 ≤ r
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    rw [dite_eq_left hD, falconnPlus_condSurvival_eq_one_of_sqrt_two_le hD hr2 hy hq hdist]
  · push Not at hr2
    set θ : ℝ := 1 - r ^ 2 / 2
    have hθ0 : 0 ≤ θ := by
      dsimp [θ]
      have hsq : r ^ 2 < 2 := by
        have := (sq_lt_sq₀ hr.le (Real.sqrt_nonneg 2)).2 hr2
        rwa [Real.sq_sqrt zero_le_two] at this
      linarith
    have hθ1 : θ < 1 := by dsimp [θ]; nlinarith
    -- Show `1 - condSurvivalProb ≤ Pr[maxAbsInner y ≤ t] / Pr[coll] → 0`.
    have hK : ∃ K : ℝ, ∀ᶠ D : ℕ in atTop, ∀ hD : 0 < D,
        (D : ℝ) ^ (-K) ≤
          measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q := by
      rcases eq_or_lt_of_le (norm_nonneg (y - q)) with hzero | hpos
      · have hyq : y = q := sub_eq_zero.1 (norm_eq_zero.1 hzero.symm)
        refine ⟨0, Eventually.of_forall fun D hD ↦ ?_⟩
        rw [hyq, measureCollisionProb_self, neg_zero, Real.rpow_zero]
      · refine ⟨1 / (4 / ‖y - q‖ ^ 2 - 1) + 1, ?_⟩
        filter_upwards
          [crossPolytope_collision_lower_bound (E := E) hy hq hpos hdist rfl zero_lt_one]
          with D hlo hD
        have h := (hlo hD).trans (crossPolytopeBucket_le_hash_collisionProb hD y q)
        simpa only [neg_add, sub_eq_add_neg] using h
    obtain ⟨K, hK_ev⟩ := hK
    have hsuper := eventually_measureReal_maxAbsInner_le_rpow_neg (E := E) hy hθ0 hθ1 (K + 1)
    have hdiff_zero : Tendsto (fun D : ℕ ↦ 1 - (if hD : 0 < D then
        condSurvivalProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
          (fun _ x v ↦ falconnThreshold r D ≤ ⟪x, v⟫) y q
      else 0)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_
        ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)
      · filter_upwards [eventually_gt_atTop 0] with D hD
        rw [dite_eq_left hD, sub_nonneg, condSurvivalProb_eq_div]
        have hpos := (crossPolytope_collisionProb_pos hD hy hq hdist).2
        rw [div_le_one hpos]
        exact filteredCollisionProb_le_measureCollisionProb _ _ _ _ _
      · filter_upwards [eventually_gt_atTop 1, hK_ev, hsuper] with D hD1 hlo hsup
        have hD : 0 < D := zero_lt_one.trans hD1
        have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
        rw [dite_eq_left hD]
        have hpos := (crossPolytope_collisionProb_pos hD hy hq hdist).2
        -- Collision event minus filtered event is contained in `{maxAbsInner y ≤ t}`.
        have hsub : {r_vec : Fin D → E |
            crossPolytopeHash hD r_vec y = crossPolytopeHash hD r_vec q} ⊆
            {r_vec | crossPolytopeHash hD r_vec y = crossPolytopeHash hD r_vec q ∧
              falconnThreshold r D ≤ ⟪y, crossPolytopeHash hD r_vec q⟫} ∪
            {r_vec | maxAbsInner hD r_vec y ≤ θ * Real.sqrt (2 * Real.log (D : ℝ))} := by
          intro r_vec hcoll
          by_cases ht : falconnThreshold r D ≤ ⟪y, crossPolytopeHash hD r_vec q⟫
          · exact Or.inl ⟨hcoll, ht⟩
          · refine Or.inr ?_
            push Not at ht
            rw [inner_eq_maxAbsInner_of_crossPolytopeHash_eq hD hcoll] at ht
            exact ht.le
        have hgap_le : measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q -
            falconnPlusSurvivalProb E hD r y q ≤
            (crossPolytopeMeasure E D).real
              {r_vec | maxAbsInner hD r_vec y ≤ θ * Real.sqrt (2 * Real.log (D : ℝ))} := by
          have h1 := (measureReal_mono (μ := crossPolytopeMeasure E D) hsub).trans
            (measureReal_union_le _ _)
          change measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q ≤
            falconnPlusSurvivalProb E hD r y q + _ at h1
          linarith
        have hcond_gap : 1 - condSurvivalProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
            (fun _ x v ↦ falconnThreshold r D ≤ ⟪x, v⟫) y q =
            (measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q -
              falconnPlusSurvivalProb E hD r y q) /
            measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q := by
          rw [condSurvivalProb_eq_div, ← falconnPlusSurvivalProb_eq_filtered, sub_div,
            div_self hpos.ne']
        rw [hcond_gap]
        calc (measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q -
                falconnPlusSurvivalProb E hD r y q) /
              measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q
            ≤ (D : ℝ) ^ (-(K + 1)) / (D : ℝ) ^ (-K) := by
              have hnum :
                  measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) y q -
                    falconnPlusSurvivalProb E hD r y q ≤ (D : ℝ) ^ (-(K + 1)) :=
                hgap_le.trans (hsup hD)
              exact div_le_div₀ (Real.rpow_pos_of_pos hDpos _).le hnum
                (Real.rpow_pos_of_pos hDpos _) (hlo hD)
          _ = (D : ℝ) ^ (-(1 : ℝ)) := by
              rw [← Real.rpow_sub hDpos]; congr 1; ring
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hdiff_zero
    rw [sub_zero] at h1
    refine h1.congr fun D ↦ ?_
    ring

/-- **Case-2 Refutation of Theorem 1 (`thm:main`) as a bucket LSF (`def:LSF`)**:
for every `0 < r`, `1 < c`, `c * r < 2`, and every pair of unit vectors `y, q` at distance
`c * r ≤ ‖y - q‖ < 2`, for all sufficiently large `D` we have
`falconnQ2 c r D < falconnQ1 < condSurvivalProb`, contradicting the far-point filtering inequality
`condSurvivalProb ≤ falconnQ2 c r D` of Theorem 1 / Definition 2. -/
theorem falconnPlus_refutes_lsf_far_bound {y q : E} {c r : ℝ} (hy : ‖y‖ = 1) (hq : ‖q‖ = 1)
    (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) (hdist_lt : ‖y - q‖ < 2) :
    ∀ᶠ D : ℕ in atTop, ∀ hD : 0 < D,
      falconnQ2 c r D < falconnQ1 ∧
        falconnQ1 < condSurvivalProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
          (fun _ x v ↦ falconnThreshold r D ≤ ⟪x, v⟫) y q := by
  have hq2 := eventually_falconnQ2_lt_falconnQ1 hr hc hcr
  have hcond := (tendsto_falconnPlus_condSurvival_one (E := E) hr hy hq hdist_lt).eventually
    (Ioi_mem_nhds (show falconnQ1 < 1 by rw [falconnQ1_eq_half]; norm_num))
  filter_upwards [eventually_gt_atTop 0, hq2, hcond] with D hD0 hlt1 hlt2 hD
  rw [dite_eq_left hD] at hlt2
  exact ⟨hlt1, hlt2⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Standing-hypothesis non-vacuity construction**: in any finite-dimensional real inner product
space `E` of dimension `≥ 2`, for any `0 < r`, `1 < c`, `c * r < 2`, there exist unit vectors
`q, x, y ∈ E` with `‖x - q‖ = r` and `‖y - q‖ = c * r`. -/
theorem exists_unit_vectors_at_distances (hdim : 2 ≤ Module.finrank ℝ E) {c r : ℝ}
    (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    ∃ q x y : E, ‖q‖ = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x - q‖ = r ∧ ‖y - q‖ = c * r := by
  let b := stdOrthonormalBasis ℝ E
  have hlt0 : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hdim
  have hlt1 : 1 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hdim
  let e₀ : E := b ⟨0, hlt0⟩
  let e₁ : E := b ⟨1, hlt1⟩
  have he₀ : ‖e₀‖ = 1 := b.orthonormal.1 ⟨0, hlt0⟩
  have he₁ : ‖e₁‖ = 1 := b.orthonormal.1 ⟨1, hlt1⟩
  have horth : ⟪e₀, e₁⟫ = 0 := b.orthonormal.2 (by intro h; simp [Fin.ext_iff] at h)
  have mkVec (s : ℝ) (hs0 : 0 < s) (hs2 : s < 2) :
      ∃ v : E, ‖v‖ = 1 ∧ ‖v - e₀‖ = s := by
    set α : ℝ := 1 - s ^ 2 / 2
    have h1α2 : 0 ≤ 1 - α ^ 2 := by
      have heq : 1 - α ^ 2 = s ^ 2 * (4 - s ^ 2) / 4 := by dsimp [α]; ring
      rw [heq]
      have : s ^ 2 < 4 := by nlinarith
      positivity
    set β : ℝ := Real.sqrt (1 - α ^ 2)
    refine ⟨α • e₀ + β • e₁, ?_, ?_⟩
    · have hsq : ‖α • e₀ + β • e₁‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀, he₁,
          mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, horth, mul_zero, mul_zero, mul_zero, add_zero]
        dsimp [β]
        rw [Real.sq_sqrt h1α2]
        ring
      nlinarith [norm_nonneg (α • e₀ + β • e₁)]
    · have hinner : ⟪α • e₀ + β • e₁, e₀⟫ = α := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one,
          real_inner_comm e₀ e₁, horth, mul_zero, add_zero]
      have hnorm_v : ‖α • e₀ + β • e₁‖ = 1 := by
        have hsq : ‖α • e₀ + β • e₁‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀,
            he₁, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, horth, mul_zero, mul_zero, mul_zero, add_zero]
          dsimp [β]; rw [Real.sq_sqrt h1α2]; ring
        nlinarith [norm_nonneg (α • e₀ + β • e₁)]
      have hsq : ‖α • e₀ + β • e₁ - e₀‖ ^ 2 = s ^ 2 := by
        rw [norm_sub_sq_eq_of_norm_eq_one hnorm_v he₀, hinner]
        dsimp [α]; ring
      nlinarith [norm_nonneg (α • e₀ + β • e₁ - e₀)]
  obtain ⟨x, hx, hxr⟩ := mkVec r hr (by nlinarith)
  obtain ⟨y, hy, hycr⟩ := mkVec (c * r) (mul_pos (one_pos.trans hc) hr) hcr
  exact ⟨e₀, x, y, he₀, hx, hy, hxr, hycr⟩

/-- **Case-2 Refutation of `IsLSF` on the unit sphere**: in any finite-dimensional real inner
product space `E` with `dim E ≥ 2` and any `0 < r`, `1 < c`, `c * r < 2`, for all sufficiently
large `D`, the Falconn++ threshold-`t` bucket filter is NOT an `(r, c * r, q₁, q₂)`-LSF mechanism
for cross-polytope LSH on the unit sphere `{u : E // ‖u‖ = 1}`. -/
theorem falconnPlus_refutes_isLSF_sphere (hdim : 2 ≤ Module.finrank ℝ E) {c r : ℝ}
    (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    ∀ᶠ D : ℕ in atTop, ∀ hD : 0 < D,
      ¬ IsLSF (crossPolytopeMeasure E D)
          (fun r_vec (u : {v : E // ‖v‖ = 1}) ↦ crossPolytopeHash hD r_vec u.1)
          (fun _ u v ↦ falconnThreshold r D ≤ ⟪u.1, v⟫) r c falconnQ1 (falconnQ2 c r D) := by
  obtain ⟨q, _, y, hq, _, hy, _, hycr⟩ := exists_unit_vectors_at_distances (E := E) hdim hr hc hcr
  filter_upwards [falconnPlus_refutes_lsf_far_bound (E := E) hy hq hr hc hcr (hycr.symm ▸ hcr)]
    with D href hD hlsf
  obtain ⟨hq2_lt, hq1_lt⟩ := href hD
  have hpos := (crossPolytope_collisionProb_pos hD hy hq (hycr.symm ▸ hcr)).2
  have hfar : c * r ≤ dist (⟨y, hy⟩ : {v : E // ‖v‖ = 1}) ⟨q, hq⟩ := by
    rw [Subtype.dist_eq, dist_eq_norm, hycr]
  have hle := hlsf.le_of_far ⟨y, hy⟩ ⟨q, hq⟩ hfar hpos
  rw [condSurvivalProb_subtype_eq (P := fun v : E ↦ ‖v‖ = 1) (crossPolytopeMeasure E D)
    (crossPolytopeHash hD) (fun _ x v ↦ falconnThreshold r D ≤ ⟪x, v⟫) ⟨y, hy⟩ ⟨q, hq⟩] at hle
  linarith

/-- **True Falconn++ joint survival exponent**: for any `0 < r_thresh` and unit `x, q` at distance
`s = ‖x - q‖ ∈ (0, 2)`, the joint probability `Pr[h_D(x) = h_D(q) ∧ ⟪x, h_D(q)⟫ ≥ t(r_thresh, D)]`
has the EXACT same asymptotic exponent `1 / (4 / s ^ 2 - 1)` as unfiltered cross-polytope LSH. -/
theorem falconnPlus_survival_exponent {x q : E} {r_thresh s : ℝ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hr : 0 < r_thresh) (hs0 : 0 < s) (hs2 : s < 2) (hdist : ‖x - q‖ = s) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        -Real.log (falconnPlusSurvivalProb E hD r_thresh x q) / Real.log (D : ℝ)
      else 0) atTop (𝓝 (1 / (4 / s ^ 2 - 1))) := by
  have hcoll := crossPolytope_collision_exponent (E := E) hx hq hs0 hs2 hdist
  have hcond := tendsto_falconnPlus_condSurvival_one (E := E) hr hx hq (hdist.symm ▸ hs2)
  have hlog_cond : Tendsto (fun D : ℕ ↦ if hD : 0 < D then
      -Real.log (condSurvivalProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
        (fun _ u v ↦ falconnThreshold r_thresh D ≤ ⟪u, v⟫) x q) / Real.log (D : ℝ)
    else 0) atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun D : ℕ ↦
        -Real.log (if hD : 0 < D then
          condSurvivalProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
            (fun _ u v ↦ falconnThreshold r_thresh D ≤ ⟪u, v⟫) x q
        else 0)) atTop (𝓝 (-Real.log 1)) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hcond).neg
    rw [Real.log_one, neg_zero] at hlog1
    have hlog_top : Tendsto (fun D : ℕ ↦ Real.log (D : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv := hlog1.div_atTop hlog_top
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    rw [dite_eq_left hD, dite_eq_left hD]
  have hsum := hlog_cond.add hcoll
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1,
    hcond.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with D hD1 hcond_pos
  have hD : 0 < D := zero_lt_one.trans hD1
  rw [dite_eq_left hD] at hcond_pos
  rw [dite_eq_left hD, dite_eq_left hD, dite_eq_left hD]
  have hcoll_pos := (crossPolytope_collisionProb_pos hD hx hq (hdist.symm ▸ hs2)).2
  have hprod : falconnPlusSurvivalProb E hD r_thresh x q =
      condSurvivalProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
        (fun _ u v ↦ falconnThreshold r_thresh D ≤ ⟪u, v⟫) x q *
      measureCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD) x q :=
    filteredCollisionProb_eq_cond_mul hcoll_pos
  rw [hprod, Real.log_mul (lt_trans (by norm_num) hcond_pos).ne' hcoll_pos.ne']
  ring

/-- **Case-2 Refutation of Section 3.3 claimed Falconn++ exponent `ρ' < ρ`**:
the true asymptotic LSH exponent of Falconn++ (combining cross-polytope LSH with threshold-`t`
bucket filtering on the same `D` Gaussian vectors) converges to `falconnRho c r` (matching
unfiltered Falconn), NOT `falconnPlusRho c r`. -/
theorem falconnPlus_true_rho_eq_falconnRho {x y q : E} {c r : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hq : ‖q‖ = 1) (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) (hdist_x : ‖x - q‖ = r)
    (hdist_y : ‖y - q‖ = c * r) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        lshExponent (falconnPlusSurvivalProb E hD r x q) (falconnPlusSurvivalProb E hD r y q)
      else 0) atTop (𝓝 (falconnRho c r)) := by
  have hr2 : r < 2 := by nlinarith
  have hcr0 : 0 < c * r := mul_pos (one_pos.trans hc) hr
  have hx_lim := falconnPlus_survival_exponent (E := E) hx hq hr hr hr2 hdist_x
  have hy_lim := falconnPlus_survival_exponent (E := E) hy hq hr hcr0 hcr hdist_y
  have h4cr : 0 < 4 / (c ^ 2 * r ^ 2) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]
    have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ hcr0.le (by positivity)).2 hcr
    nlinarith [mul_pow c r 2]
  have h4r : 0 < 4 / r ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (pow_pos hr 2)]; nlinarith
  have hden_ne : 1 / (4 / (c * r) ^ 2 - 1) ≠ 0 := by rw [mul_pow]; positivity
  have hquot := hx_lim.div hy_lim hden_ne
  have hlim_eq : (1 / (4 / r ^ 2 - 1)) / (1 / (4 / (c * r) ^ 2 - 1)) = falconnRho c r := by
    rw [mul_pow, falconnRho_eq_ratio]; field_simp [h4r.ne', h4cr.ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with D hD1
  have hD : 0 < D := zero_lt_one.trans hD1
  have hlogD : Real.log (D : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hD1)).ne'
  simp only [Pi.div_apply, dite_eq_left hD]
  rw [lshExponent_eq_neg_log_div, div_div_div_cancel_right₀ hlogD]

/-- **Strict refutation of the Section 3.3 exponent improvement claim**: for all sufficiently large
`D`, the actual Falconn++ LSH exponent strictly exceeds the paper's claimed exponent
`falconnPlusRho c r` (and remains bounded away from it by a positive constant). -/
theorem falconnPlus_refutes_exponent_improvement {x y q : E} {c r : ℝ} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hq : ‖q‖ = 1) (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2)
    (hdist_x : ‖x - q‖ = r) (hdist_y : ‖y - q‖ = c * r) :
    ∀ᶠ D : ℕ in atTop, ∀ hD : 0 < D,
      falconnPlusRho c r <
        lshExponent (falconnPlusSurvivalProb E hD r x q) (falconnPlusSurvivalProb E hD r y q) := by
  have hlt := falconnPlusRho_lt_falconnRho hr hc hcr
  have hlim := falconnPlus_true_rho_eq_falconnRho (E := E) hx hy hq hr hc hcr hdist_x hdist_y
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (Ioi_mem_nhds hlt)] with D hD0 hgt hD
  rwa [dite_eq_left hD] at hgt

/-- **Negated-limit refutation of the Section 3.3 claimed exponent `falconnPlusRho c r`**:
the actual Falconn++ LSH exponent does not converge to `falconnPlusRho c r`. -/
theorem falconnPlus_not_tendsto_falconnPlusRho {x y q : E} {c r : ℝ} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hq : ‖q‖ = 1) (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2)
    (hdist_x : ‖x - q‖ = r) (hdist_y : ‖y - q‖ = c * r) :
    ¬ Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        lshExponent (falconnPlusSurvivalProb E hD r x q) (falconnPlusSurvivalProb E hD r y q)
      else 0) atTop (𝓝 (falconnPlusRho c r)) := by
  intro hbad
  have htrue := falconnPlus_true_rho_eq_falconnRho (E := E) hx hy hq hr hc hcr hdist_x hdist_y
  have heq : falconnPlusRho c r = falconnRho c r := tendsto_nhds_unique hbad htrue
  exact (falconnPlusRho_lt_falconnRho hr hc hcr).ne heq

end CaseTwoRefutations

/-! ### Standing-Hypothesis Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for the
sub-orthogonal regime `r = 1 < √2`, `c = √2`, `c * r = √2 < 2`, jointly satisfying all standing
hypotheses of Lemma 1, Lemma 2, Theorem 1 (Gaussian model), and the Case-2 refutations. -/
theorem nonvacuity_witness_sub_sqrt_two :
    ∃ (q x y : EuclideanSpace ℝ (Fin 2)),
      ‖q‖ = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x - q‖ = 1 ∧ ‖y - q‖ = Real.sqrt 2 * 1 ∧
        (0 : ℝ) < 1 ∧ 1 < Real.sqrt 2 ∧ Real.sqrt 2 * 1 < 2 := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp
  have hc : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hcr : Real.sqrt 2 * 1 < 2 := by
    rw [mul_one, Real.sqrt_lt' zero_lt_two]; norm_num
  obtain ⟨q, x, y, hq, hx, hy, hxr, hycr⟩ :=
    exists_unit_vectors_at_distances hdim zero_lt_one hc hcr
  exact ⟨q, x, y, hq, hx, hy, hxr, hycr, zero_lt_one, hc, hcr⟩

/-- Concrete intended-domain non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for the
exact-vacuity regime `r = √2`, `c = 5 / 4`, `c * r = 5 * √2 / 4 < 2` (where
`falconnPlus_condSurvival_eq_one_of_sqrt_two_le` holds for every `D ≥ 1`). -/
theorem nonvacuity_witness_ge_sqrt_two :
    ∃ (q x y : EuclideanSpace ℝ (Fin 2)),
      ‖q‖ = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x - q‖ = Real.sqrt 2 ∧
        ‖y - q‖ = (5 / 4 : ℝ) * Real.sqrt 2 ∧
        Real.sqrt 2 ≤ Real.sqrt 2 ∧ (1 : ℝ) < 5 / 4 ∧ (5 / 4 : ℝ) * Real.sqrt 2 < 2 := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hc : (1 : ℝ) < 5 / 4 := by norm_num
  have hcr : (5 / 4 : ℝ) * Real.sqrt 2 < 2 := by
    have hsq : ((5 / 4 : ℝ) * Real.sqrt 2) ^ 2 < 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 5 / 4) hr]
  obtain ⟨q, x, y, hq, hx, hy, hxr, hycr⟩ :=
    exists_unit_vectors_at_distances hdim hr hc hcr
  exact ⟨q, x, y, hq, hx, hy, hxr, hycr, le_rfl, hc, hcr⟩

end NonVacuityWitnesses

end Papers.arxiv_2206_01382

end
