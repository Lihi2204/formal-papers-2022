module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.GeodesicStar
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.VertexExtremalLength
public import Papers.arxiv_2208_04304.DiscreteDirichlet

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Annulus Vertex Extremal Length, Parabolicity, and the Discrete Liouville Theorem

Formalizes, in Lean with standard axioms, Euclidean annulus vertex extremal length lower bounds,
vertex-extremal-length parabolicity (`IsVELParabolic`) of uniformly nondegenerate planar geodesic
triangulations, the cotangent conductance network, and the discrete Liouville theorem for Song Dai,
*A Remark on the Rigidity of Delaunay Triangulated Plane*
(`Delaunay.tex`, `arXiv:2208.04304v1`).

## Main declarations

- Annulus VEL lower bounds and parabolicity (`namespace Papers.«arxiv-2208.04304»`):
  `exists_vel_annulus_lower_bound`, `exists_vel_annulus_const_of_two_mul_le`,
  `isVELParabolic_of_geodesicHomeomorphism`.
- Cotangent conductance network and Laplacian bridges: `cotanConductance`,
  `cotanConductance_eq_zero_of_not_adj`, `conductanceSupportGraph_cotanConductance_le`,
  `cotanWeight_nonneg_of_isDelaunay`, `cotanConductance_coe_eq_cotanWeight_of_isDelaunay`,
  `discreteLaplacian_cotanConductance_eq_weightedLaplacian`,
  `discreteLaplacian_cotanConductance_eq_finsum_adj`, `isDiscreteHarmonic_cotanConductance_iff`,
  `isLocallyFiniteConductance_cotanConductance`,
  `conductanceSupportGraph_cotanConductance_eq_oneSkeleton`.
- Discrete Liouville theorems: `discrete_liouville_of_bounded_conductance`,
  `discrete_liouville_of_bounded_weights`,
  `hasLiouvilleProperty_cotanConductance_of_uniformlyDelaunay`,
  `discrete_liouville_of_uniformlyDelaunay`.

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 1, line 95: nonnegativity and uniform positivity of cotangent weights
  (`cotanWeight_nonneg_of_isDelaunay`, `conductanceSupportGraph_cotanConductance_eq_oneSkeleton`).
- Section 4, lines 235--240: VEL-parabolicity and discrete Liouville prerequisite for
  `\label{bounded to rigid}` (`exists_vel_annulus_lower_bound`,
  `isVELParabolic_of_geodesicHomeomorphism`, `discrete_liouville_of_bounded_conductance`,
  `discrete_liouville_of_bounded_weights`, `discrete_liouville_of_uniformlyDelaunay`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex MeasureTheory
open ProbabilityTheory TauCeti.Green
open scoped Real ENNReal NNReal

/-! ### 1. Annulus Area, Corner Subtriangles, and Spoke-Length Comparability -/

section PlanarGeometryHelpers

private lemma volume_annulus_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ≤ ENNReal.ofReal (2 * Real.pi * b * (b - a)) := by
  have heq : {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} = Metric.closedBall (0 : ℂ) b \ Metric.ball (0 : ℂ) a :=
    by ext z; simp [dist_zero_right, and_comm]
  have htop : volume (Metric.ball (0 : ℂ) a) ≠ ⊤ := by
    rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (by finiteness) ENNReal.coe_ne_top
  rw [heq, measure_sdiff (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hab)) measurableSet_ball.nullMeasurableSet htop,
    Complex.volume_closedBall, Complex.volume_ball,
    show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi by simp [← NNReal.coe_real_pi],
    ← ENNReal.ofReal_pow (ha.trans hab), ← ENNReal.ofReal_pow ha,
    ← ENNReal.ofReal_mul (sq_nonneg b), ← ENNReal.ofReal_mul (sq_nonneg a),
    ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg a) Real.pi_pos.le)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) Real.pi_pos.le])

private lemma mem_annulus_of_closedBall {w z : ℂ} {s a b : ℝ} (hz : z ∈ Metric.closedBall w s)
    (ha : a + s ≤ ‖w‖) (hb : ‖w‖ + s ≤ b) : max 0 a ≤ ‖z‖ ∧ ‖z‖ ≤ b := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz; have h1 := norm_sub_norm_le w z
  rw [norm_sub_rev] at h1
  exact ⟨max_le (norm_nonneg z) (by linarith), by linarith [norm_sub_norm_le z w]⟩

private lemma volume_interior_convexHull_eq (a b c : ℂ) :
    volume (interior (convexHull ℝ ({a, b, c} : Set ℂ))) =
      volume (convexHull ℝ ({a, b, c} : Set ℂ)) := by
  set K := convexHull ℝ ({a, b, c} : Set ℂ)
  have hadd := measure_sdiff_add_inter (μ := volume) (t := interior K) (s := K)
    isOpen_interior.measurableSet
  rw [Set.inter_eq_right.mpr interior_subset, show K \ interior K = frontier K by
    rw [frontier, (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed.closure_eq],
    Convex.addHaar_frontier volume (convex_convexHull ℝ _), zero_add] at hadd; exact hadd

private lemma sin_triAngle_ge_of_nondegenerate {V : Type*} {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsPLMetric T l) {ε₀ : ℝ}
    (hnd : IsUniformlyNondegenerate T l ε₀) {i j k : V} (htri : IsTriangle T i j k) :
    Real.sin ε₀ ≤ Real.sin (triAngle l i j k) := by
  have hθ := hnd.2 _ _ _ htri; have hθ_le : triAngle l i j k ≤ Real.pi - ε₀ := by
    linarith [triAngle_sum_eq_pi hl htri, hnd.1, hnd.2 _ _ _ htri.rot, hnd.2 _ _ _ htri.rot']
  exact (le_or_gt (triAngle l i j k) (Real.pi / 2)).elim
    (fun h ↦ Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hnd.1, Real.pi_pos]) h hθ)
    fun h ↦ Real.sin_pi_sub (triAngle l i j k) ▸ Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hnd.1, Real.pi_pos]) (by linarith) (by linarith)

private lemma exists_corner_subtriangle {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {i j k : V} (htri : IsTriangle T i j k) {s : ℝ} (hs0 : 0 < s)
    (hsj : s ≤ inducedMetric T φ i j) (hsk : s ≤ inducedMetric T φ i k) :
    ∃ U : Set ℂ, MeasurableSet U ∧ U ⊆ interior (convexHull ℝ ({φ (T.vertex i),
      φ (T.vertex j), φ (T.vertex k)} : Set ℂ)) ∧ U ⊆ Metric.closedBall (φ (T.vertex i)) s ∧
      volume U = ENNReal.ofReal ((1 / 2 : ℝ) * s ^ 2 *
        Real.sin (triAngle (inducedMetric T φ) i j k)) := by
  set A := φ (T.vertex i); set B := φ (T.vertex j); set C := φ (T.vertex k)
  have hij := hφ.inducedMetric_pos_of_adj htri.adj_12
  have hik := hφ.inducedMetric_pos_of_adj htri.adj_13
  set α := s / inducedMetric T φ i j; set β := s / inducedMetric T φ i k
  have hα0 : 0 ≤ α := (div_pos hs0 hij).le; have hβ0 : 0 ≤ β := (div_pos hs0 hik).le
  set P := A + α • (B - A); set Q := A + β • (C - A)
  have hseg (X : ℂ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : A + t • (X - A) ∈ segment ℝ A X :=
    segment_eq_image ℝ A X ▸ ⟨t, ⟨ht0, ht1⟩, by simp [Complex.real_smul]; ring⟩
  have hball (v : V) (hv : 0 < inducedMetric T φ i v) :
      A + (s / inducedMetric T φ i v) • (φ (T.vertex v) - A) ∈ Metric.closedBall A s := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_pos hs0 hv).le,
      show ‖φ (T.vertex v) - A‖ = inducedMetric T φ i v by rw [inducedMetric_apply, norm_sub_rev]]
    exact le_of_eq (div_mul_cancel₀ s hv.ne')
  refine ⟨interior (convexHull ℝ ({A, P, Q} : Set ℂ)), isOpen_interior.measurableSet,
    interior_mono (convexHull_min ?_ (convex_convexHull ℝ _)),
    interior_subset.trans (convexHull_min ?_ (convex_closedBall A s)), ?_⟩
  · rintro z (rfl | rfl | rfl)
    exacts [subset_convexHull ℝ _ (by simp),
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (hseg B hα0 ((div_le_one hij).mpr hsj)),
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (hseg C hβ0 ((div_le_one hik).mpr hsk))]
  · rintro z (rfl | rfl | rfl); exacts [by simpa using hs0.le, hball j hij, hball k hik]
  · obtain ⟨σ, hσ, hσ_eq⟩ := htri.2.2.2
    have hscale : triangleDet A P Q = α * β * triangleDet A B C := by
      simp only [P, Q, triangleDet_def, add_sub_cancel_left, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]; ring
    rw [volume_interior_convexHull_eq, volume_convexHull_triangle, hscale, abs_mul,
      abs_of_nonneg (mul_nonneg hα0 hβ0), ENNReal.ofReal_mul (mul_nonneg hα0 hβ0), mul_assoc,
      ← volume_convexHull_triangle A B C, ← hφ.image_closedSimplex_eq_convexHull
        Complex.finrank_real_complex htri hσ hσ_eq, hφ.volume_image_closedSimplex htri hσ hσ_eq,
      ← ENNReal.ofReal_mul (mul_nonneg hα0 hβ0)]
    congr 1; rw [triArea_def]; dsimp only [α, β]; have h1 := hij.ne'; have h2 := hik.ne'; field_simp

private lemma image_vertex_triple_eq {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} {σ : Finset V} {a b c : V} (heq : (σ : Set V) = {a, b, c}) :
    φ '' (T.vertex '' (σ : Set V)) = {φ (T.vertex a), φ (T.vertex b), φ (T.vertex c)} := by
  simp only [heq, Set.image_insert_eq, Set.image_singleton]

private lemma sum_measure_triangle_le {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) (F : Finset V)
    (σfn : V → Finset V) (U : V → Set ℂ) (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (htri : ∀ i ∈ F, ∃ j k : V, IsTriangle T i j k ∧ σfn i ∈ T ∧ (σfn i : Set V) = {i, j, k} ∧
      U i ⊆ interior (convexHull ℝ (φ '' (T.vertex '' (σfn i : Set V)))) ∩ Ω) :
    ∑ i ∈ F, volume (U i) ≤ 3 * volume Ω := by
  classical
  let S : Finset (Finset V) := F.image σfn
  let triΩ (σ : Finset V) := interior (convexHull ℝ (φ '' (T.vertex '' (σ : Set V)))) ∩ Ω
  have hS_disj : (S : Set (Finset V)).PairwiseDisjoint triΩ := fun σ₁ hσ₁ σ₂ hσ₂ hne ↦ by
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hσ₁
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hσ₂
    obtain ⟨_, _, h1, hs₁, heq₁, _⟩ := htri i₁ hi₁; obtain ⟨_, _, h2, hs₂, heq₂, _⟩ := htri i₂ hi₂
    change Disjoint (triΩ (σfn i₁)) (triΩ (σfn i₂)); dsimp [triΩ]
    rw [image_vertex_triple_eq heq₁, image_vertex_triple_eq heq₂]
    exact ((hφ.disjoint_interior_convexHull_of_ne Complex.finrank_real_complex hne h1 h2 hs₁ hs₂
      heq₁ heq₂).mono_left Set.inter_subset_left).mono_right Set.inter_subset_left
  calc ∑ i ∈ F, volume (U i)
      ≤ ∑ i ∈ F, volume (triΩ (σfn i)) :=
        Finset.sum_le_sum fun i hi ↦ measure_mono (htri i hi).choose_spec.choose_spec.2.2.2
    _ = ∑ σ ∈ S, ∑ _i ∈ F with σfn _i = σ, volume (triΩ σ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem σfn hi)]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
          fun _ hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ σ ∈ S, 3 * volume (triΩ σ) := Finset.sum_le_sum fun σ hσS ↦ by
        rw [Finset.sum_const, nsmul_eq_mul]; obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hσS
        obtain ⟨_, _, htri₀, _, hσ₀_eq, _⟩ := htri i₀ hi₀
        have hcard_le : (F.filter fun i ↦ σfn i = σfn i₀).card ≤ (σfn i₀).card :=
          Finset.card_le_card fun i hi ↦ by
            obtain ⟨hiF, heq⟩ := Finset.mem_filter.mp hi; rw [← heq]
            exact Finset.mem_coe.mp ((htri i hiF).choose_spec.choose_spec.2.2.1 ▸ (by simp))
        have hσcard : (σfn i₀).card = 3 := by
          rw [← Set.ncard_coe_finset, hσ₀_eq, Set.ncard_insert_of_notMem
            (by simp [htri₀.1, htri₀.2.2.1.symm]), Set.ncard_pair htri₀.2.1]
        gcongr; exact_mod_cast hcard_le.trans hσcard.le
    _ = 3 * ∑ σ ∈ S, volume (triΩ σ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * volume Ω := by
        gcongr; rw [← measure_biUnion_finset hS_disj fun _ _ ↦
          isOpen_interior.measurableSet.inter hΩ]
        exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)

private lemma card_corner_subtriangles_div_le {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {ε₀ : ℝ}
    (hsin_pos : 0 < Real.sin ε₀) (hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ) ε₀)
    (F : Finset V) (j₀ k₀ : V → V) (htri₀ : ∀ i ∈ F, IsTriangle T i (j₀ i) (k₀ i)) {s : ℝ}
    (hs_pos : 0 < s) (hlen : ∀ i ∈ F, s ≤ inducedMetric T φ i (j₀ i) ∧
      s ≤ inducedMetric T φ i (k₀ i)) {Ω : Set ℂ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_sub : ∀ i ∈ F, Metric.closedBall (φ (T.vertex i)) s ⊆ Ω)
    {V_Ω : ℝ} (hΩ_vol : volume Ω ≤ ENNReal.ofReal V_Ω) :
    (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (6 * V_Ω / (s ^ 2 * Real.sin ε₀)) := by
  classical
  have hcor := fun i hi ↦
    exists_corner_subtriangle hφ (htri₀ i hi) hs_pos (hlen i hi).1 (hlen i hi).2
  have hsum_U := sum_measure_triangle_le hφ F
    (fun i ↦ if hi : i ∈ F then (htri₀ i hi).2.2.2.choose else ∅)
    (fun i ↦ if hi : i ∈ F then (hcor i hi).choose else ∅) Ω hΩ_meas fun i hi ↦ by
      have hσ := (htri₀ i hi).2.2.2.choose_spec; have hcs := (hcor i hi).choose_spec
      refine ⟨j₀ i, k₀ i, htri₀ i hi, ?_, ?_, Set.subset_inter ?_ ?_⟩ <;>
        simp only [hi, ↓reduceDIte, image_vertex_triple_eq hσ.2]
      exacts [hσ.1, hσ.2, hcs.2.1, hcs.2.2.1.trans (hΩ_sub i hi)]
  let a₀ : ℝ := (1 / 2 : ℝ) * s ^ 2 * Real.sin ε₀; have ha₀ : 0 < a₀ := by positivity
  have hmul : (F.card : ℝ≥0∞) * ENNReal.ofReal a₀ ≤ ENNReal.ofReal (3 * V_Ω) := calc
    (F.card : ℝ≥0∞) * ENNReal.ofReal a₀ = ∑ _i ∈ F, ENNReal.ofReal a₀ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ F, volume (if hi : i ∈ F then (hcor i hi).choose else ∅) := Finset.sum_le_sum
        fun i hi ↦ by
          simp only [hi, ↓reduceDIte, (hcor i hi).choose_spec.2.2.2]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (sin_triAngle_ge_of_nondegenerate hφ.isPLMetric_inducedMetric hnd₀ (htri₀ i hi))
            (by positivity))
    _ ≤ 3 * ENNReal.ofReal V_Ω := hsum_U.trans (by gcongr)
    _ = ENNReal.ofReal (3 * V_Ω) := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha₀).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos ha₀] at hmul
  exact hmul.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp [a₀]; ring)))

private lemma spoke_len_comparability_of_nondegenerate {V : Type*}
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ}
    (hsurf : IsLocallyFiniteSurface T) (hφ : IsGeodesicHomeomorphism T φ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ Real.pi / 3)
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε₀) (i : V) :
    ∃ (dM : ℝ) (j₀ k₀ : V), 0 < dM ∧ IsTriangle T i j₀ k₀ ∧
      (∀ j : V, T.oneSkeleton.Adj i j → inducedMetric T φ i j ≤ dM ∧
        Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀) * dM ≤ inducedMetric T φ i j) ∧
      φ '' closedStar T i ⊆ Metric.closedBall (φ (T.vertex i)) dM := by
  classical
  have hlink := hφ.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex hsurf i
  obtain ⟨m, hm, c, hc_inj, hverts, _, hspoke, htri⟩ := exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let l := inducedMetric T φ; have hl := hφ.isGeodesicEmbedding.isPLMetric_inducedMetric
  have hm_le : m ≤ Nat.floor (2 * Real.pi / ε₀) := Nat.le_floor <|
    (show (T.vertexLink i).vertices.ncard = m by
      rw [hverts, Set.ncard_range_of_injective hc_inj, Nat.card_fin]) ▸
    hφ.card_neighbors_le_two_pi_div Complex.finrank_real_complex hsurf hnd i
  have hsin_pos : 0 < Real.sin ε₀ := Real.sin_pos_of_pos_of_lt_pi hε₀
    (lt_of_le_of_lt hε₀_le (by linarith [Real.pi_pos]))
  have hwalk_pow : ∀ (d : ℕ) (r : Fin m),
      Real.sin ε₀ ^ d * l i (c r) ≤ l i (c ((cycNext hm0)^[d] r)) := fun d ↦ by
    induction d with
    | zero => intro r; simp
    | succ d ih =>
      intro r; rw [pow_succ', mul_assoc, Function.iterate_succ_apply']
      have ht := (htri ((cycNext hm0)^[d] r)).swap_23
      exact (mul_le_mul_of_nonneg_left (ih r) hsin_pos.le).trans
        ((le_div_iff₀ (hl.pos_of_adj (hspoke _))).mp (sin_le_div_and_div_le_inv_sin_of_angles_ge
          hl ht hε₀ (hnd.2 _ _ _ ht) (hnd.2 _ _ _ ht.rot) (hnd.2 _ _ _ ht.rot')).1)
  have hval : ∀ k (x : Fin m), ((cycNext hm0)^[k] x).val = (x.val + k) % m := fun k ↦ by
    induction k with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', cycNext_val, ih x, Nat.mod_add_mod, add_assoc]
  obtain ⟨r_max, _, hr_max⟩ := Finset.exists_max_image Finset.univ (fun r ↦ l i (c r))
    Finset.univ_nonempty
  set dM := l i (c r_max); have hdM_pos : 0 < dM := hl.pos_of_adj (hspoke r_max)
  have hadj_bd (j : V) (hij : T.oneSkeleton.Adj i j) :
      l i j ≤ dM ∧ Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀) * dM ≤ l i j := by
    obtain ⟨s, rfl⟩ := hverts ▸ (T.mem_vertices_vertexLink_iff.mpr hij)
    let d := (s.val + m - r_max.val) % m; have hw := hwalk_pow d r_max
    rw [show (cycNext hm0)^[d] r_max = s from Fin.ext (by
      rw [hval d r_max, Nat.add_mod_mod, show r_max.val + (s.val + m - r_max.val) = s.val + m by
        omega, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt])] at hw
    exact ⟨hr_max s (Finset.mem_univ s), (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
      hsin_pos.le (Real.sin_le_one ε₀) (Nat.lt_of_lt_of_le (Nat.mod_lt _ hm0) hm_le).le)
      hdM_pos.le).trans hw⟩
  refine ⟨dM, c ⟨0, hm0⟩, c (cycNext hm0 ⟨0, hm0⟩), hdM_pos, htri ⟨0, hm0⟩, hadj_bd, ?_⟩
  rintro y ⟨x, hx, rfl⟩; obtain ⟨σ, hσ, hiσ, hxσ⟩ := mem_closedStar_iff.mp hx
  obtain ⟨τ, hτ_mem, hσ_sub, hτ_card⟩ := hsurf.1.exists_coface hσ; have hiτ : i ∈ τ := hσ_sub hiσ
  obtain ⟨j, k, hjk, herase⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hiτ, hτ_card])
  have hτ_set : (τ : Set V) = {i, j, k} := by rw [← Finset.insert_erase hiτ, herase]; simp
  have htri_τ : IsTriangle T i j k := ⟨fun h ↦ Finset.notMem_erase i τ (herase ▸ h ▸ by simp), hjk,
      fun h ↦ Finset.notMem_erase i τ (herase ▸ h ▸ by simp), τ, hτ_mem, hτ_set⟩
  have hxτ : φ x ∈ convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set ℂ) := by
    rw [← hφ.isGeodesicEmbedding.image_closedSimplex_eq_convexHull Complex.finrank_real_complex
      htri_τ hτ_mem hτ_set]; exact ⟨x, closedSimplex_mono hσ_sub hxσ, rfl⟩
  refine convexHull_min (fun z hz ↦ ?_) (convex_closedBall (φ (T.vertex i)) dM) hxτ
  rcases hz with rfl | rfl | rfl
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hdM_pos.le
  · simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, ← inducedMetric_apply] using
      (hadj_bd j htri_τ.adj_12).1
  · simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, ← inducedMetric_apply] using
      (hadj_bd k htri_τ.adj_13).1
end PlanarGeometryHelpers

/-! ### 2. Annulus Vertex Extremal Length Lower Bounds -/
section AnnulusExtremalLength

private lemma walk_support_sum_annulus_aux {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} {r₁ r₂ Δ : ℝ} (hΔ : 0 < Δ) (hΔ_eq : Δ = r₂ - r₁)
    (dM : V → ℝ) (hdM_pos : ∀ i, 0 < dM i)
    (hdM : ∀ i j, T.oneSkeleton.Adj i j → inducedMetric T φ i j ≤ dM i)
    (A : Set V) (hA_def : A = {i : V | (r₁ ≤ ‖φ (T.vertex i)‖ ∧ ‖φ (T.vertex i)‖ < r₂) ∨
      (‖φ (T.vertex i)‖ < r₁ ∧ ∃ j, T.oneSkeleton.Adj i j ∧ r₁ ≤ ‖φ (T.vertex j)‖)})
    (η : V → ℝ≥0∞) (hη_A : ∀ i ∈ A, η i = ENNReal.ofReal (min 1 (dM i / Δ))) :
    ∀ {b v : V} (q : T.oneSkeleton.Walk b v), r₂ ≤ ‖φ (T.vertex v)‖ →
      ENNReal.ofReal ((r₂ - max r₁ ‖φ (T.vertex b)‖) / Δ) ≤ (q.support.map η).sum := by
  intro b v q; induction q with
  | nil =>
    intro hv; rw [ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hv.trans (le_max_right r₁ _))) hΔ.le)]; exact bot_le
  | @cons b c _ hbc q' ih =>
    intro hv; have ihv := ih hv
    simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons]
    by_cases hbr₂ : r₂ ≤ ‖φ (T.vertex b)‖
    · rw [ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hbr₂.trans (le_max_right r₁ _))) hΔ.le)]; exact bot_le
    push Not at hbr₂; by_cases hskip : ‖φ (T.vertex b)‖ < r₁ ∧ ‖φ (T.vertex c)‖ < r₁
    · rw [max_eq_left hskip.1.le]; rw [max_eq_left hskip.2.le] at ihv; exact ihv.trans le_add_self
    have hbA : b ∈ A := hA_def ▸ (lt_or_ge ‖φ (T.vertex b)‖ r₁).elim
      (fun h ↦ Or.inr ⟨h, c, hbc, not_lt.mp fun hc ↦ hskip ⟨h, hc⟩⟩) (fun h ↦ Or.inl ⟨h, hbr₂⟩)
    rw [hη_A b hbA]; by_cases hbig : Δ ≤ dM b
    · rw [min_eq_left ((one_le_div hΔ).mpr hbig), ENNReal.ofReal_one]
      exact (ENNReal.ofReal_le_ofReal ((div_le_one hΔ).mpr
        (by rw [hΔ_eq]; linarith [le_max_left r₁ ‖φ (T.vertex b)‖]))).trans
        (by rw [ENNReal.ofReal_one]; exact le_self_add)
    · push Not at hbig; rw [min_eq_right ((div_le_one hΔ).mpr hbig.le)]
      have htri_bc : ‖φ (T.vertex c)‖ - ‖φ (T.vertex b)‖ ≤ dM b :=
        (by rw [inducedMetric_apply, norm_sub_rev]; exact norm_sub_norm_le _ _ :
          ‖φ (T.vertex c)‖ - ‖φ (T.vertex b)‖ ≤ inducedMetric T φ b c).trans (hdM b c hbc)
      have hdiff_le : max r₁ ‖φ (T.vertex c)‖ - max r₁ ‖φ (T.vertex b)‖ ≤ dM b :=
        sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left r₁ ‖φ (T.vertex b)‖, hdM_pos b])
          (by linarith [le_max_right r₁ ‖φ (T.vertex b)‖]))
      exact (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))).trans (ENNReal.ofReal_add_le.trans
        (add_le_add (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hdiff_le hΔ.le)) ihv))

private lemma annulus_energy_small_le {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {ε₀ r₁ r₂ : ℝ} (hΔ : 0 < r₂ - r₁)
    (hsin_pos : 0 < Real.sin ε₀) (hc₁_pos : 0 < Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀))
    (hε₀ : 0 < ε₀) (hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ) ε₀) {dM : V → ℝ}
    (hdM_pos : ∀ i, 0 < dM i) {j₀ k₀ : V → V} (htri₀ : ∀ i, IsTriangle T i (j₀ i) (k₀ i))
    (hadj_bd : ∀ i j, T.oneSkeleton.Adj i j → inducedMetric T φ i j ≤ dM i ∧
      Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀) * dM i ≤ inducedMetric T φ i j)
    (hstar_bd : ∀ i, φ '' closedStar T i ⊆ Metric.closedBall (φ (T.vertex i)) (dM i))
    {A_small : Finset V} (hA_mem : ∀ i ∈ A_small, dM i < r₂ - r₁ ∧
      ((r₁ ≤ ‖φ (T.vertex i)‖ ∧ ‖φ (T.vertex i)‖ < r₂) ∨
        (‖φ (T.vertex i)‖ < r₁ ∧ ∃ j, T.oneSkeleton.Adj i j ∧ r₁ ≤ ‖φ (T.vertex j)‖)))
    {Ω_near : Set ℂ} (hΩ_meas : MeasurableSet Ω_near)
    (hΩ_vol : volume Ω_near ≤ ENNReal.ofReal (16 * Real.pi * r₂ * (r₂ - r₁)))
    (hΩ_def : Ω_near = {z : ℂ | max 0 (r₁ - 2 * (r₂ - r₁)) ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ + (r₂ - r₁)}) :
    ∑ i ∈ A_small, ENNReal.ofReal (dM i / (r₂ - r₁)) ^ 2 ≤ ENNReal.ofReal (96 * Real.pi /
      ((Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀)) ^ 2 * Real.sin ε₀ ^ 2) * (r₂ / (r₂ - r₁))) := by
  classical
  set Δ := r₂ - r₁; set c₁ := Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀)
  let σfn (i : V) := (htri₀ i).2.2.2.choose
  let Ufn (i : V) := interior (convexHull ℝ (φ '' (T.vertex '' (σfn i : Set V))))
  have hsum_U := sum_measure_triangle_le hφ A_small σfn Ufn Ω_near hΩ_meas fun i hi ↦ by
    obtain ⟨hi_lt, hiA⟩ := hA_mem i hi; have hi_r₁ : r₁ - Δ < ‖φ (T.vertex i)‖ := by
      rcases hiA with ⟨_, _⟩ | ⟨_, j, hij, hj⟩; · linarith
      · have htri : r₁ - ‖φ (T.vertex i)‖ ≤ inducedMetric T φ i j := by
          rw [inducedMetric_apply, norm_sub_rev]
          exact (sub_le_sub_right hj _).trans (norm_sub_norm_le _ _)
        linarith [(hadj_bd i j hij).1]
    have hi_r₂ : ‖φ (T.vertex i)‖ < r₂ := hiA.elim And.right fun h ↦ h.1.trans (sub_pos.mp hΔ)
    have hσ := (htri₀ i).2.2.2.choose_spec
    refine ⟨j₀ i, k₀ i, htri₀ i, hσ.1, hσ.2, Set.subset_inter Set.Subset.rfl fun z hz ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ : z ∈ φ '' closedSimplex T (σfn i) := by
      rw [hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex (htri₀ i) hσ.1 hσ.2,
        ← image_vertex_triple_eq hσ.2]; exact interior_subset hz
    exact hΩ_def ▸ mem_annulus_of_closedBall (hstar_bd i ⟨x, mem_closedStar_iff.mpr
      ⟨σfn i, hσ.1, Finset.mem_coe.mp (hσ.2 ▸ (by simp)), hx⟩, rfl⟩) (by linarith) (by linarith)
  let K : ℝ := 2 / (c₁ ^ 2 * Real.sin ε₀ ^ 2 * Δ ^ 2); have hK_pos : 0 < K := by positivity
  have hterm : ∀ i ∈ A_small, ENNReal.ofReal (dM i / Δ) ^ 2 ≤ ENNReal.ofReal K * volume (Ufn i) :=
    fun i _ ↦ by
      have hσ := (htri₀ i).2.2.2.choose_spec; have hvol_eq : volume (Ufn i) =
          ENNReal.ofReal (triArea (inducedMetric T φ) i (j₀ i) (k₀ i)) := by
        dsimp [Ufn]; rw [image_vertex_triple_eq hσ.2, volume_interior_convexHull_eq,
          ← hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex (htri₀ i) hσ.1 hσ.2,
          hφ.volume_image_closedSimplex (htri₀ i) hσ.1 hσ.2]
      rw [← ENNReal.ofReal_pow (div_nonneg (hdM_pos i).le hΔ.le), hvol_eq,
        ← ENNReal.ofReal_mul hK_pos.le]; refine ENNReal.ofReal_le_ofReal ?_
      have harea_lb := (triArea_bounds_of_angles_ge hφ.isPLMetric_inducedMetric (htri₀ i) hε₀
        (hnd₀.2 _ _ _ (htri₀ i)) (hnd₀.2 _ _ _ (htri₀ i).rot) (hnd₀.2 _ _ _ (htri₀ i).rot')).1
      have hsq_lb : c₁ ^ 2 * dM i ^ 2 ≤ inducedMetric T φ i (j₀ i) ^ 2 := by
        nlinarith [(hadj_bd i (j₀ i) (htri₀ i).adj_12).2, mul_nonneg hc₁_pos.le (hdM_pos i).le]
      have h1 := hc₁_pos.ne'; have h2 := hsin_pos.ne'; have h3 := hΔ.ne'
      calc (dM i / Δ) ^ 2 = 2 * (Real.sin ε₀ ^ 2 / 2 * (c₁ ^ 2 * dM i ^ 2)) /
              (c₁ ^ 2 * Real.sin ε₀ ^ 2 * Δ ^ 2) := by field_simp
        _ ≤ K * triArea (inducedMetric T φ) i (j₀ i) (k₀ i) := by
          rw [show K * triArea (inducedMetric T φ) i (j₀ i) (k₀ i) = 2 * triArea
            (inducedMetric T φ) i (j₀ i) (k₀ i) / (c₁ ^ 2 * Real.sin ε₀ ^ 2 * Δ ^ 2) by
              dsimp [K]; ring]
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.sin ε₀)]) (by positivity)
  calc ∑ i ∈ A_small, ENNReal.ofReal (dM i / Δ) ^ 2
      ≤ ENNReal.ofReal K * ∑ i ∈ A_small, volume (Ufn i) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ ENNReal.ofReal K * (3 * ENNReal.ofReal (16 * Real.pi * r₂ * Δ)) := by
        gcongr; exact hsum_U.trans (by gcongr)
    _ = ENNReal.ofReal (96 * Real.pi / (c₁ ^ 2 * Real.sin ε₀ ^ 2) * (r₂ / Δ)) := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul hK_pos.le]; congr 1; dsimp [K]; field_simp; ring

private lemma annulus_energy_large_far_le {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {ε₀ r₁ r₂ : ℝ} (hΔ : 0 < r₂ - r₁)
    (hr₁ : 0 < r₁) (hsin_pos : 0 < Real.sin ε₀)
    (hc₁_pos : 0 < Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀))
    (hc₁_le : Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀) ≤ 1)
    (hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ) ε₀) {j₀ k₀ : V → V}
    (htri₀ : ∀ i, IsTriangle T i (j₀ i) (k₀ i)) {dM : V → ℝ}
    (hadj_bd : ∀ i j, T.oneSkeleton.Adj i j → inducedMetric T φ i j ≤ dM i ∧
      Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀) * dM i ≤ inducedMetric T φ i j)
    {A_large_far : Finset V} (hfar_mem : ∀ i ∈ A_large_far, ‖φ (T.vertex i)‖ < r₁ - (r₂ - r₁) ∧
      ∃ j, T.oneSkeleton.Adj i j ∧ r₁ ≤ ‖φ (T.vertex j)‖) :
    (A_large_far.card : ℝ≥0∞) ≤ ENNReal.ofReal (72 * Real.pi /
      ((Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀)) ^ 2 * Real.sin ε₀) * (r₂ / (r₂ - r₁))) := by
  classical
  set Δ := r₂ - r₁; set c₁ := Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀)
  let K_max : ℕ := Nat.ceil (r₁ / Δ) + 1
  let S (k : ℕ) := A_large_far.filter fun i ↦
    2 ^ k * Δ ≤ r₁ - ‖φ (T.vertex i)‖ ∧ r₁ - ‖φ (T.vertex i)‖ < 2 ^ (k + 1) * Δ
  have hfar_sub : A_large_far ⊆ (Finset.range K_max).biUnion S := fun i hi ↦ by
    have hdiv_pos : 0 ≤ (r₁ - ‖φ (T.vertex i)‖) / Δ :=
      div_nonneg (by linarith [(hfar_mem i hi).1]) hΔ.le
    let n := Nat.floor ((r₁ - ‖φ (T.vertex i)‖) / Δ); let k := Nat.log 2 n
    have hn_ge : 1 ≤ n := Nat.le_floor
      (by norm_num; exact ((one_lt_div hΔ).mpr (by linarith [(hfar_mem i hi).1])).le)
    have h2 : (2 : ℝ) ^ k ≤ (r₁ - ‖φ (T.vertex i)‖) / Δ := by
      simpa [Nat.cast_pow] using
        (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le hdiv_pos)
    have hk_range : k ∈ Finset.range K_max := Finset.mem_range.mpr (by
      have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_pow_self (by decide)).le
      have h3 : (r₁ - ‖φ (T.vertex i)‖) / Δ ≤ r₁ / Δ :=
        div_le_div_of_nonneg_right (by linarith [norm_nonneg (φ (T.vertex i))]) hΔ.le
      exact_mod_cast (show (k : ℝ) < (Nat.ceil (r₁ / Δ) + 1 : ℕ) by
        push_cast; linarith [Nat.le_ceil (r₁ / Δ)]))
    have hlt_pow : (r₁ - ‖φ (T.vertex i)‖) / Δ < (2 : ℝ) ^ (k + 1) := by
      simpa [Nat.cast_pow] using Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
    exact Finset.mem_biUnion.mpr ⟨k, hk_range,
      Finset.mem_filter.mpr ⟨hi, (le_div_iff₀ hΔ).mp h2, (div_lt_iff₀ hΔ).mp hlt_pow⟩⟩
  have hSk_le : ∀ k : ℕ, ((S k).card : ℝ≥0∞) ≤
      ENNReal.ofReal (36 * Real.pi / (c₁ ^ 2 * Real.sin ε₀) * (r₁ / Δ) * (1 / 2 : ℝ) ^ k) := by
    intro k; let d_k : ℝ := 2 ^ k * Δ; let s_k : ℝ := c₁ * d_k; have hd_k : 0 < d_k := by positivity
    let a_k : ℝ := max 0 (r₁ - 3 * d_k); let Ω_k : Set ℂ := {z : ℂ | a_k ≤ ‖z‖ ∧ ‖z‖ ≤ r₁}
    have hΩ_k_vol : volume Ω_k ≤ ENNReal.ofReal (6 * Real.pi * r₁ * d_k) :=
      (volume_annulus_le (le_max_left _ _) (max_le hr₁.le (by linarith))).trans
        (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (by
          linarith [le_max_right (0 : ℝ) (r₁ - 3 * d_k)] : r₁ - a_k ≤ 3 * d_k)
          (by positivity)).trans_eq (by ring)))
    have hcard := card_corner_subtriangles_div_le hφ hsin_pos hnd₀ (S k) j₀ k₀ (fun i _ ↦ htri₀ i)
      (by positivity : 0 < s_k) (fun i hi ↦ by
        obtain ⟨hi_far, h_lo, _⟩ := Finset.mem_filter.mp hi
        obtain ⟨j, hij, hj⟩ := (hfar_mem i hi_far).2
        have htri : r₁ - ‖φ (T.vertex i)‖ ≤ inducedMetric T φ i j := by
          rw [inducedMetric_apply, norm_sub_rev]
          exact (sub_le_sub_right hj _).trans (norm_sub_norm_le _ _)
        have hlo := mul_le_mul_of_nonneg_left (h_lo.trans (htri.trans (hadj_bd i j hij).1))
          hc₁_pos.le
        exact ⟨hlo.trans (hadj_bd i _ (htri₀ i).adj_12).2,
          hlo.trans (hadj_bd i _ (htri₀ i).adj_13).2⟩) ((measurableSet_le measurable_const
        measurable_norm).inter (measurableSet_le measurable_norm measurable_const))
      (fun i hi z hz ↦ by
        obtain ⟨_, _, h_hi⟩ := Finset.mem_filter.mp hi
        have hhi_dk : r₁ - ‖φ (T.vertex i)‖ < 2 * d_k := by
          dsimp [d_k] at *; rw [pow_succ'] at h_hi; linarith
        exact mem_annulus_of_closedBall hz (by linarith [mul_le_of_le_one_left hd_k.le hc₁_le])
          (by linarith [mul_le_of_le_one_left hd_k.le hc₁_le])) hΩ_k_vol
    refine hcard.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    dsimp [s_k, d_k]; have hc := hc₁_pos.ne'; have hs := hsin_pos.ne'; have hd := hΔ.ne'
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [one_div, inv_pow]; field_simp; ring
  calc (A_large_far.card : ℝ≥0∞) ≤ (((Finset.range K_max).biUnion S).card : ℝ≥0∞) :=
        Nat.cast_le.mpr (Finset.card_le_card hfar_sub)
    _ ≤ ∑ k ∈ Finset.range K_max, ((S k).card : ℝ≥0∞) := by norm_cast; exact Finset.card_biUnion_le
    _ ≤ ENNReal.ofReal (∑ k ∈ Finset.range K_max,
          36 * Real.pi / (c₁ ^ 2 * Real.sin ε₀) * (r₁ / Δ) * (1 / 2 : ℝ) ^ k) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
        exact Finset.sum_le_sum fun k _ ↦ hSk_le k
    _ ≤ ENNReal.ofReal (72 * Real.pi / (c₁ ^ 2 * Real.sin ε₀) * (r₂ / Δ)) := by
        refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum]
        have hgeo : ∑ k ∈ Finset.range K_max, (1 / 2 : ℝ) ^ k ≤ 2 := by
          rw [geom_sum_eq (by norm_num)]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K_max,
            show ((1 / 2 : ℝ) ^ K_max - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K_max by ring]
        have hc_nn : 0 ≤ 36 * Real.pi / (c₁ ^ 2 * Real.sin ε₀) := by positivity
        exact ((mul_le_mul_of_nonneg_left hgeo (mul_nonneg hc_nn (div_nonneg hr₁.le hΔ.le))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (by linarith : r₁ ≤ r₂) hΔ.le) hc_nn) (by norm_num))).trans_eq (by ring)

/-- Annulus vertex extremal length lower bound: for every `ε > 0`, there exists `C > 0` depending
only on `ε` such that for any locally finite triangulated surface `T`, any planar geodesic
homeomorphism `φ : T.Realization → ℂ` whose induced PL metric is `ε`-uniformly nondegenerate, any
radii `0 < r₁`, `0 < r₂`, and any vertex subsets `V₁, V₂ ⊆ V` with `φ(T.vertex i) ∈ ball 0 r₁` for
all `i ∈ V₁` and `φ(T.vertex i) ∉ ball 0 r₂` for all `i ∈ V₂`,
`ENNReal.ofReal (C * (1 - (r₁ / r₂) ^ 2)) ≤ vertexExtremalLength T.oneSkeleton V₁ V₂`. -/
theorem exists_vel_annulus_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {V : Type*} {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ},
      IsLocallyFiniteSurface T → IsGeodesicHomeomorphism T φ →
      IsUniformlyNondegenerate T (inducedMetric T φ) ε →
      ∀ {V₁ V₂ : Set V} {r₁ r₂ : ℝ}, 0 < r₁ → 0 < r₂ →
        (∀ i ∈ V₁, φ (T.vertex i) ∈ Metric.ball 0 r₁) →
        (∀ i ∈ V₂, φ (T.vertex i) ∉ Metric.ball 0 r₂) →
        ENNReal.ofReal (C * (1 - (r₁ / r₂) ^ 2)) ≤ vertexExtremalLength T.oneSkeleton V₁ V₂ := by
  let ε₀ : ℝ := min ε (Real.pi / 3); have hε₀ : 0 < ε₀ := lt_min hε (by positivity)
  have hε₀_le : ε₀ ≤ Real.pi / 3 := min_le_right _ _
  have hsin_pos : 0 < Real.sin ε₀ :=
    Real.sin_pos_of_pos_of_lt_pi hε₀ (lt_of_le_of_lt hε₀_le (by linarith [Real.pi_pos]))
  let c₁ : ℝ := Real.sin ε₀ ^ Nat.floor (2 * Real.pi / ε₀)
  have hc₁_pos : 0 < c₁ := pow_pos hsin_pos _; have hc₁_le : c₁ ≤ 1 :=
    pow_le_one₀ hsin_pos.le (Real.sin_le_one ε₀)
  let M₀ : ℝ := 96 * Real.pi / (c₁ ^ 2 * Real.sin ε₀ ^ 2) +
    96 * Real.pi / (c₁ ^ 2 * Real.sin ε₀) + 72 * Real.pi / (c₁ ^ 2 * Real.sin ε₀)
  let C : ℝ := 1 / (2 * M₀); have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {V} {T} {φ} hsurf hφ hnd {V₁} {V₂} {r₁} {r₂} hr₁ hr₂ hV₁ hV₂ ↦ ?_⟩
  classical
  by_cases hr₁₂ : r₂ ≤ r₁
  · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hC_pos.le (by
      have := (one_le_div hr₂).mpr hr₁₂; nlinarith))]; exact bot_le
  push Not at hr₁₂; set Δ : ℝ := r₂ - r₁; have hΔ : 0 < Δ := sub_pos.mpr hr₁₂
  have hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ) ε₀ :=
    ⟨hε₀, fun i j k ht ↦ (min_le_left _ _).trans (hnd.2 i j k ht)⟩
  have hcomp := fun i ↦ spoke_len_comparability_of_nondegenerate hsurf hφ hε₀ hε₀_le hnd₀ i
  let dM (i : V) := (hcomp i).choose; let j₀ (i : V) := (hcomp i).choose_spec.choose
  let k₀ (i : V) := (hcomp i).choose_spec.choose_spec.choose
  have hspec (i : V) := (hcomp i).choose_spec.choose_spec.choose_spec
  have hdM_pos (i : V) := (hspec i).1; have htri₀ (i : V) := (hspec i).2.1
  have hadj_bd (i j : V) (h : T.oneSkeleton.Adj i j) := (hspec i).2.2.1 j h
  have hstar_bd (i : V) := (hspec i).2.2.2
  let A : Set V := {i : V | (r₁ ≤ ‖φ (T.vertex i)‖ ∧ ‖φ (T.vertex i)‖ < r₂) ∨
    (‖φ (T.vertex i)‖ < r₁ ∧ ∃ j, T.oneSkeleton.Adj i j ∧ r₁ ≤ ‖φ (T.vertex j)‖)}
  let η (i : V) : ℝ≥0∞ := if i ∈ A then ENNReal.ofReal (min 1 (dM i / Δ)) else 0
  have hη_adm : IsVertexMetricAdmissible T.oneSkeleton V₁ V₂ η := isVertexMetricAdmissible_iff.mpr
    fun u hu v hv p ↦ by
      have hu_lt : ‖φ (T.vertex u)‖ < r₁ := by
        simpa [Metric.mem_ball, dist_zero_right] using hV₁ u hu
      have hv_ge : r₂ ≤ ‖φ (T.vertex v)‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hV₂ v hv
      simpa [max_eq_left hu_lt.le, show (r₂ - r₁) / Δ = 1 from div_self hΔ.ne'] using
        walk_support_sum_annulus_aux hΔ rfl dM hdM_pos (fun i j hij ↦ (hadj_bd i j hij).1) A rfl η
          (fun i hi ↦ by simp [η, hi]) p hv_ge
  have hA_sub : A ⊆ {i : V | φ (T.vertex i) ∈ Metric.ball 0 r₂} := fun i hi ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hi.elim And.right fun h ↦ h.1.trans hr₁₂
  have hA_fin : A.Finite := (hφ.finite_vertices_mem_ball 0 r₂).subset hA_sub
  let A_fin := hA_fin.toFinset; let A_small := A_fin.filter fun i ↦ dM i < Δ
  let A_large := A_fin.filter fun i ↦ ¬ dM i < Δ
  let A_large_near := A_large.filter fun i ↦ r₁ - Δ ≤ ‖φ (T.vertex i)‖
  let A_large_far := A_large.filter fun i ↦ ¬ r₁ - Δ ≤ ‖φ (T.vertex i)‖
  let Ω_near : Set ℂ := {z : ℂ | max 0 (r₁ - 2 * Δ) ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ + Δ}
  have hΩ_near_meas : MeasurableSet Ω_near := (measurableSet_le measurable_const
    measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hΩ_near_vol : volume Ω_near ≤ ENNReal.ofReal (16 * Real.pi * r₂ * Δ) := by
    have hab : max 0 (r₁ - 2 * Δ) ≤ r₂ + Δ := max_le (by positivity) (by linarith)
    refine (volume_annulus_le (le_max_left _ _) hab).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb_le : r₂ + Δ ≤ 2 * r₂ := by dsimp [Δ]; linarith
    have hdiff : r₂ + Δ - max 0 (r₁ - 2 * Δ) ≤ 4 * Δ := by
      linarith [le_max_right (0 : ℝ) (r₁ - 2 * Δ)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hb_le (by positivity)) hdiff
      (sub_nonneg.mpr hab) (by positivity)).trans_eq (by ring)
  have hSmall_le : ∑ i ∈ A_small, η i ^ 2 ≤
      ENNReal.ofReal (96 * Real.pi / (c₁ ^ 2 * Real.sin ε₀ ^ 2) * (r₂ / Δ)) := by
    have hsum_eq : ∑ i ∈ A_small, η i ^ 2 = ∑ i ∈ A_small, ENNReal.ofReal (dM i / Δ) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨hiA, hi_lt⟩ := Finset.mem_filter.mp hi
        simp only [η, hA_fin.mem_toFinset.mp hiA, ↓reduceIte,
          min_eq_right ((div_le_one hΔ).mpr hi_lt.le)]
    exact hsum_eq ▸ annulus_energy_small_le hφ.isGeodesicEmbedding hΔ hsin_pos hc₁_pos hε₀ hnd₀
      hdM_pos htri₀ hadj_bd hstar_bd (fun i hi ↦ let ⟨hiA, h⟩ := Finset.mem_filter.mp hi
        ⟨h, hA_fin.mem_toFinset.mp hiA⟩) hΩ_near_meas hΩ_near_vol rfl
  have hLg (F : Finset V) (hF : ∀ i ∈ F, i ∈ A_large) : ∑ i ∈ F, η i ^ 2 = (F.card : ℝ≥0∞) := by
    have hsum_eq : ∑ i ∈ F, η i ^ 2 = ∑ _i ∈ F, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨hiA, hi_dM⟩ := Finset.mem_filter.mp (hF i hi)
      simp only [η, hA_fin.mem_toFinset.mp hiA, ↓reduceIte,
        min_eq_left ((one_le_div hΔ).mpr (not_lt.mp hi_dM)), ENNReal.ofReal_one, one_pow]
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hLargeNear_le : ∑ i ∈ A_large_near, η i ^ 2 ≤
      ENNReal.ofReal (96 * Real.pi / (c₁ ^ 2 * Real.sin ε₀) * (r₂ / Δ)) := by
    rw [hLg A_large_near fun i hi ↦ (Finset.mem_filter.mp hi).1]
    refine (card_corner_subtriangles_div_le hφ.isGeodesicEmbedding hsin_pos hnd₀ A_large_near j₀ k₀
      (fun i _ ↦ htri₀ i) (mul_pos hc₁_pos hΔ) (fun i hi ↦ by
        have hlo := mul_le_mul_of_nonneg_left
          (not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2) hc₁_pos.le
        exact ⟨hlo.trans (hadj_bd i _ (htri₀ i).adj_12).2,
          hlo.trans (hadj_bd i _ (htri₀ i).adj_13).2⟩) hΩ_near_meas (fun i hi z hz ↦ by
        obtain ⟨hiL, _⟩ := Finset.mem_filter.mp hi; have hi_r₂ : ‖φ (T.vertex i)‖ < r₂ := by
          simpa [Metric.mem_ball, dist_zero_right] using
            hA_sub (hA_fin.mem_toFinset.mp (Finset.mem_filter.mp hiL).1)
        exact mem_annulus_of_closedBall hz (by linarith [mul_le_of_le_one_left hΔ.le hc₁_le])
          (by linarith [mul_le_of_le_one_left hΔ.le hc₁_le])) hΩ_near_vol).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq (by
        have h1 := hc₁_pos.ne'; have h2 := hsin_pos.ne'; have h3 := hΔ.ne'; field_simp; ring)))
  have hLargeFar_le : ∑ i ∈ A_large_far, η i ^ 2 ≤
      ENNReal.ofReal (72 * Real.pi / (c₁ ^ 2 * Real.sin ε₀) * (r₂ / Δ)) := by
    rw [hLg A_large_far fun i hi ↦ (Finset.mem_filter.mp hi).1]
    exact annulus_energy_large_far_le hφ.isGeodesicEmbedding hΔ hr₁ hsin_pos hc₁_pos hc₁_le hnd₀
      htri₀ hadj_bd fun i hi ↦ by
        obtain ⟨hiL, hi_lt⟩ := Finset.mem_filter.mp hi
        rcases hA_fin.mem_toFinset.mp (Finset.mem_filter.mp hiL).1 with ⟨hge, _⟩ | ⟨_, j, hij, hj⟩
        · exact absurd (by linarith [not_le.mp hi_lt] : ‖φ (T.vertex i)‖ < r₁) (not_lt_of_ge hge)
        · exact ⟨not_le.mp hi_lt, j, hij, hj⟩
  have hE_tot : vertexMetricEnergy η ≤ ENNReal.ofReal (M₀ * (r₂ / Δ)) := calc
    vertexMetricEnergy η = ∑ i ∈ A_small, η i ^ 2 + ∑ i ∈ A_large_near, η i ^ 2 +
        ∑ i ∈ A_large_far, η i ^ 2 := by
      rw [vertexMetricEnergy_def, tsum_eq_sum (s := A_fin) fun i hi ↦ by
        simp [η, show i ∉ A from fun h ↦ hi (hA_fin.mem_toFinset.mpr h)],
        ← Finset.sum_filter_add_sum_filter_not A_fin (fun i ↦ dM i < Δ),
        ← Finset.sum_filter_add_sum_filter_not A_large (fun i ↦ r₁ - Δ ≤ ‖φ (T.vertex i)‖),
        add_assoc]
    _ ≤ ENNReal.ofReal (96 * Real.pi / (c₁ ^ 2 * Real.sin ε₀ ^ 2) * (r₂ / Δ)) +
          ENNReal.ofReal (96 * Real.pi / (c₁ ^ 2 * Real.sin ε₀) * (r₂ / Δ)) + ENNReal.ofReal
          (72 * Real.pi / (c₁ ^ 2 * Real.sin ε₀) * (r₂ / Δ)) := by gcongr
    _ = ENNReal.ofReal (M₀ * (r₂ / Δ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; dsimp [M₀]; ring
  have hmod_le := (vertexModulus_le_of_admissible hη_adm).trans hE_tot
  rw [vertexExtremalLength_def, ENNReal.le_inv_iff_mul_le]
  calc ENNReal.ofReal (C * (1 - (r₁ / r₂) ^ 2)) * vertexModulus T.oneSkeleton V₁ V₂
      ≤ ENNReal.ofReal (C * (1 - (r₁ / r₂) ^ 2)) * ENNReal.ofReal (M₀ * (r₂ / Δ)) := by gcongr
    _ = ENNReal.ofReal (C * (1 - (r₁ / r₂) ^ 2) * (M₀ * (r₂ / Δ))) := by
        by_cases hpos : 0 ≤ C * (1 - (r₁ / r₂) ^ 2)
        · exact (ENNReal.ofReal_mul hpos).symm
        · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hpos), zero_mul, ENNReal.ofReal_eq_zero.mpr
            (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) (by positivity))]
    _ ≤ 1 := (ENNReal.ofReal_le_ofReal (by
        have h1 : 1 - (r₁ / r₂) ^ 2 ≤ 2 * (Δ / r₂) := by
          rw [show 1 - (r₁ / r₂) ^ 2 = (1 - r₁ / r₂) * (1 + r₁ / r₂) by ring,
            show 1 - r₁ / r₂ = Δ / r₂ by dsimp [Δ]; field_simp]
          nlinarith [div_pos hΔ hr₂, (div_lt_one hr₂).mpr hr₁₂]
        have hM₀_ne : M₀ ≠ 0 := by positivity
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_pos.le)
          (by positivity)).trans_eq (by dsimp [C]; field_simp))).trans_eq ENNReal.ofReal_one

/-- Uniform positive lower bound on vertex extremal length across any dyadic Euclidean annulus
(`0 < r₁` and `2 * r₁ ≤ r₂`) in an `ε`-uniformly nondegenerate planar geodesic homeomorphism. -/
theorem exists_vel_annulus_const_of_two_mul_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {V : Type*} {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ},
      IsLocallyFiniteSurface T → IsGeodesicHomeomorphism T φ →
      IsUniformlyNondegenerate T (inducedMetric T φ) ε →
      ∀ {V₁ V₂ : Set V} {r₁ r₂ : ℝ}, 0 < r₁ → 2 * r₁ ≤ r₂ →
        (∀ i ∈ V₁, φ (T.vertex i) ∈ Metric.ball 0 r₁) →
        (∀ i ∈ V₂, φ (T.vertex i) ∉ Metric.ball 0 r₂) →
        ENNReal.ofReal C ≤ vertexExtremalLength T.oneSkeleton V₁ V₂ := by
  obtain ⟨C, hC, hbound⟩ := exists_vel_annulus_lower_bound ε hε
  refine ⟨(3 / 4 : ℝ) * C, by positivity,
    fun {V} {T} {φ} hsurf hφ hnd {V₁} {V₂} {r₁} {r₂} hr₁ hr₁₂ hV₁ hV₂ ↦ ?_⟩
  have hr₂ : 0 < r₂ := by linarith
  have hdiv : r₁ / r₂ ≤ 1 / 2 := (div_le_iff₀ hr₂).mpr (by linarith)
  have hsq : (r₁ / r₂) ^ 2 ≤ 1 / 4 := by nlinarith [div_nonneg hr₁.le hr₂.le]
  exact (ENNReal.ofReal_le_ofReal (by nlinarith)).trans (hbound hsurf hφ hnd hr₁ hr₂ hV₁ hV₂)

end AnnulusExtremalLength

/-! ### 3. VEL-Parabolicity of Uniformly Nondegenerate Planar Geodesic Homeomorphisms -/

section VELParabolicity

private lemma walk_exists_crossing_edge {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} {r : ℝ} {u v : V} (p : T.oneSkeleton.Walk u v)
    (hu : ‖φ (T.vertex u)‖ < r) (hv : r ≤ ‖φ (T.vertex v)‖) :
    ∃ a b : V, T.oneSkeleton.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support ∧
      ‖φ (T.vertex a)‖ < r ∧ r ≤ ‖φ (T.vertex b)‖ := by
  induction p with
  | nil => exact absurd hv (not_le_of_gt hu)
  | @cons a b _ hab q ih =>
    by_cases hbr : r ≤ ‖φ (T.vertex b)‖
    · exact ⟨a, b, hab, by simp,
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q), hu, hbr⟩
    · obtain ⟨x, y, hxy, hx, hy, hxr, hyr⟩ := ih (lt_of_not_ge hbr) hv
      exact ⟨x, y, hxy, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxr, hyr⟩

private lemma exists_next_separating_layer {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hsurf : IsLocallyFiniteSurface T) (hφ : IsGeodesicHomeomorphism T φ)
    (U : Finset V) (R_prev : ℝ) :
    ∃ (r r' : ℝ) (V_next : Finset V), max R_prev 0 < r ∧ 2 * r < r' ∧ V_next.Nonempty ∧
      (∀ i ∈ U, φ '' closedStar T i ⊆ Metric.ball 0 r) ∧
      (∀ j ∈ V_next, φ (T.vertex j) ∉ Metric.ball 0 (2 * r)) ∧
      (∀ u v : V, ‖φ (T.vertex u)‖ < r' → r' ≤ ‖φ (T.vertex v)‖ →
        ∀ p : T.oneSkeleton.Walk u v, ∃ w ∈ V_next, w ∈ p.support) := by
  classical
  have hfin_lk (i : V) : (T.vertexLink i).vertices.Finite := (isLinkCycle_iff.mp
      (hφ.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex hsurf i)).1
  have hbound (F : Finset V) (b : ℝ) :
      ∃ R : ℝ, b < R ∧ ∀ i ∈ F, φ '' closedStar T i ⊆ Metric.ball 0 R := by
    obtain ⟨R₀, hR₀⟩ := (F.isCompact_biUnion fun i _ ↦ (isCompact_closedStar (hfin_lk i)).image
      hφ.isGeodesicEmbedding.continuous).isBounded.subset_ball 0
    exact ⟨max b (max R₀ 0) + 1, by linarith [le_max_left b (max R₀ 0)], fun i hi z hz ↦
      Metric.ball_subset_ball (by linarith [le_max_right b (max R₀ 0), le_max_left R₀ 0])
        (hR₀ (Set.mem_biUnion hi hz))⟩
  obtain ⟨r, hr_prev, hU_sub⟩ := hbound U (max R_prev 0)
  let V_tilde := (hφ.finite_vertices_mem_ball 0 (2 * r)).toFinset
  let V' := V_tilde.biUnion fun i ↦ insert i (hfin_lk i).toFinset
  obtain ⟨r', hr', hV'_sub⟩ := hbound V' (2 * r)
  have hopen_cov : Metric.sphere (0 : ℂ) r' ⊆ ⋃ i : V, interior (φ '' closedStar T i) := by
    intro z _; obtain ⟨x, rfl⟩ := hφ.surjective z
    obtain ⟨i, hi⟩ := T.exists_mem_openStarRealization x; exact Set.mem_iUnion.mpr ⟨i,
      hφ.isGeodesicEmbedding.image_openStar_subset_interior_image_closedStar
        Complex.finrank_real_complex (hφ.isLinkCycle_of_isLocallyFiniteSurface
          Complex.finrank_real_complex hsurf i)
        ⟨x, (openStar_eq_openStarRealization T i).symm ▸ hi, rfl⟩⟩
  obtain ⟨F₀, hF₀⟩ := (isCompact_sphere (0 : ℂ) r').elim_finite_subcover
    (fun i : V ↦ interior (φ '' closedStar T i)) (fun _ ↦ isOpen_interior) hopen_cov
  let V'_next := F₀.filter fun i ↦
    (Metric.sphere (0 : ℂ) r' ∩ interior (φ '' closedStar T i)).Nonempty
  have hcov_sph : Metric.sphere (0 : ℂ) r' ⊆ ⋃ i ∈ V'_next, interior (φ '' closedStar T i) :=
    fun z hz ↦ let ⟨i, hiF, hzi⟩ := Set.mem_iUnion₂.mp (hF₀ hz)
      Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hiF, ⟨z, hz, hzi⟩⟩, hzi⟩
  have hnot_mem_V' : ∀ i ∈ V'_next, i ∉ V' := fun i hi hiV' ↦ by
    obtain ⟨z, hz_sph, hz_int⟩ := (Finset.mem_filter.mp hi).2
    have hz_ball := hV'_sub i hiV' (interior_subset hz_int)
    simp only [Metric.mem_sphere, Metric.mem_ball, dist_zero_right] at hz_sph hz_ball; linarith
  let V_next := V'_next ∪ V'_next.biUnion fun i ↦ (hfin_lk i).toFinset
  refine ⟨r, r', V_next, hr_prev, hr', ?_, hU_sub, ?_, ?_⟩
  · have hz : (r' : ℂ) ∈ Metric.sphere (0 : ℂ) r' := by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [le_max_right R_prev 0])]
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hcov_sph hz); exact ⟨i, Finset.mem_union_left _ hi⟩
  · intro j hj hball
    have hj_tilde : j ∈ V_tilde := (hφ.finite_vertices_mem_ball 0 (2 * r)).mem_toFinset.mpr hball
    rcases Finset.mem_union.mp hj with hj' | hij
    · exact hnot_mem_V' j hj' (Finset.mem_biUnion.mpr ⟨j, hj_tilde, Finset.mem_insert_self _ _⟩)
    · obtain ⟨i, hi', hij'⟩ := Finset.mem_biUnion.mp hij
      exact hnot_mem_V' i hi' (Finset.mem_biUnion.mpr ⟨j, hj_tilde, Finset.mem_insert_of_mem
        ((hfin_lk j).mem_toFinset.mpr (T.mem_vertices_vertexLink_iff.mpr
          (T.mem_vertices_vertexLink_iff.mp ((hfin_lk i).mem_toFinset.mp hij')).symm))⟩)
  · intro u v hu hv p
    obtain ⟨a, b, hab, ha_supp, hb_supp, ha_lt, hb_ge⟩ := walk_exists_crossing_edge p hu hv
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) (by fun_prop :
      Continuous fun t : ℝ ↦ ‖(1 - t) • φ (T.vertex a) + t • φ (T.vertex b)‖).continuousOn
      ⟨by simpa using ha_lt.le, by simpa using hb_ge⟩
    obtain ⟨x, hx_edge, hxz⟩ : (1 - t) • φ (T.vertex a) + t • φ (T.vertex b) ∈
        φ '' closedSimplex T {a, b} := by
      rw [hφ.isGeodesicEmbedding.image_closedSimplex_of_adj hab, segment_eq_image]
      exact ⟨t, ht, rfl⟩
    obtain ⟨i, hi_next, hzi⟩ := Set.mem_iUnion₂.mp
      (hcov_sph (by rwa [Metric.mem_sphere, dist_zero_right]))
    obtain ⟨y, hy_star, hyz⟩ := interior_subset hzi; obtain ⟨σ, hσ, hiσ, hxσ⟩ := mem_closedStar_iff
      |>.mp (hφ.isGeodesicEmbedding.injective (hxz.trans hyz.symm) ▸ hy_star)
    obtain ⟨w, hw_supp⟩ := T.exists_mem_openStarRealization x
    rw [T.mem_openStarRealization_iff_mem_support] at hw_supp
    have hw_Vnext : w ∈ V_next := (eq_or_ne w i).elim
      (fun h ↦ h ▸ Finset.mem_union_left _ hi_next) fun hne ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, hi_next, (hfin_lk i).mem_toFinset.mpr (by
        rw [T.mem_vertices_vertexLink_iff, AbstractSimplicialComplex.oneSkeleton_adj]
        exact ⟨Ne.symm hne, (T.isRelLowerSet_faces hσ).2
          (Finset.insert_subset_iff.mpr ⟨hiσ, Finset.singleton_subset_iff.mpr (hxσ hw_supp)⟩)
          (Finset.insert_nonempty _ _)⟩)⟩)
    rcases (by simpa using (mem_closedSimplex_iff.mp hx_edge) hw_supp : w = a ∨ w = b) with
      rfl | rfl <;> exact ⟨w, hw_Vnext, by assumption⟩

/-- For any locally finite triangulated surface `T` and any planar geodesic homeomorphism
`φ : T.Realization → ℂ` whose induced PL metric is `ε`-uniformly nondegenerate, the $1$-skeleton
`T.oneSkeleton` is VEL-parabolic (`IsVELParabolic T.oneSkeleton`). -/
theorem isVELParabolic_of_geodesicHomeomorphism {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} {ε : ℝ} (hsurf : IsLocallyFiniteSurface T)
    (hφ : IsGeodesicHomeomorphism T φ) (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) :
    IsVELParabolic T.oneSkeleton := by
  classical
  obtain ⟨v₀⟩ := hφ.nonempty_vertices
  let V₀ : Finset V := {v₀}; have hV₀_ne : V₀.Nonempty := ⟨v₀, Finset.mem_singleton_self v₀⟩
  let stepFn (s : {U : Finset V // U.Nonempty} × ℝ) :
      Finset V × ℝ × ℝ × ({U : Finset V // U.Nonempty} × ℝ) :=
    let h := exists_next_separating_layer hsurf hφ s.1.1 s.2
    let V_next := h.choose_spec.choose_spec.choose
    let hV := h.choose_spec.choose_spec.choose_spec.2.2.1
    (V_next, h.choose, h.choose_spec.choose, (⟨s.1.1 ∪ V_next,
      ⟨hV.choose, Finset.mem_union_right _ hV.choose_spec⟩⟩, h.choose_spec.choose))
  let seqState : ℕ → {U : Finset V // U.Nonempty} × ℝ :=
    Nat.rec (⟨V₀, hV₀_ne⟩, 0) fun _ s ↦ (stepFn s).2.2.2
  let V_seq_fin : ℕ → Finset V | 0 => V₀ | n + 1 => (stepFn (seqState n)).1
  let r_seq (n : ℕ) := (stepFn (seqState n)).2.1; let r'_seq (n : ℕ) := (stepFn (seqState n)).2.2.1
  have hr_spec : ∀ n, max (seqState n).2 0 < r_seq n ∧ 2 * r_seq n < r'_seq n ∧
      (V_seq_fin (n + 1)).Nonempty ∧
      (∀ i ∈ (seqState n).1.1, φ '' closedStar T i ⊆ Metric.ball 0 (r_seq n)) ∧
      (∀ j ∈ V_seq_fin (n + 1), φ (T.vertex j) ∉ Metric.ball 0 (2 * r_seq n)) ∧
      (∀ u v : V, ‖φ (T.vertex u)‖ < r'_seq n → r'_seq n ≤ ‖φ (T.vertex v)‖ →
        ∀ p : T.oneSkeleton.Walk u v, ∃ w ∈ V_seq_fin (n + 1), w ∈ p.support) := fun n ↦
    (exists_next_separating_layer hsurf hφ (seqState n).1.1 (seqState n).2).choose_spec
      |>.choose_spec.choose_spec
  have hU_sub : ∀ {k n : ℕ}, k ≤ n → V_seq_fin k ⊆ (seqState n).1.1 := fun {k n} hkn ↦ by
    induction n with
    | zero => rcases k with _ | k; exacts [Finset.Subset.rfl, by omega]
    | succ n ih =>
      rcases eq_or_lt_of_le hkn with rfl | hlt
      exacts [Finset.subset_union_right, (ih (Nat.lt_succ_iff.mp hlt)).trans
        Finset.subset_union_left]
  have hr'_mono : ∀ {m k : ℕ}, m ≤ k → r'_seq m < 2 * r_seq (k + 1) := fun {m k} hmk ↦ by
    have hstep_le : ∀ a b : ℕ, a ≤ b → (seqState a).2 ≤ (seqState b).2 := fun a b hab ↦ by
      induction b with
      | zero => rcases a with _ | a; exacts [le_rfl, by omega]
      | succ b ihb =>
        rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
        · exact (ihb (Nat.lt_succ_iff.mp hlt)).trans (show (seqState b).2 ≤ r'_seq b by
            linarith [(hr_spec b).1, (hr_spec b).2.1, le_max_left (seqState b).2 0,
              le_max_right (seqState b).2 0])
    have hrm : r'_seq m ≤ (seqState (k + 1)).2 := hstep_le (m + 1) (k + 1) (by omega)
    linarith [(hr_spec (k + 1)).1, le_max_left (seqState (k + 1)).2 0,
      le_max_right (seqState (k + 1)).2 0]
  have hu_lt_r' {i m : ℕ} {u : V} (him : i ≤ m) (hu : u ∈ (V_seq_fin i : Set V)) :
      ‖φ (T.vertex u)‖ < r'_seq m := by
    have hu_ball := (hr_spec m).2.2.2.1 u (hU_sub him hu)
      ⟨T.vertex u, vertex_mem_closedStar T u, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hu_ball
    linarith [lt_of_le_of_lt (le_max_right _ _) (hr_spec m).1, (hr_spec m).2.1]
  have hdisj : Pairwise fun i j ↦ Disjoint (V_seq_fin i : Set V) (V_seq_fin j : Set V) := by
    have hlt (i j : ℕ) (hij : i < j) : Disjoint (V_seq_fin i : Set V) (V_seq_fin j : Set V) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ (hr_spec m).2.2.2.2.1 u hu₂
        (Metric.ball_subset_ball (by linarith [lt_of_le_of_lt (le_max_right _ _) (hr_spec m).1])
          ((hr_spec m).2.2.2.1 u (hU_sub (by omega) hu₁)
            ⟨T.vertex u, vertex_mem_closedStar T u, rfl⟩))
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim (hlt i j) fun h ↦ (hlt j i h).symm
  have hsep : ∀ i₁ i₂ i₃ : ℕ, i₁ < i₂ → i₂ < i₃ →
      ∀ u ∈ (V_seq_fin i₁ : Set V), ∀ v ∈ (V_seq_fin i₃ : Set V),
      ∀ p : T.oneSkeleton.Walk u v, ∃ w ∈ (V_seq_fin i₂ : Set V), w ∈ p.support := by
    intro i₁ i₂ i₃ h12 h23 u hu v hv p
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₂ ≠ 0)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₃ ≠ 0)
    have hv_not : 2 * r_seq k ≤ ‖φ (T.vertex v)‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using (hr_spec k).2.2.2.2.1 v hv
    have hv_ge : r'_seq m ≤ ‖φ (T.vertex v)‖ := by
      rcases eq_or_lt_of_le (by omega : m ≤ k) with rfl | hmk; · linarith [(hr_spec m).2.1]
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        exact (hr'_mono (by omega : m ≤ k')).le.trans hv_not
    exact (hr_spec m).2.2.2.2.2 u v (hu_lt_r' (by omega) hu) hv_ge p
  have hsep_inf : ∀ n : ℕ, ∃ W : Finset V, (V₀ : Set V) ⊆ (W : Set V) ∧
      ∀ u ∈ (V_seq_fin 0 : Set V), ∀ v ∈ (W : Set V)ᶜ, ∀ p : T.oneSkeleton.Walk u v,
      ∃ w ∈ (V_seq_fin n : Set V), w ∈ p.support
    | 0 => ⟨V₀, Set.Subset.rfl, fun u hu _ _ p ↦ ⟨u, hu, SimpleGraph.Walk.start_mem_support p⟩⟩
    | m + 1 => ⟨(hφ.finite_vertices_mem_ball 0 (r'_seq m)).toFinset, fun u hu ↦ by
          simpa [(hφ.finite_vertices_mem_ball 0 (r'_seq m)).mem_toFinset,
            Metric.mem_ball, dist_zero_right] using hu_lt_r' (Nat.zero_le m) hu,
        fun u hu v hv p ↦ (hr_spec m).2.2.2.2.2 u v (hu_lt_r' (Nat.zero_le m) hu) (by
          simpa [(hφ.finite_vertices_mem_ball 0 (r'_seq m)).mem_toFinset,
            Metric.mem_ball, dist_zero_right] using hv) p⟩
  obtain ⟨C, hC_pos, hvel_lb⟩ := exists_vel_annulus_const_of_two_mul_le ε hnd.1
  refine isVELParabolic_of_separating_seq_pos hφ.connected_oneSkeleton
    (fun n ↦ (V_seq_fin n : Set V)) hV₀_ne rfl hdisj hsep hsep_inf
    (ENNReal.ofReal_pos.mpr hC_pos) fun k ↦ ?_
  have hrk_pos : 0 < r_seq (2 * k) := lt_of_le_of_lt (le_max_right _ _) (hr_spec (2 * k)).1
  exact hvel_lb hsurf hφ hnd hrk_pos le_rfl (fun i hi ↦ (hr_spec (2 * k)).2.2.2.1 i
    (hU_sub le_rfl hi) ⟨T.vertex i, vertex_mem_closedStar T i, rfl⟩) (hr_spec (2 * k)).2.2.2.2.1
end VELParabolicity

/-! ### 4. Cotangent Conductance Network and Weighted Laplacian Bridges -/
section CotangentConductance

/-- The nonnegative cotangent conductance kernel `Real.toNNReal (cotanWeight T l i j)` on `V`. -/
noncomputable def cotanConductance {V : Type*} (T : AbstractSimplicialComplex V)
    (l : V → V → ℝ) (i j : V) : ℝ≥0 := Real.toNNReal (cotanWeight T l i j)
theorem cotanConductance_def {V : Type*} (T : AbstractSimplicialComplex V) (l : V → V → ℝ) :
    cotanConductance T l = fun i j ↦ Real.toNNReal (cotanWeight T l i j) := rfl
@[simp, grind =] theorem cotanConductance_apply {V : Type*} (T : AbstractSimplicialComplex V)
    (l : V → V → ℝ) (i j : V) : cotanConductance T l i j = (cotanWeight T l i j).toNNReal := rfl

/-- Outside edges of `T.oneSkeleton`, `cotanConductance T l` vanishes. -/
theorem cotanConductance_eq_zero_of_not_adj {V : Type*} {T : AbstractSimplicialComplex V}
    (l : V → V → ℝ) {i j : V} (h : ¬ T.oneSkeleton.Adj i j) : cotanConductance T l i j = 0 := by
  rw [cotanConductance_apply, cotanWeight_eq_zero_of_not_adj l h, Real.toNNReal_zero]

/-- The positive-conductance support graph of `cotanConductance T l` is a subgraph of
`T.oneSkeleton`. -/
theorem conductanceSupportGraph_cotanConductance_le {V : Type*} (T : AbstractSimplicialComplex V)
    (l : V → V → ℝ) : conductanceSupportGraph (cotanConductance T l) ≤ T.oneSkeleton := by
  intro x y hxy; rw [conductanceSupportGraph_adj] at hxy; by_contra hnot; rcases hxy.2 with h | h
  exacts [lt_irrefl 0 (cotanConductance_eq_zero_of_not_adj l hnot ▸ h),
    lt_irrefl 0 (cotanConductance_eq_zero_of_not_adj l (fun hs ↦ hnot hs.symm) ▸ h)]

private lemma isTriangle_prev_of_link {V : Type*} {T : AbstractSimplicialComplex V} {m : ℕ}
    (hm0 : 0 < m) {i : V} {c : Fin m → V}
    (hadj : ∀ r s, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) (r : Fin m) :
    IsTriangle T i (c r) (c (cycPrev hm0 r)) := vertexLink_oneSkeleton_adj_iff_isTriangle.mp
    ((hadj r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inr rfl)))

private lemma isTriangle_next_of_link {V : Type*} {T : AbstractSimplicialComplex V} {m : ℕ}
    (hm0 : 0 < m) {i : V} {c : Fin m → V}
    (hadj : ∀ r s, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) (r : Fin m) :
    IsTriangle T i (c r) (c (cycNext hm0 r)) := vertexLink_oneSkeleton_adj_iff_isTriangle.mp
    ((hadj r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl)))

/-- Under a Delaunay PL metric `l` on `T`, `cotanWeight T l i j` is nonnegative whenever `i` has a
cyclic vertex link (`IsLinkCycle`). -/
theorem cotanWeight_nonneg_of_isDelaunay {V : Type*} {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsPLMetric T l) (hdel : IsDelaunay T l)
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle) (j : V) : 0 ≤ cotanWeight T l i j := by
  by_cases hadj : T.oneSkeleton.Adj i j
  · obtain ⟨m, hm, c, hc_inj, hverts, hadj_lk, _, _⟩ := exists_cyclic_enum_triangles hlink
    have hm0 : 0 < m := by omega
    obtain ⟨r, rfl⟩ := hverts ▸ T.mem_vertices_vertexLink_iff.mpr hadj
    rw [cotanWeight_eq_half_add_cyclic l hm c hc_inj hverts hadj_lk r]
    have ht1 := isTriangle_prev_of_link hm0 hadj_lk r
    have ht2 := isTriangle_next_of_link hm0 hadj_lk r
    exact mul_nonneg (by positivity) (cotanSum_nonneg_of_add_le_pi (triAngle_pos hl ht1.rot')
      (triAngle_lt_pi hl ht1.rot') (triAngle_pos hl ht2.rot') (triAngle_lt_pi hl ht2.rot')
      (hdel i (c r) (c (cycPrev hm0 r)) (c (cycNext hm0 r)) (hc_inj.ne (cycPrev_ne_cycNext hm r))
        ht1 ht2))
  · rw [cotanWeight_eq_zero_of_not_adj l hadj]

/-- Under a Delaunay PL metric `l` on `T`, `(cotanConductance T l i j : ℝ) = cotanWeight T l i j`
at every vertex `i` with a cyclic vertex link. -/
theorem cotanConductance_coe_eq_cotanWeight_of_isDelaunay {V : Type*}
    {T : AbstractSimplicialComplex V} {l : V → V → ℝ} (hl : IsPLMetric T l)
    (hdel : IsDelaunay T l) {i : V} (hlink : (T.vertexLink i).IsLinkCycle) (j : V) :
    (cotanConductance T l i j : ℝ) = cotanWeight T l i j :=
  Real.coe_toNNReal _ (cotanWeight_nonneg_of_isDelaunay hl hdel hlink j)

/-- Under a Delaunay PL metric `l` on `T`, `discreteLaplacian (cotanConductance T l) f i` agrees
with `weightedLaplacian T.oneSkeleton (cotanWeight T l) f i` at every interior vertex `i`. -/
theorem discreteLaplacian_cotanConductance_eq_weightedLaplacian {V : Type*}
    {T : AbstractSimplicialComplex V} {l : V → V → ℝ} (hl : IsPLMetric T l)
    (hdel : IsDelaunay T l) {i : V} (hlink : (T.vertexLink i).IsLinkCycle) (f : V → ℝ) :
    discreteLaplacian (cotanConductance T l) f i =
      weightedLaplacian T.oneSkeleton (cotanWeight T l) f i :=
  (weightedLaplacian_eq_discreteLaplacian
    (fun j _ ↦ (cotanConductance_coe_eq_cotanWeight_of_isDelaunay hl hdel hlink j).symm)
    (fun _ hna ↦ cotanConductance_eq_zero_of_not_adj l hna) f).symm

/-- Under a Delaunay PL metric `l` on `T`, `discreteLaplacian (cotanConductance T l) f i` equals the
finsum over `T.oneSkeleton`-neighbors of `i` weighted by `cotanWeight T l` at every interior vertex
`i` (`IsLinkCycle`). -/
theorem discreteLaplacian_cotanConductance_eq_finsum_adj {V : Type*}
    {T : AbstractSimplicialComplex V} {l : V → V → ℝ} (hl : IsPLMetric T l)
    (hdel : IsDelaunay T l) {i : V} (hlink : (T.vertexLink i).IsLinkCycle) (f : V → ℝ) :
    discreteLaplacian (cotanConductance T l) f i =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, cotanWeight T l i j.1 * (f j.1 - f i) :=
  discreteLaplacian_cotanConductance_eq_weightedLaplacian hl hdel hlink f

/-- Under a Delaunay PL metric `l` on a triangulated surface with cyclic vertex links,
`IsDiscreteHarmonic (cotanConductance T l) f` is equivalent to pointwise
`IsWeightedHarmonicAt T.oneSkeleton (cotanWeight T l) f i` at every vertex `i : V`. -/
theorem isDiscreteHarmonic_cotanConductance_iff {V : Type*}
    {T : AbstractSimplicialComplex V} {l : V → V → ℝ} (hl : IsPLMetric T l)
    (hdel : IsDelaunay T l) (hlink : ∀ v : V, (T.vertexLink v).IsLinkCycle) (f : V → ℝ) :
    IsDiscreteHarmonic (cotanConductance T l) f ↔
      ∀ i : V, IsWeightedHarmonicAt T.oneSkeleton (cotanWeight T l) f i :=
  isDiscreteHarmonic_iff_forall_isWeightedHarmonicAt
    (fun i j _ ↦ (cotanConductance_coe_eq_cotanWeight_of_isDelaunay hl hdel (hlink i) j).symm)
    (fun _ _ hna ↦ cotanConductance_eq_zero_of_not_adj l hna) f

/-- Whenever `l` is symmetric and every vertex link of `T` is finite, `cotanConductance T l` is a
locally finite conductance network. -/
theorem isLocallyFiniteConductance_cotanConductance {V : Type*}
    {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl_symm : ∀ a b : V, l a b = l b a) (hfin : ∀ i : V, (T.vertexLink i).IsFinite) :
    IsLocallyFiniteConductance (cotanConductance T l) := by
  rw [isLocallyFiniteConductance_iff, isConductanceNetwork_iff]
  refine ⟨fun x y ↦ by simp only [cotanConductance_apply, cotanWeight_symm T hl_symm x y],
    fun x ↦ (hfin x).subset fun y hy ↦ by_contra fun hnot ↦
      (Function.mem_support.mp hy) (cotanConductance_eq_zero_of_not_adj l
        (by simpa [T.mem_vertices_vertexLink_iff] using hnot))⟩

/-- Under a `δ`-uniformly Delaunay PL metric `l` on a triangulated surface with cyclic vertex
links, every edge of `T.oneSkeleton` has strictly positive cotangent weight, so the
positive-conductance support graph of `cotanConductance T l` equals `T.oneSkeleton`. -/
theorem conductanceSupportGraph_cotanConductance_eq_oneSkeleton {V : Type*}
    {T : AbstractSimplicialComplex V} {l : V → V → ℝ} {δ : ℝ}
    (hl : IsPLMetric T l) (hdel : IsUniformlyDelaunay T l δ)
    (hlink : ∀ i : V, (T.vertexLink i).IsLinkCycle) :
    conductanceSupportGraph (cotanConductance T l) = T.oneSkeleton := by
  refine le_antisymm (conductanceSupportGraph_cotanConductance_le T l) fun i j hadj ↦ ?_
  rw [conductanceSupportGraph_adj, cotanConductance_apply]
  exact ⟨hadj.ne, Or.inl (Real.toNNReal_pos.mpr
    (cotanWeight_pos_of_isUniformlyDelaunay hl hdel (hlink i) hadj))⟩

end CotangentConductance

/-! ### 5. Discrete Liouville Theorems for Bounded Conductances and Uniformly Delaunay Metrics -/

section DiscreteLiouville

private lemma cot_le_cot_of_mem_Ico {ε' θ : ℝ} (hε' : 0 < ε') (hε'_le : ε' ≤ Real.pi / 2)
    (hθ_ge : ε' ≤ θ) (hθ_lt : θ < Real.pi) : Real.cot θ ≤ Real.cot ε' := by
  have hsin_ε := Real.sin_pos_of_pos_of_lt_pi hε' (by linarith [Real.pi_pos])
  have hcos_ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hε'_le⟩
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  exact (le_or_gt θ (Real.pi / 2)).elim
    (fun hhalf ↦ div_le_div₀ hcos_ε (Real.cos_le_cos_of_nonneg_of_le_pi hε'.le
      (by linarith [Real.pi_pos]) hθ_ge) hsin_ε
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf hθ_ge))
    fun hhalf ↦ (div_nonpos_of_nonpos_of_nonneg (Real.cos_nonpos_of_pi_div_two_le_of_le
      hhalf.le (by linarith)) (Real.sin_pos_of_pos_of_lt_pi (hε'.trans_le hθ_ge) hθ_lt).le).trans
      (div_nonneg hcos_ε hsin_ε.le)

private lemma infVertexConductance_le_of_edge_le {V : Type*}
    {T : AbstractSimplicialComplex V} {φ₀ : T.Realization → ℂ} {ε₀ M : ℝ}
    (hsurf : IsLocallyFiniteSurface T) (hφ₀ : IsGeodesicHomeomorphism T φ₀)
    (hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ₀) ε₀) (hM : 0 ≤ M)
    {c : V → V → ℝ≥0} (hzero : ∀ v w : V, ¬ T.oneSkeleton.Adj v w → c v w = 0)
    (hle : ∀ v w : V, T.oneSkeleton.Adj v w → (c v w : ℝ) ≤ M) (v : V) :
    infVertexConductance c v ≤ (2 * Real.pi / ε₀) * M := by
  classical
  have hfin_v := (isLinkCycle_iff.mp
    (hφ₀.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex hsurf v)).1
  rw [infVertexConductance_eq_sum c v fun w hw ↦ by_contra fun hnot ↦
    hw (hzero v w fun hadj ↦ hnot (hfin_v.mem_toFinset.mpr
      (T.mem_vertices_vertexLink_iff.mpr hadj)))]
  calc ∑ w ∈ hfin_v.toFinset, (c v w : ℝ)
      ≤ ∑ _w ∈ hfin_v.toFinset, M := Finset.sum_le_sum fun w hw ↦
        hle v w (T.mem_vertices_vertexLink_iff.mp (hfin_v.mem_toFinset.mp hw))
    _ = ((T.vertexLink v).vertices.ncard : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin_v]
    _ ≤ (2 * Real.pi / ε₀) * M := mul_le_mul_of_nonneg_right
        (hφ₀.card_neighbors_le_two_pi_div Complex.finrank_real_complex hsurf hnd₀ v) hM

private lemma infVertexConductance_cotanConductance_le {V : Type*}
    {T : AbstractSimplicialComplex V} {φ₀ : T.Realization → ℂ} {ε₀ : ℝ}
    (hsurf : IsLocallyFiniteSurface T) (hφ₀ : IsGeodesicHomeomorphism T φ₀)
    (hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ₀) ε₀)
    {l : V → V → ℝ} (hl : IsPLMetric T l) {ε : ℝ} (hnd : IsUniformlyNondegenerate T l ε) :
    ∃ C > 0, ∀ v : V, infVertexConductance (cotanConductance T l) v ≤ C := by
  let ε' : ℝ := min ε (Real.pi / 3); have hε' : 0 < ε' := lt_min hnd.1 (by positivity)
  have hε'_le : ε' ≤ Real.pi / 2 := (min_le_right _ _).trans (by linarith [Real.pi_pos])
  have hcot_pos : 0 < Real.cot ε' := Real.cot_eq_cos_div_sin ε' ▸ div_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])⟩)
    (Real.sin_pos_of_pos_of_lt_pi hε' (by linarith [Real.pi_pos]))
  refine ⟨(2 * Real.pi / ε₀) * Real.cot ε', mul_pos (div_pos (by positivity) hnd₀.1) hcot_pos,
    infVertexConductance_le_of_edge_le hsurf hφ₀ hnd₀ hcot_pos.le
      (fun _ _ ↦ cotanConductance_eq_zero_of_not_adj l) fun v w hadj ↦ ?_⟩
  have hlink_v := hφ₀.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex hsurf v
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_lk, _, _⟩ := exists_cyclic_enum_triangles hlink_v
  have hm0 : 0 < m := by omega
  obtain ⟨r, rfl⟩ := hverts ▸ T.mem_vertices_vertexLink_iff.mpr hadj
  have ht1 := isTriangle_prev_of_link hm0 hadj_lk r
  have ht2 := isTriangle_next_of_link hm0 hadj_lk r
  have h1 := cot_le_cot_of_mem_Ico hε' hε'_le ((min_le_left _ _).trans (hnd.2 _ _ _ ht1.rot'))
    (triAngle_lt_pi hl ht1.rot')
  have h2 := cot_le_cot_of_mem_Ico hε' hε'_le ((min_le_left _ _).trans (hnd.2 _ _ _ ht2.rot'))
    (triAngle_lt_pi hl ht2.rot')
  rw [cotanConductance_apply, Real.coe_toNNReal',
    cotanWeight_eq_half_add_cyclic l hm c hc_inj hverts hadj_lk r]
  exact max_le (by linarith) hcot_pos.le

private lemma isBounded_range_of_exists_abs_le {V : Type*} {f : V → ℝ}
    (hbdd : ∃ B : ℝ, ∀ v : V, |f v| ≤ B) : Bornology.IsBounded (Set.range f) := by
  obtain ⟨B, hB⟩ := hbdd; rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨B, ?_⟩; rintro _ ⟨v, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hB v

/-- Discrete Liouville theorem for bounded conductances: on any locally finite triangulated surface
`T` admitting a planar geodesic homeomorphism `φ₀ : T.Realization → ℂ` whose induced PL metric is
`ε₀`-uniformly nondegenerate, every connected locally finite conductance network `c` supported on
`T.oneSkeleton` with uniformly bounded vertex conductances satisfies `HasLiouvilleProperty c`. -/
theorem discrete_liouville_of_bounded_conductance {V : Type*} {T : AbstractSimplicialComplex V}
    {φ₀ : T.Realization → ℂ} {ε₀ : ℝ} (hsurf : IsLocallyFiniteSurface T)
    (hφ₀ : IsGeodesicHomeomorphism T φ₀)
    (hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ₀) ε₀) {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (hconn : (conductanceSupportGraph c).Connected)
    (hle : conductanceSupportGraph c ≤ T.oneSkeleton) {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ v : V, infVertexConductance c v ≤ C) : HasLiouvilleProperty c :=
  hasLiouvilleProperty_of_isVELParabolic hc hconn hle hCpos hC
    (isVELParabolic_of_geodesicHomeomorphism hsurf hφ₀ hnd₀)

/-- Discrete Liouville theorem for positive upper-bounded symmetric edge weights: on any locally
finite triangulated surface `T` admitting an `ε₀`-uniformly nondegenerate planar geodesic
homeomorphism `φ₀ : T.Realization → ℂ`, if `μ : V → V → ℝ` is symmetric, strictly positive, and
uniformly bounded above by `M` on edges of `T.oneSkeleton`, then every bounded function `f : V → ℝ`
that is `μ`-harmonic at every vertex is constant. -/
theorem discrete_liouville_of_bounded_weights {V : Type*} {T : AbstractSimplicialComplex V}
    {φ₀ : T.Realization → ℂ} {ε₀ : ℝ} (hsurf : IsLocallyFiniteSurface T)
    (hφ₀ : IsGeodesicHomeomorphism T φ₀)
    (hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ₀) ε₀) {μ : V → V → ℝ}
    (hμ_symm : ∀ a b : V, T.oneSkeleton.Adj a b → μ a b = μ b a) {M : ℝ}
    (hμ_pos : ∀ a b : V, T.oneSkeleton.Adj a b → 0 < μ a b)
    (hμ_le : ∀ a b : V, T.oneSkeleton.Adj a b → μ a b ≤ M) {f : V → ℝ}
    (hbdd : ∃ B : ℝ, ∀ v : V, |f v| ≤ B)
    (hharm : ∀ i : V, IsWeightedHarmonicAt T.oneSkeleton μ f i) : ∀ u v : V, f u = f v := by
  classical
  have hlink (v : V) := hφ₀.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex
    hsurf v
  obtain ⟨v₀⟩ := hφ₀.nonempty_vertices
  obtain ⟨m₀, hm₀, cyc₀, _, _, _, hspoke₀, _⟩ := exists_cyclic_enum_triangles (hlink v₀)
  have hadj₀ : T.oneSkeleton.Adj v₀ (cyc₀ ⟨0, by omega⟩) := hspoke₀ ⟨0, by omega⟩
  have hM_pos : 0 < M := (hμ_pos _ _ hadj₀).trans_le (hμ_le _ _ hadj₀)
  let c : V → V → ℝ≥0 := fun a b ↦ if T.oneSkeleton.Adj a b then Real.toNNReal (μ a b) else 0
  have hc_pos {a b : V} (hab : T.oneSkeleton.Adj a b) : c a b = (μ a b).toNNReal := by
    dsimp [c]; split_ifs; rfl
  have hc_neg {a b : V} (hab : ¬ T.oneSkeleton.Adj a b) : c a b = 0 := by dsimp [c]; split_ifs; rfl
  have hc : IsLocallyFiniteConductance c := by
    rw [isLocallyFiniteConductance_iff, isConductanceNetwork_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ (isLinkCycle_iff.mp (hlink x)).1.subset fun y hy ↦
      T.mem_vertices_vertexLink_iff.mpr (by_contra fun hna ↦ (Function.mem_support.mp hy)
        (hc_neg hna))⟩
    by_cases hxy : T.oneSkeleton.Adj x y
    · rw [hc_pos hxy, hc_pos hxy.symm, hμ_symm x y hxy]
    · rw [hc_neg hxy, hc_neg fun h ↦ hxy h.symm]
  have hsupp_eq : conductanceSupportGraph c = T.oneSkeleton := le_antisymm
    (fun x y hxy ↦ by
      rw [conductanceSupportGraph_adj] at hxy; by_contra hna; rcases hxy.2 with h | h
      · rw [hc_neg hna] at h; exact lt_irrefl 0 h
      · rw [hc_neg fun hs ↦ hna hs.symm] at h; exact lt_irrefl 0 h)
    fun x y hxy ↦ (conductanceSupportGraph_adj _ _ _).mpr
      ⟨hxy.ne, Or.inl (by rw [hc_pos hxy, Real.toNNReal_pos]; exact hμ_pos x y hxy)⟩
  have hliouv := discrete_liouville_of_bounded_conductance hsurf hφ₀ hnd₀ hc
    (hsupp_eq.symm ▸ hφ₀.connected_oneSkeleton) hsupp_eq.le
    (mul_pos (div_pos (by positivity) hnd₀.1) hM_pos)
    (infVertexConductance_le_of_edge_le hsurf hφ₀ hnd₀ hM_pos.le (fun _ _ ↦ hc_neg) fun v w hadj ↦
      by rw [hc_pos hadj, Real.coe_toNNReal _ (hμ_pos v w hadj).le]; exact hμ_le _ _ hadj)
  have hharm_c : IsDiscreteHarmonic c f := (isDiscreteHarmonic_iff_forall_isWeightedHarmonicAt
    (fun i j hij ↦ by rw [hc_pos hij, Real.coe_toNNReal _ (hμ_pos i j hij).le])
    (fun _ _ hna ↦ hc_neg hna) f).mpr hharm
  exact hasLiouvilleProperty_iff.mp hliouv f hharm_c (isBounded_range_of_exists_abs_le hbdd)

/-- On any locally finite triangulated surface `T` admitting an `ε₀`-uniformly nondegenerate planar
geodesic homeomorphism `φ₀ : T.Realization → ℂ`, and for any `ε`-uniformly nondegenerate,
`δ`-uniformly Delaunay PL metric `l` on `T`, `HasLiouvilleProperty (cotanConductance T l)` holds. -/
theorem hasLiouvilleProperty_cotanConductance_of_uniformlyDelaunay {V : Type*}
    {T : AbstractSimplicialComplex V} {φ₀ : T.Realization → ℂ} {ε₀ : ℝ}
    (hsurf : IsLocallyFiniteSurface T) (hφ₀ : IsGeodesicHomeomorphism T φ₀)
    (hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ₀) ε₀) {l : V → V → ℝ} {ε δ : ℝ}
    (hl : IsPLMetric T l) (hnd : IsUniformlyNondegenerate T l ε)
    (hdel : IsUniformlyDelaunay T l δ) : HasLiouvilleProperty (cotanConductance T l) := by
  have hlink (v : V) := hφ₀.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex
    hsurf v
  have hsupp := conductanceSupportGraph_cotanConductance_eq_oneSkeleton hl hdel hlink
  obtain ⟨C, hCpos, hC⟩ := infVertexConductance_cotanConductance_le hsurf hφ₀ hnd₀ hl hnd
  exact discrete_liouville_of_bounded_conductance hsurf hφ₀ hnd₀
    (isLocallyFiniteConductance_cotanConductance hl.symm fun v ↦ (isLinkCycle_iff.mp (hlink v)).1)
    (hsupp.symm ▸ hφ₀.connected_oneSkeleton)
    (conductanceSupportGraph_cotanConductance_le T l) hCpos hC

/-- Discrete Liouville theorem for uniformly Delaunay cotangent networks: on any locally finite
triangulated surface `T` admitting an `ε₀`-uniformly nondegenerate planar geodesic homeomorphism
`φ₀ : T.Realization → ℂ`, and any `ε`-uniformly nondegenerate, `δ`-uniformly Delaunay PL metric `l`
on `T`, every bounded `cotanWeight T l`-harmonic function `f : V → ℝ` is constant. -/
theorem discrete_liouville_of_uniformlyDelaunay {V : Type*} {T : AbstractSimplicialComplex V}
    {φ₀ : T.Realization → ℂ} {ε₀ : ℝ} (hsurf : IsLocallyFiniteSurface T)
    (hφ₀ : IsGeodesicHomeomorphism T φ₀) (hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ₀) ε₀)
    {l : V → V → ℝ} {ε δ : ℝ} (hl : IsPLMetric T l) (hnd : IsUniformlyNondegenerate T l ε)
    (hdel : IsUniformlyDelaunay T l δ) {f : V → ℝ} (hbdd : ∃ B : ℝ, ∀ v : V, |f v| ≤ B)
    (hharm : ∀ i : V, IsWeightedHarmonicAt T.oneSkeleton (cotanWeight T l) f i) :
    ∀ u v : V, f u = f v := by
  have hlink (v : V) := hφ₀.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex
    hsurf v
  exact hasLiouvilleProperty_iff.mp
    (hasLiouvilleProperty_cotanConductance_of_uniformlyDelaunay hsurf hφ₀ hnd₀ hl hnd hdel) f
    ((isDiscreteHarmonic_cotanConductance_iff hl hdel.isDelaunay hlink f).mpr hharm)
    (isBounded_range_of_exists_abs_le hbdd)
end DiscreteLiouville
end Papers.arxiv_2208_04304
