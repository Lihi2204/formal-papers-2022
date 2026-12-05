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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Uniform $1$-Ring Star Separation Bounds

This module formalizes, in Lean with standard axioms, the explicit positive star-separation
constant `starSepConst ε` and uniform $1$-ring boundary and triangle separation lower bounds for
planar geodesic embeddings `IsGeodesicEmbedding T φ` at interior vertices (`IsLinkCycle`) under
uniform angle nondegeneracy, building on `PaperLib.Geometry.DiscreteConformal.GeodesicStar`.

## Main declarations

- Star-separation constant: `Papers.«arxiv-2208.04304».starSepConst`,
  `Papers.«arxiv-2208.04304».starSepConst_def`, `Papers.«arxiv-2208.04304».starSepConst_pos`.
- Topological interior of embedded $1$-rings:
  `Papers.«arxiv-2208.04304».image_openStar_eq_interior_image_closedStar`.
- Triangle star-separation bounds: `Papers.«arxiv-2208.04304».star_sep_of_incident_angles_ge`,
  `Papers.«arxiv-2208.04304».star_sep_of_isLinkCycle_vertex`,
  `Papers.«arxiv-2208.04304».star_sep_of_uniformlyNondegenerate`,
  `Papers.«arxiv-2208.04304».exists_star_sep_const_of_uniformlyNondegenerate`,
  `Papers.«arxiv-2208.04304».exists_star_sep_infDist_of_uniformlyNondegenerate`,
  `Papers.«arxiv-2208.04304».exists_star_sep_infEdist_of_uniformlyNondegenerate`.
- Spoke-length $1$-ring boundary separation bounds:
  `Papers.«arxiv-2208.04304».star_sep_spoke_of_incident_angles_ge`,
  `Papers.«arxiv-2208.04304».star_sep_spoke_of_notMem_image_openStar`,
  `Papers.«arxiv-2208.04304».star_sep_spoke_of_mem_frontier_image_closedStar`,
  `Papers.«arxiv-2208.04304».star_sep_spoke_infDist_of_uniformlyNondegenerate`,
  `Papers.«arxiv-2208.04304».star_sep_spoke_infEdist_of_uniformlyNondegenerate`.

## Source correspondence

- `Delaunay.tex` (`arXiv:2208.04304v1`), Section 4, lines 284–288:
  uniform $1$-ring star-separation prerequisite for the conformal-modulus boundedness lemma
  `\label{boundedness}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Real

/-! ### 1. Explicit Star-Separation Constant -/

section StarSeparationConstant

/-- Explicit positive star-separation constant `δ(ε) > 0` depending only on `ε : ℝ`. -/
noncomputable def starSepConst (ε : ℝ) : ℝ :=
  let ε₀ := min ε (Real.pi / 3); let N := Nat.floor (2 * Real.pi / ε₀)
  let α₀ := min (Real.pi / 2) (Real.log (4 / 3) * Real.sin ε₀)
  (Real.sin ε₀) ^ (N + 2) * min (1 / 12 : ℝ) ((1 / 2 : ℝ) * Real.sin α₀)

/-- Definitional unfolding of `starSepConst`. -/
lemma starSepConst_def (ε : ℝ) :
    starSepConst ε =
      (let ε₀ := min ε (Real.pi / 3); let N := Nat.floor (2 * Real.pi / ε₀)
       let α₀ := min (Real.pi / 2) (Real.log (4 / 3) * Real.sin ε₀)
       (Real.sin ε₀) ^ (N + 2) * min (1 / 12 : ℝ) ((1 / 2 : ℝ) * Real.sin α₀)) := rfl

/-- For every `ε > 0`, the star-separation constant `starSepConst ε` is strictly positive. -/
lemma starSepConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < starSepConst ε := by
  dsimp only [starSepConst]; set ε₀ : ℝ := min ε (Real.pi / 3)
  have hsin_ε₀ : 0 < Real.sin ε₀ := Real.sin_pos_of_pos_of_lt_pi (lt_min hε (by positivity))
    (by linarith [min_le_right ε (Real.pi / 3), Real.pi_pos])
  set α₀ : ℝ := min (Real.pi / 2) (Real.log (4 / 3) * Real.sin ε₀)
  have hsin_α₀ : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi
    (lt_min (by positivity) (mul_pos (Real.log_pos (by norm_num)) hsin_ε₀))
    (by linarith [min_le_left (Real.pi / 2) (Real.log (4 / 3) * Real.sin ε₀), Real.pi_pos])
  exact mul_pos (pow_pos hsin_ε₀ _) (lt_min (by norm_num) (mul_pos (by norm_num) hsin_α₀))

end StarSeparationConstant

/-! ### 2. Topological Interior of Embedded $1$-Ring Stars -/

section OpenStarInterior

/-- Under a planar geodesic embedding `φ : T.Realization → ℂ`, the image of the open star of any
interior vertex (`(T.vertexLink i).IsLinkCycle`) equals `interior (φ '' closedStar T i)`. -/
theorem image_openStar_eq_interior_image_closedStar {V : Type*}
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle) :
    φ '' openStar T i = interior (φ '' closedStar T i) := by
  classical
  refine Set.Subset.antisymm
    (hφ.image_openStar_subset_interior_image_closedStar Complex.finrank_real_complex hlink) ?_
  intro y hy; set o : ℂ := φ (T.vertex i)
  by_cases hyo : y = o; · exact hyo ▸ ⟨T.vertex i, vertex_mem_openStar T i, rfl⟩
  have hyo_pos : 0 < ‖y - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyo)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  set η : ℝ := δ / (2 * ‖y - o‖); have hη_pos : 0 < η := by positivity
  set z : ℂ := o + (1 + η) • (y - o)
  have hz_mem : z ∈ φ '' closedStar T i := interior_subset (hball (Metric.mem_ball.mpr <| by
    rw [dist_eq_norm, show z - y = η • (y - o) by simp only [z]; module, norm_smul,
      Real.norm_of_nonneg hη_pos.le, show η * ‖y - o‖ = δ / 2 by dsimp [η]; field_simp]; linarith))
  obtain ⟨x, ⟨σ, hσ_T, hi_σ, hx_supp⟩, hzx⟩ := hz_mem
  obtain ⟨m, hm, c, -, hverts, hadj, -, htri_r⟩ := exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  obtain ⟨r, hσ_sub⟩ : ∃ r : Fin m, σ ⊆ {i, c r, c (nxt r)} := by
    by_cases hne : (σ.erase i).Nonempty
    · have hlk : σ.erase i ∈ T.vertexLink i := T.mem_vertexLink_iff.mpr
        ⟨hne, Finset.notMem_erase i σ, by rw [Finset.insert_erase hi_σ]; exact hσ_T⟩
      obtain ⟨ρ, hρ_mem, hsub_ρ, hρ_card⟩ := (isLinkCycle_iff.mp hlink).2.1.exists_coface hlk
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hρ_card
      have hadj_uw := PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huw, hρ_mem⟩
      obtain ⟨p, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_uw.symm
      obtain ⟨q, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_uw
      have hins : σ ⊆ {i, c p, c q} :=
        Finset.insert_erase hi_σ ▸ Finset.insert_subset_insert i hsub_ρ
      rcases (cycAdj_iff_eq_next_or_prev hm0 p q).mp ((hadj p q).mp hadj_uw) with rfl | rfl
      · exact ⟨p, hins⟩
      · exact ⟨cycPrev hm0 p, hins.trans fun v hv ↦ by
          simp only [nxt, cycNext_cycPrev, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto⟩
    · exact ⟨⟨0, hm0⟩, fun v hv ↦ if hvi : v = i then by simp [hvi]
        else absurd ⟨v, Finset.mem_erase.mpr ⟨hvi, hv⟩⟩ hne⟩
  have htri := htri_r r; have hdet := hφ.triangleDet_ne_zero htri
  have hz_conv : z ∈ convexHull ℝ ({o, φ (T.vertex (c r)), φ (T.vertex (c (nxt r)))} : Set ℂ) := by
    rw [← hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri
      (isTriangle_iff.mp htri).2.2.2 (by simp)]; exact ⟨x, hx_supp.trans hσ_sub, hzx⟩
  obtain ⟨u, hu_std, hu_eq⟩ :=
    (TauCeti.Green.affineMap_image_standardTriangle _ _ _ hdet).symm ▸ hz_conv
  obtain ⟨hu_re, hu_im, hu_sum⟩ := TauCeti.Green.mem_standardTriangle.mp hu_std
  have hz_sub : z - o = u.re • (φ (T.vertex (c r)) - o) +
      u.im • (φ (T.vertex (c (nxt r))) - o) := by
    rw [← hu_eq, TauCeti.Green.affineMap_apply]
    conv_lhs => rw [show u = u.re • (1 : ℂ) + u.im • Complex.I by apply Complex.ext <;> simp]
    simp only [ContinuousLinearEquiv.coe_coe, map_add, map_smul,
      TauCeti.Green.triangleCoordinates_one, TauCeti.Green.triangleCoordinates_I]; abel
  set s : ℝ := u.re / (1 + η); set t : ℝ := u.im / (1 + η)
  have hs_nn : 0 ≤ s := div_nonneg hu_re (by positivity)
  have ht_nn : 0 ≤ t := div_nonneg hu_im (by positivity)
  have hst_lt : s + t < 1 := by
    rw [show s + t = (u.re + u.im) / (1 + η) by dsimp [s, t]; ring, div_lt_one (by positivity)]
    linarith
  have hy_sub : y - o = s • (φ (T.vertex (c r)) - o) + t • (φ (T.vertex (c (nxt r))) - o) := by
    have h1 := congrArg (fun w : ℂ ↦ ((1 + η)⁻¹ : ℝ) • w) (show (1 + η) • (y - o) =
      u.re • (φ (T.vertex (c r)) - o) + u.im • (φ (T.vertex (c (nxt r))) - o) by
        rw [← hz_sub]; simp [z])
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (by positivity : (1 + η) ≠ 0), one_smul] at h1
    simpa only [s, t, div_eq_inv_mul] using h1
  have hedge_in {b : V} (hadj_ib : T.oneSkeleton.Adj i b) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
      (hy_b : y - o = ξ • (φ (T.vertex b) - o)) : y ∈ φ '' openStar T i := by
    have hy_seg : y ∈ segment ℝ (φ (T.vertex i)) (φ (T.vertex b)) :=
      ⟨1 - ξ, ξ, by linarith, hξ0.le, sub_add_cancel 1 ξ, by
        rw [show (1 - ξ) • φ (T.vertex i) + ξ • φ (T.vertex b) = o + ξ • (φ (T.vertex b) - o) by
          change (1 - ξ) • o + _ = _; module, ← hy_b, add_sub_cancel]⟩
    obtain ⟨w, hw_cl, hwy⟩ := (hφ.image_closedSimplex_of_adj hadj_ib).symm ▸ hy_seg
    refine ⟨w, lt_of_le_of_ne (Realization.nonneg T w i) fun hi0 ↦ ?_, hwy⟩
    have hsupp_b : w.1.support ⊆ {b} := fun q hq ↦
      (Finset.mem_insert.mp (hw_cl hq)).elim
        (fun hqi ↦ absurd (Finsupp.mem_support_iff.mp hq) (by simp [hqi, hi0])) id
    have hsum_w := Realization.sum_eq_one T w
    rw [Finsupp.sum, Finset.sum_subset hsupp_b (fun q _ hq ↦ Finsupp.notMem_support_iff.mp hq),
      Finset.sum_singleton] at hsum_w
    rw [(Realization.eq_vertex_iff T w b).mpr hsum_w] at hwy
    have hvb_ne := sub_ne_zero.mpr (hφ.injective.ne (T.vertex_injective.ne hadj_ib.ne.symm))
    exact absurd (smul_eq_zero.mp (show (1 - ξ) • (φ (T.vertex b) - o) = 0 by
      rw [sub_smul, one_smul, ← hy_b, ← hwy]; abel)) (by push Not; exact ⟨by linarith, hvb_ne⟩)
  by_cases hs0 : s = 0
  · by_cases ht0 : t = 0
    · rw [hs0, ht0, zero_smul, zero_smul, add_zero] at hy_sub
      exact absurd (sub_eq_zero.mp hy_sub) hyo
    · exact hedge_in htri.adj_13 (lt_of_le_of_ne ht_nn (Ne.symm ht0)) (by linarith)
        (by simpa [hs0] using hy_sub)
  · by_cases ht0 : t = 0
    · exact hedge_in htri.adj_12 (lt_of_le_of_ne hs_nn (Ne.symm hs0)) (by linarith)
        (by simpa [ht0] using hy_sub)
    · let U : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1}
      have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
      have hy_int : y ∈ interior (convexHull ℝ
          ({o, φ (T.vertex (c r)), φ (T.vertex (c (nxt r)))} : Set ℂ)) := by
        rw [← TauCeti.Green.affineMap_image_interior_standardTriangle _ _ _ hdet]
        refine ⟨⟨s, t⟩, interior_maximal (fun w (hw : w ∈ U) ↦
          TauCeti.Green.mem_standardTriangle.mpr ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩) hU
          ⟨lt_of_le_of_ne hs_nn (Ne.symm hs0), lt_of_le_of_ne ht_nn (Ne.symm ht0), hst_lt⟩, ?_⟩
        rw [TauCeti.Green.affineMap_apply,
          show (⟨s, t⟩ : ℂ) = s • (1 : ℂ) + t • Complex.I by apply Complex.ext <;> simp,
          map_add, map_smul, map_smul]
        simp only [ContinuousLinearEquiv.coe_coe, TauCeti.Green.triangleCoordinates_one,
          TauCeti.Green.triangleCoordinates_I]
        rw [show y = o + (y - o) by abel, hy_sub]; abel
      obtain ⟨w, hw_op, hwy⟩ := (hφ.image_openSimplex_eq_interior_convexHull
        Complex.finrank_real_complex htri (isTriangle_iff.mp htri).2.2.2 (by simp)).symm ▸ hy_int
      exact ⟨w, lt_of_le_of_ne (Realization.nonneg T w i) fun hi0 ↦
        Finsupp.mem_support_iff.mp (hw_op ▸ by simp : i ∈ w.1.support) hi0.symm, hwy⟩

end OpenStarInterior

/-! ### 3. Polar Fan Envelope and Lipschitz Sector Geometry -/

section PolarStarGeometry

private lemma inner_neg_I_mul_eq_triangleDet (a b : ℂ) :
    inner ℝ (-Complex.I * a) b = TauCeti.Green.triangleDet 0 b a := by
  rw [Complex.inner, TauCeti.Green.triangleDet_def]
  simp only [sub_zero, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring

private lemma sin_ge_sin_of_ge_of_le_pi_sub {ε θ : ℝ} (hε : 0 ≤ ε)
    (h1 : ε ≤ θ) (h2 : θ ≤ Real.pi - ε) : Real.sin ε ≤ Real.sin θ := by
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle h1
  · exact Real.sin_pi_sub θ ▸ Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

private lemma sin_add_le_sin_add_sin {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ Real.pi) : Real.sin (x + y) ≤ Real.sin x + Real.sin y := by
  rw [Real.sin_add]
  nlinarith [Real.cos_le_one x, Real.cos_le_one y, Real.sin_nonneg_of_nonneg_of_le_pi hx
    (by linarith), Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith)]

private lemma unit_ray_convex_comb (u₀ : ℂ) (a b θ : ℝ) :
    (Real.sin (b - a) : ℝ) • (u₀ * Complex.exp (↑θ * Complex.I)) =
      (Real.sin (b - θ) : ℝ) • (u₀ * Complex.exp (↑a * Complex.I)) +
        (Real.sin (θ - a) : ℝ) • (u₀ * Complex.exp (↑b * Complex.I)) := by
  have hre : (Real.sin (b - a) : ℂ) =
      (Real.sin (b - θ) : ℂ) * Complex.exp (↑(a - θ) * Complex.I) +
        (Real.sin (θ - a) : ℂ) * Complex.exp (↑(b - θ) * Complex.I) := by
    apply Complex.ext <;>
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · rw [show a - θ = -(θ - a) by ring, Real.cos_neg,
        show b - a = (b - θ) + (θ - a) by ring, Real.sin_add]; ring
    · rw [show a - θ = -(θ - a) by ring, Real.sin_neg]; ring
  have hm := congrArg (fun z : ℂ ↦ u₀ * (Complex.exp (↑θ * Complex.I) * z)) hre
  simp only [mul_add, mul_left_comm (Complex.exp (↑θ * Complex.I)), ← Complex.exp_add,
    ← add_mul, ← Complex.ofReal_add, show θ + (a - θ) = a by ring,
    show θ + (b - θ) = b by ring] at hm
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; linear_combination hm

private lemma convexHull_triple_diam_le (a b c : ℂ) :
    Metric.diam (convexHull ℝ ({a, b, c} : Set ℂ)) ≤
      max (dist a b) (max (dist b c) (dist c a)) := by
  set M : ℝ := max (dist a b) (max (dist b c) (dist c a))
  have hM_nn : 0 ≤ M := le_max_of_le_left dist_nonneg
  have hpair (p q : ℂ) (hp : p ∈ ({a, b, c} : Set ℂ)) (hq : q ∈ ({a, b, c} : Set ℂ)) :
      dist p q ≤ M := by
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
      | exact (dist_self _).le.trans hM_nn | exact le_max_left _ _
      | exact le_max_of_le_right (le_max_left _ _) | exact le_max_of_le_right (le_max_right _ _)
      | (rw [dist_comm]; exact le_max_left _ _)
      | (rw [dist_comm]; exact le_max_of_le_right (le_max_left _ _))
      | (rw [dist_comm]; exact le_max_of_le_right (le_max_right _ _))
  refine Metric.diam_le_of_forall_dist_le hM_nn fun x hx y hy ↦ ?_
  have hy_sub : ({a, b, c} : Set ℂ) ⊆ Metric.closedBall y M := fun p hp ↦ by
    have hym := convexHull_min (fun q hq ↦ by
      rw [Metric.mem_closedBall, dist_comm]; exact hpair p q hp hq) (convex_closedBall p M) hy
    rwa [Metric.mem_closedBall, dist_comm] at hym
  exact Metric.mem_closedBall.mp (convexHull_min hy_sub (convex_closedBall y M) hx)

private lemma spokeUnit_eq_mul_exp' {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j k : V} (htri : IsTriangle T i j k)
    (hdet : 0 < TauCeti.Green.triangleDet 0 (φ (T.vertex j) - φ (T.vertex i))
      (φ (T.vertex k) - φ (T.vertex i))) :
    let u := φ (T.vertex j) - φ (T.vertex i); let v := φ (T.vertex k) - φ (T.vertex i)
    (‖v‖⁻¹ : ℝ) • v = ((‖u‖⁻¹ : ℝ) • u) *
        Complex.exp (↑(triAngle (inducedMetric T φ) i j k) * Complex.I) ∧
      Real.sin (triAngle (inducedMetric T φ) j k i) =
        TauCeti.Green.triangleDet 0 u v / (‖u‖ * ‖v - u‖) ∧
      Real.sin (triAngle (inducedMetric T φ) k i j) =
        TauCeti.Green.triangleDet 0 u v / (‖v‖ * ‖v - u‖) := by
  intro u v
  have hu : 0 < ‖u‖ := hφ.inducedMetric_pos_of_adj htri.adj_12.symm
  have hv : 0 < ‖v‖ := hφ.inducedMetric_pos_of_adj htri.adj_13.symm
  have hij : inducedMetric T φ i j = ‖u‖ := by rw [inducedMetric_symm, inducedMetric_apply]
  have hik : inducedMetric T φ i k = ‖v‖ := by rw [inducedMetric_symm, inducedMetric_apply]
  have hjk : inducedMetric T φ j k = ‖v - u‖ := by
    simp only [inducedMetric_apply, u, v]; rw [norm_sub_rev]; congr 1; abel
  have hnormSq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcos : Real.cos (triAngle (inducedMetric T φ) i j k) =
      (u.re * v.re + u.im * v.im) / (‖u‖ * ‖v‖) := by
    rw [cos_triAngle hφ.isPLMetric_inducedMetric htri, triCosAngle_def, hij, hik, hjk,
      hnormSq (v - u), Complex.sub_re, Complex.sub_im, hnormSq u, hnormSq v]
    have hne : ‖u‖ * ‖v‖ ≠ 0 := (mul_pos hu hv).ne'; field_simp; ring
  have hsin_area {a b c : V} (habc : IsTriangle T a b c)
      (hdet_abc : |TauCeti.Green.triangleDet (φ (T.vertex a)) (φ (T.vertex b))
        (φ (T.vertex c))| = TauCeti.Green.triangleDet 0 u v) :
      Real.sin (triAngle (inducedMetric T φ) a b c) =
        TauCeti.Green.triangleDet 0 u v / (inducedMetric T φ a b * inducedMetric T φ a c) := by
    have ha := hφ.half_abs_triangleDet_eq_triArea habc; rw [hdet_abc, triArea_def] at ha
    rw [eq_div_iff (mul_pos (hφ.isPLMetric_inducedMetric.pos_12 habc)
      (hφ.isPLMetric_inducedMetric.pos_13 habc)).ne']; linarith
  have hsin0 := hsin_area htri (by
    rw [show TauCeti.Green.triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) =
      TauCeti.Green.triangleDet 0 u v by simp [TauCeti.Green.triangleDet_def, u, v],
      abs_of_pos hdet]); rw [hij, hik] at hsin0
  refine ⟨?_, ?_, ?_⟩
  · symm; apply Complex.ext <;>
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hcos, hsin0, TauCeti.Green.triangleDet_def] <;>
      (have h1 := hnormSq u; have hu' : ‖u‖ ≠ 0 := hu.ne'; have hv' : ‖v‖ ≠ 0 := hv.ne';
        field_simp; rw [h1]; ring)
  · have hrot := hsin_area htri.rot (by
      rw [show TauCeti.Green.triangleDet (φ (T.vertex j)) (φ (T.vertex k)) (φ (T.vertex i)) =
        TauCeti.Green.triangleDet 0 u v by simp [TauCeti.Green.triangleDet_def, u, v]; ring,
        abs_of_pos hdet])
    rwa [hjk, inducedMetric_symm, hij, mul_comm] at hrot
  · have hrot' := hsin_area htri.rot' (by
      rw [show TauCeti.Green.triangleDet (φ (T.vertex k)) (φ (T.vertex i)) (φ (T.vertex j)) =
        TauCeti.Green.triangleDet 0 u v by simp [TauCeti.Green.triangleDet_def, u, v]; ring,
        abs_of_pos hdet])
    rwa [inducedMetric_symm (i := k) (j := i), hik, inducedMetric_symm (i := k) (j := j), hjk]
      at hrot'

private lemma sector_radial_bounds {o u₀ v₁ v₂ : ℂ} (hu₀ : ‖u₀‖ = 1)
    (hv₁_pos : 0 < ‖v₁‖) (hv₂_pos : 0 < ‖v₂‖) (hdet : 0 < TauCeti.Green.triangleDet 0 v₁ v₂)
    {ε a b : ℝ} (hε_pos : 0 < ε) (hab_ge : ε ≤ b - a) (hab_le : b - a ≤ Real.pi - ε)
    (hv₁ : v₁ = ‖v₁‖ • (u₀ * Complex.exp (↑a * Complex.I)))
    (hv₂ : v₂ = ‖v₂‖ • (u₀ * Complex.exp (↑b * Complex.I)))
    (hsin₁ : Real.sin ε ≤ TauCeti.Green.triangleDet 0 v₁ v₂ / (‖v₁‖ * ‖v₂ - v₁‖))
    (hsin₂ : Real.sin ε ≤ TauCeti.Green.triangleDet 0 v₁ v₂ / (‖v₂‖ * ‖v₂ - v₁‖)) :
    let d := ‖v₂ - v₁‖; let n := -Complex.I * ((d⁻¹ : ℝ) • (v₂ - v₁))
    let h := TauCeti.Green.triangleDet 0 v₁ v₂ / d
    let R : ℝ → ℝ := fun θ ↦ h / inner ℝ n (u₀ * Complex.exp (↑θ * Complex.I))
    0 < h ∧ min ‖v₁‖ ‖v₂‖ * Real.sin ε ≤ h ∧
      (∀ θ ∈ Set.Icc a b, Real.sin ε ≤ inner ℝ n (u₀ * Complex.exp (↑θ * Complex.I))) ∧
      R a = ‖v₁‖ ∧ R b = ‖v₂‖ ∧ (∀ θ ∈ Set.Icc a b, h ≤ R θ ∧ 0 < R θ) ∧
      ContinuousOn R (Set.Icc a b) ∧
      (∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b,
        |Real.log (R θ₁) - Real.log (R θ₂)| ≤ (1 / Real.sin ε) * |θ₁ - θ₂|) ∧
      (∀ θ ∈ Set.Icc a b, ∀ ρ ∈ Set.Icc 0 (R θ),
        o + ρ • (u₀ * Complex.exp (↑θ * Complex.I)) ∈
          convexHull ℝ ({o, o + v₁, o + v₂} : Set ℂ)) := by
  intro d n h R
  have hd_pos : 0 < d := norm_pos_iff.mpr fun h0 ↦ by
    rw [sub_eq_zero.mp h0] at hdet; simp [TauCeti.Green.triangleDet_def] at hdet; linarith
  have hn_norm : ‖n‖ = 1 := by
    dsimp only [n]; rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  have hh_pos : 0 < h := div_pos hdet hd_pos
  have hh_ge : min ‖v₁‖ ‖v₂‖ * Real.sin ε ≤ h := by
    have h1 := mul_le_mul_of_nonneg_left hsin₁ hv₁_pos.le
    rw [show ‖v₁‖ * (TauCeti.Green.triangleDet 0 v₁ v₂ / (‖v₁‖ * d)) = h by
      dsimp [h, d]; field_simp] at h1
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.sin_nonneg_of_nonneg_of_le_pi hε_pos.le (by linarith))).trans h1
  have hnv (w : ℂ) (hw : TauCeti.Green.triangleDet 0 w (v₂ - v₁) =
      TauCeti.Green.triangleDet 0 v₁ v₂) : inner ℝ n w = h := by
    rw [show n = (d⁻¹ : ℝ) • (-Complex.I * (v₂ - v₁)) by simp [n, Complex.real_smul],
      real_inner_smul_left, inner_neg_I_mul_eq_triangleDet, hw]; dsimp [h]
    rw [div_eq_inv_mul, mul_comm]
  have hnv₁ : inner ℝ n v₁ = h := hnv v₁ (by simp [TauCeti.Green.triangleDet_def]; ring)
  have hnv₂ : inner ℝ n v₂ = h := hnv v₂ (by simp [TauCeti.Green.triangleDet_def]; ring)
  have hn_ray {w : ℂ} {θ : ℝ} (hw : 0 < ‖w‖) (hnw : inner ℝ n w = h)
      (heq : w = ‖w‖ • (u₀ * Complex.exp (↑θ * Complex.I))) :
      inner ℝ n (u₀ * Complex.exp (↑θ * Complex.I)) = h / ‖w‖ := by
    have h1 := congrArg (fun z : ℂ ↦ ‖w‖⁻¹ * inner ℝ n z) heq
    rw [hnw, real_inner_smul_right, inv_mul_cancel_left₀ hw.ne'] at h1
    rw [← h1, div_eq_inv_mul, mul_comm]
  have hna := hn_ray hv₁_pos hnv₁ hv₁; have hnb := hn_ray hv₂_pos hnv₂ hv₂
  have hsin_ε_pos := Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith [Real.pi_pos])
  have hsin_ba_pos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < b - a) (by linarith)
  have hinner_ge : ∀ θ ∈ Set.Icc a b,
      Real.sin ε ≤ inner ℝ n (u₀ * Complex.exp (↑θ * Complex.I)) := fun θ hθ ↦ by
    have hin := congrArg (inner ℝ n) (unit_ray_convex_comb u₀ a b θ)
    simp only [real_inner_smul_right, inner_add_right, hna, hnb] at hin
    have h_a : Real.sin ε ≤ h / ‖v₁‖ := by
      rwa [show h / ‖v₁‖ = TauCeti.Green.triangleDet 0 v₁ v₂ / (‖v₁‖ * d) by dsimp [h, d]; ring]
    have h_b : Real.sin ε ≤ h / ‖v₂‖ := by
      rwa [show h / ‖v₂‖ = TauCeti.Green.triangleDet 0 v₁ v₂ / (‖v₂‖ * d) by dsimp [h, d]; ring]
    have hs1 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
    have hs2 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.1) (by linarith [hθ.2])
    have hadd_sin : Real.sin (b - a) ≤ Real.sin (b - θ) + Real.sin (θ - a) := by
      simpa [show (b - θ) + (θ - a) = b - a by ring] using
        sin_add_le_sin_add_sin (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hθ.1) (by linarith)
    nlinarith
  have hRa : R a = ‖v₁‖ := by
    dsimp only [R]; rw [hna, div_div_eq_mul_div, mul_div_cancel_left₀ _ hh_pos.ne']
  have hRb : R b = ‖v₂‖ := by
    dsimp only [R]; rw [hnb, div_div_eq_mul_div, mul_div_cancel_left₀ _ hh_pos.ne']
  have hR_bd : ∀ θ ∈ Set.Icc a b, h ≤ R θ ∧ 0 < R θ := fun θ hθ ↦ by
    have hin_pos := lt_of_lt_of_le hsin_ε_pos (hinner_ge θ hθ)
    have hcs := abs_real_inner_le_norm n (u₀ * Complex.exp (↑θ * Complex.I))
    rw [hn_norm, norm_mul, hu₀, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one] at hcs
    exact ⟨(le_div_iff₀ hin_pos).mpr (by nlinarith [(abs_le.mp hcs).2]), div_pos hh_pos hin_pos⟩
  have hR_cont : ContinuousOn R (Set.Icc a b) :=
    ContinuousOn.div continuousOn_const ((innerSL ℝ n).continuous.comp (continuous_const.mul
      ((Complex.continuous_ofReal.mul continuous_const).cexp))).continuousOn
      fun θ hθ ↦ (lt_of_lt_of_le hsin_ε_pos (hinner_ge θ hθ)).ne'
  have hlog_lip : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b,
      |Real.log (R θ₁) - Real.log (R θ₂)| ≤ (1 / Real.sin ε) * |θ₁ - θ₂| := fun θ₁ hθ₁ θ₂ hθ₂ ↦ by
    let uFn : ℝ → ℂ := fun θ ↦ u₀ * Complex.exp (↑θ * Complex.I)
    let g : ℝ → ℝ := fun θ ↦ Real.log h - Real.log (inner ℝ n (uFn θ))
    have hg_eq : ∀ θ ∈ Set.Icc a b, g θ = Real.log (R θ) := fun θ hθ ↦
      (Real.log_div hh_pos.ne' (lt_of_lt_of_le hsin_ε_pos (hinner_ge θ hθ)).ne').symm
    have hderiv : ∀ θ ∈ Set.Icc a b,
        HasDerivWithinAt g (-(inner ℝ n (Complex.I * uFn θ) / inner ℝ n (uFn θ)))
          (Set.Icc a b) θ := fun θ hθ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
          (hasDerivAt_id θ)).mul_const Complex.I
      have hu_d : HasDerivAt uFn (Complex.I * uFn θ) θ := by
        simpa [uFn, mul_comm Complex.I, mul_assoc] using h1.cexp.const_mul u₀
      have hin_d : HasDerivAt (fun t : ℝ ↦ inner ℝ n (uFn t)) (inner ℝ n (Complex.I * uFn θ)) θ :=
        (innerSL ℝ n).hasFDerivAt.comp_hasDerivAt θ hu_d
      convert ((hasDerivAt_const θ (Real.log h)).sub
        (hin_d.log (lt_of_lt_of_le hsin_ε_pos (hinner_ge θ hθ)).ne')).hasDerivWithinAt using 1
      ring
    have hbd : ∀ θ ∈ Set.Icc a b,
        ‖-(inner ℝ n (Complex.I * uFn θ) / inner ℝ n (uFn θ))‖ ≤ 1 / Real.sin ε := fun θ hθ ↦ by
      rw [norm_neg, Real.norm_eq_abs, abs_div,
        abs_of_pos (lt_of_lt_of_le hsin_ε_pos (hinner_ge θ hθ))]
      have hcs : |inner ℝ n (Complex.I * uFn θ)| ≤ 1 := by
        simpa [hn_norm, norm_mul, Complex.norm_I, hu₀, Complex.norm_exp_ofReal_mul_I, uFn] using
          abs_real_inner_le_norm n (Complex.I * uFn θ)
      exact div_le_div₀ zero_le_one hcs hsin_ε_pos (hinner_ge θ hθ)
    simpa only [Real.norm_eq_abs, hg_eq θ₁ hθ₁, hg_eq θ₂ hθ₂] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd hθ₂ hθ₁
  have hmem_conv : ∀ θ ∈ Set.Icc a b, ∀ ρ ∈ Set.Icc 0 (R θ),
      o + ρ • (u₀ * Complex.exp (↑θ * Complex.I)) ∈
        convexHull ℝ ({o, o + v₁, o + v₂} : Set ℂ) := fun θ hθ ρ hρ ↦ by
    let uθ := u₀ * Complex.exp (↑θ * Complex.I); have hR_pos := (hR_bd θ hθ).2
    set t₁ : ℝ := R θ * Real.sin (b - θ) / (Real.sin (b - a) * ‖v₁‖)
    set t₂ : ℝ := R θ * Real.sin (θ - a) / (Real.sin (b - a) * ‖v₂‖)
    have hs1_nn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
    have hs2_nn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.1) (by linarith [hθ.2])
    have hvec : R θ • uθ = t₁ • v₁ + t₂ • v₂ := by
      have hc := congrArg (fun z : ℂ ↦ (R θ / Real.sin (b - a)) • z) (unit_ray_convex_comb u₀ a b θ)
      simp only [smul_add, smul_smul] at hc
      rw [show R θ / Real.sin (b - a) * Real.sin (b - a) = R θ by field_simp] at hc
      rw [hc, hv₁, hv₂, smul_smul, smul_smul]; congr 2 <;> [dsimp [t₁]; dsimp [t₂]] <;> field_simp
    have ht_sum : t₁ + t₂ = 1 := by
      have hin := congrArg (inner ℝ n) hvec
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hnv₁, hnv₂, div_mul_cancel₀ _ (lt_of_lt_of_le hsin_ε_pos (hinner_ge θ hθ)).ne',
        ← add_mul] at hin
      exact mul_right_cancel₀ hh_pos.ne' (by linarith)
    have hseg : o + R θ • uθ ∈ segment ℝ (o + v₁) (o + v₂) :=
      ⟨t₁, t₂, by positivity, by positivity, ht_sum, by
        rw [hvec, smul_add, smul_add, show t₁ • o + t₁ • v₁ + (t₂ • o + t₂ • v₂) =
          (t₁ + t₂) • o + (t₁ • v₁ + t₂ • v₂) by module, ht_sum, one_smul]⟩
    have hbd_pt : o + R θ • uθ ∈ convexHull ℝ ({o, o + v₁, o + v₂} : Set ℂ) :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hseg
    have hseg0 : o + ρ • uθ ∈ segment ℝ o (o + R θ • uθ) :=
      ⟨1 - ρ / R θ, ρ / R θ, sub_nonneg.mpr ((div_le_one hR_pos).mpr hρ.2),
        div_nonneg hρ.1 hR_pos.le, sub_add_cancel _ _, by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ hR_pos.ne', ← add_assoc, ← add_smul,
          sub_add_cancel, one_smul]⟩
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) hbd_pt hseg0
  exact ⟨hh_pos, hh_ge, hinner_ge, hRa, hRb, hR_bd, hR_cont, hlog_lip, hmem_conv⟩

private noncomputable def fanRadial {N : ℕ} (p : Fin (N + 1) → ℝ)
    (R_sec : Fin N → ℝ → ℝ) (θ : ℝ) : ℝ :=
  if h : ∃ r : Fin N, θ ∈ Set.Icc (p r.castSucc) (p r.succ) then R_sec h.choose θ else 0

private lemma fanRadial_spec {N : ℕ} (hN : 1 ≤ N) (p : Fin (N + 1) → ℝ)
    (hp : ∀ r : Fin N, p r.castSucc < p r.succ) (R_sec : Fin N → ℝ → ℝ)
    (hcompat : ∀ r : Fin N, (hr : r.val + 1 < N) →
      R_sec r (p r.succ) = R_sec ⟨r.val + 1, hr⟩ (p ⟨r.val + 1, by omega⟩))
    (hcont : ∀ r : Fin N, ContinuousOn (R_sec r) (Set.Icc (p r.castSucc) (p r.succ))) {R_min L : ℝ}
    (hR_bd : ∀ r : Fin N, ∀ θ ∈ Set.Icc (p r.castSucc) (p r.succ), R_min ≤ R_sec r θ)
    (hlip : ∀ r : Fin N, ∀ θ₁ ∈ Set.Icc (p r.castSucc) (p r.succ),
      ∀ θ₂ ∈ Set.Icc (p r.castSucc) (p r.succ),
        |Real.log (R_sec r θ₁) - Real.log (R_sec r θ₂)| ≤ L * |θ₁ - θ₂|) :
    let R := fanRadial p R_sec
    (∀ r : Fin N, ∀ θ ∈ Set.Icc (p r.castSucc) (p r.succ), R θ = R_sec r θ) ∧
    ContinuousOn R (Set.Icc (p 0) (p ⟨N, by omega⟩)) ∧
    (∀ θ ∈ Set.Icc (p 0) (p ⟨N, by omega⟩), R_min ≤ R θ) ∧
    (∀ θ₁ ∈ Set.Icc (p 0) (p ⟨N, by omega⟩), ∀ θ₂ ∈ Set.Icc (p 0) (p ⟨N, by omega⟩),
      |Real.log (R θ₁) - Real.log (R θ₂)| ≤ L * |θ₁ - θ₂|) := by
  intro R
  have hp_mono : Monotone p := Fin.monotone_iff_le_succ.mpr fun r ↦ (hp r).le
  have hp_lt : StrictMono p := Fin.strictMono_iff_lt_succ.mpr hp
  have hagree (r s : Fin N) (hrs : r.val ≤ s.val) (θ : ℝ)
      (hθr : θ ∈ Set.Icc (p r.castSucc) (p r.succ))
      (hθs : θ ∈ Set.Icc (p s.castSucc) (p s.succ)) : R_sec r θ = R_sec s θ := by
    rcases eq_or_lt_of_le hrs with heq | hlt
    · obtain rfl : r = s := Fin.ext heq; rfl
    · have hs_eq : s.val = r.val + 1 := by
        by_contra hne
        linarith [hp_lt (Fin.lt_def.mpr (by dsimp; omega) : r.succ < s.castSucc), hθs.1, hθr.2]
      have hθ_knot : θ = p r.succ := le_antisymm hθr.2
        (by rw [show r.succ = s.castSucc from Fin.ext hs_eq.symm]; exact hθs.1)
      subst hθ_knot; rw [show s = ⟨r.val + 1, by omega⟩ from Fin.ext hs_eq]
      exact hcompat r (by omega)
  have hR_eq (r : Fin N) (θ : ℝ) (hθ : θ ∈ Set.Icc (p r.castSucc) (p r.succ)) :
      R θ = R_sec r θ := by
    have hex : ∃ s : Fin N, θ ∈ Set.Icc (p s.castSucc) (p s.succ) := ⟨r, hθ⟩
    dsimp only [R, fanRadial]; simp only [hex, ↓reduceDIte]
    exact (le_total hex.choose.val r.val).elim
      (fun hle ↦ hagree hex.choose r hle θ hex.choose_spec hθ)
      (fun hle ↦ (hagree r hex.choose hle θ hθ hex.choose_spec).symm)
  have hprefix (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ N) :
      ContinuousOn R (Set.Icc (p 0) (p ⟨k, by omega⟩)) ∧
      (∀ θ ∈ Set.Icc (p 0) (p ⟨k, by omega⟩), R_min ≤ R θ) ∧
      (∀ θ₁ ∈ Set.Icc (p 0) (p ⟨k, by omega⟩), ∀ θ₂ ∈ Set.Icc (p 0) (p ⟨k, by omega⟩),
        |Real.log (R θ₁) - Real.log (R θ₂)| ≤ L * |θ₁ - θ₂|) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show Set.Icc (p 0) (p ⟨1, by omega⟩) =
        Set.Icc (p (⟨0, by omega⟩ : Fin N).castSucc) (p (⟨0, by omega⟩ : Fin N).succ) from rfl]
      exact ⟨(hcont ⟨0, by omega⟩).congr fun θ hθ ↦ hR_eq _ θ hθ,
        fun θ hθ ↦ hR_eq _ θ hθ ▸ hR_bd _ θ hθ,
        fun θ₁ hθ₁ θ₂ hθ₂ ↦ by rw [hR_eq _ θ₁ hθ₁, hR_eq _ θ₂ hθ₂]; exact hlip _ θ₁ hθ₁ θ₂ hθ₂⟩
    | succ k hk ih =>
      obtain ⟨ih_cont, ih_bd, ih_lip⟩ := ih (by omega); set r : Fin N := ⟨k, hkn⟩
      have hsplit : Set.Icc (p 0) (p r.succ) =
          Set.Icc (p 0) (p r.castSucc) ∪ Set.Icc (p r.castSucc) (p r.succ) :=
        (Set.Icc_union_Icc_eq_Icc (hp_mono (Fin.zero_le _)) (hp r).le).symm
      refine ⟨hsplit ▸ ih_cont.union_of_isClosed ((hcont r).congr fun θ hθ ↦ hR_eq r θ hθ)
          isClosed_Icc isClosed_Icc,
        fun θ hθ ↦ (hsplit ▸ hθ).elim (ih_bd θ) (fun h ↦ hR_eq r θ h ▸ hR_bd r θ h), ?_⟩
      have hdir (a b : ℝ) (ha : a ∈ Set.Icc (p 0) (p r.succ)) (hb : b ∈ Set.Icc (p 0) (p r.succ))
          (hab : a ≤ b) : |Real.log (R a) - Real.log (R b)| ≤ L * |a - b| := by
        rw [hsplit] at ha hb
        rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
        · exact ih_lip a ha1 b hb1
        · have hkL : p r.castSucc ∈ Set.Icc (p 0) (p r.castSucc) :=
            ⟨hp_mono (Fin.zero_le _), le_rfl⟩
          have hkR : p r.castSucc ∈ Set.Icc (p r.castSucc) (p r.succ) := ⟨le_rfl, (hp r).le⟩
          have h1 := ih_lip a ha1 (p r.castSucc) hkL
          have h2 := hlip r (p r.castSucc) hkR b hb2
          rw [← hR_eq r (p r.castSucc) hkR, ← hR_eq r b hb2,
            abs_of_nonpos (sub_nonpos.mpr hb2.1), neg_sub] at h2
          rw [abs_of_nonpos (sub_nonpos.mpr ha1.2), neg_sub] at h1
          rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
          exact (abs_sub_le _ (Real.log (R (p r.castSucc))) _).trans
            ((add_le_add h1 h2).trans_eq (by ring))
        · simp [le_antisymm (hab.trans hb1.2) ha2.1, le_antisymm hb1.2 (ha2.1.trans hab)]
        · rw [hR_eq r a ha2, hR_eq r b hb2]; exact hlip r a ha2 b hb2
      exact fun θ₁ hθ₁ θ₂ hθ₂ ↦ (le_total θ₁ θ₂).elim (hdir θ₁ θ₂ hθ₁ hθ₂) fun h ↦ by
        rw [abs_sub_comm (Real.log (R θ₁)), abs_sub_comm θ₁ θ₂]; exact hdir θ₂ θ₁ hθ₂ hθ₁ h
  exact ⟨hR_eq, hprefix N hN le_rfl⟩

private lemma polar_open_ball_subset_union_sectors {N : ℕ} (o u₀ : ℂ) (hu₀ : ‖u₀‖ = 1)
    (p : Fin (N + 1) → ℝ) (v₁ v₂ : Fin N → ℂ) (R : ℝ → ℝ)
    (hcont : ContinuousOn R (Set.Icc (p 0) (p ⟨N, Nat.lt_succ_self N⟩)))
    (hcov : ∀ r : Fin N, ∀ θ ∈ Set.Icc (p r.castSucc) (p r.succ), ∀ ρ ∈ Set.Icc 0 (R θ),
      o + ρ • (u₀ * Complex.exp (↑θ * Complex.I)) ∈
        convexHull ℝ ({o, o + v₁ r, o + v₂ r} : Set ℂ))
    (hp_cov : ∀ θ ∈ Set.Icc (p 0) (p ⟨N, Nat.lt_succ_self N⟩),
      ∃ r : Fin N, θ ∈ Set.Icc (p r.castSucc) (p r.succ))
    {w : ℂ} {θ₀ : ℝ} (hθ₀_lo : p 0 < θ₀) (hθ₀_hi : θ₀ < p ⟨N, Nat.lt_succ_self N⟩)
    (hw_pos : 0 < ‖w - o‖) (hw_lt : ‖w - o‖ < R θ₀)
    (hw_eq : w - o = ‖w - o‖ • (u₀ * Complex.exp (↑θ₀ * Complex.I))) :
    w ∈ interior (⋃ r : Fin N, convexHull ℝ ({o, o + v₁ r, o + v₂ r} : Set ℂ)) := by
  set d : ℝ := ‖w - o‖; set m : ℝ := (R θ₀ - d) / 2; have hm_pos : 0 < m := by dsimp [m]; linarith
  obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (Icc_mem_nhds hθ₀_lo hθ₀_hi)) m hm_pos
  set η : ℝ := min (min η₀ (Real.pi / 2)) (min (θ₀ - p 0) (p ⟨N, Nat.lt_succ_self N⟩ - θ₀))
  have hη_pos : 0 < η := lt_min (lt_min hη₀_pos (by positivity))
    (lt_min (sub_pos.mpr hθ₀_lo) (sub_pos.mpr hθ₀_hi))
  have hη_le_pi2 : η ≤ Real.pi / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hsin_η_pos : 0 < Real.sin (η / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  set δ : ℝ := min m (min (d / 2) (d / 2 * Real.sin (η / 2)))
  have hδ_pos : 0 < δ := lt_min hm_pos (lt_min (by positivity) (by positivity))
  refine mem_interior.mpr ⟨Metric.ball w δ, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hδ_pos⟩
  have hy_lt : ‖y - w‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hy_d_gt : d / 2 < ‖y - o‖ := by
    have h1 : d ≤ ‖y - o‖ + ‖y - w‖ := by
      simpa [d, sub_sub_sub_cancel_right] using norm_sub_le (y - o) (y - w)
    have h2 : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hy_d_pos : 0 < ‖y - o‖ := by linarith
  have hy_d_lt : ‖y - o‖ < d + m := by
    have h1 : ‖y - o‖ ≤ ‖y - w‖ + d := by
      simpa [d, add_sub_cancel] using norm_add_le (y - w) (w - o)
    linarith [hy_lt, min_le_left m (min (d / 2) (d / 2 * Real.sin (η / 2)))]
  set u_y : ℂ := ((‖y - o‖)⁻¹ : ℝ) • (y - o); set u_w : ℂ := u₀ * Complex.exp (↑θ₀ * Complex.I)
  have hu_y_norm : ‖u_y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_d_pos.le), inv_mul_cancel₀ hy_d_pos.ne']
  have hu_w_norm : ‖u_w‖ = 1 := by rw [norm_mul, hu₀, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu_w_ne : u_w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_w_norm; norm_num at hu_w_norm
  set z : ℂ := u_y / u_w; have hz_norm : ‖z‖ = 1 := by rw [norm_div, hu_y_norm, hu_w_norm, div_one]
  have hz_sub_norm : ‖z - 1‖ < 2 * Real.sin (η / 2) := by
    have hz1 : ‖z - 1‖ = ‖u_y - u_w‖ := by
      rw [show z - 1 = (u_y - u_w) / u_w by dsimp [z]; field_simp, norm_div, hu_w_norm, div_one]
    have hvec : (‖y - o‖ : ℝ) • (u_y - u_w) = (y - w) + (d - ‖y - o‖) • u_w := by
      rw [smul_sub, show (‖y - o‖ : ℝ) • u_y = y - o by
        simp only [u_y, smul_smul, mul_inv_cancel₀ hy_d_pos.ne', one_smul], sub_smul, ← hw_eq]
      module
    have hscale : ‖y - o‖ * ‖u_y - u_w‖ ≤ 2 * ‖y - w‖ :=
      calc ‖y - o‖ * ‖u_y - u_w‖
          = ‖(y - w) + (d - ‖y - o‖) • u_w‖ := by
            rw [← hvec, norm_smul, Real.norm_of_nonneg hy_d_pos.le]
        _ ≤ ‖y - w‖ + |d - ‖y - o‖| := (norm_add_le _ _).trans_eq
            (by rw [norm_smul, Real.norm_eq_abs, hu_w_norm, mul_one])
        _ ≤ ‖y - w‖ + ‖y - w‖ := by
            gcongr; rw [abs_sub_comm]
            exact (abs_norm_sub_norm_le (y - o) (w - o)).trans_eq (by congr 1; ring)
        _ = 2 * ‖y - w‖ := by ring
    have := lt_of_lt_of_le hy_lt ((min_le_right _ _).trans (min_le_right _ _))
    have := mul_lt_mul_of_pos_right (show d < 2 * ‖y - o‖ by linarith) hsin_η_pos
    rw [hz1]; exact lt_of_mul_lt_mul_left (by linarith : ‖y - o‖ * ‖u_y - u_w‖ <
      ‖y - o‖ * (2 * Real.sin (η / 2))) hy_d_pos.le
  have hcos_lt : Real.cos η < z.re := by
    have hz1 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hz_norm
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow, ← sq, ← sq] at this
    have hsq : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, sub_zero]; linarith
    have hsq_lt := pow_lt_pow_left₀ hz_sub_norm (norm_nonneg _) (by norm_num : 2 ≠ 0)
    have h1 := Real.cos_two_mul' (η / 2); rw [show 2 * (η / 2) = η by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (η / 2)]
  set α : ℝ := Complex.arg z
  have hz_exp : Complex.exp (↑α * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z; rwa [hz_norm, Complex.ofReal_one, one_mul] at this
  have hα_abs_lt : |α| < η := by
    rw [show z.re = Real.cos |α| by rw [Real.cos_abs, ← hz_exp, Complex.exp_ofReal_mul_I_re]]
      at hcos_lt
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hη_pos.le, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩⟩).mp hcos_lt
  set ψ : ℝ := θ₀ + α
  have hψ_mem : ψ ∈ Set.Icc (p 0) (p ⟨N, Nat.lt_succ_self N⟩) := by
    have h1 := abs_lt.mp hα_abs_lt
    have hlo : η ≤ θ₀ - p 0 := (min_le_right _ _).trans (min_le_left _ _)
    have hhi : η ≤ p ⟨N, Nat.lt_succ_self N⟩ - θ₀ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hRψ_gt : d + m < R ψ := by
    have hdist : dist ψ θ₀ < η₀ := (Real.dist_eq ψ θ₀ ▸ show |ψ - θ₀| = |α| by congr 1; ring) ▸
      lt_of_lt_of_le hα_abs_lt ((min_le_left _ _).trans (min_le_left _ _))
    have hdiff := abs_lt.mp (Real.dist_eq (R ψ) (R θ₀) ▸ hη₀ hdist); dsimp [m] at *; linarith
  have hy_polar : y = o + ‖y - o‖ • (u₀ * Complex.exp (↑ψ * Complex.I)) := by
    have hu_eq : u₀ * Complex.exp (↑ψ * Complex.I) = u_y := by
      rw [show ψ = θ₀ + α from rfl, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc]
      change u_w * Complex.exp (↑α * Complex.I) = u_y; rw [hz_exp]; exact mul_div_cancel₀ _ hu_w_ne
    rw [hu_eq]; simp only [u_y, smul_smul, mul_inv_cancel₀ hy_d_pos.ne', one_smul]; ring
  obtain ⟨r, hr⟩ := hp_cov ψ hψ_mem; rw [hy_polar]
  exact Set.mem_iUnion.mpr ⟨r, hcov r ψ hr ‖y - o‖ ⟨hy_d_pos.le, by linarith⟩⟩

private lemma core_three_case_dist {ε₀ R_min R_z R_w r_z r_w α : ℝ} {d_z d_w : ℂ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ Real.pi / 3) (hR_min_pos : 0 < R_min)
    (hRz_ge : R_min ≤ R_z) (hRw_ge : R_min ≤ R_w)
    (hlog_lip : |Real.log R_w - Real.log R_z| ≤ (1 / Real.sin ε₀) * |α|)
    (hα_bd : |α| ≤ Real.pi) (hrz_pos : 0 < r_z) (hrw_pos : 0 < r_w)
    (hrz_le : r_z ≤ (2 / 3 : ℝ) * R_z) (hrw_ge : R_w ≤ r_w)
    (hdist_sq : ‖d_w - d_z‖ ^ 2 = r_w ^ 2 + r_z ^ 2 - 2 * r_w * r_z * Real.cos α) :
    min (1 / 12 : ℝ) ((1 / 2 : ℝ) * Real.sin (min (Real.pi / 2)
      (Real.log (4 / 3) * Real.sin ε₀))) * R_min ≤ ‖d_w - d_z‖ := by
  have hsin_ε₀ := Real.sin_pos_of_pos_of_lt_pi hε₀_pos (by linarith [Real.pi_pos])
  set α₀ : ℝ := min (Real.pi / 2) (Real.log (4 / 3) * Real.sin ε₀)
  have hα₀_pos : 0 < α₀ := lt_min (by positivity) (mul_pos (Real.log_pos (by norm_num)) hsin_ε₀)
  have hsin_α₀ : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα₀_pos
    (by linarith [min_le_left (Real.pi / 2) (Real.log (4 / 3) * Real.sin ε₀), Real.pi_pos])
  have hRz_pos : 0 < R_z := lt_of_lt_of_le hR_min_pos hRz_ge
  have hRw_pos : 0 < R_w := lt_of_lt_of_le hR_min_pos hRw_ge
  have hnorm_sub : r_w - r_z ≤ ‖d_w - d_z‖ := by
    have hsq : (r_w - r_z) ^ 2 ≤ ‖d_w - d_z‖ ^ 2 := by
      rw [hdist_sq]; nlinarith [Real.cos_le_one α, mul_pos hrw_pos hrz_pos]
    nlinarith [norm_nonneg (d_w - d_z)]
  by_cases hα_small : |α| ≤ α₀
  · have hlog_bd : Real.log R_z - Real.log R_w ≤ Real.log (4 / 3) :=
      calc Real.log R_z - Real.log R_w
          ≤ |Real.log R_w - Real.log R_z| := abs_sub_comm R_z.log R_w.log ▸ le_abs_self _
        _ ≤ (1 / Real.sin ε₀) * (Real.log (4 / 3) * Real.sin ε₀) := hlog_lip.trans
          (mul_le_mul_of_nonneg_left (hα_small.trans (min_le_right _ _)) (by positivity))
        _ = Real.log (4 / 3) := by field_simp
    have hratio : (3 / 4 : ℝ) * R_z ≤ R_w := by
      have hexp := Real.exp_le_exp.mpr (show Real.log (3 / 4 * R_z) ≤ Real.log R_w by
        rw [Real.log_mul (by norm_num) hRz_pos.ne',
          show Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) by
            rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]]; linarith)
      rwa [Real.exp_log (by positivity), Real.exp_log hRw_pos] at hexp
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hR_min_pos.le).trans
      ((show (1 / 12 : ℝ) * R_min ≤ r_w - r_z by linarith).trans hnorm_sub)
  · push Not at hα_small
    by_cases hrz_half : r_z ≤ (1 / 2 : ℝ) * R_min
    · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by norm_num)) hR_min_pos.le).trans
        ((show (1 / 2 : ℝ) * R_min ≤ r_w - r_z by linarith).trans hnorm_sub)
    · push Not at hrz_half
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hR_min_pos.le).trans ?_
      rcases le_or_gt |α| (Real.pi / 2) with hpi2 | hpi2
      · have hsin_abs : Real.sin |α| = |Real.sin α| := by
          rcases le_or_gt 0 α with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
              (by linarith [abs_of_nonneg h]))]
          · rw [abs_of_neg h, Real.sin_neg, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h
              (by linarith [abs_of_neg h, Real.pi_pos]))]
        have hsin_ge : Real.sin α₀ ≤ |Real.sin α| := hsin_abs ▸
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi2 hα_small.le
        have hsq : (r_z * |Real.sin α|) ^ 2 ≤ ‖d_w - d_z‖ ^ 2 := by
          rw [hdist_sq, mul_pow, sq_abs]
          nlinarith [sq_nonneg (r_w - r_z * Real.cos α), Real.sin_sq_add_cos_sq α]
        nlinarith [norm_nonneg (d_w - d_z), mul_nonneg hrz_pos.le (abs_nonneg (Real.sin α)),
          mul_le_mul hrz_half.le hsin_ge hsin_α₀.le hrz_pos.le]
      · have hcos_neg : Real.cos α < 0 := Real.cos_abs α ▸ Real.cos_neg_of_pi_div_two_lt_of_lt
          hpi2 (lt_of_le_of_lt hα_bd (by linarith [Real.pi_pos]))
        have hsq : r_z ^ 2 ≤ ‖d_w - d_z‖ ^ 2 := by
          rw [hdist_sq]; nlinarith [sq_nonneg r_w, mul_pos hrw_pos hrz_pos]
        have hle2 : (1 / 2 : ℝ) * Real.sin α₀ * R_min ≤ (1 / 2 : ℝ) * R_min :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (Real.sin_le_one _))
            hR_min_pos.le
        nlinarith [norm_nonneg (d_w - d_z)]

private lemma ray_comb_polar {u₀ v₁ v₂ d : ℂ} (hu₀ : ‖u₀‖ = 1) (hd_ne : d ≠ 0)
    {a b a₀ b₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab_gt : a₀ < b₀) (hab_lt : b₀ - a₀ < Real.pi)
    (hv₁ : v₁ = ‖v₁‖ • (u₀ * Complex.exp (↑a₀ * Complex.I)))
    (hv₂ : v₂ = ‖v₂‖ • (u₀ * Complex.exp (↑b₀ * Complex.I)))
    (hv₁_pos : 0 < ‖v₁‖) (hv₂_pos : 0 < ‖v₂‖) (hd : d = a • v₁ + b • v₂) :
    ∃ θ₀ ∈ Set.Icc a₀ b₀, d = ‖d‖ • (u₀ * Complex.exp (↑θ₀ * Complex.I)) := by
  set m₀ : ℝ := (a₀ + b₀) / 2; set δ₀ : ℝ := (b₀ - a₀) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  have hδ₀_lt : δ₀ < Real.pi / 2 := by dsimp [δ₀]; linarith
  set a' : ℝ := a * ‖v₁‖; set b' : ℝ := b * ‖v₂‖
  have ha'_nn : 0 ≤ a' := mul_nonneg ha hv₁_pos.le
  have hb'_nn : 0 ≤ b' := mul_nonneg hb hv₂_pos.le
  set u_m : ℂ := u₀ * Complex.exp (↑m₀ * Complex.I)
  have hu_m_norm : ‖u_m‖ = 1 := by rw [norm_mul, hu₀, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu_m_ne : u_m ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_m_norm; norm_num at hu_m_norm
  set w₀ : ℂ := d / u_m; have hw₀_ne : w₀ ≠ 0 := div_ne_zero hd_ne hu_m_ne
  have hw₀_eq : w₀ = (a' : ℂ) * Complex.exp (↑(-δ₀) * Complex.I) +
      (b' : ℂ) * Complex.exp (↑δ₀ * Complex.I) := by
    have ha_v : a • v₁ = u_m * ((a' : ℂ) * Complex.exp (↑(-δ₀) * Complex.I)) := by
      rw [hv₁, Complex.real_smul, Complex.real_smul, show a₀ = m₀ + -δ₀ by dsimp [m₀, δ₀]; ring,
        Complex.ofReal_add, add_mul, Complex.exp_add]; dsimp [a', u_m]; push_cast; ring
    have hb_v : b • v₂ = u_m * ((b' : ℂ) * Complex.exp (↑δ₀ * Complex.I)) := by
      rw [hv₂, Complex.real_smul, Complex.real_smul, show b₀ = m₀ + δ₀ by dsimp [m₀, δ₀]; ring,
        Complex.ofReal_add, add_mul, Complex.exp_add]; dsimp [b', u_m]; push_cast; ring
    rw [show w₀ = d / u_m from rfl, hd, ha_v, hb_v, ← mul_add, mul_div_cancel_left₀ _ hu_m_ne]
  have hcos_δ₀ : 0 < Real.cos δ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ₀_lt⟩
  have hsin_δ₀ : 0 < Real.sin δ₀ := Real.sin_pos_of_pos_of_lt_pi hδ₀_pos (by linarith)
  have hw₀_re : w₀.re = (a' + b') * Real.cos δ₀ := by
    rw [hw₀_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
  have hw₀_im : w₀.im = (b' - a') * Real.sin δ₀ := by
    rw [hw₀_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have hab'_pos : 0 < a' + b' := by
    by_contra h0; push Not at h0
    exact hw₀_ne (by simp [hw₀_eq, show a' = 0 by linarith, show b' = 0 by linarith])
  set β : ℝ := Complex.arg w₀
  have hβ_lt : |β| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hw₀_re ▸ mul_pos hab'_pos hcos_δ₀))
  have hw₀_norm : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hw₀_exp := Complex.norm_mul_exp_arg_mul_I w₀
  have hre_β : ‖w₀‖ * Real.cos β = w₀.re := by
    have h := congrArg Complex.re hw₀_exp
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re] at h; exact h
  have him_β : ‖w₀‖ * Real.sin β = w₀.im := by
    have h := congrArg Complex.im hw₀_exp
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im] at h; exact h
  have h1 : 0 ≤ ‖w₀‖ * Real.sin (δ₀ - β) := by
    rw [Real.sin_sub, show ‖w₀‖ * (Real.sin δ₀ * Real.cos β - Real.cos δ₀ * Real.sin β) =
      Real.sin δ₀ * (‖w₀‖ * Real.cos β) - Real.cos δ₀ * (‖w₀‖ * Real.sin β) by ring,
      hre_β, him_β, hw₀_re, hw₀_im,
      show Real.sin δ₀ * ((a' + b') * Real.cos δ₀) - Real.cos δ₀ * ((b' - a') * Real.sin δ₀) =
        2 * a' * (Real.sin δ₀ * Real.cos δ₀) by ring]
    exact mul_nonneg (by linarith) (mul_pos hsin_δ₀ hcos_δ₀).le
  have h2 : 0 ≤ ‖w₀‖ * Real.sin (δ₀ + β) := by
    rw [Real.sin_add, show ‖w₀‖ * (Real.sin δ₀ * Real.cos β + Real.cos δ₀ * Real.sin β) =
      Real.sin δ₀ * (‖w₀‖ * Real.cos β) + Real.cos δ₀ * (‖w₀‖ * Real.sin β) by ring,
      hre_β, him_β, hw₀_re, hw₀_im,
      show Real.sin δ₀ * ((a' + b') * Real.cos δ₀) + Real.cos δ₀ * ((b' - a') * Real.sin δ₀) =
        2 * b' * (Real.sin δ₀ * Real.cos δ₀) by ring]
    exact mul_nonneg (by linarith) (mul_pos hsin_δ₀ hcos_δ₀).le
  have hβ_lo : -δ₀ ≤ β := by
    by_contra hlt; push Not at hlt
    exact absurd h2 (not_le_of_gt (mul_neg_of_pos_of_neg hw₀_norm
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [(abs_lt.mp hβ_lt).1]))))
  have hβ_hi : β ≤ δ₀ := by
    by_contra hgt; push Not at hgt
    exact absurd h1 (not_le_of_gt (mul_neg_of_pos_of_neg hw₀_norm
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [(abs_lt.mp hβ_lt).2]))))
  refine ⟨m₀ + β, ⟨by have : -((b₀ - a₀) / 2) ≤ β := hβ_lo; dsimp only [m₀]; linarith,
    by have : β ≤ (b₀ - a₀) / 2 := hβ_hi; dsimp only [m₀]; linarith⟩, ?_⟩
  have hw₀_d : w₀ = (‖d‖ : ℂ) * Complex.exp (↑β * Complex.I) :=
    (by rw [norm_div, hu_m_norm, div_one] : ‖w₀‖ = ‖d‖) ▸ hw₀_exp.symm
  have hm := congrArg (fun x : ℂ ↦ u_m * x) hw₀_d
  rw [show u_m * w₀ = d from mul_div_cancel₀ _ hu_m_ne] at hm; conv_lhs => rw [hm]
  rw [Complex.real_smul, Complex.ofReal_add, add_mul, Complex.exp_add]; dsimp [u_m]; ring

end PolarStarGeometry

/-! ### 4. Uniform $1$-Ring and Triangle Star-Separation Lower Bounds -/

section StarSeparationBounds

/-- Local $1$-ring star-separation bound at an interior vertex `i` (`(T.vertexLink i).IsLinkCycle`)
whose incident triangles have all interior angles bounded below by `ε > 0`: for any incident
triangle `{i, j, k}`, any point `z` with barycentric weight `lam_i ≥ 1 / 3` at `i`, and any
`w ∉ interior (φ '' closedStar T i)`, `starSepConst ε * Metric.diam (φ '' closedSimplex T {i, j, k})
≤ dist w z`. -/
theorem star_sep_of_incident_angles_ge {V : Type*} [DecidableEq V]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hε : 0 < ε)
    {i j k : V} (htri : IsTriangle T i j k) (hlink : (T.vertexLink i).IsLinkCycle)
    (hinc : ∀ u v : V, IsTriangle T i u v →
      ε ≤ triAngle (inducedMetric T φ) i u v ∧ ε ≤ triAngle (inducedMetric T φ) u v i ∧
        ε ≤ triAngle (inducedMetric T φ) v i u)
    {z w : ℂ} (hw_not : w ∉ interior (φ '' closedStar T i))
    {lam_i lam_j lam_k : ℝ} (hli : 1 / 3 ≤ lam_i) (hlj : 0 ≤ lam_j) (hlk : 0 ≤ lam_k)
    (hsum : lam_i + lam_j + lam_k = 1)
    (hz_eq : z = lam_i • φ (T.vertex i) + lam_j • φ (T.vertex j) + lam_k • φ (T.vertex k)) :
    starSepConst ε * Metric.diam (φ '' closedSimplex T {i, j, k}) ≤ dist w z := by
  have hε_le : ε ≤ Real.pi / 3 := by
    obtain ⟨h1, h2, h3⟩ := hinc j k htri
    linarith [triAngle_sum_eq_pi hφ.isPLMetric_inducedMetric htri]
  have hε₀_eq : min ε (Real.pi / 3) = ε := min_eq_left hε_le
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have hsin_le_one : Real.sin ε ≤ 1 := Real.sin_le_one _
  obtain ⟨m, hm3, c, hc_inj, hverts, hadj, hccw, hangle_sum⟩ := hφ.exists_ccw_cyclic_enum hlink
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let o : ℂ := φ (T.vertex i)
  let v : Fin m → ℂ := fun r ↦ φ (T.vertex (c r)) - o
  have htri_r (r : Fin m) : IsTriangle T i (c r) (c (nxt r)) :=
    vertexLink_oneSkeleton_adj_iff_isTriangle.mp ((hadj r (nxt r)).mpr
      (cycAdj_iff.mpr (Or.inl (cycNext_val hm0 r))))
  have hdet_r (r : Fin m) : 0 < TauCeti.Green.triangleDet 0 (v r) (v (nxt r)) := by
    simpa only [show ((φ (T.vertex (c (cycNext (by omega) r))) - φ (T.vertex i)) *
      starRingEnd ℂ (φ (T.vertex (c r)) - φ (T.vertex i))).im =
      TauCeti.Green.triangleDet 0 (v r) (v (nxt r)) by
        simp [v, nxt, o, TauCeti.Green.triangleDet_def]; ring] using hccw r
  have hv_pos (r : Fin m) : 0 < ‖v r‖ := hφ.inducedMetric_pos_of_adj (htri_r r).adj_12.symm
  let θ (r : Fin m) : ℝ := triAngle (inducedMetric T φ) i (c r) (c (nxt r))
  let α (t : ℕ) : ℝ := ∑ r : Fin m with r.val < t, θ r
  have hα_step (r : Fin m) : α (r.val + 1) = α r.val + θ r := by
    have hfilt : (Finset.univ.filter (fun s : Fin m ↦ s.val < r.val + 1)) =
        insert r (Finset.univ.filter (fun s : Fin m ↦ s.val < r.val)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    simp only [α, hfilt]; rw [Finset.sum_insert (by simp)]; ring
  have hα_m : α m = 2 * Real.pi := by rw [← hangle_sum]; simp only [α]; congr 1; ext s; simp
  let u₀ : ℂ := (‖v ⟨0, hm0⟩‖⁻¹ : ℝ) • v ⟨0, hm0⟩
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hv_pos _).le),
      inv_mul_cancel₀ (hv_pos _).ne']
  have hsp (t : ℕ) (ht : t < m) :
      (‖v ⟨t, ht⟩‖⁻¹ : ℝ) • v ⟨t, ht⟩ = u₀ * Complex.exp (↑(α t) * Complex.I) := by
    induction t with
    | zero => simp [u₀, show α 0 = 0 by simp [α]]
    | succ t ih =>
      have ht_lt : t < m := Nat.lt_of_succ_lt ht
      have h1 := (spokeUnit_eq_mul_exp' hφ (htri_r ⟨t, ht_lt⟩) (hdet_r ⟨t, ht_lt⟩)).1
      change (‖v (nxt ⟨t, ht_lt⟩)‖⁻¹ : ℝ) • v (nxt ⟨t, ht_lt⟩) =
        ((‖v ⟨t, ht_lt⟩‖⁻¹ : ℝ) • v ⟨t, ht_lt⟩) * Complex.exp (↑(θ ⟨t, ht_lt⟩) * Complex.I) at h1
      rw [show nxt ⟨t, ht_lt⟩ = ⟨t + 1, ht⟩ from
        Fin.ext (by simp [nxt, cycNext_val, Nat.mod_eq_of_lt ht])] at h1
      rw [h1, ih ht_lt, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        ← hα_step ⟨t, ht_lt⟩]
  have hv_polar (r : Fin m) : v r = ‖v r‖ • (u₀ * Complex.exp (↑(α r.val) * Complex.I)) := by
    rw [← hsp r.val r.isLt, smul_smul, mul_inv_cancel₀ (hv_pos r).ne', one_smul]
  have hv_nxt_polar (r : Fin m) :
      v (nxt r) = ‖v (nxt r)‖ • (u₀ * Complex.exp (↑(α (r.val + 1)) * Complex.I)) := by
    by_cases hlast : r.val + 1 = m
    · rw [show nxt r = ⟨0, hm0⟩ from Fin.ext (by simp [nxt, cycNext_val, hlast]), hlast, hα_m,
        show (↑(2 * Real.pi) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]; dsimp [u₀]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hv_pos ⟨0, hm0⟩).ne',
        Complex.ofReal_one, one_mul]
    · have hlt : r.val + 1 < m := by omega
      rw [show nxt r = ⟨r.val + 1, hlt⟩ from Fin.ext (by
        simp [nxt, cycNext_val, Nat.mod_eq_of_lt hlt])]; exact hv_polar ⟨r.val + 1, hlt⟩
  have hθ_ge (r : Fin m) : ε ≤ θ r := (hinc _ _ (htri_r r)).1
  have hθ_le (r : Fin m) : θ r ≤ Real.pi - 2 * ε := by
    obtain ⟨_, h2, h3⟩ := hinc _ _ (htri_r r)
    linarith [triAngle_sum_eq_pi hφ.isPLMetric_inducedMetric (htri_r r)]
  obtain ⟨s₀, hs₀⟩ : j ∈ Set.range c := hverts ▸ T.mem_vertices_vertexLink_iff.mpr htri.adj_12
  have hstep_ratio (r : Fin m) : Real.sin ε * ‖v r‖ ≤ ‖v (nxt r)‖ := by
    obtain ⟨ha1, ha2, ha3⟩ := hinc _ _ (htri_r r).swap_23
    have hbr := sin_le_div_and_div_le_inv_sin_of_angles_ge hφ.isPLMetric_inducedMetric
      (htri_r r).swap_23 hε ha1 ha2 ha3
    rw [inducedMetric_symm, inducedMetric_apply, inducedMetric_symm, inducedMetric_apply] at hbr
    exact (le_div_iff₀ (hv_pos r)).mp hbr.1
  have hm_le_floor : m ≤ Nat.floor (2 * Real.pi / ε) := Nat.le_floor <| by
    rw [le_div_iff₀ hε, ← hangle_sum]
    exact (by simp : (m : ℝ) * ε = ∑ _r : Fin m, ε).trans_le (Finset.sum_le_sum fun r _ ↦ hθ_ge r)
  have hv_min_s₀ (r : Fin m) : Real.sin ε ^ m * ‖v s₀‖ ≤ ‖v r‖ := by
    have hwalk (q : ℕ) : Real.sin ε ^ q * ‖v s₀‖ ≤ ‖v (nxt^[q] s₀)‖ := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih hsin_pos.le).trans (hstep_ratio _)
    have hit_val (q : ℕ) (s : Fin m) : (nxt^[q] s).val = (s.val + q) % m := by
      induction q generalizing s with
      | zero => simp [Nat.mod_eq_of_lt s.isLt]
      | succ q ih =>
        rw [Function.iterate_succ_apply, ih, cycNext_val, Nat.mod_add_mod]; congr 1; omega
    let d_idx : ℕ := (r.val + m - s₀.val) % m
    have hit_eq : nxt^[d_idx] s₀ = r := Fin.ext <| by
      rw [hit_val, Nat.add_mod_mod, show s₀.val + (r.val + m - s₀.val) = r.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    rw [← hit_eq]; exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hsin_pos.le hsin_le_one
      (Nat.mod_lt _ hm0).le) (hv_pos s₀).le).trans (hwalk d_idx)
  have hdiam_le_ij : Real.sin ε * Metric.diam (φ '' closedSimplex T {i, j, k}) ≤ ‖v s₀‖ := by
    rw [hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri
      (isTriangle_iff.mp htri).2.2.2 (by simp)]
    have h_ij : dist (φ (T.vertex i)) (φ (T.vertex j)) = ‖v s₀‖ := by
      rw [dist_eq_norm, norm_sub_rev]; simp [v, o, hs₀]
    have hside {p q : V} (hpq : Real.sin ε ≤ inducedMetric T φ i j / inducedMetric T φ p q)
        (hpos : 0 < inducedMetric T φ p q) : inducedMetric T φ p q ≤ (Real.sin ε)⁻¹ * ‖v s₀‖ := by
      have h1 := (le_div_iff₀ hpos).mp hpq
      rw [show inducedMetric T φ i j = ‖v s₀‖ by
        rw [inducedMetric_apply, ← h_ij, dist_eq_norm]] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsin_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hsin_pos.ne', one_mul] at h2
    obtain ⟨ht1, ht2, ht3⟩ := hinc j k htri
    have h_ik := hside (sin_le_div_and_div_le_inv_sin_of_angles_ge hφ.isPLMetric_inducedMetric
      htri hε ht1 ht2 ht3).1 (hφ.isPLMetric_inducedMetric.pos_13 htri)
    have hsym := inducedMetric_symm T φ
    have h_jk := hside (by
      have h1 := (sin_le_div_and_div_le_inv_sin_of_angles_ge hφ.isPLMetric_inducedMetric
        htri.swap_12 hε (by rwa [triAngle_swap (hsym i k)])
        (by rwa [triAngle_swap (hsym k j)]) (by rwa [triAngle_swap (hsym j i)])).1
      rwa [hsym j i] at h1) (hφ.isPLMetric_inducedMetric.pos_23 htri)
    rw [inducedMetric_apply] at h_jk h_ik
    have hmax : max (dist (φ (T.vertex i)) (φ (T.vertex j)))
        (max (dist (φ (T.vertex j)) (φ (T.vertex k)))
          (dist (φ (T.vertex k)) (φ (T.vertex i)))) ≤ (Real.sin ε)⁻¹ * ‖v s₀‖ :=
      max_le (h_ij.le.trans (le_mul_of_one_le_left (hv_pos s₀).le
        ((one_le_inv₀ hsin_pos).mpr hsin_le_one))) (max_le (by simpa [dist_eq_norm] using h_jk)
        (by rw [dist_comm]; simpa [dist_eq_norm] using h_ik))
    calc Real.sin ε * Metric.diam (convexHull ℝ _)
        ≤ Real.sin ε * ((Real.sin ε)⁻¹ * ‖v s₀‖) :=
          mul_le_mul_of_nonneg_left ((convexHull_triple_diam_le _ _ _).trans hmax) hsin_pos.le
      _ = ‖v s₀‖ := by rw [← mul_assoc, mul_inv_cancel₀ hsin_pos.ne', one_mul]
  let D : ℝ := Metric.diam (φ '' closedSimplex T {i, j, k})
  set R_min : ℝ := Real.sin ε ^ (Nat.floor (2 * Real.pi / ε) + 2) * D
  have hD_pos : 0 < D := by
    have hconv := hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri
      (isTriangle_iff.mp htri).2.2.2 (by simp)
    have hbd :=
      ((isCompact_closedSimplex (isTriangle_iff.mp htri).2.2.2).image hφ.continuous).isBounded
    have hij_pos : 0 < dist (φ (T.vertex i)) (φ (T.vertex j)) := by
      rw [dist_eq_norm, norm_sub_rev, ← inducedMetric_apply, inducedMetric_symm]
      exact hφ.isPLMetric_inducedMetric.pos_12 htri
    exact lt_of_lt_of_le hij_pos (Metric.dist_le_diam_of_mem hbd
      (hconv ▸ subset_convexHull ℝ _ (Set.mem_insert _ _))
      (hconv ▸ subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hR_min_pos : 0 < R_min := by positivity
  have hsec_data (r : Fin m) :
      let n := -Complex.I * ((‖v (nxt r) - v r‖⁻¹ : ℝ) • (v (nxt r) - v r))
      let h := TauCeti.Green.triangleDet 0 (v r) (v (nxt r)) / ‖v (nxt r) - v r‖
      let R_s : ℝ → ℝ := fun θ ↦ h / inner ℝ n (u₀ * Complex.exp (↑θ * Complex.I))
      0 < h ∧ R_min ≤ h ∧
        (∀ θ ∈ Set.Icc (α r.val) (α (r.val + 1)),
          Real.sin ε ≤ inner ℝ n (u₀ * Complex.exp (↑θ * Complex.I))) ∧
        R_s (α r.val) = ‖v r‖ ∧ R_s (α (r.val + 1)) = ‖v (nxt r)‖ ∧
        (∀ θ ∈ Set.Icc (α r.val) (α (r.val + 1)), h ≤ R_s θ ∧ 0 < R_s θ) ∧
        ContinuousOn R_s (Set.Icc (α r.val) (α (r.val + 1))) ∧
        (∀ θ₁ ∈ Set.Icc (α r.val) (α (r.val + 1)), ∀ θ₂ ∈ Set.Icc (α r.val) (α (r.val + 1)),
          |Real.log (R_s θ₁) - Real.log (R_s θ₂)| ≤ (1 / Real.sin ε) * |θ₁ - θ₂|) ∧
        (∀ θ ∈ Set.Icc (α r.val) (α (r.val + 1)), ∀ ρ ∈ Set.Icc 0 (R_s θ),
          o + ρ • (u₀ * Complex.exp (↑θ * Complex.I)) ∈
            convexHull ℝ ({o, o + v r, o + v (nxt r)} : Set ℂ)) := by
    have hs := spokeUnit_eq_mul_exp' hφ (htri_r r) (hdet_r r); dsimp only at hs
    obtain ⟨ha1, ha2, ha3⟩ := hinc _ _ (htri_r r)
    have hsum_r := triAngle_sum_eq_pi hφ.isPLMetric_inducedMetric (htri_r r)
    have hsb := sector_radial_bounds (o := o) hu₀_norm (hv_pos r) (hv_pos (nxt r)) (hdet_r r)
      hε (by rw [hα_step r]; linarith [hθ_ge r]) (by rw [hα_step r]; linarith [hθ_le r])
      (hv_polar r) (hv_nxt_polar r)
      (hs.2.1 ▸ sin_ge_sin_of_ge_of_le_pi_sub hε.le ha2 (by linarith))
      (hs.2.2 ▸ sin_ge_sin_of_ge_of_le_pi_sub hε.le ha3 (by linarith))
    have hvr (s : Fin m) : Real.sin ε ^ (m + 1) * D ≤ ‖v s‖ :=
      (by ring : Real.sin ε ^ (m + 1) * D = Real.sin ε ^ m * (Real.sin ε * D)).trans_le
        ((mul_le_mul_of_nonneg_left hdiam_le_ij (by positivity)).trans (hv_min_s₀ s))
    have hmin_ge : R_min ≤ min ‖v r‖ ‖v (nxt r)‖ * Real.sin ε :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hsin_pos.le hsin_le_one (by omega))
        hD_pos.le).trans ((by ring : Real.sin ε ^ (m + 2) * D =
          (Real.sin ε ^ (m + 1) * D) * Real.sin ε).trans_le
          (mul_le_mul_of_nonneg_right (le_min (hvr r) (hvr (nxt r))) hsin_pos.le))
    exact ⟨hsb.1, hmin_ge.trans hsb.2.1, hsb.2.2⟩
  let N := 3 * m; have hN_pos : 1 ≤ N := by omega
  let p_ext : Fin (N + 1) → ℝ := fun t ↦
    ((t.val / m : ℕ) : ℝ) * (2 * Real.pi) + α (t.val % m) - 2 * Real.pi
  let idx_ext (r : Fin N) : Fin m := ⟨r.val % m, Nat.mod_lt _ hm0⟩
  let sh (r : Fin N) : ℝ := ((r.val / m : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi
  let R_sec_ext : Fin N → ℝ → ℝ := fun r θ ↦
    (TauCeti.Green.triangleDet 0 (v (idx_ext r)) (v (nxt (idx_ext r))) /
      ‖v (nxt (idx_ext r)) - v (idx_ext r)‖) /
      inner ℝ (-Complex.I * ((‖v (nxt (idx_ext r)) - v (idx_ext r)‖⁻¹ : ℝ) •
        (v (nxt (idx_ext r)) - v (idx_ext r)))) (u₀ * Complex.exp (↑θ * Complex.I))
  have hp_ext_shift (r : Fin N) :
      p_ext r.castSucc = sh r + α (idx_ext r).val ∧
        p_ext r.succ = sh r + α ((idx_ext r).val + 1) := by
    refine ⟨by simp [p_ext, idx_ext, sh]; ring, ?_⟩
    dsimp [p_ext, idx_ext, sh]; have hdm := Nat.div_add_mod r.val m
    by_cases hlast : r.val % m + 1 = m
    · have h1 : r.val + 1 = m * (r.val / m + 1) := by linarith
      rw [show (r.val + 1) / m = r.val / m + 1 by rw [h1, Nat.mul_div_right _ hm0],
        show (r.val + 1) % m = 0 by rw [h1, Nat.mul_mod_right], hlast, hα_m]
      simp [show α 0 = 0 by simp [α]]; ring
    · have hlt : r.val % m + 1 < m := lt_of_le_of_ne (Nat.mod_lt _ hm0) hlast
      have h1 : r.val + 1 = r.val % m + 1 + m * (r.val / m) := by linarith
      rw [show (r.val + 1) / m = r.val / m by
          rw [h1, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt hlt, zero_add],
        show (r.val + 1) % m = r.val % m + 1 by
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]]; ring
  have hexp_int_shift (k : ℤ) (θ : ℝ) :
      Complex.exp (↑(θ + (k : ℝ) * (2 * Real.pi)) * Complex.I) = Complex.exp (↑θ * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_intCast,
      mul_assoc, show ↑(2 * Real.pi) * Complex.I = 2 * ↑Real.pi * Complex.I by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift_exp (r : Fin N) (θ : ℝ) :
      u₀ * Complex.exp (↑(θ - sh r) * Complex.I) = u₀ * Complex.exp (↑θ * Complex.I) := by
    congr 1; have h1 := hexp_int_shift (1 - ((r.val / m : ℕ) : ℤ)) θ
    rw [Int.cast_sub, Int.cast_one, Int.cast_natCast] at h1
    rwa [show θ + (1 - ((r.val / m : ℕ) : ℝ)) * (2 * Real.pi) = θ - sh r by dsimp [sh]; ring] at h1
  have hsh_mem {r : Fin N} {θ : ℝ} (hθ : θ ∈ Set.Icc (p_ext r.castSucc) (p_ext r.succ)) :
      θ - sh r ∈ Set.Icc (α (idx_ext r).val) (α ((idx_ext r).val + 1)) := by
    rw [(hp_ext_shift r).1, (hp_ext_shift r).2] at hθ
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hp_ext_lt (r : Fin N) : p_ext r.castSucc < p_ext r.succ := by
    rw [(hp_ext_shift r).1, (hp_ext_shift r).2, hα_step (idx_ext r)]
    linarith [triAngle_pos hφ.isPLMetric_inducedMetric (htri_r (idx_ext r))]
  have hcompat_ext (r : Fin N) (hr : r.val + 1 < N) :
      R_sec_ext r (p_ext r.succ) = R_sec_ext ⟨r.val + 1, hr⟩ (p_ext ⟨r.val + 1, by omega⟩) := by
    let r' : Fin N := ⟨r.val + 1, hr⟩
    have hpt1 : R_sec_ext r (p_ext r.succ) = ‖v (nxt (idx_ext r))‖ := by
      dsimp [R_sec_ext]; rw [← hshift_exp r (p_ext r.succ),
        show p_ext r.succ - sh r = α ((idx_ext r).val + 1) by rw [(hp_ext_shift r).2]; ring]
      exact (hsec_data (idx_ext r)).2.2.2.2.1
    have hpt2 : R_sec_ext r' (p_ext r'.castSucc) = ‖v (idx_ext r')‖ := by
      dsimp [R_sec_ext]; rw [← hshift_exp r' (p_ext r'.castSucc),
        show p_ext r'.castSucc - sh r' = α (idx_ext r').val by rw [(hp_ext_shift r').1]; ring]
      exact (hsec_data (idx_ext r')).2.2.2.1
    rw [hpt1, show nxt (idx_ext r) = idx_ext r' from
      Fin.ext (by simp [nxt, idx_ext, r', cycNext_val]), ← hpt2]; rfl
  have hspec := fanRadial_spec hN_pos p_ext hp_ext_lt R_sec_ext hcompat_ext
    (fun r ↦ ((hsec_data (idx_ext r)).2.2.2.2.2.2.1.comp
      (continuous_id.sub continuous_const).continuousOn
        (fun _ hθ ↦ hsh_mem hθ)).congr fun θ _ ↦ by dsimp [R_sec_ext]; rw [← hshift_exp r θ])
    (fun r θ hθ ↦ by
      have hs := hsec_data (idx_ext r); dsimp [R_sec_ext]; rw [← hshift_exp r θ]
      exact hs.2.1.trans (hs.2.2.2.2.2.1 (θ - sh r) (hsh_mem hθ)).1)
    (fun r θ₁ hθ₁ θ₂ hθ₂ ↦ by
      have hlip := (hsec_data (idx_ext r)).2.2.2.2.2.2.2.1 (θ₁ - sh r) (hsh_mem hθ₁)
        (θ₂ - sh r) (hsh_mem hθ₂)
      dsimp [R_sec_ext]; rw [← hshift_exp r θ₁, ← hshift_exp r θ₂]
      exact hlip.trans_eq (by congr 2; ring_nf))
  let R := fanRadial p_ext R_sec_ext
  have hp0_eq : p_ext 0 = -(2 * Real.pi) := by simp [p_ext, show α 0 = 0 by simp [α]]
  have hpN_eq : p_ext ⟨N, Nat.lt_succ_self N⟩ = 4 * Real.pi := by
    simp [p_ext, N, Nat.mul_div_left 3 hm0, Nat.mul_mod_left 3 m, show α 0 = 0 by simp [α]]; ring
  have hconv_sub (r : Fin m) :
      convexHull ℝ ({o, o + v r, o + v (nxt r)} : Set ℂ) ⊆ φ '' closedStar T i := by
    obtain ⟨σ, hσ, hσ_eq⟩ := (htri_r r).2.2.2
    have hσ_fin : σ = {i, c r, c (nxt r)} := Finset.coe_inj.mp (by simpa using hσ_eq)
    subst hσ_fin; simp only [v, o, add_sub_cancel]
    rw [← hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex (htri_r r) hσ hσ_eq]
    exact Set.image_mono fun x hx ↦ ⟨{i, c r, c (nxt r)}, hσ, by simp, hx⟩
  have hw_ne_o : w ≠ o := fun h0 ↦
    hw_not (h0 ▸ hφ.vertex_mem_interior_image_closedStar Complex.finrank_real_complex hlink)
  have hw_not_un : w ∉ interior (⋃ r : Fin N,
      convexHull ℝ ({o, o + v (idx_ext r), o + v (nxt (idx_ext r))} : Set ℂ)) := fun hw_in ↦
    hw_not (interior_mono (Set.iUnion_subset fun r ↦ hconv_sub (idx_ext r)) hw_in)
  have hp_cov : ∀ θ ∈ Set.Icc (p_ext 0) (p_ext ⟨N, Nat.lt_succ_self N⟩),
      ∃ r : Fin N, θ ∈ Set.Icc (p_ext r.castSucc) (p_ext r.succ) := fun θ hθ ↦ by
    let S := Finset.univ.filter fun r : Fin N ↦ p_ext r.castSucc ≤ θ
    obtain ⟨r, hrS, hrmax⟩ := S.exists_max_image (fun r : Fin N ↦ r.val)
      ⟨⟨0, hN_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ.1⟩⟩
    refine ⟨r, (Finset.mem_filter.mp hrS).2, ?_⟩
    by_cases hlast : r.val + 1 = N
    · exact (show r.succ = ⟨N, Nat.lt_succ_self N⟩ from Fin.ext (by simp [hlast])) ▸ hθ.2
    · by_contra hlt; push Not at hlt
      have := hrmax ⟨r.val + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩)
      dsimp at this; omega
  let arg_w : ℝ := Complex.arg ((w - o) / u₀)
  let θ_w : ℝ := if 0 ≤ arg_w then arg_w else arg_w + 2 * Real.pi
  have hθ_w_lo : 0 ≤ θ_w := by
    dsimp [θ_w]; split_ifs <;> linarith [Complex.neg_pi_lt_arg ((w - o) / u₀)]
  have hθ_w_hi : θ_w < 2 * Real.pi := by
    dsimp [θ_w]; split_ifs <;> linarith [Complex.arg_le_pi ((w - o) / u₀), Real.pi_pos]
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hwo_polar : w - o = ‖w - o‖ • (u₀ * Complex.exp (↑θ_w * Complex.I)) := by
    have hexp_eq : (‖w - o‖ : ℂ) * Complex.exp (↑θ_w * Complex.I) = (w - o) / u₀ := by
      have h1 := Complex.norm_mul_exp_arg_mul_I ((w - o) / u₀)
      rw [norm_div, hu₀_norm, div_one] at h1; dsimp [θ_w]; split_ifs
      · exact h1
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add,
          show (↑(2 * Real.pi) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]; exact h1
    rw [Complex.real_smul, ← mul_assoc, mul_comm (‖w - o‖ : ℂ) u₀, mul_assoc, hexp_eq,
      mul_div_cancel₀ _ hu₀_ne]
  have hw_ge_Rw : R θ_w ≤ ‖w - o‖ := by
    by_contra hlt; push Not at hlt
    have hcov_ext : ∀ r : Fin N, ∀ θ ∈ Set.Icc (p_ext r.castSucc) (p_ext r.succ),
        ∀ ρ ∈ Set.Icc 0 (R θ), o + ρ • (u₀ * Complex.exp (↑θ * Complex.I)) ∈
          convexHull ℝ ({o, o + v (idx_ext r), o + v (nxt (idx_ext r))} : Set ℂ) := by
      intro r θ hθ ρ hρ
      have hR_eq : R θ =
          (TauCeti.Green.triangleDet 0 (v (idx_ext r)) (v (nxt (idx_ext r))) /
            ‖v (nxt (idx_ext r)) - v (idx_ext r)‖) /
          inner ℝ (-Complex.I * ((‖v (nxt (idx_ext r)) - v (idx_ext r)‖⁻¹ : ℝ) •
            (v (nxt (idx_ext r)) - v (idx_ext r)))) (u₀ * Complex.exp (↑(θ - sh r) * Complex.I)) :=
        by dsimp [R]; rw [hspec.1 r θ hθ]; dsimp [R_sec_ext]; rw [hshift_exp r θ]
      have hsec := (hsec_data (idx_ext r)).2.2.2.2.2.2.2.2 (θ - sh r) (hsh_mem hθ) ρ
        ⟨hρ.1, hρ.2.trans_eq hR_eq⟩
      rwa [hshift_exp r θ] at hsec
    exact hw_not_un (polar_open_ball_subset_union_sectors o u₀ hu₀_norm p_ext
      (fun r ↦ v (idx_ext r)) (fun r ↦ v (nxt (idx_ext r))) R hspec.2.1 hcov_ext hp_cov
      (by rw [hp0_eq]; linarith [Real.pi_pos]) (by rw [hpN_eq]; linarith [Real.pi_pos])
      (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne_o)) hlt hwo_polar)
  have hRw_ge_min : R_min ≤ R θ_w :=
    hspec.2.2.1 θ_w ⟨by rw [hp0_eq]; linarith [Real.pi_pos], by rw [hpN_eq]; linarith [Real.pi_pos]⟩
  have hstar_mul : starSepConst ε * D = min (1 / 12 : ℝ) ((1 / 2 : ℝ) * Real.sin
      (min (Real.pi / 2) (Real.log (4 / 3) * Real.sin ε))) * R_min := by
    dsimp [starSepConst, R_min]; rw [hε₀_eq]; ring
  by_cases hz_o : z = o
  · rw [hz_o, dist_eq_norm, hstar_mul]
    exact (mul_le_of_le_one_left hR_min_pos.le ((min_le_left _ _).trans (by norm_num))).trans
      (by linarith [hw_ge_Rw, hRw_ge_min])
  · obtain ⟨s₁, hs₁⟩ : k ∈ Set.range c := hverts ▸ T.mem_vertices_vertexLink_iff.mpr htri.adj_13
    have hcyc_jk : cycAdj m s₀ s₁ := (hadj s₀ s₁).mp
      (vertexLink_oneSkeleton_adj_iff_isTriangle.mpr (by rw [hs₀, hs₁]; exact htri))
    have hz_sub_o : z - o = lam_j • (φ (T.vertex j) - o) + lam_k • (φ (T.vertex k) - o) := by
      rw [hz_eq]; conv_lhs => rw [show o = (lam_i + lam_j + lam_k) • o by rw [hsum, one_smul]]
      module
    obtain ⟨r₀, a, b, ha_nn, hb_nn, hab_sum, hz_comb⟩ : ∃ (r₀ : Fin m) (a b : ℝ),
        0 ≤ a ∧ 0 ≤ b ∧ a + b = lam_j + lam_k ∧ z - o = a • v r₀ + b • v (nxt r₀) := by
      rcases cycAdj_iff.mp hcyc_jk with h1 | h1
      · have hs1_eq : nxt s₀ = s₁ := Fin.ext (by simp [nxt, cycNext_val, h1])
        exact ⟨s₀, lam_j, lam_k, hlj, hlk, rfl, by rw [hz_sub_o]; simp only [v, hs₀, hs1_eq, hs₁]⟩
      · have hs0_eq : nxt s₁ = s₀ := Fin.ext (by simp [nxt, cycNext_val, h1])
        exact ⟨s₁, lam_k, lam_j, hlk, hlj, add_comm _ _,
          by rw [hz_sub_o, add_comm]; simp only [v, hs₁, hs0_eq, hs₀]⟩
    obtain ⟨θ₀, hθ₀_mem, hzo_polar⟩ := ray_comb_polar hu₀_norm (sub_ne_zero.mpr hz_o) ha_nn hb_nn
      (by rw [hα_step r₀]; linarith [hθ_ge r₀]) (by rw [hα_step r₀]; linarith [hθ_le r₀])
      (hv_polar r₀) (hv_nxt_polar r₀) (hv_pos r₀) (hv_pos (nxt r₀)) hz_comb
    have hθ₀_02pi : θ₀ ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨(Finset.sum_nonneg fun s _ ↦ (hθ_ge s).trans' hε.le).trans hθ₀_mem.1,
       hθ₀_mem.2.trans ((Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Finset.mem_filter.mpr
         ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 r₀.isLt⟩)
         (fun x _ _ ↦ (hθ_ge x).trans' hε.le)).trans hα_m.le)⟩
    have hR_shift_eq (q_n : ℕ) (hq_lt : q_n < 3) :
        R (θ₀ + (((q_n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          (TauCeti.Green.triangleDet 0 (v r₀) (v (nxt r₀)) / ‖v (nxt r₀) - v r₀‖) /
            inner ℝ (-Complex.I * ((‖v (nxt r₀) - v r₀‖⁻¹ : ℝ) • (v (nxt r₀) - v r₀)))
              (u₀ * Complex.exp (↑θ₀ * Complex.I)) := by
      let r_k : Fin N := ⟨q_n * m + r₀.val, by
        have := Nat.mul_le_mul_right m (show q_n ≤ 2 by omega); dsimp [N]; omega⟩
      have hk_div : r_k.val / m = q_n := by
        dsimp [r_k]; rw [mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt r₀.isLt, add_zero]
      have hk_mod : r_k.val % m = r₀.val := by
        dsimp [r_k]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r₀.isLt]
      have hmem_k : θ₀ + (((q_n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) ∈
          Set.Icc (p_ext r_k.castSucc) (p_ext r_k.succ) := by
        rw [(hp_ext_shift r_k).1, (hp_ext_shift r_k).2, show sh r_k =
          (((q_n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) by dsimp [sh]; rw [hk_div]; push_cast; ring,
          show idx_ext r_k = r₀ from Fin.ext hk_mod]
        exact ⟨by linarith [hθ₀_mem.1], by linarith [hθ₀_mem.2]⟩
      dsimp [R]; rw [hspec.1 r_k _ hmem_k]; dsimp [R_sec_ext]
      rw [show idx_ext r_k = r₀ from Fin.ext hk_mod, hexp_int_shift]
    have hRθ₀_eq : R θ₀ =
        (TauCeti.Green.triangleDet 0 (v r₀) (v (nxt r₀)) / ‖v (nxt r₀) - v r₀‖) /
          inner ℝ (-Complex.I * ((‖v (nxt r₀) - v r₀‖⁻¹ : ℝ) • (v (nxt r₀) - v r₀)))
            (u₀ * Complex.exp (↑θ₀ * Complex.I)) := by
      simpa only [show θ₀ + (((1 : ℕ) : ℤ) - 1 : ℤ) * (2 * Real.pi) = θ₀ by push_cast; ring] using
        hR_shift_eq 1 (by norm_num)
    have hshift_per (q_n : ℕ) (hq_lt : q_n < 3) :
        R (θ₀ + (((q_n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) = R θ₀ :=
      (hR_shift_eq q_n hq_lt).trans hRθ₀_eq.symm
    have hrz_le : ‖z - o‖ ≤ (2 / 3 : ℝ) * R θ₀ := by
      have hs := hsec_data r₀
      let n₀ := -Complex.I * ((‖v (nxt r₀) - v r₀‖⁻¹ : ℝ) • (v (nxt r₀) - v r₀))
      let h₀ := TauCeti.Green.triangleDet 0 (v r₀) (v (nxt r₀)) / ‖v (nxt r₀) - v r₀‖
      have hn_spoke (w : ℂ) (hw : TauCeti.Green.triangleDet 0 w (v (nxt r₀) - v r₀) =
          TauCeti.Green.triangleDet 0 (v r₀) (v (nxt r₀))) : inner ℝ n₀ w = h₀ := by
        rw [show n₀ = (‖v (nxt r₀) - v r₀‖⁻¹ : ℝ) • (-Complex.I * (v (nxt r₀) - v r₀)) by
          simp [n₀, Complex.real_smul], real_inner_smul_left, inner_neg_I_mul_eq_triangleDet, hw,
          show h₀ = TauCeti.Green.triangleDet 0 (v r₀) (v (nxt r₀)) *
            ‖v (nxt r₀) - v r₀‖⁻¹ from div_eq_mul_inv _ _, mul_comm]
      have hn_v1 := hn_spoke (v r₀) (by simp [TauCeti.Green.triangleDet_def]; ring)
      have hn_v2 := hn_spoke (v (nxt r₀)) (by simp [TauCeti.Green.triangleDet_def]; ring)
      have hin_zo : inner ℝ n₀ (z - o) ≤ (2 / 3 : ℝ) * h₀ := by
        rw [hz_comb, inner_add_right, real_inner_smul_right, real_inner_smul_right, hn_v1, hn_v2,
          ← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hs.1.le
      have hin_polar : inner ℝ n₀ (z - o) =
          ‖z - o‖ * inner ℝ n₀ (u₀ * Complex.exp (↑θ₀ * Complex.I)) := by
        conv_lhs => rw [hzo_polar, real_inner_smul_right]
      rw [hin_polar] at hin_zo
      rwa [hRθ₀_eq, ← mul_div_assoc, le_div_iff₀ (lt_of_lt_of_le hsin_pos (hs.2.2.1 θ₀ hθ₀_mem))]
    obtain ⟨θ_z, hθ_z_mem, hθ_z_diff, hRz_eq, hzo_polar_z⟩ : ∃ θ_z : ℝ,
        θ_z ∈ Set.Icc (p_ext 0) (p_ext ⟨N, Nat.lt_succ_self N⟩) ∧
        |θ_w - θ_z| ≤ Real.pi ∧ R θ_z = R θ₀ ∧
        z - o = ‖z - o‖ • (u₀ * Complex.exp (↑θ_z * Complex.I)) := by
      by_cases hgt_pi : Real.pi < θ_w - θ₀
      · exact ⟨θ₀ + (((2 : ℕ) : ℤ) - 1 : ℤ) * (2 * Real.pi),
          ⟨by rw [hp0_eq]; push_cast; linarith [hθ₀_02pi.1, Real.pi_pos],
           by rw [hpN_eq]; push_cast; linarith [hθ₀_02pi.2]⟩,
          abs_le.mpr ⟨by push_cast; linarith [hθ_w_hi, hθ₀_02pi.1],
            by push_cast; linarith [hθ_w_hi, hθ₀_02pi.1]⟩,
          hshift_per 2 (by norm_num), by rw [hexp_int_shift]; exact hzo_polar⟩
      · by_cases hlt_neg_pi : θ_w - θ₀ < -Real.pi
        · exact ⟨θ₀ + (((0 : ℕ) : ℤ) - 1 : ℤ) * (2 * Real.pi),
            ⟨by rw [hp0_eq]; push_cast; linarith [hθ₀_02pi.1, Real.pi_pos],
             by rw [hpN_eq]; push_cast; linarith [hθ₀_02pi.2, Real.pi_pos]⟩,
            abs_le.mpr ⟨by push_cast; linarith [hθ_w_lo, hθ₀_02pi.2],
              by push_cast; linarith [hθ_w_lo, hθ₀_02pi.2]⟩,
            hshift_per 0 (by norm_num), by rw [hexp_int_shift]; exact hzo_polar⟩
        · exact ⟨θ₀, ⟨by rw [hp0_eq]; linarith [hθ₀_02pi.1, Real.pi_pos],
            by rw [hpN_eq]; linarith [hθ₀_02pi.2, Real.pi_pos]⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩, rfl, hzo_polar⟩
    have hlog_lip := hspec.2.2.2 θ_w ⟨by rw [hp0_eq]; linarith [Real.pi_pos],
      by rw [hpN_eq]; linarith [Real.pi_pos]⟩ θ_z hθ_z_mem
    have hdist_sq : ‖(w - o) - (z - o)‖ ^ 2 =
        ‖w - o‖ ^ 2 + ‖z - o‖ ^ 2 - 2 * ‖w - o‖ * ‖z - o‖ * Real.cos (θ_w - θ_z) := by
      let u1 : ℂ := Complex.exp (↑θ_w * Complex.I); let u2 : ℂ := Complex.exp (↑θ_z * Complex.I)
      have hdiff : (w - o) - (z - o) = u₀ * ((‖w - o‖ : ℂ) * u1 - (‖z - o‖ : ℂ) * u2) := by
        conv_lhs => rw [hwo_polar, hzo_polar_z]
        dsimp only [u1, u2]; rw [Complex.real_smul, Complex.real_smul]; ring
      rw [hdiff, norm_mul, hu₀_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        show ((‖w - o‖ : ℂ) * u1 - (‖z - o‖ : ℂ) * u2).re =
          ‖w - o‖ * Real.cos θ_w - ‖z - o‖ * Real.cos θ_z by simp [u1, u2],
        show ((‖w - o‖ : ℂ) * u1 - (‖z - o‖ : ℂ) * u2).im =
          ‖w - o‖ * Real.sin θ_w - ‖z - o‖ * Real.sin θ_z by simp [u1, u2], Real.cos_sub]
      linear_combination ‖w - o‖ ^ 2 * Real.sin_sq_add_cos_sq θ_w +
        ‖z - o‖ ^ 2 * Real.sin_sq_add_cos_sq θ_z
    have hcore := core_three_case_dist (R_min := R_min) (R_z := R θ_z) (R_w := R θ_w)
      hε hε_le hR_min_pos (hspec.2.2.1 θ_z hθ_z_mem) hRw_ge_min hlog_lip hθ_z_diff
      (norm_pos_iff.mpr (sub_ne_zero.mpr hz_o)) (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne_o))
      (hRz_eq.symm ▸ hrz_le) hw_ge_Rw hdist_sq
    rwa [show (w - o) - (z - o) = w - z by ring, ← dist_eq_norm, ← hstar_mul] at hcore

/-- Single-star separation bound under global `ε`-uniform nondegeneracy at an interior vertex `i`
(`(T.vertexLink i).IsLinkCycle`) for `z` with weight `lam_i ≥ 1 / 3` at `i`. -/
theorem star_sep_of_isLinkCycle_vertex {V : Type*} [DecidableEq V]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) {i j k : V}
    (htri : IsTriangle T i j k) (hlink : (T.vertexLink i).IsLinkCycle)
    {z w : ℂ} (hw_not : w ∉ interior (φ '' closedStar T i))
    {lam_i lam_j lam_k : ℝ} (hli : 1 / 3 ≤ lam_i) (hlj : 0 ≤ lam_j) (hlk : 0 ≤ lam_k)
    (hsum : lam_i + lam_j + lam_k = 1)
    (hz_eq : z = lam_i • φ (T.vertex i) + lam_j • φ (T.vertex j) + lam_k • φ (T.vertex k)) :
    starSepConst ε * Metric.diam (φ '' closedSimplex T {i, j, k}) ≤ dist w z :=
  star_sep_of_incident_angles_ge hφ hnd.1 htri hlink
    (fun u v huv ↦ ⟨hnd.2 i u v huv, hnd.2 u v i huv.rot, hnd.2 v i u huv.rot'⟩)
    hw_not hli hlj hlk hsum hz_eq

/-- Explicit triangle star-separation lower bound for any interior triangle `{i, j, k}` of an
`ε`-uniformly nondegenerate planar geodesic embedding `φ : T.Realization → ℂ`. -/
theorem star_sep_of_uniformlyNondegenerate {V : Type*} [DecidableEq V]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) {i j k : V}
    (htri : IsTriangle T i j k) (hi : (T.vertexLink i).IsLinkCycle)
    (hj : (T.vertexLink j).IsLinkCycle) (hk : (T.vertexLink k).IsLinkCycle)
    {w : ℂ} (hw : w ∈ (interior (φ '' closedStar T i) ∪ interior (φ '' closedStar T j) ∪
      interior (φ '' closedStar T k))ᶜ) {z : ℂ} (hz : z ∈ φ '' closedSimplex T {i, j, k}) :
    starSepConst ε * Metric.diam (φ '' closedSimplex T {i, j, k}) ≤ dist w z := by
  rw [hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri
    (isTriangle_iff.mp htri).2.2.2 (by simp)] at hz
  have hdet := hφ.triangleDet_ne_zero htri
  obtain ⟨u, hu_std, rfl⟩ := (TauCeti.Green.affineMap_image_standardTriangle _ _ _ hdet).symm ▸ hz
  obtain ⟨hu_re, hu_im, hu_sum⟩ := TauCeti.Green.mem_standardTriangle.mp hu_std
  set lam_i : ℝ := 1 - u.re - u.im; set lam_j : ℝ := u.re; set lam_k : ℝ := u.im
  have hz_eq : TauCeti.Green.affineMap (TauCeti.Green.triangleCoordinates (φ (T.vertex i))
        (φ (T.vertex j)) (φ (T.vertex k)) hdet).toContinuousLinearMap (φ (T.vertex i)) u =
      lam_i • φ (T.vertex i) + lam_j • φ (T.vertex j) + lam_k • φ (T.vertex k) := by
    rw [TauCeti.Green.affineMap_apply]
    conv_lhs => rw [show u = u.re • (1 : ℂ) + u.im • Complex.I by apply Complex.ext <;> simp,
      map_add, map_smul, map_smul]; simp only [ContinuousLinearEquiv.coe_coe,
        TauCeti.Green.triangleCoordinates_one, TauCeti.Green.triangleCoordinates_I]
    simp only [lam_i, lam_j, lam_k, Complex.real_smul]; push_cast; ring
  rcases le_or_gt (1 / 3 : ℝ) lam_i with h1 | h1
  · exact star_sep_of_isLinkCycle_vertex hφ hnd htri hi (fun h ↦ hw (Or.inl (Or.inl h)))
      h1 hu_re hu_im (by dsimp [lam_i, lam_j, lam_k]; ring) hz_eq
  · rcases le_or_gt (1 / 3 : ℝ) lam_j with h2 | h2
    · rw [show ({i, j, k} : Finset V) = {j, k, i} by ext; simp; tauto]
      exact star_sep_of_isLinkCycle_vertex (lam_i := lam_j) (lam_j := lam_k) (lam_k := lam_i)
        hφ hnd htri.rot hj (fun h ↦ hw (Or.inl (Or.inr h))) h2 hu_im (by dsimp [lam_i]; linarith)
        (by dsimp [lam_i, lam_j, lam_k]; ring) (by rw [hz_eq]; module)
    · rw [show ({i, j, k} : Finset V) = {k, i, j} by ext; simp; tauto]
      exact star_sep_of_isLinkCycle_vertex (lam_i := lam_k) (lam_j := lam_i) (lam_k := lam_j)
        hφ hnd htri.rot' hk (fun h ↦ hw (Or.inr h))
        (by dsimp [lam_i, lam_j, lam_k] at h1 h2; linarith) (by dsimp [lam_i]; linarith) hu_re
        (by dsimp [lam_i, lam_j, lam_k]; ring) (by rw [hz_eq]; module)

/-- Existential universal star-separation lower bound depending only on `ε > 0`. -/
theorem exists_star_sep_const_of_uniformlyNondegenerate (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type*} [DecidableEq V] {T : AbstractSimplicialComplex V}
      {φ : T.Realization → ℂ}, IsGeodesicEmbedding T φ →
      IsUniformlyNondegenerate T (inducedMetric T φ) ε → ∀ {i j k : V}, IsTriangle T i j k →
        (T.vertexLink i).IsLinkCycle → (T.vertexLink j).IsLinkCycle →
        (T.vertexLink k).IsLinkCycle → ∀ w ∈ (interior (φ '' closedStar T i) ∪
          interior (φ '' closedStar T j) ∪ interior (φ '' closedStar T k))ᶜ,
        ∀ z ∈ φ '' closedSimplex T {i, j, k},
          δ * Metric.diam (φ '' closedSimplex T {i, j, k}) ≤ dist w z :=
  ⟨starSepConst ε, starSepConst_pos hε, fun {_} _ _ _ hφ hnd _ _ _ htri hi hj hk _ hw _ hz ↦
    star_sep_of_uniformlyNondegenerate hφ hnd htri hi hj hk hw hz⟩

/-- Metric `Metric.infDist` formulation of the universal triangle star-separation lower bound. -/
theorem exists_star_sep_infDist_of_uniformlyNondegenerate (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type*} [DecidableEq V] {T : AbstractSimplicialComplex V}
      {φ : T.Realization → ℂ}, IsGeodesicEmbedding T φ →
      IsUniformlyNondegenerate T (inducedMetric T φ) ε → ∀ {i j k : V}, IsTriangle T i j k →
        (T.vertexLink i).IsLinkCycle → (T.vertexLink j).IsLinkCycle →
        (T.vertexLink k).IsLinkCycle → ∀ z ∈ φ '' closedSimplex T {i, j, k},
          δ * Metric.diam (φ '' closedSimplex T {i, j, k}) ≤ Metric.infDist z
            (interior (φ '' closedStar T i) ∪ interior (φ '' closedStar T j) ∪
              interior (φ '' closedStar T k))ᶜ := by
  obtain ⟨δ, hδ, hpt⟩ := exists_star_sep_const_of_uniformlyNondegenerate ε hε
  refine ⟨δ, hδ, fun {V} _ T φ hφ hnd i j k htri hi hj hk z hz ↦ ?_⟩
  have hcpct : IsCompact (φ '' closedStar T i ∪ φ '' closedStar T j ∪ φ '' closedStar T k) :=
    (((isCompact_closedStar (isLinkCycle_iff.mp hi).1).image hφ.continuous).union
      ((isCompact_closedStar (isLinkCycle_iff.mp hj).1).image hφ.continuous)).union
      ((isCompact_closedStar (isLinkCycle_iff.mp hk).1).image hφ.continuous)
  obtain ⟨R, hR⟩ := hcpct.isBounded.subset_closedBall (0 : ℂ)
  have hne : (interior (φ '' closedStar T i) ∪ interior (φ '' closedStar T j) ∪
      interior (φ '' closedStar T k))ᶜ.Nonempty := ⟨((max R 0 + 1 : ℝ) : ℂ), fun hmem ↦ by
    have hball := hR (by
      rcases hmem with (h | h) | h <;>
        [exact Or.inl (Or.inl (interior_subset h));
         exact Or.inl (Or.inr (interior_subset h)); exact Or.inr (interior_subset h)])
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hball; linarith [le_max_left R 0]⟩
  exact (Metric.le_infDist hne).mpr fun w hw ↦ dist_comm w z ▸ hpt hφ hnd htri hi hj hk w hw z hz

/-- Extended metric `Metric.infEDist` formulation of the universal triangle star-separation bound.
-/
theorem exists_star_sep_infEdist_of_uniformlyNondegenerate (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type*} [DecidableEq V] {T : AbstractSimplicialComplex V}
      {φ : T.Realization → ℂ}, IsGeodesicEmbedding T φ →
      IsUniformlyNondegenerate T (inducedMetric T φ) ε → ∀ {i j k : V}, IsTriangle T i j k →
        (T.vertexLink i).IsLinkCycle → (T.vertexLink j).IsLinkCycle →
        (T.vertexLink k).IsLinkCycle → ∀ z ∈ φ '' closedSimplex T {i, j, k},
          ENNReal.ofReal (δ * Metric.diam (φ '' closedSimplex T {i, j, k})) ≤ Metric.infEDist z
            (interior (φ '' closedStar T i) ∪ interior (φ '' closedStar T j) ∪
              interior (φ '' closedStar T k))ᶜ := by
  obtain ⟨δ, hδ, hpt⟩ := exists_star_sep_const_of_uniformlyNondegenerate ε hε
  refine ⟨δ, hδ, fun {_} _ _ _ hφ hnd _ _ _ htri hi hj hk z hz ↦ ?_⟩
  exact Metric.le_infEDist.mpr fun w hw ↦ by
    rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal (hpt hφ hnd htri hi hj hk w hw z hz)

/-! ### 5. $1$-Ring Spoke-Length Separation from `(φ '' openStar T i)ᶜ` and Boundary -/

/-- Local $1$-ring spoke separation at an interior vertex `i` (`(T.vertexLink i).IsLinkCycle`)
whose incident triangles have all interior angles at least `ε > 0`. -/
theorem star_sep_spoke_of_incident_angles_ge {V : Type*}
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hε : 0 < ε) {i j : V} (hlink : (T.vertexLink i).IsLinkCycle)
    (hinc : ∀ u v : V, IsTriangle T i u v →
      ε ≤ triAngle (inducedMetric T φ) i u v ∧ ε ≤ triAngle (inducedMetric T φ) u v i ∧
        ε ≤ triAngle (inducedMetric T φ) v i u)
    (hij : T.oneSkeleton.Adj i j) {w : ℂ} (hw : w ∉ φ '' openStar T i) :
    starSepConst ε * ‖φ (T.vertex j) - φ (T.vertex i)‖ ≤ ‖w - φ (T.vertex i)‖ := by
  classical
  obtain ⟨m, hm, c, -, hverts, -, -, htri_c⟩ := exists_cyclic_enum_triangles hlink
  obtain ⟨r, rfl⟩ := hverts ▸ T.mem_vertices_vertexLink_iff.mpr hij
  set k : V := c (cycNext (by omega) r); have htri : IsTriangle T i (c r) k := htri_c r
  have hsep := star_sep_of_incident_angles_ge (z := φ (T.vertex i)) hφ hε htri hlink hinc
    (image_openStar_eq_interior_image_closedStar hφ hlink ▸ hw)
    (lam_i := 1) (lam_j := 0) (lam_k := 0) (by norm_num) le_rfl le_rfl (by norm_num) (by simp)
  have hbd :=
    ((isCompact_closedSimplex (isTriangle_iff.mp htri).2.2.2).image hφ.continuous).isBounded
  have hdiam_ge : ‖φ (T.vertex (c r)) - φ (T.vertex i)‖ ≤
      Metric.diam (φ '' closedSimplex T {i, c r, k}) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hbd ⟨T.vertex (c r), mem_closedSimplex_iff.mpr
      (by rw [AbstractSimplicialComplex.support_vertex]; simp), rfl⟩ ⟨T.vertex i,
      mem_closedSimplex_iff.mpr (by rw [AbstractSimplicialComplex.support_vertex]; simp), rfl⟩
  rw [← dist_eq_norm w]
  exact (mul_le_mul_of_nonneg_left hdiam_ge (starSepConst_pos hε).le).trans hsep

/-- Spoke-length separation bound from `(φ '' openStar T i)ᶜ` under `ε`-uniform nondegeneracy. -/
theorem star_sep_spoke_of_notMem_image_openStar {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) {i j : V}
    (hlink : (T.vertexLink i).IsLinkCycle) (hij : T.oneSkeleton.Adj i j) {w : ℂ}
    (hw : w ∉ φ '' openStar T i) :
    starSepConst ε * ‖φ (T.vertex j) - φ (T.vertex i)‖ ≤ ‖w - φ (T.vertex i)‖ :=
  star_sep_spoke_of_incident_angles_ge hφ hnd.1 hlink
    (fun u v huv ↦ ⟨hnd.2 i u v huv, hnd.2 u v i huv.rot, hnd.2 v i u huv.rot'⟩) hij hw

/-- Spoke-length separation bound on `frontier (φ '' closedStar T i)`. -/
theorem star_sep_spoke_of_mem_frontier_image_closedStar {V : Type*}
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) {i j : V}
    (hlink : (T.vertexLink i).IsLinkCycle) (hij : T.oneSkeleton.Adj i j) {w : ℂ}
    (hw : w ∈ frontier (φ '' closedStar T i)) :
    starSepConst ε * ‖φ (T.vertex j) - φ (T.vertex i)‖ ≤ ‖w - φ (T.vertex i)‖ :=
  star_sep_spoke_of_notMem_image_openStar hφ hnd hlink hij
    (image_openStar_eq_interior_image_closedStar hφ hlink ▸ hw.2)

/-- Metric `Metric.infDist` lower bound from `φ (T.vertex i)` to `(φ '' openStar T i)ᶜ`. -/
theorem star_sep_spoke_infDist_of_uniformlyNondegenerate {V : Type*}
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) {i j : V}
    (hlink : (T.vertexLink i).IsLinkCycle) (hij : T.oneSkeleton.Adj i j) :
    starSepConst ε * ‖φ (T.vertex j) - φ (T.vertex i)‖ ≤
      Metric.infDist (φ (T.vertex i)) (φ '' openStar T i)ᶜ := by
  obtain ⟨R, hR⟩ := ((isCompact_closedStar (isLinkCycle_iff.mp hlink).1).image
    hφ.continuous).isBounded.subset_closedBall (0 : ℂ)
  have hne : (φ '' openStar T i)ᶜ.Nonempty := ⟨((max R 0 + 1 : ℝ) : ℂ), fun hmem ↦ by
    have hball := hR (Set.image_mono (openStar_subset_closedStar T i) hmem)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hball; linarith [le_max_left R 0]⟩
  refine (Metric.le_infDist hne).mpr fun w hw ↦ ?_; rw [dist_comm, dist_eq_norm]
  exact star_sep_spoke_of_notMem_image_openStar hφ hnd hlink hij hw

/-- Extended `Metric.infEDist` lower bound from `φ (T.vertex i)` to `(φ '' openStar T i)ᶜ`. -/
theorem star_sep_spoke_infEdist_of_uniformlyNondegenerate {V : Type*}
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) {i j : V}
    (hlink : (T.vertexLink i).IsLinkCycle) (hij : T.oneSkeleton.Adj i j) :
    ENNReal.ofReal (starSepConst ε * ‖φ (T.vertex j) - φ (T.vertex i)‖) ≤
      Metric.infEDist (φ (T.vertex i)) (φ '' openStar T i)ᶜ :=
  Metric.le_infEDist.mpr fun w hw ↦ by
    rw [edist_dist, dist_comm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (star_sep_spoke_of_notMem_image_openStar hφ hnd hlink hij hw)

end StarSeparationBounds
end Papers.arxiv_2208_04304
