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

public import Papers.arxiv_2208_04304.BarycentricQC
public import Papers.arxiv_2208_04304.EuclideanPreliminaries
public import Papers.arxiv_2208_04304.KeyEstimate
public import Papers.arxiv_2208_04304.StarSeparation

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Global Boundedness of the Conformal Factor (Lemma `\label{boundedness}`)

This module formalizes in Lean with standard axioms Lemma `\label{boundedness}` from Section 4 of
Song Dai's paper *A Remark on the Rigidity of Delaunay Triangulated Plane* (`arXiv:2208.04304v1`):
given a locally finite triangulated surface $T$, a planar geodesic homeomorphism $\phi : |T| \to
\mathbb{C}$, and a planar geodesic embedding $\phi' : |T| \to \mathbb{C}$ whose induced PL metrics
$l = l(\phi)$ and $l' = l(\phi')$ are both $\varepsilon$-uniformly nondegenerate and Delaunay, if
$l' = u * l$ is discretely conformal with conformal factor $u : V \to \mathbb{R}$, then $u$ is
globally bounded on $V$.

## Main declarations

- `boundedness_of_conformal_factor`: explicit-bound global boundedness `∃ B : ℝ, ∀ v : V, |u v| ≤ B`
  from `BarycentricQC.exists_qc_annulus_containment_subcomplexPolyhedron`,
  `StarSeparation.subcomplex_ball_sandwich_of_geodesicHomeomorphism`, and
  `KeyEstimate.key_estimate` (in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 4, Lemma 4.4 (`\label{boundedness}`, lines 284–288): `boundedness_of_conformal_factor`.
-/

public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.Green
open scoped Real

section Boundedness

private lemma isGeodesicEmbedding_sub_const {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) (z₀ : ℂ) :
    IsGeodesicEmbedding T (fun x ↦ φ x - z₀) := by
  let h : ℂ ≃ₜ ℂ := Homeomorph.subRight z₀
  refine ⟨h.isEmbedding.comp hφ.isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  change (fun w : ℂ ↦ w - z₀) ∘ φ '' closedSimplex T σ =
    segment ℝ (φ (T.vertex i) - z₀) (φ (T.vertex j) - z₀)
  rw [Set.image_comp, hφ.image_closedSimplex_edge hij hσ hσ_eq]
  ext w
  simp only [Set.mem_image, segment_eq_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(1 - t) • φ (T.vertex i) + t • φ (T.vertex j), ⟨t, ht, rfl⟩, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring

private lemma isGeodesicHomeomorphism_sub_const {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicHomeomorphism T φ) (z₀ : ℂ) :
    IsGeodesicHomeomorphism T (fun x ↦ φ x - z₀) :=
  ⟨isGeodesicEmbedding_sub_const hφ.isGeodesicEmbedding z₀,
    (Homeomorph.subRight z₀).surjective.comp hφ.surjective⟩

private lemma inducedMetric_sub_const {V : Type*} {T : AbstractSimplicialComplex V}
    (φ : T.Realization → ℂ) (z₀ : ℂ) :
    inducedMetric T (fun x ↦ φ x - z₀) = inducedMetric T φ := by
  ext i j
  simp only [inducedMetric_apply, sub_sub_sub_cancel_right]

/-- Global boundedness of the conformal factor (Lemma `\label{boundedness}`): if `φ` is a planar
geodesic homeomorphism of a locally finite triangulated surface `T` onto `ℂ`, `φ'` is a planar
geodesic embedding of `T` into `ℂ`, both induced PL metrics satisfy `ε`-uniform nondegeneracy and
the Delaunay condition, and `l(φ') = conformalScale u l(φ)` on $1$-skeleton edges, then the
conformal factor `u` is uniformly bounded on `V`. -/
theorem boundedness_of_conformal_factor {V : Type*} {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε)
    (hdel : IsDelaunay T (inducedMetric T φ))
    (hdel' : IsDelaunay T (inducedMetric T φ'))
    {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b) :
    ∃ B : ℝ, ∀ v : V, |u v| ≤ B := by
  have : Nonempty V := hφ.nonempty_vertices
  let a₀ : V := Classical.arbitrary V
  let φ₀ : T.Realization → ℂ := fun x ↦ φ x - φ (T.vertex a₀)
  let φ'₀ : T.Realization → ℂ := fun x ↦ φ' x - φ' (T.vertex a₀)
  have hφ₀ : IsGeodesicHomeomorphism T φ₀ :=
    isGeodesicHomeomorphism_sub_const hφ (φ (T.vertex a₀))
  have hφ'₀ : IsGeodesicEmbedding T φ'₀ :=
    isGeodesicEmbedding_sub_const hφ' (φ' (T.vertex a₀))
  have hm₀ : inducedMetric T φ₀ = inducedMetric T φ :=
    inducedMetric_sub_const φ (φ (T.vertex a₀))
  have hm'₀ : inducedMetric T φ'₀ = inducedMetric T φ' :=
    inducedMetric_sub_const φ' (φ' (T.vertex a₀))
  have hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ₀) ε := hm₀ ▸ hnd
  have hnd'₀ : IsUniformlyNondegenerate T (inducedMetric T φ'₀) ε := hm'₀ ▸ hnd'
  have hdel₀ : IsDelaunay T (inducedMetric T φ₀) := hm₀ ▸ hdel
  have hdel'₀ : IsDelaunay T (inducedMetric T φ'₀) := hm'₀ ▸ hdel'
  have hconf₀ : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ'₀ a b = conformalScale u (inducedMetric T φ₀) a b := by
    intro a b hab
    rw [hm₀, hm'₀]
    exact hconf a b hab
  have hconf₀_neg : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ₀ a b = conformalScale (-u) (inducedMetric T φ'₀) a b :=
    fun a b hab ↦ conformalScale_neg_eq (hconf₀ a b hab)
  have ha₀_eq : φ₀ (T.vertex a₀) = 0 := sub_self _
  have ha'₀_eq : φ'₀ (T.vertex a₀) = 0 := sub_self _
  have hlink₀ : (T.vertexLink a₀).IsLinkCycle :=
    hφ₀.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex hsurf a₀
  have hstar_cpct : IsCompact (φ₀ '' closedStar T a₀) :=
    (isCompact_closedStar (isLinkCycle_iff.mp hlink₀).1).image
      hφ₀.isGeodesicEmbedding.continuous
  obtain ⟨R_raw, hR_raw⟩ := hstar_cpct.isBounded.subset_ball 0
  set R_star : ℝ := max R_raw 1
  have hR_star_pos : 0 < R_star := by positivity
  have hstar_sub : φ₀ '' closedStar T a₀ ⊆ Metric.ball 0 R_star :=
    hR_raw.trans (Metric.ball_subset_ball (le_max_left R_raw 1))
  have hε_pos : 0 < ε := hnd.1
  have hε_le_pi3 : ε ≤ Real.pi / 3 := by
    obtain ⟨m, hm, c, _, _, hadj, _, htri⟩ := exists_cyclic_enum_triangles hlink₀
    let r₀ : Fin m := ⟨0, by omega⟩
    have ht := htri r₀
    linarith [triAngle_sum_eq_pi hφ.isGeodesicEmbedding.isPLMetric_inducedMetric ht,
      hnd.2 _ _ _ ht, hnd.2 _ _ _ ht.rot, hnd.2 _ _ _ ht.rot']
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith [Real.pi_pos])
  set C : ℝ := subcomplexBallConst ε
  have hC_gt_one : 1 < C := one_lt_subcomplexBallConst hε_pos
  have hC_pos : 0 < C := subcomplexBallConst_pos hε_pos
  set C' : ℝ := Real.exp (200 * Real.pi * max 1 (4 / Real.sin ε ^ 8))
  have harg_pos : 0 < 200 * Real.pi * max 1 (4 / Real.sin ε ^ 8) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmax : 0 < max (1 : ℝ) (4 / Real.sin ε ^ 8) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hC'_gt_one : 1 < C' := Real.one_lt_exp_iff.mpr harg_pos
  have hC'_pos : 0 < C' := Real.exp_pos _
  set M : ℝ := keyEstimateConst ε
  have hM_pos : 0 < M := keyEstimateConst_pos hε_pos
  let B : ℝ := |u a₀| + (Real.log (C ^ 2 * C') + 2 * M)
  refine ⟨B, fun b ↦ ?_⟩
  set r₀ : ℝ := max R_star (2 * C * (‖φ₀ (T.vertex b)‖ + 1))
  have hr₀_ge_R : R_star ≤ r₀ := le_max_left _ _
  have hr₀_ge_b : 2 * C * (‖φ₀ (T.vertex b)‖ + 1) ≤ r₀ := le_max_right _ _
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hR_star_pos hr₀_ge_R
  set r₂ : ℝ := C * C' * r₀
  have hCC'_gt_one : 1 < C * C' := one_lt_mul_of_lt_of_le hC_gt_one hC'_gt_one.le
  have hr₀_lt_r₂ : r₀ < r₂ := by
    simpa only [r₂, one_mul] using mul_lt_mul_of_pos_right hCC'_gt_one hr₀_pos
  have hr₂_pos : 0 < r₂ := lt_trans hr₀_pos hr₀_lt_r₂
  have hstar_r₀ : φ₀ '' closedStar T a₀ ⊆ Metric.ball 0 r₀ :=
    hstar_sub.trans (Metric.ball_subset_ball hr₀_ge_R)
  have hstar_r₂ : φ₀ '' closedStar T a₀ ⊆ Metric.ball 0 r₂ :=
    hstar_r₀.trans (Metric.ball_subset_ball hr₀_lt_r₂.le)
  let T₁ := inducedSubcomplex T {v : V | φ₀ (T.vertex v) ∈ Metric.ball 0 r₀}
  let T₂ := inducedSubcomplex T {v : V | φ₀ (T.vertex v) ∈ Metric.ball 0 r₂}
  obtain ⟨hT₁_le, hT₁_cov, hT₁_sub⟩ :=
    subcomplex_ball_sandwich_of_geodesicHomeomorphism hsurf hφ₀ hnd₀ ha₀_eq hr₀_pos hstar_r₀
  obtain ⟨hT₂_le, hT₂_cov, hT₂_sub⟩ :=
    subcomplex_ball_sandwich_of_geodesicHomeomorphism hsurf hφ₀ hnd₀ ha₀_eq hr₂_pos hstar_r₂
  have hT₂_cov' : Metric.ball 0 (C' * r₀) ⊆ φ₀ '' subcomplexPolyhedron T T₂ := by
    have hr₂_div : r₂ / C = C' * r₀ := by
      dsimp only [r₂]
      rw [show C * C' * r₀ = C * (C' * r₀) by ring, mul_div_cancel_left₀ _ hC_pos.ne']
    rwa [← hr₂_div]
  obtain ⟨r', hr'_pos, hT₁'_sub, hT₂'_cov⟩ :=
    exists_qc_annulus_containment_subcomplexPolyhedron hsurf hφ₀ hφ'₀ hnd₀ hnd'₀
      ha₀_eq ha'₀_eq hr₀_pos hT₁_le hT₂_le hT₁_sub hT₂_cov'
  have ha₀_ball_r₀ : φ₀ (T.vertex a₀) ∈ Metric.ball 0 r₀ := by
    rw [ha₀_eq]; exact Metric.mem_ball_self hr₀_pos
  have ha₀_ball_half : φ₀ (T.vertex a₀) ∈ Metric.ball 0 ((r₀ / C) / 2) := by
    rw [ha₀_eq]; exact Metric.mem_ball_self (by positivity)
  have hb_norm_half : ‖φ₀ (T.vertex b)‖ < (r₀ / C) / 2 := by
    have h1 : 2 * C * ‖φ₀ (T.vertex b)‖ < r₀ := by linarith [hC_pos]
    rw [lt_div_iff₀ two_pos, lt_div_iff₀ hC_pos]
    linarith
  have hb_ball_half : φ₀ (T.vertex b) ∈ Metric.ball 0 ((r₀ / C) / 2) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hb_norm_half
  have hb_ball_r₀ : φ₀ (T.vertex b) ∈ Metric.ball 0 r₀ := by
    have hlt : (r₀ / C) / 2 < r₀ := by
      rw [div_lt_iff₀ two_pos, div_lt_iff₀ hC_pos]
      nlinarith [hr₀_pos, hC_gt_one]
    exact Metric.ball_subset_ball hlt.le hb_ball_half
  have hb_ball_r₂ : φ₀ (T.vertex b) ∈ Metric.ball 0 r₂ :=
    Metric.ball_subset_ball hr₀_lt_r₂.le hb_ball_r₀
  have ha₀_ball_r₂ : φ₀ (T.vertex a₀) ∈ Metric.ball 0 r₂ :=
    Metric.ball_subset_ball hr₀_lt_r₂.le ha₀_ball_r₀
  have ha₀_T₁ : a₀ ∈ T₁.vertices := by
    simpa only [T₁, vertices_inducedSubcomplex, Set.mem_ofPred_eq] using ha₀_ball_r₀
  have hb_T₁ : b ∈ T₁.vertices := by
    simpa only [T₁, vertices_inducedSubcomplex, Set.mem_ofPred_eq] using hb_ball_r₀
  have ha₀_T₂ : a₀ ∈ T₂.vertices := by
    simpa only [T₂, vertices_inducedSubcomplex, Set.mem_ofPred_eq] using ha₀_ball_r₂
  have hb_T₂ : b ∈ T₂.vertices := by
    simpa only [T₂, vertices_inducedSubcomplex, Set.mem_ofPred_eq] using hb_ball_r₂
  have ha'₀_ball_r' : φ'₀ (T.vertex a₀) ∈ Metric.ball 0 ((2 * r') / 2) := by
    rw [ha'₀_eq]; exact Metric.mem_ball_self (by positivity)
  have hb'_ball_r' : φ'₀ (T.vertex b) ∈ Metric.ball 0 ((2 * r') / 2) := by
    have hmem : φ'₀ (T.vertex b) ∈ Metric.ball 0 r' :=
      hT₁'_sub ⟨T.vertex b, vertex_mem_subcomplexPolyhedron_iff.mpr hb_T₁, rfl⟩
    simpa only [show (2 * r') / 2 = r' by ring] using hmem
  have hkey_fwd_a₀ : Real.log ((2 * r') / r₂) - M ≤ u a₀ :=
    key_estimate hsurf hφ₀.isGeodesicEmbedding hφ'₀ hnd₀ hnd'₀ hdel₀ hdel'₀ hconf₀
      hr₂_pos (by positivity) hT₂_sub hT₂'_cov a₀ ha₀_T₂ ha'₀_ball_r'
  have hkey_fwd_b : Real.log ((2 * r') / r₂) - M ≤ u b :=
    key_estimate hsurf hφ₀.isGeodesicEmbedding hφ'₀ hnd₀ hnd'₀ hdel₀ hdel'₀ hconf₀
      hr₂_pos (by positivity) hT₂_sub hT₂'_cov b hb_T₂ hb'_ball_r'
  have hkey_rev_a₀ : Real.log ((r₀ / C) / r') - M ≤ -u a₀ :=
    key_estimate hsurf hφ'₀ hφ₀.isGeodesicEmbedding hnd'₀ hnd₀ hdel'₀ hdel₀ hconf₀_neg
      hr'_pos (div_pos hr₀_pos hC_pos) hT₁'_sub hT₁_cov a₀ ha₀_T₁ ha₀_ball_half
  have hkey_rev_b : Real.log ((r₀ / C) / r') - M ≤ -u b :=
    key_estimate hsurf hφ'₀ hφ₀.isGeodesicEmbedding hnd'₀ hnd₀ hdel'₀ hdel₀ hconf₀_neg
      hr'_pos (div_pos hr₀_pos hC_pos) hT₁'_sub hT₁_cov b hb_T₁ hb_ball_half
  have hsum_logs_ge :
      -Real.log (C ^ 2 * C') ≤ Real.log ((2 * r') / r₂) + Real.log ((r₀ / C) / r') := by
    have hprod_eq : ((2 * r') / r₂) * ((r₀ / C) / r') = 2 / (C ^ 2 * C') := by
      dsimp only [r₂]
      field_simp [hr'_pos.ne', hr₀_pos.ne', hC_pos.ne', hC'_pos.ne']
    rw [← Real.log_mul (by positivity) (by positivity), hprod_eq, ← Real.log_inv, inv_eq_one_div]
    refine Real.log_le_log (by positivity) ?_
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hdiff_abs : |u b - u a₀| ≤ Real.log (C ^ 2 * C') + 2 * M :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |u b| ≤ |u a₀| + |u b - u a₀| := by
    calc |u b| = |u a₀ + (u b - u a₀)| := by ring_nf
      _ ≤ |u a₀| + |u b - u a₀| := abs_add_le _ _
  linarith

end Boundedness

end Papers.arxiv_2208_04304
