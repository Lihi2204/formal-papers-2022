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

public import Papers.arxiv_2208_04304.HyperbolicMaxPrinciples
public import Papers.arxiv_2208_04304.EuclideanPreliminaries

/-!
# Key Conformal-Factor Lower Bound (Lemma `\label{key estimate}`)

This module formalizes in Lean with standard axioms the key lower bound on the Euclidean discrete
conformal factor (`\label{key estimate}`) from Section 4 of Song Dai's paper *A Remark on the
Rigidity of Delaunay Triangulated Plane* (`arXiv:2208.04304v1`).

Given two uniformly nondegenerate Delaunay planar geodesic embeddings
$\phi, \phi' : |T| \to \mathbb{C}$ related by a discrete conformal factor $u$ and a subcomplex
$T_0 \le T$ satisfying $\phi(|T_0|) \subset D_r$ and $D_{r'} \subset \phi'(|T_0|)$, every vertex
$i \in T_0$ with $\phi'(i) \in D_{r'/2}$ satisfies $u_i \ge \log(r'/r) - M(\varepsilon)$ for an
explicit positive constant $M(\varepsilon) = -\log(\sin^3(\min(\varepsilon, \pi/3)) / 32)$
depending only on the nondegeneracy angle bound $\varepsilon > 0$.

## Main declarations

- `keyEstimateConst`, `keyEstimateConst_def`, `keyEstimateConst_pos`: explicit positive constant
  $M(\varepsilon) = -\log(\sin^3(\min(\varepsilon, \pi / 3)) / 32)$.
- `key_estimate`: explicit-constant form of Lemma `\label{key estimate}`.
- `exists_key_estimate_const`: existential form `∃ M > 0, ...` matching the statement of
  Lemma `\label{key estimate}` (all in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 4, Lemma 4.2 (`\label{key estimate}`, lines 243–248 and 257–283):
  `keyEstimateConst`, `keyEstimateConst_pos`, `key_estimate`, `exists_key_estimate_const`.
-/

public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Green
open scoped Real

section KeyEstimate

/-- Explicit positive constant `M(ε) = -log (sin (min ε (π / 3)) ^ 3 / 32)` for the discrete
conformal factor lower bound on covered disks. -/
noncomputable def keyEstimateConst (ε : ℝ) : ℝ :=
  -Real.log (Real.sin (min ε (Real.pi / 3)) ^ 3 / 32)

/-- Definitional unfolding of `keyEstimateConst`. -/
lemma keyEstimateConst_def (ε : ℝ) :
    keyEstimateConst ε = -Real.log (Real.sin (min ε (Real.pi / 3)) ^ 3 / 32) := by rfl

/-- For every `ε > 0`, `keyEstimateConst ε` is strictly positive. -/
theorem keyEstimateConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < keyEstimateConst ε := by
  rw [keyEstimateConst_def]
  set ε₀ : ℝ := min ε (Real.pi / 3)
  have hε₀_pos : 0 < ε₀ := lt_min hε (div_pos Real.pi_pos (by norm_num))
  have hε₀_le : ε₀ ≤ Real.pi / 3 := min_le_right _ _
  have hsin_pos : 0 < Real.sin ε₀ :=
    Real.sin_pos_of_pos_of_lt_pi hε₀_pos (by linarith [Real.pi_pos])
  have hsin_le_one : Real.sin ε₀ ≤ 1 := Real.sin_le_one ε₀
  have hpow_le : Real.sin ε₀ ^ 3 ≤ 1 := by nlinarith [sq_nonneg (Real.sin ε₀)]
  have hdiv_pos : 0 < Real.sin ε₀ ^ 3 / 32 := by positivity
  have hdiv_lt : Real.sin ε₀ ^ 3 / 32 < 1 := by linarith
  linarith [Real.log_neg hdiv_pos hdiv_lt]

private lemma isGeodesicEmbedding_smul {V : Type*} {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {c : ℝ} (hc : 0 < c) :
    IsGeodesicEmbedding T (fun x ↦ c • φ x) := by
  have hemb : Topology.IsEmbedding (fun x ↦ c • φ x) :=
    (Homeomorph.smulOfNeZero c hc.ne').isEmbedding.comp hφ.isEmbedding
  refine ⟨hemb, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  change ((fun z : ℂ ↦ c • z) ∘ φ) '' closedSimplex T σ =
    segment ℝ (c • φ (T.vertex i)) (c • φ (T.vertex j))
  rw [Set.image_comp, hφ.image_closedSimplex_edge hij hσ hσ_eq]
  ext z
  simp only [Set.mem_image, segment_eq_image]
  constructor
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [smul_add, smul_comm c]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(1 - t) • φ (T.vertex i) + t • φ (T.vertex j), ⟨t, ht, rfl⟩, ?_⟩
    simp only [smul_add, smul_comm c]

private lemma inducedMetric_smul {V : Type*} {T : AbstractSimplicialComplex V}
    (φ : T.Realization → ℂ) {c : ℝ} (hc : 0 < c) (a b : V) :
    inducedMetric T (fun x ↦ c • φ x) a b = c * inducedMetric T φ a b := by
  rw [inducedMetric_apply, inducedMetric_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hc.le]

private lemma triAngle_inducedMetric_smul {V : Type*} {T : AbstractSimplicialComplex V}
    (φ : T.Realization → ℂ) {c : ℝ} (hc : 0 < c) (i j k : V) :
    triAngle (inducedMetric T (fun x ↦ c • φ x)) i j k =
      triAngle (inducedMetric T φ) i j k := by
  have hmet : inducedMetric T (fun x ↦ c • φ x) = fun a b ↦ c * inducedMetric T φ a b := by
    ext a b; exact inducedMetric_smul φ hc a b
  rw [hmet, triAngle_const_mul hc.ne']

private lemma isTriangle_of_oneRingComplex {V : Type*} {T : AbstractSimplicialComplex V} {i : V}
    {a b c : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
    (htri : IsTriangle (oneRingComplex T i) a b c) : IsTriangle T a.1 b.1 c.1 := by
  classical
  obtain ⟨hab, hbc, hca, hmem⟩ := isTriangle_iff.mp htri
  obtain ⟨_, τ, hτ, _, hsub⟩ := (mem_oneRingComplex_iff_image T i _).mp hmem
  refine isTriangle_iff.mpr ⟨Subtype.val_injective.ne hab, Subtype.val_injective.ne hbc,
    Subtype.val_injective.ne hca, (T.isRelLowerSet_faces hτ).2 ?_ (by simp)⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx1
  · exact hsub (Finset.mem_image_of_mem _ (by simp))
  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
    · exact hsub (Finset.mem_image_of_mem _ (by simp))
    · rw [Finset.mem_singleton.mp hx2]
      exact hsub (Finset.mem_image_of_mem _ (by simp))

private lemma isDelaunay_oneRingComplex_comp {V : Type*} [DecidableEq V]
    {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hdel : IsDelaunay T (inducedMetric T φ)) (i : V) :
    IsDelaunay (oneRingComplex T i)
      (inducedMetric (oneRingComplex T i) (φ ∘ (oneRingInclusion T i).realizationMap)) := by
  intro a b k₁ k₂ hne hk₁ hk₂
  have hmet (p q : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      inducedMetric (oneRingComplex T i) (φ ∘ (oneRingInclusion T i).realizationMap) p q =
        inducedMetric T φ p.1 q.1 := by
    simp only [inducedMetric_apply, Function.comp_apply, oneRingInclusion_realizationMap_vertex]
  have hang (k : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      triAngle (inducedMetric (oneRingComplex T i) (φ ∘ (oneRingInclusion T i).realizationMap))
          k a b =
        triAngle (inducedMetric T φ) k.1 a.1 b.1 := by
    simp only [triAngle_def, triCosAngle_def, hmet]
  rw [hang k₁, hang k₂]
  exact hdel a.1 b.1 k₁.1 k₂.1 (Subtype.val_injective.ne hne)
    (isTriangle_of_oneRingComplex hk₁) (isTriangle_of_oneRingComplex hk₂)

private lemma exists_triangle_of_isLinkCycle_adj {V : Type*} {T : AbstractSimplicialComplex V}
    {i j : V} (hlink : (T.vertexLink i).IsLinkCycle) (hadj : T.oneSkeleton.Adj i j) :
    ∃ k : V, IsTriangle T i j k := by
  obtain ⟨m, hm, c, _, hverts, hadj_lk, -, -⟩ := exists_cyclic_enum_triangles hlink
  obtain ⟨r, rfl⟩ := hverts ▸ T.mem_vertices_vertexLink_iff.mpr hadj
  have hm0 : 0 < m := by omega
  refine ⟨c (cycNext hm0 r), vertexLink_oneSkeleton_adj_iff_isTriangle.mp ?_⟩
  exact (hadj_lk r (cycNext hm0 r)).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl))

private lemma exp_uh_ge_of_adj {V : Type*} {T : AbstractSimplicialComplex V}
    {φ₁ φ'₁ : T.Realization → ℂ}
    (hφ₁ : IsGeodesicEmbedding T φ₁) (hφ'₁ : IsGeodesicEmbedding T φ'₁)
    {ε₀ : ℝ}
    (hnd₁ : IsUniformlyNondegenerate T (inducedMetric T φ₁) ε₀)
    (hnd'₁ : IsUniformlyNondegenerate T (inducedMetric T φ'₁) ε₀)
    {u₁ : V → ℝ}
    (hconf₁ : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ'₁ a b = conformalScale u₁ (inducedMetric T φ₁) a b)
    {i₀ j : V} (hlink : (T.vertexLink i₀).IsLinkCycle) (hadj : T.oneSkeleton.Adj i₀ j)
    (hz₀ : ‖φ₁ (T.vertex i₀)‖ < 1) (hz'₀ : ‖φ'₁ (T.vertex i₀)‖ < 1) :
    (inducedMetric T φ'₁ i₀ j / inducedMetric T φ₁ i₀ j) * Real.sin ε₀ ^ 2 *
        ((1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2)) ≤
      Real.exp (u₁ i₀ +
        Real.log ((1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2))) := by
  obtain ⟨k, htri⟩ := exists_triangle_of_isLinkCycle_adj hlink hadj
  have hgrad : Real.sin ε₀ ^ 2 ≤ Real.exp ((u₁ i₀ - u₁ j) / 2) :=
    exp_half_sub_ge_sin_sq_of_uniformlyNondegenerate
      hφ₁.isPLMetric_inducedMetric hφ'₁.isPLMetric_inducedMetric hnd₁ hnd'₁ hconf₁ htri
  have hl₁_pos : 0 < inducedMetric T φ₁ i₀ j := hφ₁.inducedMetric_pos_of_adj hadj
  have hl'₁_pos : 0 < inducedMetric T φ'₁ i₀ j := hφ'₁.inducedMetric_pos_of_adj hadj
  have hratio : Real.exp ((u₁ i₀ + u₁ j) / 2) =
      inducedMetric T φ'₁ i₀ j / inducedMetric T φ₁ i₀ j := by
    have hc := hconf₁ i₀ j hadj
    rw [conformalScale_apply] at hc
    exact (eq_div_iff hl₁_pos.ne').mpr hc.symm
  have h1z : 0 < 1 - ‖φ₁ (T.vertex i₀)‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hz₀
  have h1z' : 0 < 1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hz'₀
  have hexp_uh :
      Real.exp (u₁ i₀ +
          Real.log ((1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2))) =
        (inducedMetric T φ'₁ i₀ j / inducedMetric T φ₁ i₀ j) *
          Real.exp ((u₁ i₀ - u₁ j) / 2) *
          ((1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2)) := by
    rw [Real.exp_add, Real.exp_log (div_pos h1z h1z'), ← hratio, ← Real.exp_add]
    congr 2; ring
  rw [hexp_uh]
  have hfac1 : 0 ≤ inducedMetric T φ'₁ i₀ j / inducedMetric T φ₁ i₀ j := by positivity
  have hfac2 : 0 ≤ (1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad hfac1) hfac2

/-- Key conformal-factor lower bound on covered disks: if `φ, φ' : T.Realization → ℂ` are
`ε`-uniformly nondegenerate Delaunay planar geodesic embeddings of a locally finite triangulated
surface `T` related by a discrete conformal factor `u`, and a precomplex
`T₀ : PreAbstractSimplicialComplex V` (in particular any subcomplex `T₀ ≤ T`) satisfies
`φ '' subcomplexPolyhedron T T₀ ⊆ Metric.ball 0 r` and
`Metric.ball 0 r' ⊆ φ' '' subcomplexPolyhedron T T₀`, then every vertex `i ∈ T₀.vertices` with
`φ' (T.vertex i) ∈ Metric.ball 0 (r' / 2)` satisfies
`Real.log (r' / r) - keyEstimateConst ε ≤ u i`. -/
theorem key_estimate {V : Type*} {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T)
    {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) (hφ' : IsGeodesicEmbedding T φ')
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε)
    (hdel : IsDelaunay T (inducedMetric T φ))
    (hdel' : IsDelaunay T (inducedMetric T φ'))
    {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    {T₀ : PreAbstractSimplicialComplex V}
    (hsub : φ '' subcomplexPolyhedron T T₀ ⊆ Metric.ball 0 r)
    (hcov' : Metric.ball 0 r' ⊆ φ' '' subcomplexPolyhedron T T₀) :
    ∀ i : V, i ∈ T₀.vertices → φ' (T.vertex i) ∈ Metric.ball 0 (r' / 2) →
      Real.log (r' / r) - keyEstimateConst ε ≤ u i := by
  classical
  intro i hi_T₀ hi_ball
  set ε₀ : ℝ := min ε (Real.pi / 3)
  have hε₀_pos : 0 < ε₀ := lt_min hnd.1 (div_pos Real.pi_pos (by norm_num))
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le_pi3 : ε₀ ≤ Real.pi / 3 := min_le_right _ _
  have hsin_pos : 0 < Real.sin ε₀ :=
    Real.sin_pos_of_pos_of_lt_pi hε₀_pos (by linarith [Real.pi_pos])
  have hsin_le_one : Real.sin ε₀ ≤ 1 := Real.sin_le_one ε₀
  set r_sc : ℝ := Real.sin ε₀ ^ 3 / 8
  have hr_sc_pos : 0 < r_sc := by positivity
  have hr_sc_le : r_sc ≤ 1 / 8 := by
    have hpow : Real.sin ε₀ ^ 3 ≤ 1 := by nlinarith [sq_nonneg (Real.sin ε₀)]
    dsimp only [r_sc]; linarith
  set c : ℝ := r_sc / r
  set c' : ℝ := 8 / (7 * r')
  have hc_pos : 0 < c := div_pos hr_sc_pos hr
  have hc'_pos : 0 < c' := by positivity
  let φ₁ : T.Realization → ℂ := fun x ↦ c • φ x
  let φ'₁ : T.Realization → ℂ := fun x ↦ c' • φ' x
  have hφ₁ : IsGeodesicEmbedding T φ₁ := isGeodesicEmbedding_smul hφ hc_pos
  have hφ'₁ : IsGeodesicEmbedding T φ'₁ := isGeodesicEmbedding_smul hφ' hc'_pos
  have hnd₁ : IsUniformlyNondegenerate T (inducedMetric T φ₁) ε₀ :=
    ⟨hε₀_pos, fun a b k htri ↦ by
      rw [triAngle_inducedMetric_smul φ hc_pos]
      exact hε₀_le_ε.trans (hnd.2 a b k htri)⟩
  have hnd'₁ : IsUniformlyNondegenerate T (inducedMetric T φ'₁) ε₀ :=
    ⟨hε₀_pos, fun a b k htri ↦ by
      rw [triAngle_inducedMetric_smul φ' hc'_pos]
      exact hε₀_le_ε.trans (hnd'.2 a b k htri)⟩
  have hdel₁ : IsDelaunay T (inducedMetric T φ₁) := fun a b k₁ k₂ hne hk₁ hk₂ ↦ by
    rw [triAngle_inducedMetric_smul φ hc_pos, triAngle_inducedMetric_smul φ hc_pos]
    exact hdel a b k₁ k₂ hne hk₁ hk₂
  have hdel'₁ : IsDelaunay T (inducedMetric T φ'₁) := fun a b k₁ k₂ hne hk₁ hk₂ ↦ by
    rw [triAngle_inducedMetric_smul φ' hc'_pos, triAngle_inducedMetric_smul φ' hc'_pos]
    exact hdel' a b k₁ k₂ hne hk₁ hk₂
  let u₁ : V → ℝ := fun v ↦ u v + Real.log (c' / c)
  have hconf₁ : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ'₁ a b = conformalScale u₁ (inducedMetric T φ₁) a b := by
    intro a b hadj
    rw [inducedMetric_smul φ' hc'_pos, hconf a b hadj, conformalScale_apply, conformalScale_apply,
      inducedMetric_smul φ hc_pos]
    have hexp : Real.exp ((u₁ a + u₁ b) / 2) = (c' / c) * Real.exp ((u a + u b) / 2) := by
      have harg : (u₁ a + u₁ b) / 2 = Real.log (c' / c) + (u a + u b) / 2 := by
        dsimp only [u₁]; ring
      rw [harg, Real.exp_add, Real.exp_log (div_pos hc'_pos hc_pos)]
    rw [hexp]
    field_simp [hc_pos.ne']
  have hsub₁ : φ₁ '' subcomplexPolyhedron T T₀ ⊆ Metric.ball 0 r_sc := by
    rintro _ ⟨x, hx, rfl⟩
    have hxr : ‖φ x‖ < r := by
      simpa [Metric.mem_ball, dist_zero_right] using hsub ⟨x, hx, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right, φ₁, norm_smul, Real.norm_of_nonneg hc_pos.le]
    calc c * ‖φ x‖ < c * r := mul_lt_mul_of_pos_left hxr hc_pos
      _ = r_sc := div_mul_cancel₀ r_sc hr.ne'
  have hcov'₁ : Metric.ball 0 (8 / 7 : ℝ) ⊆ φ'₁ '' subcomplexPolyhedron T T₀ := by
    intro w hw
    have hw_norm : ‖w‖ < 8 / 7 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hpre_mem : c'⁻¹ • w ∈ Metric.ball 0 r' := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hc'_pos).le]
      have hc'_inv : c'⁻¹ = (7 / 8 : ℝ) * r' := by
        dsimp only [c']; field_simp [hr'.ne']
      rw [hc'_inv]
      nlinarith
    obtain ⟨x, hx, hfx⟩ := hcov' hpre_mem
    refine ⟨x, hx, ?_⟩
    simp only [φ'₁, hfx, smul_smul, mul_inv_cancel₀ hc'_pos.ne', one_smul]
  have hcov'₁_range : Metric.ball 0 (8 / 7 : ℝ) ⊆ Set.range φ'₁ :=
    hcov'₁.trans (Set.image_subset_range _ _)
  let V₁ : Set V := {v : V | φ'₁ (T.vertex v) ∈ Metric.ball 0 1}
  have hV₁_fin : V₁.Finite :=
    finite_vertices_mem_ball_of_isEmbedding hφ'₁.isEmbedding (by norm_num : (1 : ℝ) < 8 / 7)
      hcov'₁_range
  have hi_norm'₁ : ‖φ'₁ (T.vertex i)‖ < 4 / 7 := by
    have hi_norm : ‖φ' (T.vertex i)‖ < r' / 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using hi_ball
    simp only [φ'₁, norm_smul, Real.norm_of_nonneg hc'_pos.le]
    have hmul : c' * (r' / 2) = 4 / 7 := by dsimp only [c']; field_simp [hr'.ne']; ring
    calc c' * ‖φ' (T.vertex i)‖ < c' * (r' / 2) := mul_lt_mul_of_pos_left hi_norm hc'_pos
      _ = 4 / 7 := hmul
  have hi_V₁ : i ∈ V₁ := by
    simp only [V₁, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    linarith
  let u_h : V → ℝ := fun v ↦
    u₁ v + Real.log ((1 - ‖φ₁ (T.vertex v)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex v)‖ ^ 2))
  have hV₁_ne : hV₁_fin.toFinset.Nonempty := ⟨i, hV₁_fin.mem_toFinset.mpr hi_V₁⟩
  obtain ⟨i₀, hi₀_fin, hi₀_min⟩ := hV₁_fin.toFinset.exists_min_image u_h hV₁_ne
  have hi₀_V₁ : i₀ ∈ V₁ := hV₁_fin.mem_toFinset.mp hi₀_fin
  have hi₀_norm' : ‖φ'₁ (T.vertex i₀)‖ < 1 := by
    simpa [V₁, Metric.mem_ball, dist_zero_right] using hi₀_V₁
  have hi₀_ball87 : φ'₁ (T.vertex i₀) ∈ Metric.ball 0 (8 / 7 : ℝ) := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  have hlink : (T.vertexLink i₀).IsLinkCycle :=
    IsGeodesicEmbedding.isLinkCycle_of_mem_covered_ball hsurf hφ'₁ hcov'₁_range hi₀_ball87
  obtain ⟨hi₀_T₀, hadj_T₀⟩ := subcomplexPolyhedron_ball_mem_and_adj hφ'₁ hcov'₁ hi₀_ball87
  have hnorm₁_of_T₀ {v : V} (hv : v ∈ T₀.vertices) : ‖φ₁ (T.vertex v)‖ < r_sc := by
    have hmem := hsub₁ ⟨T.vertex v, vertex_mem_subcomplexPolyhedron_iff.mpr hv, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right] using hmem
  have hnorm₁_star {w : V} (hw : w = i₀ ∨ T.oneSkeleton.Adj i₀ w) : ‖φ₁ (T.vertex w)‖ < r_sc :=
    hnorm₁_of_T₀ (hw.elim (fun h ↦ h ▸ hi₀_T₀) fun hadj ↦ (hadj_T₀ w hadj).2)
  have hi₀_norm₁ : ‖φ₁ (T.vertex i₀)‖ < r_sc := hnorm₁_star (Or.inl rfl)
  have hi₀_norm₁_lt1 : ‖φ₁ (T.vertex i₀)‖ < 1 := by linarith
  have hi₀_one_sub_gt_half : (1 / 2 : ℝ) < 1 - ‖φ₁ (T.vertex i₀)‖ ^ 2 := by
    nlinarith [norm_nonneg (φ₁ (T.vertex i₀))]
  have hl₁_lt_two_r {w : V} (hw : T.oneSkeleton.Adj i₀ w) :
      inducedMetric T φ₁ i₀ w < 2 * r_sc := by
    rw [inducedMetric_apply]
    have htri := norm_sub_le (φ₁ (T.vertex i₀)) (φ₁ (T.vertex w))
    linarith [hnorm₁_star (Or.inr hw)]
  have huh_i₀_nonneg : 0 ≤ u_h i₀ := by
    by_cases hcase3 : ∃ j₁ : V, T.oneSkeleton.Adj i₀ j₁ ∧ j₁ ∉ V₁
    · obtain ⟨j₁, hadj, hj₁_not⟩ := hcase3
      have hj₁_ge : 1 ≤ ‖φ'₁ (T.vertex j₁)‖ := by
        simpa [V₁, Metric.mem_ball, dist_zero_right, not_lt] using hj₁_not
      have hl'₁_ge : 1 - ‖φ'₁ (T.vertex i₀)‖ ≤ inducedMetric T φ'₁ i₀ j₁ := by
        rw [inducedMetric_apply, norm_sub_rev]
        linarith [norm_sub_norm_le (φ'₁ (T.vertex j₁)) (φ'₁ (T.vertex i₀))]
      have hhexp := exp_uh_ge_of_adj hφ₁ hφ'₁ hnd₁ hnd'₁ hconf₁ hlink hadj
        hi₀_norm₁_lt1 hi₀_norm'
      have h1z'_pos : 0 < 1 - ‖φ'₁ (T.vertex i₀)‖ := by linarith
      have h1z'p_pos : 0 < 1 + ‖φ'₁ (T.vertex i₀)‖ := by linarith [norm_nonneg (φ'₁ (T.vertex i₀))]
      have h1z'p_lt2 : 1 + ‖φ'₁ (T.vertex i₀)‖ < 2 := by linarith
      have hl₁_pos : 0 < inducedMetric T φ₁ i₀ j₁ := hφ₁.inducedMetric_pos_of_adj hadj
      have hl'₁_pos : 0 < inducedMetric T φ'₁ i₀ j₁ := hφ'₁.inducedMetric_pos_of_adj hadj
      have hl₁_lt : inducedMetric T φ₁ i₀ j₁ < Real.sin ε₀ ^ 3 / 4 := by
        have h := hl₁_lt_two_r hadj; dsimp only [r_sc] at h; linarith
      have h1_le_lhs : 1 ≤ (inducedMetric T φ'₁ i₀ j₁ / inducedMetric T φ₁ i₀ j₁) *
          Real.sin ε₀ ^ 2 *
          ((1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2)) := by
        have hfac : 1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2 =
            (1 - ‖φ'₁ (T.vertex i₀)‖) * (1 + ‖φ'₁ (T.vertex i₀)‖) := by ring
        rw [hfac]
        have hden_pos : 0 < inducedMetric T φ₁ i₀ j₁ *
            ((1 - ‖φ'₁ (T.vertex i₀)‖) * (1 + ‖φ'₁ (T.vertex i₀)‖)) := by positivity
        have hrew : (inducedMetric T φ'₁ i₀ j₁ / inducedMetric T φ₁ i₀ j₁) * Real.sin ε₀ ^ 2 *
            ((1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) /
              ((1 - ‖φ'₁ (T.vertex i₀)‖) * (1 + ‖φ'₁ (T.vertex i₀)‖))) =
            (inducedMetric T φ'₁ i₀ j₁ * Real.sin ε₀ ^ 2 * (1 - ‖φ₁ (T.vertex i₀)‖ ^ 2)) /
              (inducedMetric T φ₁ i₀ j₁ *
                ((1 - ‖φ'₁ (T.vertex i₀)‖) * (1 + ‖φ'₁ (T.vertex i₀)‖))) := by
          field_simp [hl₁_pos.ne', h1z'_pos.ne', h1z'p_pos.ne']
        rw [hrew, one_le_div hden_pos]
        have hnum_ge : (1 - ‖φ'₁ (T.vertex i₀)‖) * Real.sin ε₀ ^ 2 * (1 / 2) ≤
            inducedMetric T φ'₁ i₀ j₁ * Real.sin ε₀ ^ 2 * (1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) := by
          have h1 : (1 - ‖φ'₁ (T.vertex i₀)‖) * Real.sin ε₀ ^ 2 ≤
              inducedMetric T φ'₁ i₀ j₁ * Real.sin ε₀ ^ 2 :=
            mul_le_mul_of_nonneg_right hl'₁_ge (sq_nonneg _)
          exact mul_le_mul h1 hi₀_one_sub_gt_half.le (by norm_num) (by positivity)
        have hden_le : inducedMetric T φ₁ i₀ j₁ *
            ((1 - ‖φ'₁ (T.vertex i₀)‖) * (1 + ‖φ'₁ (T.vertex i₀)‖)) ≤
            (Real.sin ε₀ ^ 3 / 4) * ((1 - ‖φ'₁ (T.vertex i₀)‖) * 2) := by
          have h1 : (1 - ‖φ'₁ (T.vertex i₀)‖) * (1 + ‖φ'₁ (T.vertex i₀)‖) ≤
              (1 - ‖φ'₁ (T.vertex i₀)‖) * 2 :=
            mul_le_mul_of_nonneg_left h1z'p_lt2.le h1z'_pos.le
          exact mul_le_mul hl₁_lt.le h1 (by positivity) (by positivity)
        have hsin3_le : Real.sin ε₀ ^ 3 ≤ Real.sin ε₀ ^ 2 := by
          nlinarith [sq_nonneg (Real.sin ε₀)]
        have hmid : (Real.sin ε₀ ^ 3 / 4) * ((1 - ‖φ'₁ (T.vertex i₀)‖) * 2) ≤
            (1 - ‖φ'₁ (T.vertex i₀)‖) * Real.sin ε₀ ^ 2 * (1 / 2) := by
          nlinarith
        exact hden_le.trans (hmid.trans hnum_ge)
      exact Real.one_le_exp_iff.mp (h1_le_lhs.trans hhexp)
    · push Not at hcase3
      by_cases hcase2 : ∃ j₀ : V, T.oneSkeleton.Adj i₀ j₀ ∧
          (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) * Real.sin ε₀ ≤ inducedMetric T φ'₁ i₀ j₀
      · obtain ⟨j₀, hadj, hl'₁_ge⟩ := hcase2
        have hhexp := exp_uh_ge_of_adj hφ₁ hφ'₁ hnd₁ hnd'₁ hconf₁ hlink hadj
          hi₀_norm₁_lt1 hi₀_norm'
        have hl₁_pos : 0 < inducedMetric T φ₁ i₀ j₀ := hφ₁.inducedMetric_pos_of_adj hadj
        have hl'₁_pos : 0 < inducedMetric T φ'₁ i₀ j₀ := hφ'₁.inducedMetric_pos_of_adj hadj
        have h1z'_sq_pos : 0 < 1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2 :=
          one_sub_sq_norm_pos_of_norm_lt_one hi₀_norm'
        have hl₁_lt : inducedMetric T φ₁ i₀ j₀ < Real.sin ε₀ ^ 3 / 4 := by
          have h := hl₁_lt_two_r hadj; dsimp only [r_sc] at h; linarith
        have h1_le_lhs : 1 ≤ (inducedMetric T φ'₁ i₀ j₀ / inducedMetric T φ₁ i₀ j₀) *
            Real.sin ε₀ ^ 2 *
            ((1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2)) := by
          have hden_pos : 0 < inducedMetric T φ₁ i₀ j₀ * (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) := by
            positivity
          have hrew : (inducedMetric T φ'₁ i₀ j₀ / inducedMetric T φ₁ i₀ j₀) * Real.sin ε₀ ^ 2 *
              ((1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2)) =
              (inducedMetric T φ'₁ i₀ j₀ * Real.sin ε₀ ^ 2 * (1 - ‖φ₁ (T.vertex i₀)‖ ^ 2)) /
                (inducedMetric T φ₁ i₀ j₀ * (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2)) := by
            field_simp [hl₁_pos.ne', h1z'_sq_pos.ne']
          rw [hrew, one_le_div hden_pos]
          have hnum_ge : (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) * Real.sin ε₀ ^ 3 * (1 / 2) ≤
              inducedMetric T φ'₁ i₀ j₀ * Real.sin ε₀ ^ 2 * (1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) := by
            have h1 : (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) * Real.sin ε₀ ^ 3 ≤
                inducedMetric T φ'₁ i₀ j₀ * Real.sin ε₀ ^ 2 := by
              calc (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) * Real.sin ε₀ ^ 3
                  = ((1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) * Real.sin ε₀) * Real.sin ε₀ ^ 2 := by ring
                _ ≤ inducedMetric T φ'₁ i₀ j₀ * Real.sin ε₀ ^ 2 :=
                    mul_le_mul_of_nonneg_right hl'₁_ge (sq_nonneg _)
            exact mul_le_mul h1 hi₀_one_sub_gt_half.le (by norm_num) (by positivity)
          have hden_le : inducedMetric T φ₁ i₀ j₀ * (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) ≤
              (Real.sin ε₀ ^ 3 / 4) * (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hl₁_lt.le h1z'_sq_pos.le
          have hmid : (Real.sin ε₀ ^ 3 / 4) * (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) ≤
              (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) * Real.sin ε₀ ^ 3 * (1 / 2) := by
            have hpos : 0 ≤ (1 - ‖φ'₁ (T.vertex i₀)‖ ^ 2) * Real.sin ε₀ ^ 3 := by positivity
            linarith
          exact hden_le.trans (hmid.trans hnum_ge)
        exact Real.one_le_exp_iff.mp (h1_le_lhs.trans hhexp)
      · push Not at hcase2
        let ψ := φ₁ ∘ (oneRingInclusion T i₀).realizationMap
        let ψ' := φ'₁ ∘ (oneRingInclusion T i₀).realizationMap
        have hψ : IsGeodesicEmbedding (oneRingComplex T i₀) ψ :=
          IsGeodesicEmbedding.comp_oneRingInclusion hφ₁ i₀
        have hψ' : IsGeodesicEmbedding (oneRingComplex T i₀) ψ' :=
          IsGeodesicEmbedding.comp_oneRingInclusion hφ'₁ i₀
        have hψ_v (v : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v}) :
            ψ ((oneRingComplex T i₀).vertex v) = φ₁ (T.vertex v.1) := by
          simp only [ψ, Function.comp_apply, oneRingInclusion_realizationMap_vertex]
        have hψ'_v (v : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v}) :
            ψ' ((oneRingComplex T i₀).vertex v) = φ'₁ (T.vertex v.1) := by
          simp only [ψ', Function.comp_apply, oneRingInclusion_realizationMap_vertex]
        have hz_ring (v : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v}) :
            ‖ψ ((oneRingComplex T i₀).vertex v)‖ < 1 := by
          rw [hψ_v]; linarith [hnorm₁_star v.2]
        have hv_V₁ (v : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v}) : v.1 ∈ V₁ :=
          v.2.elim (fun h ↦ by rw [h]; exact hi₀_V₁) fun hadj ↦ hcase3 v.1 hadj
        have hz'_ring (v : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v}) :
            ‖ψ' ((oneRingComplex T i₀).vertex v)‖ < 1 := by
          rw [hψ'_v]; simpa [V₁, Metric.mem_ball, dist_zero_right] using hv_V₁ v
        have hmet_ψ (a b : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v}) :
            inducedMetric (oneRingComplex T i₀) ψ a b = inducedMetric T φ₁ a.1 b.1 := by
          simp only [inducedMetric_apply, hψ_v]
        have hmet_ψ' (a b : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v}) :
            inducedMetric (oneRingComplex T i₀) ψ' a b = inducedMetric T φ'₁ a.1 b.1 := by
          simp only [inducedMetric_apply, hψ'_v]
        have hang_ψ : ∀ j k : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v},
            IsTriangle (oneRingComplex T i₀) ⟨i₀, Or.inl rfl⟩ j k →
            ε₀ ≤ triAngle (inducedMetric (oneRingComplex T i₀) ψ) k ⟨i₀, Or.inl rfl⟩ j := by
          intro j k htri
          have htriT := (isTriangle_of_oneRingComplex htri).rot'
          have heq : triAngle (inducedMetric (oneRingComplex T i₀) ψ) k ⟨i₀, Or.inl rfl⟩ j =
              triAngle (inducedMetric T φ₁) k.1 i₀ j.1 := by
            simp only [triAngle_def, triCosAngle_def, hmet_ψ]
          rw [heq]; exact hnd₁.2 k.1 i₀ j.1 htriT
        have hang_ψ' : ∀ j k : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v},
            IsTriangle (oneRingComplex T i₀) ⟨i₀, Or.inl rfl⟩ j k →
            ε₀ ≤ triAngle (inducedMetric (oneRingComplex T i₀) ψ') k ⟨i₀, Or.inl rfl⟩ j := by
          intro j k htri
          have htriT := (isTriangle_of_oneRingComplex htri).rot'
          have heq : triAngle (inducedMetric (oneRingComplex T i₀) ψ') k ⟨i₀, Or.inl rfl⟩ j =
              triAngle (inducedMetric T φ'₁) k.1 i₀ j.1 := by
            simp only [triAngle_def, triCosAngle_def, hmet_ψ']
          rw [heq]; exact hnd'₁.2 k.1 i₀ j.1 htriT
        have hbd_ψ : ∀ j : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v}, j.1 ≠ i₀ →
            inducedMetric (oneRingComplex T i₀) ψ ⟨i₀, Or.inl rfl⟩ j <
              (1 - ‖ψ ((oneRingComplex T i₀).vertex ⟨i₀, Or.inl rfl⟩)‖ ^ 2) * Real.sin ε₀ := by
          intro j hj
          rw [hmet_ψ, hψ_v]
          have hadj : T.oneSkeleton.Adj i₀ j.1 := j.2.resolve_left hj
          have h1 : inducedMetric T φ₁ i₀ j.1 < Real.sin ε₀ ^ 3 / 4 := by
            have h := hl₁_lt_two_r hadj; dsimp only [r_sc] at h; linarith
          have h2 : Real.sin ε₀ ^ 3 / 4 ≤ Real.sin ε₀ / 4 := by
            have hsq : Real.sin ε₀ ^ 2 ≤ 1 := by nlinarith
            nlinarith
          have h3 : Real.sin ε₀ / 4 < (1 / 2) * Real.sin ε₀ := by linarith
          have h4 : (1 / 2) * Real.sin ε₀ < (1 - ‖φ₁ (T.vertex i₀)‖ ^ 2) * Real.sin ε₀ :=
            mul_lt_mul_of_pos_right hi₀_one_sub_gt_half hsin_pos
          linarith
        have hbd_ψ' : ∀ j : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v}, j.1 ≠ i₀ →
            inducedMetric (oneRingComplex T i₀) ψ' ⟨i₀, Or.inl rfl⟩ j <
              (1 - ‖ψ' ((oneRingComplex T i₀).vertex ⟨i₀, Or.inl rfl⟩)‖ ^ 2) * Real.sin ε₀ := by
          intro j hj
          rw [hmet_ψ', hψ'_v]
          exact hcase2 j.1 (j.2.resolve_left hj)
        obtain ⟨φ_h, hind⟩ :=
          hyperbolic_oneRing_embedding_of_spoke_bound hlink hψ hz_ring hε₀_pos hang_ψ hbd_ψ
        obtain ⟨φ'_h, hind'⟩ :=
          hyperbolic_oneRing_embedding_of_spoke_bound hlink hψ' hz'_ring hε₀_pos hang_ψ' hbd_ψ'
        have hdel_h : IsHyperbolicDelaunay (oneRingComplex T i₀) φ_h :=
          isHyperbolicDelaunay_of_induced_oneRing hlink hψ hind
            (isDelaunay_oneRingComplex_comp hdel₁ i₀) hε₀_pos hang_ψ hbd_ψ
        have hdel'_h : IsHyperbolicDelaunay (oneRingComplex T i₀) φ'_h :=
          isHyperbolicDelaunay_of_induced_oneRing hlink hψ' hind'
            (isDelaunay_oneRingComplex_comp hdel'₁ i₀) hε₀_pos hang_ψ' hbd_ψ'
        have hconf_euc_ring : ∀ a b, (oneRingComplex T i₀).oneSkeleton.Adj a b →
            inducedMetric (oneRingComplex T i₀) ψ' a b =
              conformalScale (u₁ ∘ Subtype.val) (inducedMetric (oneRingComplex T i₀) ψ) a b := by
          intro a b hadj
          rw [hmet_ψ', hconf₁ a.1 b.1 (oneSkeleton_adj_of_oneRingComplex_adj hadj),
            conformalScale_apply, conformalScale_apply, hmet_ψ]
          rfl
        have hconf_hyp :=
          (euclidean_iff_hyperbolic_discretelyConformal hind hind' (u₁ ∘ Subtype.val)).mp
            hconf_euc_ring
        have huh_ring :
            (fun v : {v : V // v = i₀ ∨ T.oneSkeleton.Adj i₀ v} ↦
                (u₁ ∘ Subtype.val) v +
                  Real.log ((1 - ‖ψ ((oneRingComplex T i₀).vertex v)‖ ^ 2) /
                    (1 - ‖ψ' ((oneRingComplex T i₀).vertex v)‖ ^ 2))) =
              u_h ∘ Subtype.val := by
          ext v; simp only [Function.comp_apply, hψ_v, hψ'_v, u_h]
        rw [huh_ring] at hconf_hyp
        have hmp := (hyperbolic_oneRing_min_principle hlink hind.isHyperbolicGeodesicEmbedding
          hind'.isHyperbolicGeodesicEmbedding hdel_h hdel'_h hconf_hyp).2.2
        by_contra hneg
        push Not at hneg
        have hzero := hmp (fun w ↦ le_min (hi₀_min w.1 (hV₁_fin.mem_toFinset.mpr (hv_V₁ w)))
          hneg.le) ⟨i₀, Or.inl rfl⟩
        exact hneg.ne hzero
  have huh_i_nonneg : 0 ≤ u_h i := huh_i₀_nonneg.trans (hi₀_min i (hV₁_fin.mem_toFinset.mpr hi_V₁))
  have hi_norm₁ : ‖φ₁ (T.vertex i)‖ < r_sc := hnorm₁_of_T₀ hi_T₀
  have h1z_i_pos : 0 < 1 - ‖φ₁ (T.vertex i)‖ ^ 2 :=
    one_sub_sq_norm_pos_of_norm_lt_one (by linarith)
  have h1z_i_le1 : 1 - ‖φ₁ (T.vertex i)‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖φ₁ (T.vertex i)‖]
  have h1z'_i_gt_half : (1 / 2 : ℝ) < 1 - ‖φ'₁ (T.vertex i)‖ ^ 2 := by
    nlinarith [norm_nonneg (φ'₁ (T.vertex i))]
  have h1z'_i_pos : 0 < 1 - ‖φ'₁ (T.vertex i)‖ ^ 2 := by linarith
  have hlog_div_le :
      Real.log ((1 - ‖φ₁ (T.vertex i)‖ ^ 2) / (1 - ‖φ'₁ (T.vertex i)‖ ^ 2)) ≤ Real.log 2 := by
    refine Real.log_le_log (div_pos h1z_i_pos h1z'_i_pos) ?_
    rw [div_le_iff₀ h1z'_i_pos]
    linarith
  have hu₁_ge : -Real.log 2 ≤ u₁ i := by
    dsimp only [u_h] at huh_i_nonneg
    linarith
  have hlog_const_le : Real.log (Real.sin ε₀ ^ 3 / 32) ≤ Real.log (7 * Real.sin ε₀ ^ 3 / 128) :=
    Real.log_le_log (by positivity) (by nlinarith [pow_pos hsin_pos 3])
  have hlog_cc' : Real.log (c' / c) = -(Real.log (r' / r) + Real.log (7 * Real.sin ε₀ ^ 3 / 128) +
      Real.log 2) := by
    have hprod : (c' / c) * ((r' / r) * (7 * Real.sin ε₀ ^ 3 / 128) * 2) = 1 := by
      dsimp only [c, c', r_sc]
      field_simp [hr.ne', hr'.ne', hsin_pos.ne']
      ring
    have hlog1 : Real.log ((c' / c) * ((r' / r) * (7 * Real.sin ε₀ ^ 3 / 128) * 2)) = 0 := by
      rw [hprod, Real.log_one]
    rw [Real.log_mul (div_pos hc'_pos hc_pos).ne' (by positivity),
      Real.log_mul (by positivity) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_mul (div_pos hr' hr).ne' (by positivity)] at hlog1
    linarith
  rw [keyEstimateConst_def]
  dsimp only [u₁] at hu₁_ge
  linarith

/-- Existential form of the key conformal-factor lower bound: for every `ε > 0`, there exists a
constant `M > 0` depending only on `ε` such that every pair of `ε`-uniformly nondegenerate Delaunay
planar geodesic embeddings of a locally finite triangulated surface satisfies the lower bound
`Real.log (r' / r) - M ≤ u i` on the half-radius covered disk. -/
theorem exists_key_estimate_const {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {V : Type*} {T : AbstractSimplicialComplex V},
        IsLocallyFiniteSurface T →
        ∀ {φ φ' : T.Realization → ℂ},
          IsGeodesicEmbedding T φ → IsGeodesicEmbedding T φ' →
          IsUniformlyNondegenerate T (inducedMetric T φ) ε →
          IsUniformlyNondegenerate T (inducedMetric T φ') ε →
          IsDelaunay T (inducedMetric T φ) →
          IsDelaunay T (inducedMetric T φ') →
          ∀ {u : V → ℝ},
            (∀ a b : V, T.oneSkeleton.Adj a b →
              inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b) →
            ∀ {r r' : ℝ}, 0 < r → 0 < r' →
              ∀ {T₀ : PreAbstractSimplicialComplex V},
                φ '' subcomplexPolyhedron T T₀ ⊆ Metric.ball 0 r →
                Metric.ball 0 r' ⊆ φ' '' subcomplexPolyhedron T T₀ →
                ∀ i : V, i ∈ T₀.vertices → φ' (T.vertex i) ∈ Metric.ball 0 (r' / 2) →
                  Real.log (r' / r) - M ≤ u i :=
  ⟨keyEstimateConst ε, keyEstimateConst_pos hε,
    fun {_ _} hsurf {_ _} hφ hφ' hnd hnd' hdel hdel' {_} hconf {_ _} hr hr' {_} hsub hcov' ↦
      key_estimate hsurf hφ hφ' hnd hnd' hdel hdel' hconf hr hr' hsub hcov'⟩

end KeyEstimate

end Papers.arxiv_2208_04304
