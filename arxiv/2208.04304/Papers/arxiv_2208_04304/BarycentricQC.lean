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

public import PaperLib.Analysis.Quasiconformal.AnnulusDistortion
public import PaperLib.Geometry.DiscreteConformal.GeodesicStar
public import Papers.arxiv_2208_04304.EuclideanPreliminaries

import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

/-!
# Piecewise-Affine Barycentric Embeddings and Quasiconformal Annulus Distortion

This module formalizes in Lean with standard axioms the piecewise-affine barycentric geodesic
embedding, uniform maximal dilatation bounds on uniformly nondegenerate triangles, and the
quasiconformal annulus modulus distortion and containment estimates needed for conformal-factor
boundedness in Song Dai's paper *A Remark on the Rigidity of Delaunay Triangulated Plane*
(`arXiv:2208.04304v1`).

## Main declarations

- Barycentric geodesic embeddings: `baryEmbedding`, `baryEmbedding_def`, `baryEmbedding_vertex`,
  `inducedMetric_baryEmbedding`, `continuous_baryEmbedding`, `baryEmbedding_image_closedSimplex_eq`,
  `baryEmbedding_image_openSimplex_eq`, `baryEmbedding_injective`,
  `baryEmbedding_isGeodesicEmbedding`, `baryEmbedding_isGeodesicHomeomorphism`,
  `baryEmbedding_image_biUnion_closedSimplex_eq`, `baryEmbedding_image_subcomplexPolyhedron_eq`.
- Single-triangle linear equivalence and dilatation bounds: `triangleLinearEquiv`,
  `triangleLinearEquiv_def`, `triangleLinearEquiv_sub_left`, `triangleLinearEquiv_sub_right`,
  `maxDilatation_triangleCoordinates_le`, `maxDilatation_triangleLinearEquiv_le`,
  `maxDilatation_triangleLinearEquiv_of_uniformlyNondegenerate`.
- Piecewise-affine transfer map and annulus containment: `baryTransferMap`,
  `baryTransferMap_def`, `baryTransferMap_baryEmbedding`, `baryTransferMap_vertex`,
  `continuous_baryTransferMap`, `baryTransferMap_injective`, `baryTransferMap_image_closedSimplex`,
  `baryTransferMap_image_biUnion_closedSimplex`, `baryTransferMap_image_subcomplexPolyhedron`,
  `baryTransferMap_eqOn_triangle`, `baryTransferMap_affine_on_triangle`,
  `baryTransferMap_locallyLipschitz`, `volume_sdiff_openTriangles_eq_zero`,
  `exists_qc_annulus_containment`, `exists_qc_annulus_containment_subcomplex`,
  `exists_qc_annulus_containment_subcomplexPolyhedron` (in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

- `Delaunay.tex` (`arXiv:2208.04304v1`), Section 4, lines 284--288:
  piecewise-affine quasiconformal annulus modulus distortion prerequisite for `\label{boundedness}`.
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.Green
open MeasureTheory Function
open scoped Real NNReal

/-! ### 1. Canonical Barycentric Geodesic Embeddings -/

section BarycentricEmbedding

variable {V : Type*}

/-- The canonical barycentric map `T.Realization → ℂ` interpolating the vertex values
`v ↦ φ (T.vertex v)` affinely on every simplex of `T`. -/
noncomputable def baryEmbedding (T : AbstractSimplicialComplex V)
    (φ : T.Realization → ℂ) (x : T.Realization) : ℂ :=
  x.1.sum fun v c ↦ c • φ (T.vertex v)

/-- Definitional equation for `baryEmbedding`. -/
theorem baryEmbedding_def (T : AbstractSimplicialComplex V) (φ : T.Realization → ℂ)
    (x : T.Realization) :
    baryEmbedding T φ x = x.1.sum fun v c ↦ c • φ (T.vertex v) := rfl

/-- `baryEmbedding T φ` agrees with `φ` on every vertex of `T`. -/
@[simp, grind =]
theorem baryEmbedding_vertex (T : AbstractSimplicialComplex V) (φ : T.Realization → ℂ) (v : V) :
    baryEmbedding T φ (T.vertex v) = φ (T.vertex v) := by
  rw [baryEmbedding_def, vertex_val,
    Finsupp.sum_single_index (h := fun w c ↦ c • φ (T.vertex w)) (zero_smul _ _), one_smul]

/-- `baryEmbedding T φ` induces the exact same edge-length function on `T` as `φ`. -/
@[simp]
theorem inducedMetric_baryEmbedding (T : AbstractSimplicialComplex V) (φ : T.Realization → ℂ) :
    inducedMetric T (baryEmbedding T φ) = inducedMetric T φ := by
  ext i j; simp only [inducedMetric_apply, baryEmbedding_vertex]

private lemma baryEmbedding_eq_sum_of_support_subset {T : AbstractSimplicialComplex V}
    (φ : T.Realization → ℂ) {x : T.Realization} {s : Finset V} (hs : x.1.support ⊆ s) :
    baryEmbedding T φ x = ∑ v ∈ s, x.1 v • φ (T.vertex v) := by
  rw [baryEmbedding_def, Finsupp.sum_of_support_subset x.1 hs
    (fun v c ↦ c • φ (T.vertex v)) (fun _ _ ↦ zero_smul _ _)]

/-- `baryEmbedding T φ` is continuous in the weak topology on `T.Realization` for any map
`φ : T.Realization → ℂ`. -/
theorem continuous_baryEmbedding (T : AbstractSimplicialComplex V) (φ : T.Realization → ℂ) :
    Continuous (baryEmbedding T φ) := by
  refine continuous_iff_faceInclusion.mpr fun σ ↦ ?_
  have hcoord : Continuous fun x : StandardSimplex σ.1 ↦ (x.1 : V → ℝ) := continuous_induced_dom
  refine (continuous_finsetSum (f := fun v (x : StandardSimplex σ.1) ↦
    (x.1 : V → ℝ) v • φ (T.vertex v)) σ.1 fun v _ ↦
    ((continuous_apply v).comp hcoord).smul continuous_const).congr fun x ↦ ?_
  simp only [Function.comp_apply]
  rw [baryEmbedding_eq_sum_of_support_subset φ
    (by simpa [faceInclusion_val] using StandardSimplex.support_subset x)]
  simp [faceInclusion_val]

private lemma closedSimplex_singleton_eq {T : AbstractSimplicialComplex V} {σ : Finset V}
    {i : V} (hσ_fin : σ = {i}) :
    closedSimplex T σ = {T.vertex i} ∧ openSimplex T σ = {T.vertex i} := by
  subst hσ_fin
  refine ⟨?_, ?_⟩ <;> ext x
  · rw [mem_closedSimplex_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ Realization.eq_vertex_of_support_eq T x ?_, fun hx ↦ ?_⟩
    · obtain ⟨w, hw⟩ : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
        have hsum := Realization.sum_eq_one T x; rw [h0] at hsum; simp at hsum
      exact Finset.Subset.antisymm hx
        (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hx hw) ▸ hw))
    · subst hx; simp [support_vertex]
  · rw [mem_openSimplex_iff, Set.mem_singleton_iff]
    exact ⟨Realization.eq_vertex_of_support_eq T x, fun hx ↦ hx ▸ support_vertex T i⟩

private lemma openSegment_eq_segment_sdiff_endpoints {a b : ℂ} (hab : a ≠ b) :
    openSegment ℝ a b = segment ℝ a b \ {a, b} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
    openSegment_eq_image, segment_eq_image, Set.mem_image, Set.mem_Ioo, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, fun h ↦ ?_⟩
    rcases h with heq | heq
    · have h1 : t • (b - a) = 0 := by
        have : (1 - t) • a + t • b - a = t • (b - a) := by module
        rw [← this, heq, sub_self]
      exact (smul_eq_zero.mp h1).elim ht0.ne' fun hba ↦ hab (sub_eq_zero.mp hba).symm
    · have h1 : (1 - t) • (b - a) = 0 := by
        have : b - ((1 - t) • a + t • b) = (1 - t) • (b - a) := by module
        rw [← this, heq, sub_self]
      exact (smul_eq_zero.mp h1).elim (fun h1t ↦ ht1.ne (by linarith))
        fun hba ↦ hab (sub_eq_zero.mp hba).symm
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hne⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_⟩, rfl⟩
    · rintro rfl; exact hne (Or.inl (by simp))
    · rintro rfl; exact hne (Or.inr (by simp))

private lemma baryEmbedding_edge_eq {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j : V} (hij : i ≠ j)
    {σ : Finset V} (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j}) :
    baryEmbedding T φ '' closedSimplex T σ = segment ℝ (φ (T.vertex i)) (φ (T.vertex j)) ∧
      baryEmbedding T φ '' openSimplex T σ = openSegment ℝ (φ (T.vertex i)) (φ (T.vertex j)) ∧
      φ '' openSimplex T σ = openSegment ℝ (φ (T.vertex i)) (φ (T.vertex j)) ∧
      Set.InjOn (baryEmbedding T φ) (closedSimplex T σ) := by
  classical
  have hσ_fin : σ = {i, j} := Finset.coe_inj.mp (by simpa using hσ_eq); subst hσ_fin
  have hφ_ne : φ (T.vertex i) ≠ φ (T.vertex j) := hφ.injective.ne (T.vertex_injective.ne hij)
  have hcoord (x : T.Realization) (hx : x ∈ closedSimplex T {i, j}) :
      x.1 i + x.1 j = 1 ∧
        baryEmbedding T φ x = (1 - x.1 j) • φ (T.vertex i) + x.1 j • φ (T.vertex j) := by
    have hsum := Realization.sum_eq_one T x
    rw [Finsupp.sum, Finset.sum_subset hx (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
      Finset.sum_pair hij] at hsum
    have hbe := baryEmbedding_eq_sum_of_support_subset φ hx
    rw [Finset.sum_pair hij, show x.1 i = 1 - x.1 j by linarith] at hbe
    exact ⟨hsum, hbe⟩
  have hmk : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ closedSimplex T {i, j},
      x.1 j = t ∧ (t ∈ Set.Ioo (0 : ℝ) 1 → x ∈ openSimplex T {i, j}) := by
    intro t ht
    let f : V →₀ ℝ := (1 - t) • Finsupp.single i 1 + t • Finsupp.single j 1
    have hf_apply (v : V) : f v = (if i = v then 1 - t else 0) + (if j = v then t else 0) := by
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    have hf_supp : f.support ⊆ ({i, j} : Finset V) := fun v hv ↦ by
      by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact Finsupp.mem_support_iff.mp hv (by simp [hf_apply, Ne.symm hn.1, Ne.symm hn.2])
    have hf_mem : f ∈ convexHull ℝ
        ((({i, j} : Finset V).image (fun v ↦ Finsupp.single v (1 : ℝ))) : Set (V →₀ ℝ)) := by
      rw [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v ↦ by rw [hf_apply]; split_ifs <;> linarith [ht.1, ht.2], ?_, hf_supp⟩
      rw [Finsupp.sum, Finset.sum_subset hf_supp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_pair hij, hf_apply, hf_apply]; simp [hij, hij.symm]
    refine ⟨T.faceInclusion ⟨{i, j}, hσ⟩ ⟨f, hf_mem⟩,
      by rw [mem_closedSimplex_iff]; simpa [faceInclusion_val] using hf_supp,
      by simp [faceInclusion_val, hf_apply, hij], fun ht_oo ↦ ?_⟩
    rw [mem_openSimplex_iff]
    refine Finset.Subset.antisymm (by simpa [faceInclusion_val] using hf_supp) fun v hv ↦ ?_
    rw [Finsupp.mem_support_iff, faceInclusion_val, hf_apply]
    rcases Finset.mem_insert.mp hv with rfl | hvj
    · simp [hij.symm]; linarith [ht_oo.2]
    · rw [Finset.mem_singleton.mp hvj]; simp [hij]; linarith [ht_oo.1]
  have hcl : baryEmbedding T φ '' closedSimplex T {i, j} =
      segment ℝ (φ (T.vertex i)) (φ (T.vertex j)) := by
    ext z; rw [segment_eq_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1 j, ⟨Realization.nonneg T x j, Realization.le_one T x j⟩, (hcoord x hx).2.symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, hx, hxj, _⟩ := hmk t ht
      exact ⟨x, hx, by rw [(hcoord x hx).2, hxj]⟩
  have hop : baryEmbedding T φ '' openSimplex T {i, j} =
      openSegment ℝ (φ (T.vertex i)) (φ (T.vertex j)) := by
    ext z; rw [openSegment_eq_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      have hxcl : x ∈ closedSimplex T {i, j} := openSimplex_subset_closedSimplex T _ hx
      have hi_pos := Realization.pos_of_mem_support T x (hx.symm ▸ Finset.mem_insert_self i _)
      have hj_pos := Realization.pos_of_mem_support T x
        (hx.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      exact ⟨x.1 j, ⟨hj_pos, by linarith [(hcoord x hxcl).1]⟩, (hcoord x hxcl).2.symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, hx, hxj, hxop⟩ := hmk t ⟨ht.1.le, ht.2.le⟩
      exact ⟨x, hxop ht, by rw [(hcoord x hx).2, hxj]⟩
  have hφ_op : φ '' openSimplex T {i, j} = openSegment ℝ (φ (T.vertex i)) (φ (T.vertex j)) := by
    have hdiff : closedSimplex T {i, j} \ openSimplex T {i, j} = {T.vertex i, T.vertex j} := by
      ext x
      rw [Set.mem_sdiff, mem_closedSimplex_iff, mem_openSimplex_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, hne⟩
        have hne_supp : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
          have hsum := Realization.sum_eq_one T x; rw [h0] at hsum; simp at hsum
        have hc1 : x.1.support.card = 1 := by
          have h1 := Finset.card_pos.mpr hne_supp
          have h2 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx, hne⟩)
          rw [Finset.card_pair hij] at h2; omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
        rcases Finset.mem_insert.mp (hx (hv ▸ Finset.mem_singleton_self v)) with rfl | hvj
        · exact Or.inl (Realization.eq_vertex_of_support_eq T x hv)
        · exact Or.inr (Realization.eq_vertex_of_support_eq T x (Finset.mem_singleton.mp hvj ▸ hv))
      · rintro (rfl | rfl)
        · exact ⟨by simp [support_vertex], fun h ↦ hij (Finset.mem_singleton.mp
            (by rw [← support_vertex T i, h]; simp)).symm⟩
        · exact ⟨by simp [support_vertex], fun h ↦ hij (Finset.mem_singleton.mp
            (by rw [← support_vertex T j, h]; simp))⟩
    rw [← sdiff_sdiff_eq_self (openSimplex_subset_closedSimplex T {i, j}),
      Set.image_sdiff hφ.injective, hdiff, Set.image_insert_eq, Set.image_singleton,
      hφ.image_closedSimplex_edge hij hσ hσ_eq, openSegment_eq_segment_sdiff_endpoints hφ_ne]
  have hinj : Set.InjOn (baryEmbedding T φ) (closedSimplex T {i, j}) := by
    intro x hx y hy hxy; rw [(hcoord x hx).2, (hcoord y hy).2] at hxy
    have hdiff : (x.1 j - y.1 j) • (φ (T.vertex j) - φ (T.vertex i)) = 0 := by
      have : ((1 - x.1 j) • φ (T.vertex i) + x.1 j • φ (T.vertex j)) -
          ((1 - y.1 j) • φ (T.vertex i) + y.1 j • φ (T.vertex j)) =
          (x.1 j - y.1 j) • (φ (T.vertex j) - φ (T.vertex i)) := by module
      rw [← this, hxy, sub_self]
    have hjeq : x.1 j = y.1 j := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right
      (sub_ne_zero.mpr hφ_ne.symm))
    have hieq : x.1 i = y.1 i := by linarith [(hcoord x hx).1, (hcoord y hy).1]
    exact Subtype.ext (Finsupp.ext fun v ↦ by
      by_cases hvi : v = i
      · exact hvi ▸ hieq
      · by_cases hvj : v = j
        · exact hvj ▸ hjeq
        · have h0 (z : T.Realization) (hz : z ∈ closedSimplex T {i, j}) : z.1 v = 0 :=
            Finsupp.notMem_support_iff.mp fun hv ↦ (Finset.mem_insert.mp (hz hv)).elim hvi
              fun hm ↦ hvj (Finset.mem_singleton.mp hm)
          exact (h0 x hx).trans (h0 y hy).symm)
  exact ⟨hcl, hop, hφ_op, hinj⟩

private lemma baryEmbedding_triBaryPoint {T : AbstractSimplicialComplex V}
    (φ : T.Realization → ℂ) {i j k : V} (htri : IsTriangle T i j k)
    (hdet : triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    baryEmbedding T φ (triBaryPoint htri ha hb hab) =
      affineMap (triangleCoordinates (φ (T.vertex i)) (φ (T.vertex j))
        (φ (T.vertex k)) hdet).toContinuousLinearMap (φ (T.vertex i)) ⟨a, b⟩ := by
  classical
  have hsupp : (triBaryPoint htri ha hb hab).1.support ⊆ ({i, j, k} : Finset V) := fun v hv ↦ by
    by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact Finsupp.mem_support_iff.mp hv (by
      simp [triBaryPoint_apply, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2])
  rw [baryEmbedding_eq_sum_of_support_subset φ hsupp,
    Finset.sum_insert (by simp [htri.1, htri.2.2.1.symm]),
    Finset.sum_insert (by simp [htri.2.1]), Finset.sum_singleton]
  simp only [triBaryPoint_apply, htri.1, htri.1.symm, htri.2.1, htri.2.1.symm, htri.2.2.1,
    htri.2.2.1.symm, ↓reduceIte, add_zero, zero_add]
  have hz : (⟨a, b⟩ : ℂ) = a • (1 : ℂ) + b • Complex.I := by apply Complex.ext <;> simp
  rw [affineMap_apply]
  change _ = (triangleCoordinates (φ (T.vertex i)) (φ (T.vertex j))
      (φ (T.vertex k)) hdet) ⟨a, b⟩ + φ (T.vertex i)
  rw [hz, map_add, map_smul, map_smul, triangleCoordinates_one, triangleCoordinates_I]; module

private lemma interior_standardTriangle_eq :
    interior standardTriangle = {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal (fun z hz ↦ mem_standardTriangle.mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hmem (w : ℂ) (hw : ‖w‖ < r) : z + w ∈ standardTriangle :=
    interior_subset (hr_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hw))
  have hr2 : 0 < r / 2 := half_pos hr_pos
  have h1 := (mem_standardTriangle.mp (hmem (-(r / 2 : ℝ) : ℂ) (by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr2.le]; linarith))).1
  have h2 := (mem_standardTriangle.mp (hmem (-(r / 2 : ℝ) * Complex.I) (by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr2.le, Complex.norm_I, mul_one]
    linarith))).2.1
  have h3 := (mem_standardTriangle.mp (hmem ((r / 2 : ℝ) : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hr2.le]; linarith))).2.2
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma baryEmbedding_triangle_eq {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j k : V}
    (htri : IsTriangle T i j k) {σ : Finset V} (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j, k}) :
    baryEmbedding T φ '' closedSimplex T σ = φ '' closedSimplex T σ ∧
      baryEmbedding T φ '' openSimplex T σ = φ '' openSimplex T σ ∧
      Set.InjOn (baryEmbedding T φ) (closedSimplex T σ) := by
  classical
  have hσ_fin : σ = {i, j, k} := Finset.coe_inj.mp (by simpa using hσ_eq); subst hσ_fin
  have hdet := hφ.triangleDet_ne_zero htri
  set a₀ := φ (T.vertex i); set b₀ := φ (T.vertex j); set c₀ := φ (T.vertex k)
  set aff : ℂ → ℂ := affineMap (triangleCoordinates a₀ b₀ c₀ hdet).toContinuousLinearMap a₀
  have haff_inj : Function.Injective aff := fun z₁ z₂ h ↦ by
    simp only [aff, affineMap_apply] at h
    exact (triangleCoordinates a₀ b₀ c₀ hdet).injective (add_right_cancel h)
  have hmem_tri : ∀ x ∈ closedSimplex T {i, j, k},
      ∃ a b : ℝ, ∃ ha : 0 ≤ a, ∃ hb : 0 ≤ b, ∃ hab : a + b ≤ 1,
        x = triBaryPoint htri ha hb hab := by
    intro x hx
    have hsum1 : x.1 i + x.1 j + x.1 k = 1 := by
      have hs := Realization.sum_eq_one T x
      rw [Finsupp.sum, Finset.sum_subset hx (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_insert (by simp [htri.1, htri.2.2.1.symm]),
        Finset.sum_insert (by simp [htri.2.1]), Finset.sum_singleton] at hs; linarith
    refine ⟨x.1 j, x.1 k, Realization.nonneg T x j, Realization.nonneg T x k,
      by linarith [Realization.nonneg T x i], Subtype.ext (Finsupp.ext fun v ↦ ?_)⟩
    simp only [triBaryPoint_apply]
    by_cases hvi : v = i
    · subst hvi; simp [htri.1.symm, htri.2.2.1]; linarith
    · by_cases hvj : v = j
      · subst hvj; simp [htri.1, htri.2.1.symm]
      · by_cases hvk : v = k
        · subst hvk; simp [htri.2.2.1.symm, htri.2.1]
        · simp [Ne.symm hvi, Ne.symm hvj, Ne.symm hvk]
          exact Finsupp.notMem_support_iff.mp fun h ↦ by
            have := hx h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have htri_mem : ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1),
      triBaryPoint htri ha hb hab ∈ closedSimplex T {i, j, k} := fun ha hb hab v hv ↦ by
    by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact Finsupp.mem_support_iff.mp hv (by
      simp [triBaryPoint_apply, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2])
  have htri_open_iff : ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1),
      triBaryPoint htri ha hb hab ∈ openSimplex T {i, j, k} ↔
        (⟨a, b⟩ : ℂ) ∈ interior standardTriangle := by
    intro a b ha hb hab; rw [mem_openSimplex_iff, interior_standardTriangle_eq, Set.mem_ofPred_eq]
    constructor
    · intro heq
      have hi' : (triBaryPoint htri ha hb hab).1 i ≠ 0 := Finsupp.mem_support_iff.mp (heq ▸ by simp)
      have hj' : (triBaryPoint htri ha hb hab).1 j ≠ 0 := Finsupp.mem_support_iff.mp (heq ▸ by simp)
      have hk' : (triBaryPoint htri ha hb hab).1 k ≠ 0 := Finsupp.mem_support_iff.mp (heq ▸ by simp)
      simp only [triBaryPoint_apply, htri.1, htri.1.symm, htri.2.1, htri.2.1.symm, htri.2.2.1,
        htri.2.2.1.symm, ↓reduceIte, add_zero, zero_add] at hi' hj' hk'
      exact ⟨lt_of_le_of_ne ha (Ne.symm hj'), lt_of_le_of_ne hb (Ne.symm hk'),
        lt_of_le_of_ne hab fun h ↦ hi' (by linarith)⟩
    · rintro ⟨ha0, hb0, hab1⟩; refine Finset.Subset.antisymm (htri_mem ha hb hab) fun v hv ↦ ?_
      rw [Finsupp.mem_support_iff]; rcases Finset.mem_insert.mp hv with rfl | hjk
      · simp [triBaryPoint_apply, htri.1.symm, htri.2.2.1]; linarith
      · rcases Finset.mem_insert.mp hjk with rfl | hk
        · simp [triBaryPoint_apply, htri.1, htri.2.1.symm, ha0.ne']
        · rw [Finset.mem_singleton.mp hk]
          simp [triBaryPoint_apply, htri.2.2.1.symm, htri.2.1, hb0.ne']
  have hcl_aff : baryEmbedding T φ '' closedSimplex T {i, j, k} = aff '' standardTriangle := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨a, b, ha, hb, hab, rfl⟩ := hmem_tri x hx
      exact ⟨⟨a, b⟩, mem_standardTriangle.mpr ⟨ha, hb, hab⟩,
        (baryEmbedding_triBaryPoint φ htri hdet ha hb hab).symm⟩
    · rintro ⟨w, hw, rfl⟩; obtain ⟨ha, hb, hab⟩ := mem_standardTriangle.mp hw
      exact ⟨triBaryPoint htri ha hb hab, htri_mem ha hb hab,
        baryEmbedding_triBaryPoint φ htri hdet ha hb hab⟩
  have hop_aff : baryEmbedding T φ '' openSimplex T {i, j, k} =
      aff '' interior standardTriangle := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hmem_tri x (openSimplex_subset_closedSimplex T _ hx)
      exact ⟨⟨a, b⟩, (htri_open_iff ha hb hab).mp hx,
        (baryEmbedding_triBaryPoint φ htri hdet ha hb hab).symm⟩
    · rintro ⟨w, hw, rfl⟩; obtain ⟨ha, hb, hab⟩ := mem_standardTriangle.mp (interior_subset hw)
      exact ⟨triBaryPoint htri ha hb hab, (htri_open_iff ha hb hab).mpr hw,
        baryEmbedding_triBaryPoint φ htri hdet ha hb hab⟩
  have hinj : Set.InjOn (baryEmbedding T φ) (closedSimplex T {i, j, k}) := by
    intro x hx y hy hxy
    obtain ⟨ax, bx, hax, hbx, habx, rfl⟩ := hmem_tri x hx
    obtain ⟨ay, by_, hay, hby, haby, rfl⟩ := hmem_tri y hy
    rw [baryEmbedding_triBaryPoint φ htri hdet hax hbx habx,
      baryEmbedding_triBaryPoint φ htri hdet hay hby haby] at hxy
    cases haff_inj hxy; rfl
  rw [hcl_aff, hop_aff, affineMap_image_standardTriangle a₀ b₀ c₀ hdet,
    affineMap_image_interior_standardTriangle a₀ b₀ c₀ hdet,
    hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri hσ hσ_eq,
    hφ.image_openSimplex_eq_interior_convexHull Complex.finrank_real_complex htri hσ hσ_eq]
  exact ⟨rfl, rfl, hinj⟩

private lemma baryEmbedding_simplex_spec {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {σ : Finset V} (hσ : σ ∈ T) :
    baryEmbedding T φ '' closedSimplex T σ = φ '' closedSimplex T σ ∧
      baryEmbedding T φ '' openSimplex T σ = φ '' openSimplex T σ ∧
      Set.InjOn (baryEmbedding T φ) (closedSimplex T σ) := by
  classical
  have hle : σ.card ≤ 3 := hsurf.1.card_le hσ
  have hpos : 0 < σ.card := Finset.card_pos.mpr (T.isRelLowerSet_faces.prop_of_mem hσ)
  rcases (by omega : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3) with h1 | h2 | h3
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hs := closedSimplex_singleton_eq (T := T) hi
    exact ⟨by rw [hs.1, Set.image_singleton, Set.image_singleton, baryEmbedding_vertex],
      by rw [hs.2, Set.image_singleton, Set.image_singleton, baryEmbedding_vertex],
      by rw [hs.1]; exact Set.injOn_singleton _ _⟩
  · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
    have heq : (σ : Set V) = {i, j} := by simp [hij_eq]
    obtain ⟨h1, h2, h3, h4⟩ := baryEmbedding_edge_eq hφ hij hσ heq
    exact ⟨h1.trans (hφ.image_closedSimplex_edge hij hσ heq).symm, h2.trans h3.symm, h4⟩
  · obtain ⟨i, j, k, hij, hik, hjk, hijk_eq⟩ := Finset.card_eq_three.mp h3
    have htri : IsTriangle T i j k := ⟨hij, hjk, hik.symm, σ, hσ, by simp [hijk_eq]⟩
    exact baryEmbedding_triangle_eq hφ htri hσ (by simp [hijk_eq])

/-- On a locally finite triangulated surface, `baryEmbedding T φ` has the same image as `φ` on
every closed simplex of `T`. -/
theorem baryEmbedding_image_closedSimplex_eq {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {σ : Finset V} (hσ : σ ∈ T) :
    baryEmbedding T φ '' closedSimplex T σ = φ '' closedSimplex T σ :=
  (baryEmbedding_simplex_spec hsurf hφ hσ).1

/-- On a locally finite triangulated surface, `baryEmbedding T φ` has the same image as `φ` on
every open simplex of `T`. -/
theorem baryEmbedding_image_openSimplex_eq {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {σ : Finset V} (hσ : σ ∈ T) :
    baryEmbedding T φ '' openSimplex T σ = φ '' openSimplex T σ :=
  (baryEmbedding_simplex_spec hsurf hφ hσ).2.1

private lemma baryEmbedding_injOn_closedSimplex {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {σ : Finset V} (hσ : σ ∈ T) : Set.InjOn (baryEmbedding T φ) (closedSimplex T σ) :=
  (baryEmbedding_simplex_spec hsurf hφ hσ).2.2

/-- On a locally finite triangulated surface, `baryEmbedding T φ` is globally injective whenever
`φ` is a planar geodesic embedding. -/
theorem baryEmbedding_injective {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) :
    Function.Injective (baryEmbedding T φ) := by
  intro x y hxy
  have hxσ : x ∈ openSimplex T x.1.support := rfl
  have hyτ : y ∈ openSimplex T y.1.support := rfl
  obtain ⟨x', hx', hx'eq⟩ : baryEmbedding T φ x ∈ φ '' openSimplex T x.1.support := by
    rw [← baryEmbedding_image_openSimplex_eq hsurf hφ (support_mem T x)]
    exact Set.mem_image_of_mem _ hxσ
  obtain ⟨y', hy', hy'eq⟩ : baryEmbedding T φ y ∈ φ '' openSimplex T y.1.support := by
    rw [← baryEmbedding_image_openSimplex_eq hsurf hφ (support_mem T y)]
    exact Set.mem_image_of_mem _ hyτ
  have hxy' : x' = y' := hφ.injective (hx'eq.trans (hxy.trans hy'eq.symm))
  have hsupp_eq : x.1.support = y.1.support := by
    rw [← mem_openSimplex_iff.mp hx', hxy', mem_openSimplex_iff.mp hy']
  exact baryEmbedding_injOn_closedSimplex hsurf hφ (support_mem T x)
    (openSimplex_subset_closedSimplex T _ hxσ)
    (hsupp_eq ▸ openSimplex_subset_closedSimplex T _ hyτ) hxy

private lemma range_baryEmbedding_eq {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) :
    Set.range (baryEmbedding T φ) = Set.range φ := by
  ext z; simp only [Set.mem_range]; constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, _, hy⟩ : baryEmbedding T φ x ∈ φ '' openSimplex T x.1.support := by
      rw [← baryEmbedding_image_openSimplex_eq hsurf hφ (support_mem T x)]
      exact Set.mem_image_of_mem _ rfl
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, _, hx⟩ : φ y ∈ baryEmbedding T φ '' openSimplex T y.1.support := by
      rw [baryEmbedding_image_openSimplex_eq hsurf hφ (support_mem T y)]
      exact Set.mem_image_of_mem _ rfl
    exact ⟨x, hx⟩

private lemma baryEmbedding_reparametrization {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) :
    ∃ e : T.Realization ≃ₜ T.Realization,
      baryEmbedding T φ = φ ∘ e ∧
      ∀ σ ∈ T, e '' closedSimplex T σ = closedSimplex T σ := by
  let eφ : T.Realization ≃ₜ Set.range φ := hφ.isEmbedding.toHomeomorph
  have hmem (x : T.Realization) : baryEmbedding T φ x ∈ Set.range φ :=
    (range_baryEmbedding_eq hsurf hφ) ▸ Set.mem_range_self x
  let h : T.Realization → T.Realization := fun x ↦ eφ.symm ⟨baryEmbedding T φ x, hmem x⟩
  have hcomp : φ ∘ h = baryEmbedding T φ := funext fun x ↦
    congrArg Subtype.val (eφ.apply_symm_apply ⟨baryEmbedding T φ x, hmem x⟩)
  have hh_cont : Continuous h :=
    eφ.symm.continuous.comp ((continuous_baryEmbedding T φ).subtype_mk hmem)
  have hh_inj : Function.Injective h := fun x y hxy ↦ baryEmbedding_injective hsurf hφ
    ((congrFun hcomp x).symm.trans ((congrArg φ hxy).trans (congrFun hcomp y)))
  have hh_surj : Function.Surjective h := fun y ↦ by
    obtain ⟨x, hx⟩ := (range_baryEmbedding_eq hsurf hφ).symm ▸ Set.mem_range_self y
    exact ⟨x, hφ.injective ((congrFun hcomp x).trans hx)⟩
  let he : T.Realization ≃ T.Realization := Equiv.ofBijective h ⟨hh_inj, hh_surj⟩
  have he_img : ∀ σ ∈ T, he '' closedSimplex T σ = closedSimplex T σ := fun σ hσ ↦ by
    apply Set.image_injective.mpr hφ.injective
    rw [← Set.image_comp]; change (φ ∘ h) '' closedSimplex T σ = φ '' closedSimplex T σ
    rw [hcomp, baryEmbedding_image_closedSimplex_eq hsurf hφ hσ]
  have hsymm_cont : Continuous he.symm := by
    refine continuous_iff_faceInclusion.mpr fun σ ↦ ?_
    have hbij : Set.BijOn he (closedSimplex T σ.1) (closedSimplex T σ.1) :=
      ⟨fun x hx ↦ (he_img σ.1 σ.2) ▸ Set.mem_image_of_mem he hx, he.injective.injOn,
        fun y hy ↦ by rw [← he_img σ.1 σ.2] at hy; exact hy⟩
    let rEq : closedSimplex T σ.1 ≃ closedSimplex T σ.1 := hbij.equiv he
    let : CompactSpace (closedSimplex T σ.1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedSimplex σ.2)
    let rHomeo := Continuous.homeoOfEquivCompactToT2 (f := rEq)
      ((hh_cont.comp continuous_subtype_val).subtype_mk _)
    have hsub_eq : he.symm ∘ T.faceInclusion σ = fun z : StandardSimplex σ.1 ↦
        (rHomeo.symm ⟨T.faceInclusion σ z,
          (range_faceInclusion_eq_closedSimplex σ.2) ▸ Set.mem_range_self z⟩).1 := by
      funext z; apply he.injective; simp only [Function.comp_apply, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val (rHomeo.apply_symm_apply ⟨T.faceInclusion σ z,
        (range_faceInclusion_eq_closedSimplex σ.2) ▸ Set.mem_range_self z⟩)).symm
    rw [hsub_eq]
    exact continuous_subtype_val.comp (rHomeo.symm.continuous.comp
      ((T.continuous_faceInclusion σ).subtype_mk _))
  exact ⟨⟨he, hh_cont, hsymm_cont⟩, hcomp.symm, he_img⟩

/-- On a locally finite triangulated surface, `baryEmbedding T φ` is a geodesic embedding
whenever `φ` is a planar geodesic embedding. -/
theorem baryEmbedding_isGeodesicEmbedding {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) :
    IsGeodesicEmbedding T (baryEmbedding T φ) := by
  obtain ⟨e, he, _⟩ := baryEmbedding_reparametrization hsurf hφ
  refine ⟨he ▸ hφ.isEmbedding.comp e.isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  rw [baryEmbedding_image_closedSimplex_eq hsurf hφ hσ, hφ.image_closedSimplex_edge hij hσ hσ_eq,
    baryEmbedding_vertex, baryEmbedding_vertex]

/-- On a locally finite triangulated surface, `baryEmbedding T φ` is a geodesic homeomorphism
whenever `φ` is a planar geodesic homeomorphism. -/
theorem baryEmbedding_isGeodesicHomeomorphism {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) :
    IsGeodesicHomeomorphism T (baryEmbedding T φ) := by
  obtain ⟨e, he, _⟩ := baryEmbedding_reparametrization hsurf hφ.isGeodesicEmbedding
  exact ⟨baryEmbedding_isGeodesicEmbedding hsurf hφ.isGeodesicEmbedding,
    he ▸ hφ.surjective.comp e.surjective⟩

/-- For any family `ℱ` of faces of `T`, `baryEmbedding T φ` and `φ` have the same image on the
union `⋃ σ ∈ ℱ, closedSimplex T σ`. -/
theorem baryEmbedding_image_biUnion_closedSimplex_eq {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    (ℱ : Set (Finset V)) (hℱ : ∀ σ ∈ ℱ, σ ∈ T) :
    baryEmbedding T φ '' (⋃ σ ∈ ℱ, closedSimplex T σ) =
      φ '' (⋃ σ ∈ ℱ, closedSimplex T σ) := by
  simp only [Set.image_iUnion₂]
  exact Set.iUnion₂_congr fun σ hσ ↦ baryEmbedding_image_closedSimplex_eq hsurf hφ (hℱ σ hσ)

private lemma subcomplexPolyhedron_eq_biUnion_closedSimplex {T : AbstractSimplicialComplex V}
    (T₀ : PreAbstractSimplicialComplex V) :
    subcomplexPolyhedron T T₀ = ⋃ σ ∈ {σ : Finset V | σ ∈ T₀}, closedSimplex T σ := by
  ext x
  simp only [mem_subcomplexPolyhedron_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
    mem_closedSimplex_iff]
  exact ⟨fun hx ↦ ⟨x.1.support, hx, Finset.Subset.rfl⟩,
    fun ⟨σ, hσ, hxσ⟩ ↦ (T₀.isRelLowerSet_faces hσ).2 hxσ
      (T.isRelLowerSet_faces (support_mem T x)).1⟩

/-- For any sub-precomplex `T₀ ≤ T.toPreAbstractSimplicialComplex`, `baryEmbedding T φ` and `φ`
have the same image on `subcomplexPolyhedron T T₀`. -/
theorem baryEmbedding_image_subcomplexPolyhedron_eq {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {T₀ : PreAbstractSimplicialComplex V} (hT₀ : T₀ ≤ T.toPreAbstractSimplicialComplex) :
    baryEmbedding T φ '' subcomplexPolyhedron T T₀ = φ '' subcomplexPolyhedron T T₀ := by
  rw [subcomplexPolyhedron_eq_biUnion_closedSimplex]
  exact baryEmbedding_image_biUnion_closedSimplex_eq hsurf hφ _ fun _ hσ ↦ hT₀ hσ

end BarycentricEmbedding

/-! ### 2. Uniform Quasiconformal Dilatation Bound on Triangles -/

section TriangleDilatation

open ContinuousLinearEquiv

/-- The unique `ℝ`-linear equivalence `ℂ ≃L[ℝ] ℂ` sending the edges `(b₁ - a₁, c₁ - a₁)` of one
nondegenerate planar triangle to the edges `(b₂ - a₂, c₂ - a₂)` of another. -/
noncomputable def triangleLinearEquiv (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ)
    (hdet₁ : triangleDet a₁ b₁ c₁ ≠ 0) (hdet₂ : triangleDet a₂ b₂ c₂ ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (triangleCoordinates a₁ b₁ c₁ hdet₁).symm.trans (triangleCoordinates a₂ b₂ c₂ hdet₂)

/-- Definitional equation for `triangleLinearEquiv`. -/
theorem triangleLinearEquiv_def (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ)
    (hdet₁ : triangleDet a₁ b₁ c₁ ≠ 0) (hdet₂ : triangleDet a₂ b₂ c₂ ≠ 0) :
    triangleLinearEquiv a₁ b₁ c₁ a₂ b₂ c₂ hdet₁ hdet₂ =
      (triangleCoordinates a₁ b₁ c₁ hdet₁).symm.trans (triangleCoordinates a₂ b₂ c₂ hdet₂) := rfl

/-- `triangleLinearEquiv` sends the first edge vector `b₁ - a₁` to `b₂ - a₂`. -/
@[simp, grind =]
theorem triangleLinearEquiv_sub_left (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ)
    (hdet₁ : triangleDet a₁ b₁ c₁ ≠ 0) (hdet₂ : triangleDet a₂ b₂ c₂ ≠ 0) :
    triangleLinearEquiv a₁ b₁ c₁ a₂ b₂ c₂ hdet₁ hdet₂ (b₁ - a₁) = b₂ - a₂ := by
  rw [triangleLinearEquiv_def, ContinuousLinearEquiv.trans_apply,
    ← triangleCoordinates_one a₁ b₁ c₁ hdet₁, ContinuousLinearEquiv.symm_apply_apply,
    triangleCoordinates_one]

/-- `triangleLinearEquiv` sends the second edge vector `c₁ - a₁` to `c₂ - a₂`. -/
@[simp, grind =]
theorem triangleLinearEquiv_sub_right (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ)
    (hdet₁ : triangleDet a₁ b₁ c₁ ≠ 0) (hdet₂ : triangleDet a₂ b₂ c₂ ≠ 0) :
    triangleLinearEquiv a₁ b₁ c₁ a₂ b₂ c₂ hdet₁ hdet₂ (c₁ - a₁) = c₂ - a₂ := by
  rw [triangleLinearEquiv_def, ContinuousLinearEquiv.trans_apply,
    ← triangleCoordinates_I a₁ b₁ c₁ hdet₁, ContinuousLinearEquiv.symm_apply_apply,
    triangleCoordinates_I]

private lemma complex_norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma isPLMetric_fin3_of_triangleDet_ne_zero {a b c : ℂ}
    (hdet : triangleDet a b c ≠ 0) :
    IsPLMetric (⊤ : AbstractSimplicialComplex (Fin 3))
      (fun p q : Fin 3 ↦ ‖![a, b, c] p - ![a, b, c] q‖) := by
  let pts : Fin 3 → ℂ := ![a, b, c]
  have hdet_pts : ∀ p q r : Fin 3, p ≠ q → q ≠ r → r ≠ p →
      triangleDet (pts p) (pts q) (pts r) ≠ 0 := fun p q r hpq hqr hrp ↦ by
    fin_cases p <;> fin_cases q <;> fin_cases r <;>
      first
      | exact absurd rfl hpq | exact absurd rfl hqr | exact absurd rfl hrp | exact hdet
      | exact fun h ↦ hdet (by simp [pts, triangleDet_def] at h ⊢; linarith)
  have hne_pts : ∀ p q : Fin 3, p ≠ q → pts p ≠ pts q := fun p q hpq heq ↦ by
    obtain ⟨r, hr1, hr2⟩ : ∃ r : Fin 3, q ≠ r ∧ r ≠ p := by
      fin_cases p <;> fin_cases q <;>
        first
        | exact absurd rfl hpq
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    exact hdet_pts p q r hpq hr1 hr2 (by simp [triangleDet_def, heq])
  refine ⟨fun p q ↦ norm_sub_rev _ _, fun p q hadj ↦ ?_, fun p q r htri ↦ ?_⟩
  · rw [AbstractSimplicialComplex.oneSkeleton_adj] at hadj
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hne_pts p q hadj.1))
  · set u := pts q - pts p
    set v := pts r - pts p
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne_pts q p htri.1.symm))
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne_pts r p htri.2.2.1))
    have hdet_nz : u.re * v.im - u.im * v.re ≠ 0 := by
      simpa [triangleDet_def, u, v] using hdet_pts p q r htri.1 htri.2.1 htri.2.2.1
    have hlag : ‖u‖ ^ 2 * ‖v‖ ^ 2 - (u.re * v.re + u.im * v.im) ^ 2 =
        (u.re * v.im - u.im * v.re) ^ 2 := by
      rw [complex_norm_sq_re_im u, complex_norm_sq_re_im v]; ring
    have hdot_lt : -(u.re * v.re + u.im * v.im) < ‖u‖ * ‖v‖ := by
      have hsq : (u.re * v.re + u.im * v.im) ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by
        nlinarith [sq_pos_of_ne_zero hdet_nz]
      nlinarith [mul_pos hu_pos hv_pos]
    have hsub_sq : ‖pts q - pts r‖ ^ 2 < (‖pts p - pts q‖ + ‖pts p - pts r‖) ^ 2 := by
      have hqr_eq : pts q - pts r = u - v := by dsimp [u, v]; abel
      rw [hqr_eq, norm_sub_rev (pts p) (pts q), norm_sub_rev (pts p) (pts r),
        complex_norm_sq_re_im (u - v), Complex.sub_re, Complex.sub_im]
      have hexp : (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 =
          ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u.re * v.re + u.im * v.im) := by
        rw [complex_norm_sq_re_im u, complex_norm_sq_re_im v]; ring
      rw [hexp]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2
      (add_nonneg (norm_nonneg (pts p - pts q)) (norm_nonneg (pts p - pts r))) hsub_sq

private lemma triangle_side_and_det_bounds_of_angles_ge {a b c : ℂ}
    (hdet : triangleDet a b c ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hθa : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) a b c)
    (hθb : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) b c a)
    (hθc : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) c a b) :
    0 < Real.sin ε ∧ Real.sin ε ≤ 1 ∧
      ‖c - a‖ ≤ (Real.sin ε)⁻¹ * ‖b - a‖ ∧
      Real.sin ε ^ 2 * ‖b - a‖ ^ 2 ≤ |triangleDet a b c| := by
  let pts : Fin 3 → ℂ := ![a, b, c]
  let l : Fin 3 → Fin 3 → ℝ := fun p q ↦ ‖pts p - pts q‖
  have hl : IsPLMetric (⊤ : AbstractSimplicialComplex (Fin 3)) l :=
    isPLMetric_fin3_of_triangleDet_ne_zero hdet
  have htri : IsTriangle (⊤ : AbstractSimplicialComplex (Fin 3)) 0 1 2 :=
    ⟨by decide, by decide, by decide, {0, 1, 2},
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp), by simp⟩
  have hθ0 : ε ≤ triAngle l 0 1 2 := by simpa [triAngle_def, triCosAngle_def, l, pts] using hθa
  have hθ1 : ε ≤ triAngle l 1 2 0 := by simpa [triAngle_def, triCosAngle_def, l, pts] using hθb
  have hθ2 : ε ≤ triAngle l 2 0 1 := by simpa [triAngle_def, triCosAngle_def, l, pts] using hθc
  have hsum := triAngle_sum_eq_pi hl htri
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hrat := sin_le_div_and_div_le_inv_sin_of_angles_ge hl htri hε hθ0 hθ1 hθ2
  have hl01 : l 0 1 = ‖b - a‖ := by dsimp [l, pts]; rw [norm_sub_rev]
  have hl02 : l 0 2 = ‖c - a‖ := by dsimp [l, pts]; rw [norm_sub_rev]
  have hl12 : l 1 2 = ‖(b - a) - (c - a)‖ := by dsimp [l, pts]; congr 1; abel
  have hba_pos : 0 < ‖b - a‖ := hl01 ▸ hl.pos_12 htri
  have hca_pos : 0 < ‖c - a‖ := hl02 ▸ hl.pos_13 htri
  have hca_le : ‖c - a‖ ≤ (Real.sin ε)⁻¹ * ‖b - a‖ := by
    have h1 := hrat.1; rw [hl01, hl02, le_div_iff₀ hca_pos] at h1
    exact (le_inv_mul_iff₀ hsin_pos).mpr (by linarith)
  have harea := (triArea_bounds_of_angles_ge hl htri hε hθ0 hθ1 hθ2).1
  set u := b - a; set v := c - a
  have hne_uv : ‖u‖ * ‖v‖ ≠ 0 := (mul_pos hba_pos hca_pos).ne'
  have hcos : Real.cos (triAngle l 0 1 2) = (u.re * v.re + u.im * v.im) / (‖u‖ * ‖v‖) := by
    rw [cos_triAngle hl htri, triCosAngle_def, hl01, hl02, hl12, complex_norm_sq_re_im (u - v),
      Complex.sub_re, Complex.sub_im, complex_norm_sq_re_im u, complex_norm_sq_re_im v]
    field_simp; ring
  have hsin_sq : Real.sin (triAngle l 0 1 2) ^ 2 = (|triangleDet a b c| / (‖u‖ * ‖v‖)) ^ 2 := by
    rw [Real.sin_sq, hcos, div_pow, div_pow, sq_abs]
    have hpos : (‖u‖ * ‖v‖) ^ 2 ≠ 0 := pow_ne_zero 2 hne_uv
    rw [one_sub_div hpos, div_eq_div_iff hpos hpos, mul_pow, complex_norm_sq_re_im u,
      complex_norm_sq_re_im v, triangleDet_def]
    simp only [u, v, Complex.sub_re, Complex.sub_im]; ring
  have hsin_tri_pos : 0 < Real.sin (triAngle l 0 1 2) :=
    Real.sin_pos_of_pos_of_lt_pi (triAngle_pos hl htri) (triAngle_lt_pi hl htri)
  have hsin_eq : Real.sin (triAngle l 0 1 2) = |triangleDet a b c| / (‖u‖ * ‖v‖) := by
    nlinarith [div_nonneg (abs_nonneg (triangleDet a b c)) (mul_pos hba_pos hca_pos).le]
  have harea_eq : triArea l 0 1 2 = (1 / 2 : ℝ) * |triangleDet a b c| := by
    rw [triArea_def, hl01, hl02, hsin_eq]; field_simp
  rw [hl01, harea_eq] at harea
  exact ⟨hsin_pos, Real.sin_le_one ε, hca_le, by linarith⟩

/-- If all three interior angles of a nondegenerate triangle `(a, b, c)` are at least `ε > 0`,
then the maximal dilatation of `triangleCoordinates a b c hdet` is at most `2 / Real.sin ε ^ 4`. -/
theorem maxDilatation_triangleCoordinates_le {a b c : ℂ}
    (hdet : triangleDet a b c ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hθa : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) a b c)
    (hθb : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) b c a)
    (hθc : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) c a b) :
    (triangleCoordinates a b c hdet).maxDilatation ≤ 2 / Real.sin ε ^ 4 := by
  obtain ⟨hsin_pos, hsin_le1, hca_le, hdet_lb⟩ :=
    triangle_side_and_det_bounds_of_angles_ge hdet hε hθa hθb hθc
  have hba_pos : 0 < ‖b - a‖ :=
    norm_pos_iff.mpr fun h ↦ hdet (by simp [triangleDet_def, sub_eq_zero.mp h])
  set r : ℝ := ‖b - a‖⁻¹; have hr_pos : 0 < r := inv_pos.mpr hba_pos
  set u : ℝˣ := Units.mk0 r hr_pos.ne'
  set A : ℂ ≃L[ℝ] ℂ := triangleCoordinates a b c hdet
  set B : ℂ ≃L[ℝ] ℂ := (smulLeft u).trans A
  have hB_max : B.maxDilatation = A.maxDilatation := maxDilatation_smulLeft_trans u A
  have hB_eq : ∀ z : ℂ, B z = (r * z.re) • (b - a) + (r * z.im) • (c - a) := fun z ↦ by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    have hsmul : (smulLeft u : ℂ ≃L[ℝ] ℂ) z = r • z := rfl
    rw [ContinuousLinearEquiv.trans_apply, hsmul]
    conv_lhs => rw [hz, smul_add, smul_smul, smul_smul, ContinuousLinearEquiv.map_add,
      ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul,
      triangleCoordinates_one, triangleCoordinates_I]
  have hB_op : ‖(B : ℂ →L[ℝ] ℂ)‖ ≤ Real.sqrt 2 / Real.sin ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    rw [ContinuousLinearEquiv.coe_coe, hB_eq z]
    have hw1 : ‖r • (b - a)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hba_pos.ne']
    have hw2 : ‖r • (c - a)‖ ≤ (Real.sin ε)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mul_comm, ← div_eq_mul_inv]
      exact (div_le_iff₀ hba_pos).mpr hca_le
    have h1_le_inv : (1 : ℝ) ≤ (Real.sin ε)⁻¹ := (one_le_inv₀ hsin_pos).mpr hsin_le1
    have hcs : |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
      have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_abs z.re, sq_abs z.im, sq_nonneg (|z.re| - |z.im|)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg z)) hsq
    calc ‖(r * z.re) • (b - a) + (r * z.im) • (c - a)‖
        ≤ ‖z.re • (r • (b - a))‖ + ‖z.im • (r • (c - a))‖ := by
            rw [smul_smul, smul_smul, mul_comm z.re r, mul_comm z.im r]; exact norm_add_le _ _
      _ = |z.re| * ‖r • (b - a)‖ + |z.im| * ‖r • (c - a)‖ := by
            rw [norm_smul z.re _, norm_smul z.im _, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |z.re| * (Real.sin ε)⁻¹ + |z.im| * (Real.sin ε)⁻¹ := by rw [hw1]; gcongr
      _ = (Real.sin ε)⁻¹ * (|z.re| + |z.im|) := by ring
      _ ≤ (Real.sin ε)⁻¹ * (Real.sqrt 2 * ‖z‖) := by gcongr
      _ = Real.sqrt 2 / Real.sin ε * ‖z‖ := by ring
  have hB_det : Real.sin ε ^ 2 ≤ |LinearMap.det (B : ℂ →ₗ[ℝ] ℂ)| := by
    have hdet_eq : LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) = r ^ 2 * triangleDet a b c := by
      rw [LinearMap.det_complex]
      change (B 1).re * (B Complex.I).im - (B Complex.I).re * (B 1).im = _
      rw [hB_eq 1, hB_eq Complex.I]
      simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, zero_smul, add_zero,
        Complex.I_re, Complex.I_im, zero_add, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, triangleDet_def]
      ring
    rw [hdet_eq, abs_mul, abs_of_pos (pow_pos hr_pos 2)]
    calc Real.sin ε ^ 2 = r ^ 2 * (Real.sin ε ^ 2 * ‖b - a‖ ^ 2) := by
            dsimp [r]; rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 hba_pos.ne'),
              mul_one]
      _ ≤ r ^ 2 * |triangleDet a b c| := by gcongr
  have hop_eq := B.opNorm_pow_eq_outerDilatation_mul_normDet
  rw [Complex.finrank_real_complex, LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at hop_eq
  have hout_eq : B.maxDilatation = B.outerDilatation := by
    rw [maxDilatation_eq_linearDilatation_of_finrank_eq_two Complex.finrank_real_complex,
      outerDilatation_eq_linearDilatation_of_finrank_eq_two Complex.finrank_real_complex]
  have hB_op_sq : ‖(B : ℂ →L[ℝ] ℂ)‖ ^ 2 ≤ 2 / Real.sin ε ^ 2 := by
    calc ‖(B : ℂ →L[ℝ] ℂ)‖ ^ 2 ≤ (Real.sqrt 2 / Real.sin ε) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hB_op 2
      _ = 2 / Real.sin ε ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [← hB_max, hout_eq]
  have hsin2_pos : 0 < Real.sin ε ^ 2 := pow_pos hsin_pos 2
  have hdet_pos : 0 < |LinearMap.det (B : ℂ →ₗ[ℝ] ℂ)| := lt_of_lt_of_le hsin2_pos hB_det
  rw [show B.outerDilatation = ‖(B : ℂ →L[ℝ] ℂ)‖ ^ 2 / |LinearMap.det (B : ℂ →ₗ[ℝ] ℂ)| from
    eq_div_of_mul_eq hdet_pos.ne' hop_eq.symm]
  calc ‖(B : ℂ →L[ℝ] ℂ)‖ ^ 2 / |LinearMap.det (B : ℂ →ₗ[ℝ] ℂ)|
      ≤ (2 / Real.sin ε ^ 2) / Real.sin ε ^ 2 :=
          div_le_div₀ (by positivity) hB_op_sq hsin2_pos hB_det
    _ = 2 / Real.sin ε ^ 4 := by ring

/-- If all three interior angles of both nondegenerate triangles `(a₁, b₁, c₁)` and
`(a₂, b₂, c₂)` are at least `ε > 0`, then the maximal dilatation of `triangleLinearEquiv`
is at most `4 / Real.sin ε ^ 8`. -/
theorem maxDilatation_triangleLinearEquiv_le (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ)
    (hdet₁ : triangleDet a₁ b₁ c₁ ≠ 0) (hdet₂ : triangleDet a₂ b₂ c₂ ≠ 0)
    {ε : ℝ} (hε : 0 < ε)
    (hθ₁a : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) a₁ b₁ c₁)
    (hθ₁b : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) b₁ c₁ a₁)
    (hθ₁c : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) c₁ a₁ b₁)
    (hθ₂a : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) a₂ b₂ c₂)
    (hθ₂b : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) b₂ c₂ a₂)
    (hθ₂c : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) c₂ a₂ b₂) :
    (triangleLinearEquiv a₁ b₁ c₁ a₂ b₂ c₂ hdet₁ hdet₂).maxDilatation ≤ 4 / Real.sin ε ^ 8 := by
  have h1 := maxDilatation_triangleCoordinates_le hdet₁ hε hθ₁a hθ₁b hθ₁c
  have h2 := maxDilatation_triangleCoordinates_le hdet₂ hε hθ₂a hθ₂b hθ₂c
  have hle := maxDilatation_trans_le (triangleCoordinates a₁ b₁ c₁ hdet₁).symm
    (triangleCoordinates a₂ b₂ c₂ hdet₂)
  rw [maxDilatation_symm] at hle
  calc (triangleLinearEquiv a₁ b₁ c₁ a₂ b₂ c₂ hdet₁ hdet₂).maxDilatation
      ≤ (triangleCoordinates a₁ b₁ c₁ hdet₁).maxDilatation *
          (triangleCoordinates a₂ b₂ c₂ hdet₂).maxDilatation := hle
    _ ≤ (2 / Real.sin ε ^ 4) * (2 / Real.sin ε ^ 4) :=
          mul_le_mul h1 h2 (maxDilatation_nonneg _) (by positivity)
    _ = 4 / Real.sin ε ^ 8 := by ring

private lemma triAngle_inducedMetric_eq_dist {V : Type*} {T : AbstractSimplicialComplex V}
    (φ : T.Realization → ℂ) (i j k : V) :
    triAngle (inducedMetric T φ) i j k =
      triAngle (fun x y : ℂ ↦ ‖x - y‖) (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) := by
  simp only [triAngle_def, triCosAngle_def, inducedMetric_apply]

/-- Under `IsUniformlyNondegenerate` planar geodesic embeddings `φ` and `φ'`, on any combinatorial
triangle `{i, j, k}` of `T`, the triangle transfer linear equivalence has maximal dilatation at
most `4 / Real.sin ε ^ 8`. -/
theorem maxDilatation_triangleLinearEquiv_of_uniformlyNondegenerate {V : Type*}
    {T : AbstractSimplicialComplex V} {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) (hφ' : IsGeodesicEmbedding T φ') {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε)
    {i j k : V} (htri : IsTriangle T i j k) :
    (triangleLinearEquiv (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))
      (φ' (T.vertex i)) (φ' (T.vertex j)) (φ' (T.vertex k))
      (hφ.triangleDet_ne_zero htri) (hφ'.triangleDet_ne_zero htri)).maxDilatation ≤
      4 / Real.sin ε ^ 8 := by
  refine maxDilatation_triangleLinearEquiv_le _ _ _ _ _ _ _ _ hnd.1 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    rw [← triAngle_inducedMetric_eq_dist]
  · exact hnd.2 i j k htri
  · exact hnd.2 j k i htri.rot
  · exact hnd.2 k i j htri.rot'
  · exact hnd'.2 i j k htri
  · exact hnd'.2 j k i htri.rot
  · exact hnd'.2 k i j htri.rot'

end TriangleDilatation

/-! ### 3. Piecewise-Affine Transfer Map and Annulus Modulus Distortion -/

section PiecewiseAffineDistortion

variable {V : Type*}

/-- The piecewise-affine planar map `ℂ → ℂ` transferring `baryEmbedding T φ` to
`baryEmbedding T φ'`, agreeing with `φ' ∘ φ⁻¹` on vertices and sending every closed simplex
`φ(σ)` onto `φ'(σ)`. -/
noncomputable def baryTransferMap {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (φ' : T.Realization → ℂ) (z : ℂ) : ℂ :=
  baryEmbedding T φ' ((baryEmbedding_isGeodesicHomeomorphism hsurf hφ).toHomeomorph.symm z)

/-- Definitional equation for `baryTransferMap`. -/
theorem baryTransferMap_def {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (φ' : T.Realization → ℂ) (z : ℂ) :
    baryTransferMap hsurf hφ φ' z =
      baryEmbedding T φ' ((baryEmbedding_isGeodesicHomeomorphism hsurf hφ).toHomeomorph.symm z) :=
  rfl

/-- `baryTransferMap` sends `baryEmbedding T φ x` to `baryEmbedding T φ' x`. -/
@[simp, grind =]
theorem baryTransferMap_baryEmbedding {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (φ' : T.Realization → ℂ) (x : T.Realization) :
    baryTransferMap hsurf hφ φ' (baryEmbedding T φ x) = baryEmbedding T φ' x := by
  rw [baryTransferMap_def]
  exact congrArg (baryEmbedding T φ')
    ((baryEmbedding_isGeodesicHomeomorphism hsurf hφ).toHomeomorph_symm_apply_apply x)

/-- `baryTransferMap` sends `φ (T.vertex v)` to `φ' (T.vertex v)` for every vertex `v`. -/
@[simp]
theorem baryTransferMap_vertex {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (φ' : T.Realization → ℂ) (v : V) :
    baryTransferMap hsurf hφ φ' (φ (T.vertex v)) = φ' (T.vertex v) := by
  rw [← baryEmbedding_vertex T φ v, baryTransferMap_baryEmbedding, baryEmbedding_vertex]

/-- `baryTransferMap` is globally continuous on `ℂ`. -/
theorem continuous_baryTransferMap {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (φ' : T.Realization → ℂ) :
    Continuous (baryTransferMap hsurf hφ φ') :=
  (continuous_baryEmbedding T φ').comp
    (baryEmbedding_isGeodesicHomeomorphism hsurf hφ).toHomeomorph.symm.continuous

/-- `baryTransferMap` is globally injective whenever `φ'` is a geodesic embedding. -/
theorem baryTransferMap_injective {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ') :
    Function.Injective (baryTransferMap hsurf hφ φ') :=
  (baryEmbedding_injective hsurf hφ').comp
    (baryEmbedding_isGeodesicHomeomorphism hsurf hφ).toHomeomorph.symm.injective

/-- For every face `σ ∈ T`, `baryTransferMap` maps `φ '' closedSimplex T σ` onto
`φ' '' closedSimplex T σ`. -/
theorem baryTransferMap_image_closedSimplex {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {σ : Finset V} (hσ : σ ∈ T) :
    baryTransferMap hsurf hφ φ' '' (φ '' closedSimplex T σ) = φ' '' closedSimplex T σ := by
  rw [← baryEmbedding_image_closedSimplex_eq hsurf hφ.isGeodesicEmbedding hσ,
    ← baryEmbedding_image_closedSimplex_eq hsurf hφ' hσ, Set.image_image]
  congr 1; ext x; exact baryTransferMap_baryEmbedding hsurf hφ φ' x

/-- For any family `ℱ` of faces of `T`, `baryTransferMap` maps
`φ '' (⋃ σ ∈ ℱ, closedSimplex T σ)` onto `φ' '' (⋃ σ ∈ ℱ, closedSimplex T σ)`. -/
theorem baryTransferMap_image_biUnion_closedSimplex {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    (ℱ : Set (Finset V)) (hℱ : ∀ σ ∈ ℱ, σ ∈ T) :
    baryTransferMap hsurf hφ φ' '' (φ '' (⋃ σ ∈ ℱ, closedSimplex T σ)) =
      φ' '' (⋃ σ ∈ ℱ, closedSimplex T σ) := by
  simp only [Set.image_iUnion₂]
  exact Set.iUnion₂_congr fun σ hσ ↦ baryTransferMap_image_closedSimplex hsurf hφ hφ' (hℱ σ hσ)

/-- For any sub-precomplex `T₀ ≤ T.toPreAbstractSimplicialComplex`, `baryTransferMap` maps
`φ '' subcomplexPolyhedron T T₀` onto `φ' '' subcomplexPolyhedron T T₀`. -/
theorem baryTransferMap_image_subcomplexPolyhedron {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {T₀ : PreAbstractSimplicialComplex V} (hT₀ : T₀ ≤ T.toPreAbstractSimplicialComplex) :
    baryTransferMap hsurf hφ φ' '' (φ '' subcomplexPolyhedron T T₀) =
      φ' '' subcomplexPolyhedron T T₀ := by
  rw [subcomplexPolyhedron_eq_biUnion_closedSimplex]
  exact baryTransferMap_image_biUnion_closedSimplex hsurf hφ hφ' _ fun _ hσ ↦ hT₀ hσ

/-- On any closed triangle `convexHull ℝ {φ i, φ j, φ k}` of `T`, `baryTransferMap` agrees with
the affine map whose linear part is `triangleLinearEquiv`. -/
theorem baryTransferMap_eqOn_triangle {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {i j k : V} (htri : IsTriangle T i j k) :
    Set.EqOn (baryTransferMap hsurf hφ φ')
      (fun z ↦
        triangleLinearEquiv (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))
          (φ' (T.vertex i)) (φ' (T.vertex j)) (φ' (T.vertex k))
          (hφ.isGeodesicEmbedding.triangleDet_ne_zero htri)
          (hφ'.triangleDet_ne_zero htri) z +
        (φ' (T.vertex i) -
          triangleLinearEquiv (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))
            (φ' (T.vertex i)) (φ' (T.vertex j)) (φ' (T.vertex k))
            (hφ.isGeodesicEmbedding.triangleDet_ne_zero htri)
            (hφ'.triangleDet_ne_zero htri) (φ (T.vertex i))))
      (convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set ℂ)) := by
  set a₁ := φ (T.vertex i); set b₁ := φ (T.vertex j); set c₁ := φ (T.vertex k)
  set a₂ := φ' (T.vertex i); set b₂ := φ' (T.vertex j); set c₂ := φ' (T.vertex k)
  have hdet₁ := hφ.isGeodesicEmbedding.triangleDet_ne_zero htri
  have hdet₂ := hφ'.triangleDet_ne_zero htri
  set A₁ := triangleCoordinates a₁ b₁ c₁ hdet₁
  set A₂ := triangleCoordinates a₂ b₂ c₂ hdet₂
  set E := triangleLinearEquiv a₁ b₁ c₁ a₂ b₂ c₂ hdet₁ hdet₂
  intro z hz
  rw [← affineMap_image_standardTriangle a₁ b₁ c₁ hdet₁] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨ha, hb, hab⟩ := mem_standardTriangle.mp hw
  have hz₁ : A₁ w + a₁ = baryEmbedding T φ (triBaryPoint htri ha hb hab) := by
    simpa [affineMap_apply] using (baryEmbedding_triBaryPoint φ htri hdet₁ ha hb hab).symm
  have hz₂ : A₂ w + a₂ = baryEmbedding T φ' (triBaryPoint htri ha hb hab) := by
    simpa [affineMap_apply] using (baryEmbedding_triBaryPoint φ' htri hdet₂ ha hb hab).symm
  dsimp only
  rw [affineMap_apply, ContinuousLinearEquiv.coe_coe, hz₁, baryTransferMap_baryEmbedding, ← hz₂,
    ← hz₁]
  have hEA : E (A₁ w) = A₂ w := by
    dsimp [E, A₁, A₂]
    rw [triangleLinearEquiv_def, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [ContinuousLinearEquiv.map_add, hEA]
  abel

/-- On any open triangle `interior (convexHull ℝ {φ i, φ j, φ k})` of `T`, `baryTransferMap`
agrees with the affine map whose linear part is `triangleLinearEquiv`. -/
theorem baryTransferMap_affine_on_triangle {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {i j k : V} (htri : IsTriangle T i j k) :
    Set.EqOn (baryTransferMap hsurf hφ φ')
      (fun z ↦
        triangleLinearEquiv (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))
          (φ' (T.vertex i)) (φ' (T.vertex j)) (φ' (T.vertex k))
          (hφ.isGeodesicEmbedding.triangleDet_ne_zero htri)
          (hφ'.triangleDet_ne_zero htri) z +
        (φ' (T.vertex i) -
          triangleLinearEquiv (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))
            (φ' (T.vertex i)) (φ' (T.vertex j)) (φ' (T.vertex k))
            (hφ.isGeodesicEmbedding.triangleDet_ne_zero htri)
            (hφ'.triangleDet_ne_zero htri) (φ (T.vertex i))))
      (interior (convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set ℂ))) :=
  (baryTransferMap_eqOn_triangle hsurf hφ hφ' htri).mono interior_subset

private lemma norm_sub_le_of_segment_subset_finite_closed_lipschitz {α : Type*}
    {f : ℂ → ℂ} (hf_cont : Continuous f) {ℱ : Finset α} {C : α → Set ℂ}
    (hC_closed : ∀ τ ∈ ℱ, IsClosed (C τ)) {L : ℝ≥0}
    (hC_lip : ∀ τ ∈ ℱ, LipschitzOnWith L f (C τ))
    {x y : ℂ} (hseg : segment ℝ x y ⊆ ⋃ τ ∈ ℱ, C τ) :
    ‖f y - f x‖ ≤ (L : ℝ) * ‖y - x‖ := by
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ segment ℝ x y := fun t ht ↦
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
  let T_set : Set ℝ :=
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ‖f (γ t) - f x‖ ≤ (L : ℝ) * t * ‖y - x‖}
  have hT_ne : T_set.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simp [γ]⟩⟩
  have hT_closed : IsClosed T_set :=
    isClosed_Icc.inter (isClosed_le ((hf_cont.comp hγ_cont).sub continuous_const).norm
      ((continuous_const.mul continuous_id).mul continuous_const))
  have hT_bdd : BddAbove T_set := ⟨1, fun _ ht ↦ ht.1.2⟩
  set s : ℝ := sSup T_set
  have hs_mem : s ∈ T_set := hT_closed.csSup_mem hT_ne hT_bdd
  have hs_eq1 : s = 1 := by
    by_contra hne
    have hs_lt1 : s < 1 := lt_of_le_of_ne hs_mem.1.2 hne
    classical
    let ℱ₁ : Finset α := ℱ.filter fun τ ↦ γ s ∉ C τ
    have hU_closed : IsClosed (⋃ τ ∈ ℱ₁, C τ) :=
      isClosed_biUnion_finset fun τ hτ ↦ hC_closed τ (Finset.mem_filter.mp hτ).1
    have hsU : γ s ∈ (⋃ τ ∈ ℱ₁, C τ)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact fun τ hτ ↦ (Finset.mem_filter.mp hτ).2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.continuousAt.preimage_mem_nhds (hU_closed.isOpen_compl.mem_nhds hsU))
    let s' : ℝ := min 1 (s + δ / 2)
    have hs_lt_s' : s < s' := lt_min hs_lt1 (by linarith)
    have hs'_Icc : s' ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_mem.1.1.trans hs_lt_s'.le, min_le_left _ _⟩
    have hs'_ball : s' ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_lt_s')]
      linarith [min_le_right (1 : ℝ) (s + δ / 2)]
    have hγs'_not : γ s' ∉ ⋃ τ ∈ ℱ₁, C τ := hδ hs'_ball
    have hγs'_cov : γ s' ∈ ⋃ τ ∈ ℱ, C τ := hseg (hγ_mem s' hs'_Icc)
    simp only [Set.mem_iUnion, exists_prop] at hγs'_cov
    obtain ⟨τ, hτℱ, hγs'_τ⟩ := hγs'_cov
    have hγs_τ : γ s ∈ C τ := by
      by_contra hnot
      exact hγs'_not (Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτℱ, hnot⟩, hγs'_τ⟩)
    have hstep : ‖f (γ s') - f (γ s)‖ ≤ (L : ℝ) * (s' - s) * ‖y - x‖ := by
      have hlip := (hC_lip τ hτℱ).dist_le_mul (γ s') hγs'_τ (γ s) hγs_τ
      rw [dist_eq_norm, dist_eq_norm] at hlip
      have hγ_diff : γ s' - γ s = (s' - s) • (y - x) := by
        apply Complex.ext <;> simp [γ] <;> ring
      rw [hγ_diff, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hs_lt_s').le] at hlip
      nlinarith
    have hs'_mem : s' ∈ T_set := ⟨hs'_Icc, by
      calc ‖f (γ s') - f x‖
          = ‖(f (γ s') - f (γ s)) + (f (γ s) - f x)‖ := by congr 1; abel
        _ ≤ ‖f (γ s') - f (γ s)‖ + ‖f (γ s) - f x‖ := norm_add_le _ _
        _ ≤ (L : ℝ) * (s' - s) * ‖y - x‖ + (L : ℝ) * s * ‖y - x‖ := add_le_add hstep hs_mem.2
        _ = (L : ℝ) * s' * ‖y - x‖ := by ring⟩
    exact hs_lt_s'.not_ge (le_csSup hT_bdd hs'_mem)
  have h1 := hs_mem.2; rw [hs_eq1, mul_one] at h1; simpa [γ] using h1

/-- `baryTransferMap` is locally Lipschitz on `ℂ` whenever `φ'` is a geodesic embedding. -/
theorem baryTransferMap_locallyLipschitz {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ') :
    LocallyLipschitzOn Set.univ (baryTransferMap hsurf hφ φ') := by
  classical
  let e : T.Realization ≃ₜ ℂ := (baryEmbedding_isGeodesicHomeomorphism hsurf hφ).toHomeomorph
  intro z₀ _
  let B : Set ℂ := Metric.closedBall z₀ 1
  obtain ⟨S, hS⟩ := exists_finset_support_subset_of_isCompact
    ((isCompact_closedBall z₀ 1).image e.symm.continuous)
  have hlink_fin : ∀ v : V, (T.vertexLink v).IsFinite := fun v ↦
    (hsurf.2 v).elim (fun h ↦ (isLinkCycle_iff.mp h).1) (fun h ↦ (isLinkPath_iff.mp h).1)
  let S' : Finset V := S ∪ S.biUnion fun v ↦ (hlink_fin v).toFinset
  let ℱ : Finset (Finset V) := S'.powerset.filter fun τ ↦ τ ∈ T ∧ τ.card = 3
  have hcover : B ⊆ ⋃ τ ∈ ℱ, baryEmbedding T φ '' closedSimplex T τ := by
    intro z hz
    let x := e.symm z
    have hx_supp : x.1.support ⊆ S := hS x (Set.mem_image_of_mem e.symm hz)
    obtain ⟨τ, hτT, hxτ, hτ3⟩ := hsurf.1.exists_coface (support_mem T x)
    obtain ⟨v₀, hv₀⟩ : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
      have hsum := Realization.sum_eq_one T x; rw [h0] at hsum; simp at hsum
    have hτS' : τ ⊆ S' := fun w hw ↦ by
      rcases eq_or_ne w v₀ with rfl | hwv
      · exact Finset.mem_union_left _ (hx_supp hv₀)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v₀, hx_supp hv₀,
          (hlink_fin v₀).mem_toFinset.mpr ?_⟩)
        rw [T.mem_vertices_vertexLink_iff, AbstractSimplicialComplex.oneSkeleton_adj]
        exact ⟨hwv.symm, (T.isRelLowerSet_faces hτT).2
          (Finset.insert_subset_iff.mpr ⟨hxτ hv₀, Finset.singleton_subset_iff.mpr hw⟩)
          (Finset.insert_nonempty _ _)⟩
    exact Set.mem_iUnion₂.mpr
      ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hτS', hτT, hτ3⟩, x, hxτ,
        e.apply_symm_apply z⟩
  have htri_data : ∀ τ ∈ ℱ,
      IsClosed (baryEmbedding T φ '' closedSimplex T τ) ∧
        ∃ Kτ : ℝ≥0, LipschitzOnWith Kτ (baryTransferMap hsurf hφ φ')
          (baryEmbedding T φ '' closedSimplex T τ) := by
    intro τ hτ
    obtain ⟨hτT, hτ3⟩ := (Finset.mem_filter.mp hτ).2
    obtain ⟨i, j, k, hij, hik, hjk, hijk_eq⟩ := Finset.card_eq_three.mp hτ3
    have htri : IsTriangle T i j k := ⟨hij, hjk, hik.symm, τ, hτT, by simp [hijk_eq]⟩
    have himg : baryEmbedding T φ '' closedSimplex T τ =
        convexHull ℝ ({φ (T.vertex i), φ (T.vertex j), φ (T.vertex k)} : Set ℂ) := by
      rw [baryEmbedding_image_closedSimplex_eq hsurf hφ.isGeodesicEmbedding hτT,
        hφ.isGeodesicEmbedding.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri
          hτT (by simp [hijk_eq])]
    set A := triangleLinearEquiv (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k))
      (φ' (T.vertex i)) (φ' (T.vertex j)) (φ' (T.vertex k))
      (hφ.isGeodesicEmbedding.triangleDet_ne_zero htri) (hφ'.triangleDet_ne_zero htri)
    have heqOn := himg ▸ baryTransferMap_eqOn_triangle hsurf hφ hφ' htri
    refine ⟨((isCompact_closedSimplex hτT).image (continuous_baryEmbedding T φ)).isClosed,
      ‖(A : ℂ →L[ℝ] ℂ)‖₊, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, heqOn hx, heqOn hy, add_sub_add_right_eq_sub, ← map_sub,
      coe_nnNorm]
    exact (A : ℂ →L[ℝ] ℂ).le_opNorm (x - y)
  choose Kτ hC_lip using fun (τ : Finset V) (hτ : τ ∈ ℱ) ↦ (htri_data τ hτ).2
  let L : ℝ≥0 := ℱ.sup fun τ ↦ if h : τ ∈ ℱ then Kτ τ h else 0
  refine ⟨L, B, by rw [nhdsWithin_univ]; exact Metric.closedBall_mem_nhds z₀ one_pos,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine norm_sub_le_of_segment_subset_finite_closed_lipschitz
    (continuous_baryTransferMap hsurf hφ φ') (fun τ hτ ↦ (htri_data τ hτ).1) (fun τ hτ ↦ ?_)
    (((convex_closedBall z₀ 1).segment_subset hy hx).trans hcover)
  refine (hC_lip τ hτ).weaken ?_
  calc Kτ τ hτ = (if h : τ ∈ ℱ then Kτ τ h else 0) := by simp [hτ]
    _ ≤ L := Finset.le_sup (f := fun σ ↦ if h : σ ∈ ℱ then Kτ σ h else 0) hτ

/-- Under a planar geodesic homeomorphism `φ` of a locally finite triangulated surface `T`, the
complement in `ℂ` of the union of all open triangles `φ '' openSimplex T τ` (`τ.card = 3`) has
2D Lebesgue measure zero. -/
theorem volume_sdiff_openTriangles_eq_zero {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) :
    volume (Set.univ \ ⋃ τ : {τ : Finset V // τ ∈ T ∧ τ.card = 3}, φ '' openSimplex T τ.1) = 0 := by
  classical
  let : Countable V := hφ.countable_vertices
  let ι_edge := {σ : Finset V // σ ∈ T ∧ (σ.card = 1 ∨ σ.card = 2)}
  have hsub : Set.univ \ ⋃ τ : {τ : Finset V // τ ∈ T ∧ τ.card = 3}, φ '' openSimplex T τ.1 ⊆
      ⋃ σ : ι_edge, φ '' closedSimplex T σ.1 := by
    intro z hz; obtain ⟨x, rfl⟩ := hφ.surjective z
    have hσT : x.1.support ∈ T := support_mem T x
    have hle : x.1.support.card ≤ 3 := hsurf.1.card_le hσT
    have hpos : 0 < x.1.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr
      fun h0 ↦ by have hsum := Realization.sum_eq_one T x; rw [h0] at hsum; simp at hsum)
    by_cases h3 : x.1.support.card = 3
    · exact False.elim (hz.2 (Set.mem_iUnion.mpr ⟨⟨x.1.support, hσT, h3⟩, x, rfl, rfl⟩))
    · exact Set.mem_iUnion.mpr ⟨⟨x.1.support, hσT, by omega⟩, x, Set.Subset.rfl, rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun σ ↦ ?_)
  rcases σ.2.2 with h1 | h2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    rw [(closedSimplex_singleton_eq (T := T) hi).1, Set.image_singleton]
    exact MeasureTheory.measure_singleton _
  · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
    exact hφ.isGeodesicEmbedding.volume_image_edge_eq_zero hij σ.2.1 (by simp [hij_eq])

private lemma isPreconnected_compl_closedBall_complex (r : ℝ) (hr : 0 ≤ r) :
    IsPreconnected ((Metric.closedBall (0 : ℂ) r)ᶜ : Set ℂ) := by
  let g : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have heq : (Metric.closedBall (0 : ℂ) r)ᶜ = g '' (Set.Ioi r ×ˢ Set.univ) := by
    ext z
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
      Set.mem_image, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true, Prod.exists]
    refine ⟨fun hz ↦ ⟨‖z‖, Complex.arg z, hz, Complex.norm_mul_exp_arg_mul_I z⟩, ?_⟩
    rintro ⟨ρ, θ, hρ, rfl⟩; dsimp [g]
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.trans hρ.le),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [heq]; exact ((convex_Ioi r).prod convex_univ).isPreconnected.image g hg_cont.continuousOn

private lemma filledHull_closedBall_complex {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.filledHull (Metric.closedBall (0 : ℂ) r) = Metric.closedBall (0 : ℂ) r := by
  refine TauCeti.filledHull_eq_self (isPreconnected_compl_closedBall_complex r hr) fun hbdd ↦ ?_
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd; set M : ℝ := max r (max R 0) + 1
  have hM_le := hR (M : ℂ) (by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), not_le]; linarith [le_max_left r (max R 0)])
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hM_le
  linarith [le_max_right r (max R 0), le_max_left R 0]

private lemma subset_closedBall_or_compl_ball_of_disjoint_openAnnulusZero {S : Set ℂ} {r' : ℝ}
    (hr' : 0 < r') (hS : IsPreconnected S)
    (hdisj : Disjoint S (Complex.openAnnulusZero r' (2 * r'))) :
    S ⊆ Metric.closedBall 0 r' ∨ S ⊆ (Metric.ball 0 (2 * r'))ᶜ := by
  let U₁ : Set ℂ := Metric.ball 0 ((3 / 2 : ℝ) * r')
  let U₂ : Set ℂ := (Metric.closedBall (0 : ℂ) ((3 / 2 : ℝ) * r'))ᶜ
  have hU_disj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦
    h2 (Metric.ball_subset_closedBall h1)
  have hS_sides : S ⊆ Metric.closedBall 0 r' ∪ (Metric.ball 0 (2 * r'))ᶜ := fun z hz ↦ by
    have hnot : z ∉ Complex.openAnnulusZero r' (2 * r') := Set.disjoint_left.mp hdisj hz
    simp only [Complex.mem_openAnnulusZero_iff, not_and_or, not_lt] at hnot
    simpa [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] using hnot
  have hS_union : S ⊆ U₁ ∪ U₂ := hS_sides.trans (Set.union_subset_union
    (Metric.closedBall_subset_ball (by linarith))
    fun z hz hcl ↦ hz (Metric.closedBall_subset_ball (by linarith) hcl))
  rcases hS.subset_or_subset Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
      hU_disj hS_union with h1 | h2
  · exact Or.inl fun z hz ↦ (hS_sides hz).elim id fun hc ↦
      False.elim (hc (Metric.ball_subset_ball (by linarith) (h1 hz)))
  · exact Or.inr fun z hz ↦ (hS_sides hz).elim
      (fun hcl ↦ False.elim (h2 hz (Metric.closedBall_subset_closedBall (by linarith) hcl))) id

/-- **Quasiconformal Annulus Modulus Distortion and Containment Theorem**:
Given `ε > 0`, `K := max 1 (4 / Real.sin ε ^ 8)`, and `C' := Real.exp (200 * Real.pi * K)`,
let `T` be a locally finite triangulated surface with an `ε`-uniformly nondegenerate geodesic
homeomorphism `φ : T.Realization → ℂ` and an `ε`-uniformly nondegenerate geodesic embedding
`φ' : T.Realization → ℂ` normalized by `φ (T.vertex a) = 0` and `φ' (T.vertex a) = 0`.
Then for every `r > 0`, writing `f := baryTransferMap hsurf hφ φ'` and
`A' := f '' Complex.openAnnulusZero r (C' * r)`:
1. `Complex.AnnulusSeparatesZeroInf A'`,
2. `100 ≤ Complex.annulusModulus A'`, and
3. there exists `r' > 0` such that `Complex.openAnnulusZero r' (2 * r') ⊆ A'`,
   `f '' Metric.ball 0 r ⊆ Metric.ball 0 r'`, and
   `Metric.ball 0 (2 * r') ⊆ f '' Metric.ball 0 (C' * r)`. -/
theorem exists_qc_annulus_containment {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε)
    {a : V} (ha : φ (T.vertex a) = 0) (ha' : φ' (T.vertex a) = 0)
    {r : ℝ} (hr : 0 < r) :
    let K : ℝ := max 1 (4 / Real.sin ε ^ 8)
    let C' : ℝ := Real.exp (200 * Real.pi * K)
    let f : ℂ → ℂ := baryTransferMap hsurf hφ φ'
    let A' : Set ℂ := f '' Complex.openAnnulusZero r (C' * r)
    Complex.AnnulusSeparatesZeroInf A' ∧
      (100 : ℝ) ≤ Complex.annulusModulus A' ∧
      ∃ r' : ℝ, 0 < r' ∧
        Complex.openAnnulusZero r' (2 * r') ⊆ A' ∧
        f '' Metric.ball 0 r ⊆ Metric.ball 0 r' ∧
        Metric.ball 0 (2 * r') ⊆ f '' Metric.ball 0 (C' * r) := by
  classical
  dsimp only
  set K : ℝ := max 1 (4 / Real.sin ε ^ 8)
  set C' : ℝ := Real.exp (200 * Real.pi * K)
  set f : ℂ → ℂ := baryTransferMap hsurf hφ φ'
  set A' : Set ℂ := f '' Complex.openAnnulusZero r (C' * r)
  have hK : 1 ≤ K := le_max_left 1 _; have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hC'_gt1 : 1 < C' := Real.one_lt_exp_iff.mpr (by positivity)
  have hrr' : r < C' * r := lt_mul_of_one_lt_left hr hC'_gt1
  have hrC'_pos : 0 < C' * r := hr.trans hrr'
  have hf_lip : LocallyLipschitzOn Set.univ f := baryTransferMap_locallyLipschitz hsurf hφ hφ'
  have hf_inj : Function.Injective f := baryTransferMap_injective hsurf hφ hφ'
  have hf0 : f 0 = 0 := by
    calc f 0 = f (φ (T.vertex a)) := by rw [ha]
      _ = φ' (T.vertex a) := baryTransferMap_vertex hsurf hφ φ' a
      _ = 0 := ha'
  have hA'_sep : Complex.AnnulusSeparatesZeroInf A' :=
    Complex.annulusSeparatesZeroInf_image_openAnnulusZero_of_continuousOn_injOn hr hrr'
      isOpen_univ (Set.subset_univ _) hf_lip.continuousOn hf_inj.injOn hf0
  let ι := {τ : Finset V // τ ∈ T ∧ τ.card = 3}
  let : Countable V := hφ.countable_vertices; let : Countable ι := inferInstance
  have hex_tri : ∀ τ : ι, ∃ v : V × V × V,
      IsTriangle T v.1 v.2.1 v.2.2 ∧ (τ.1 : Set V) = {v.1, v.2.1, v.2.2} := fun τ ↦ by
    obtain ⟨i, j, k, hij, hik, hjk, hijk_eq⟩ := Finset.card_eq_three.mp τ.2.2
    have hτ_eq : (τ.1 : Set V) = {i, j, k} := by simp [hijk_eq]
    exact ⟨(i, j, k), ⟨hij, hjk, hik.symm, τ.1, τ.2.1, hτ_eq⟩, hτ_eq⟩
  choose triVerts htri_spec using hex_tri
  let T_open : ι → Set ℂ := fun τ ↦ φ '' openSimplex T τ.1
  have hT_open : ∀ τ : ι, IsOpen (T_open τ) := fun τ ↦ by
    obtain ⟨htri, hτ_eq⟩ := htri_spec τ
    change IsOpen (φ '' openSimplex T τ.1)
    rw [hφ.isGeodesicEmbedding.image_openSimplex_eq_interior_convexHull
      Complex.finrank_real_complex htri τ.2.1 hτ_eq]
    exact isOpen_interior
  have hT_disj : Pairwise (Disjoint on T_open) := fun τ₁ τ₂ hne ↦
    Set.disjoint_image_of_injective hφ.isGeodesicEmbedding.injective
      (disjoint_openSimplex_of_ne T (Subtype.coe_ne_coe.mpr hne))
  have hT_null : volume (Complex.openAnnulusZero r (C' * r) \ ⋃ τ : ι, T_open τ) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ _))
      (volume_sdiff_openTriangles_eq_zero hsurf hφ)
  let A_lin : ι → (ℂ ≃L[ℝ] ℂ) := fun τ ↦
    let v := triVerts τ
    triangleLinearEquiv (φ (T.vertex v.1)) (φ (T.vertex v.2.1)) (φ (T.vertex v.2.2))
      (φ' (T.vertex v.1)) (φ' (T.vertex v.2.1)) (φ' (T.vertex v.2.2))
      (hφ.isGeodesicEmbedding.triangleDet_ne_zero (htri_spec τ).1)
      (hφ'.triangleDet_ne_zero (htri_spec τ).1)
  let b_aff : ι → ℂ := fun τ ↦
    φ' (T.vertex (triVerts τ).1) - A_lin τ (φ (T.vertex (triVerts τ).1))
  have hf_aff : ∀ τ : ι, Set.EqOn f (fun z ↦ A_lin τ z + b_aff τ) (T_open τ) := fun τ ↦ by
    obtain ⟨htri, hτ_eq⟩ := htri_spec τ
    change Set.EqOn f (fun z ↦ A_lin τ z + b_aff τ) (φ '' openSimplex T τ.1)
    rw [hφ.isGeodesicEmbedding.image_openSimplex_eq_interior_convexHull
      Complex.finrank_real_complex htri τ.2.1 hτ_eq]
    exact baryTransferMap_affine_on_triangle hsurf hφ hφ' htri
  have hA_max : ∀ τ : ι, (A_lin τ).maxDilatation ≤ K := fun τ ↦
    (maxDilatation_triangleLinearEquiv_of_uniformlyNondegenerate
      hφ.isGeodesicEmbedding hφ' hnd hnd' (htri_spec τ).1).trans (le_max_right 1 _)
  have hmod_ge : (100 : ℝ) ≤ Complex.annulusModulus A' := by
    have hdiv := Complex.div_annulusModulus_le_image_of_piecewiseAffine_maxDilatation
      hr hrr' hK isOpen_univ (Set.subset_univ _) hf_lip hf_inj.injOn hf0
      hT_open hT_disj hT_null hf_aff hA_max
    have hcalc : (1 / K) * Complex.annulusModulus (Complex.openAnnulusZero r (C' * r)) = 100 := by
      rw [Complex.annulusModulus_openAnnulusZero hr hrr', mul_div_cancel_right₀ C' hr.ne',
        Real.log_exp]
      field_simp [Real.pi_pos.ne', hK_pos.ne']; norm_num
    exact hcalc ▸ hdiv
  obtain ⟨r', hr'_pos, hr'_sub⟩ :=
    Complex.exists_openAnnulusZero_subset_of_annulusModulus hA'_sep hmod_ge
  have hf_ball_sub : f '' Metric.ball 0 r ⊆ Metric.ball 0 r' := by
    have hdisj_ann : Disjoint (f '' Metric.ball 0 r) (Complex.openAnnulusZero r' (2 * r')) :=
      Set.disjoint_of_subset_right hr'_sub (Set.disjoint_image_of_injective hf_inj
        (Set.disjoint_left.mpr fun z hzb hza ↦ by
          rw [Metric.mem_ball, dist_zero_right] at hzb
          exact (Complex.mem_openAnnulusZero_iff.mp hza).1.not_ge hzb.le))
    have hconn : IsPreconnected (f '' Metric.ball 0 r) :=
      (convex_ball (0 : ℂ) r).isPreconnected.image f (hf_lip.continuousOn.mono (Set.subset_univ _))
    rcases subset_closedBall_or_compl_ball_of_disjoint_openAnnulusZero hr'_pos hconn hdisj_ann with
        hsub | hsub
    · have hopen : IsOpen (f '' Metric.ball 0 r) :=
        isOpen_image_of_continuousOn_injOn Metric.isOpen_ball
          (hf_lip.continuousOn.mono (Set.subset_univ _)) (hf_inj.injOn.mono (Set.subset_univ _))
      exact (interior_maximal hsub hopen).trans (by rw [interior_closedBall 0 hr'_pos.ne'])
    · exact False.elim (hsub ⟨0, Metric.mem_ball_self hr, hf0⟩ (Metric.mem_ball_self (by linarith)))
  have hball2_sub : Metric.ball 0 (2 * r') ⊆ f '' Metric.ball 0 (C' * r) := by
    obtain ⟨hJ₂, hI₂, -⟩ := Complex.image_ball_and_closedBall_eq_jordanInside_and_filledHull
      hrC'_pos (Set.subset_univ _) hf_lip.continuousOn hf_inj.injOn
    have hJ₂_conn : IsPreconnected (f '' Metric.sphere (0 : ℂ) (C' * r)) := by
      rw [← Complex.image_concentricLoop_Icc hrC'_pos.le, ← Set.image_comp]
      exact isPreconnected_Icc.image _
        (hf_lip.continuousOn.comp (Complex.continuous_concentricLoop _).continuousOn
          fun _ _ ↦ trivial)
    have hJ₂_disj :
        Disjoint (f '' Metric.sphere 0 (C' * r)) (Complex.openAnnulusZero r' (2 * r')) :=
      Set.disjoint_of_subset_right hr'_sub (Set.disjoint_image_of_injective hf_inj
        (Set.disjoint_left.mpr fun z hzs hza ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hzs
          exact (Complex.mem_openAnnulusZero_iff.mp hza).2.ne hzs))
    have hJ₂_out : f '' Metric.sphere 0 (C' * r) ⊆ (Metric.ball (0 : ℂ) (2 * r'))ᶜ := by
      rcases subset_closedBall_or_compl_ball_of_disjoint_openAnnulusZero hr'_pos hJ₂_conn
          hJ₂_disj with hsub | hsub
      · exfalso
        have hfill_sub : TauCeti.filledHull (f '' Metric.sphere 0 (C' * r)) ⊆
            Metric.closedBall (0 : ℂ) r' :=
          (TauCeti.filledHull_mono hsub).trans (filledHull_closedBall_complex hr'_pos.le).le
        let z_mid : ℂ := (((3 / 2 : ℝ) * r' : ℝ) : ℂ)
        have hmid_norm : ‖z_mid‖ = (3 / 2 : ℝ) * r' := by
          dsimp [z_mid]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hmid_ann : z_mid ∈ Complex.openAnnulusZero r' (2 * r') := by
          rw [Complex.mem_openAnnulusZero_iff, hmid_norm]; constructor <;> linarith
        have hmid_in : z_mid ∈ TauCeti.jordanInside (f '' Metric.sphere 0 (C' * r)) := by
          rw [← hI₂]
          exact Set.image_mono (fun z hz ↦ Metric.mem_ball.mpr (by
            simpa [dist_zero_right] using (Complex.mem_openAnnulusZero_iff.mp hz).2))
            (hr'_sub hmid_ann)
        have hmid_le := hfill_sub (TauCeti.jordanInside_subset_filledHull _ hmid_in)
        rw [Metric.mem_closedBall, dist_zero_right, hmid_norm] at hmid_le; linarith
      · exact hsub
    have hdisj_ball : Disjoint (Metric.ball (0 : ℂ) (2 * r')) (f '' Metric.sphere 0 (C' * r)) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ hJ₂_out hz2 hz1
    rcases hJ₂.subset_jordanInside_or_jordanOutside (convex_ball (0 : ℂ) (2 * r')).isPreconnected
        hdisj_ball with hin | hout
    · exact hI₂ ▸ hin
    · exfalso
      have h0_in : (0 : ℂ) ∈ TauCeti.jordanInside (f '' Metric.sphere 0 (C' * r)) := by
        rw [← hI₂]; exact ⟨0, Metric.mem_ball_self hrC'_pos, hf0⟩
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) h0_in
        (hout (Metric.mem_ball_self (by linarith)))
  exact ⟨hA'_sep, hmod_ge, r', hr'_pos, hr'_sub, hf_ball_sub, hball2_sub⟩

/-- Subcomplex form of `exists_qc_annulus_containment`: if `S₁` and `S₂` are unions of closed
simplices of `T` such that `φ '' S₁ ⊆ Metric.ball 0 r` and `Metric.ball 0 (C' * r) ⊆ φ '' S₂`,
then for the radius `r' > 0` produced by `exists_qc_annulus_containment`,
`φ' '' S₁ ⊆ Metric.ball 0 r'` and `Metric.ball 0 (2 * r') ⊆ φ' '' S₂`. -/
theorem exists_qc_annulus_containment_subcomplex {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε)
    {a : V} (ha : φ (T.vertex a) = 0) (ha' : φ' (T.vertex a) = 0)
    {r : ℝ} (hr : 0 < r)
    (ℱ₁ ℱ₂ : Set (Finset V)) (hℱ₁ : ∀ σ ∈ ℱ₁, σ ∈ T) (hℱ₂ : ∀ σ ∈ ℱ₂, σ ∈ T)
    (hS₁ : φ '' (⋃ σ ∈ ℱ₁, closedSimplex T σ) ⊆ Metric.ball 0 r)
    (hS₂ : Metric.ball 0 (Real.exp (200 * Real.pi * max 1 (4 / Real.sin ε ^ 8)) * r) ⊆
      φ '' (⋃ σ ∈ ℱ₂, closedSimplex T σ)) :
    ∃ r' : ℝ, 0 < r' ∧
      φ' '' (⋃ σ ∈ ℱ₁, closedSimplex T σ) ⊆ Metric.ball 0 r' ∧
      Metric.ball 0 (2 * r') ⊆ φ' '' (⋃ σ ∈ ℱ₂, closedSimplex T σ) := by
  obtain ⟨_, _, r', hr'_pos, _, hball1, hball2⟩ :=
    exists_qc_annulus_containment hsurf hφ hφ' hnd hnd' ha ha' hr
  refine ⟨r', hr'_pos, ?_, ?_⟩
  · rw [← baryTransferMap_image_biUnion_closedSimplex hsurf hφ hφ' ℱ₁ hℱ₁]
    exact (Set.image_mono hS₁).trans hball1
  · rw [← baryTransferMap_image_biUnion_closedSimplex hsurf hφ hφ' ℱ₂ hℱ₂]
    exact hball2.trans (Set.image_mono hS₂)

/-- Subcomplex-polyhedron form of `exists_qc_annulus_containment`: for sub-precomplexes
`T₁, T₂ ≤ T.toPreAbstractSimplicialComplex` with `φ '' subcomplexPolyhedron T T₁ ⊆ Metric.ball 0 r`
and `Metric.ball 0 (C' * r) ⊆ φ '' subcomplexPolyhedron T T₂`, there exists `r' > 0` such that
`φ' '' subcomplexPolyhedron T T₁ ⊆ Metric.ball 0 r'` and
`Metric.ball 0 (2 * r') ⊆ φ' '' subcomplexPolyhedron T T₂`. -/
theorem exists_qc_annulus_containment_subcomplexPolyhedron {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε)
    {a : V} (ha : φ (T.vertex a) = 0) (ha' : φ' (T.vertex a) = 0)
    {r : ℝ} (hr : 0 < r)
    {T₁ T₂ : PreAbstractSimplicialComplex V}
    (hT₁ : T₁ ≤ T.toPreAbstractSimplicialComplex)
    (hT₂ : T₂ ≤ T.toPreAbstractSimplicialComplex)
    (hS₁ : φ '' subcomplexPolyhedron T T₁ ⊆ Metric.ball 0 r)
    (hS₂ : Metric.ball 0 (Real.exp (200 * Real.pi * max 1 (4 / Real.sin ε ^ 8)) * r) ⊆
      φ '' subcomplexPolyhedron T T₂) :
    ∃ r' : ℝ, 0 < r' ∧
      φ' '' subcomplexPolyhedron T T₁ ⊆ Metric.ball 0 r' ∧
      Metric.ball 0 (2 * r') ⊆ φ' '' subcomplexPolyhedron T T₂ := by
  rw [subcomplexPolyhedron_eq_biUnion_closedSimplex] at hS₁ ⊢
  rw [subcomplexPolyhedron_eq_biUnion_closedSimplex] at hS₂ ⊢
  exact exists_qc_annulus_containment_subcomplex hsurf hφ hφ' hnd hnd' ha ha' hr
    _ _ (fun _ hσ ↦ hT₁ hσ) (fun _ hσ ↦ hT₂ hσ) hS₁ hS₂

end PiecewiseAffineDistortion

end Papers.arxiv_2208_04304
