module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, "How to decide whether
   two convex octahedra are affinely equivalent using their natural developments only",
   arXiv:2203.05305, https://arxiv.org/abs/2203.05305. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05305.Octahedron
import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex-Body Boundary, Vertex Four-Ray Relation, and Cauchy Rigidity for Convex Octahedra

This module establishes the convex-geometric boundary characterization, the positive four-ray
cone relation at every vertex, congruence extension, and Cauchy's rigidity theorem for convex
octahedra in `ℝ³` from Victor Alexandrov's paper *How to decide whether two convex octahedra
are affinely equivalent using their natural developments only* (`arXiv:2203.05305v1`), proved
entirely under standard Lean axioms.

## Main declarations

* `vertex_four_ray_relation`: positive four-ray linear relation among the four incident edge
  vectors at any vertex of a convex octahedron.
* `octahedronSurface_eq_frontier_convexHull`: identification of the polyhedral surface of a
  convex octahedron with the topological boundary of the convex hull of its six vertices.
* `exists_affineIsometryEquiv_of_forall_dist_eq`: extension of any distance-preserving bijection
  between the vertices of two geometric octahedra to a global affine isometry of `ℝ³`.
* `exists_affineEquiv_of_affineIndependent`: construction of a global affine automorphism mapping
  one nondegenerate tetrahedron in `ℝ³` onto another.
* `cauchy_rigidity_convexOctahedron`: Cauchy's rigidity theorem for convex octahedra — equality
  of all 12 edge lengths forces global congruence via an affine isometry of `ℝ³`.
* `cauchy_rigidity_affinelyEquivalent`: congruence rigidity corollary yielding labeled affine
  equivalence of convex octahedra with matching edge lengths.

## Source correspondence

* `alex_hs80.tex` (Sections 1–2, lines 41–77): convex-body boundary characterization
  (`octahedronSurface_eq_frontier_convexHull`) and Cauchy rigidity for convex octahedra
  (`cauchy_rigidity_convexOctahedron`, `cauchy_rigidity_affinelyEquivalent`).
* `alex_hs80.tex` (Section 4, lines 558–560, 618–620): nondegenerate tetrahedron affine
  equivalence (`exists_affineEquiv_of_affineIndependent`) and application of Cauchy rigidity.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2203_05305

open scoped RealInnerProductSpace

/-! ### 1. Positive four-ray relation at a vertex of a convex octahedron -/

private lemma det3_cramer_four_vec (u₁ u₂ u₃ u₄ : Vec3) :
    det3 u₂ u₃ u₄ • u₁ - det3 u₁ u₃ u₄ • u₂ +
      det3 u₁ u₂ u₄ • u₃ - det3 u₁ u₂ u₃ • u₄ = 0 := by
  ext i
  match i with
  | 0 =>
      simp only [det3_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      ring
  | 1 =>
      simp only [det3_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      ring
  | 2 =>
      simp only [det3_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      ring

private lemma same_strict_sign_trans {a b c : ℝ}
    (hab : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0))
    (hbc : (0 < b ∧ 0 < c) ∨ (b < 0 ∧ c < 0)) :
    (0 < a ∧ 0 < c) ∨ (a < 0 ∧ c < 0) := by
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hbc with ⟨hb', hc⟩ | ⟨hb', hc⟩
  · exact Or.inl ⟨ha, hc⟩
  · linarith
  · linarith
  · exact Or.inr ⟨ha, hc⟩

/-- At any vertex `v` of a convex octahedron `x` with incident face `(v, a, b)`, the four
incident edge vectors `x a - x v`, `x (opp a) - x v`, `x b - x v`, `x (opp b) - x v` satisfy
a strictly positive four-ray balance relation. -/
theorem vertex_four_ray_relation {x : Fin 6 → Vec3} (hx : IsConvexOctahedron x)
    {v a b : Fin 6} (hf : isOctFace v a b) :
    ∃ α₁ α₂ α₃ α₄ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ 0 < α₄ ∧
      α₁ • (x a - x v) + α₃ • (x (opp a) - x v) =
        α₂ • (x b - x v) + α₄ • (x (opp b) - x v) := by
  let u₁ : Vec3 := x a - x v
  let u₂ : Vec3 := x b - x v
  let u₃ : Vec3 := x (opp a) - x v
  let u₄ : Vec3 := x (opp b) - x v
  let d₁ : ℝ := det3 u₂ u₃ u₄
  let d₂ : ℝ := det3 u₁ u₃ u₄
  let d₃ : ℝ := det3 u₁ u₂ u₄
  let d₄ : ℝ := det3 u₁ u₂ u₃
  have hconv := isConvexOctahedron_iff.mp hx
  have h43 : (0 < d₄ ∧ 0 < d₃) ∨ (d₄ < 0 ∧ d₃ < 0) := by
    rcases hconv v a b hf with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  have hf2 : isOctFace v b (opp a) := hf.perm23.opp_third
  have h14 : (0 < d₁ ∧ 0 < d₄) ∨ (d₁ < 0 ∧ d₄ < 0) := by
    have hcyc : det3 u₂ u₃ (x (opp (opp a)) - x v) = d₄ := by
      rw [opp_opp]; exact (det3_cycle u₁ u₂ u₃).symm
    rcases hconv v b (opp a) hf2 with ⟨_, hb, hoa⟩ | ⟨_, hb, hoa⟩
    · exact Or.inl ⟨hb, hcyc ▸ hoa⟩
    · exact Or.inr ⟨hb, hcyc ▸ hoa⟩
  have hf3 : isOctFace v (opp a) (opp b) := hf2.perm23.opp_third
  have h21 : (0 < d₂ ∧ 0 < d₁) ∨ (d₂ < 0 ∧ d₁ < 0) := by
    have hcyc1 : det3 u₃ u₄ (x (opp (opp a)) - x v) = d₂ := by
      rw [opp_opp]; exact (det3_cycle u₁ u₃ u₄).symm
    have hcyc2 : det3 u₃ u₄ (x (opp (opp b)) - x v) = d₁ := by
      rw [opp_opp]; exact (det3_cycle u₂ u₃ u₄).symm
    rcases hconv v (opp a) (opp b) hf3 with ⟨_, hoa, hob⟩ | ⟨_, hoa, hob⟩
    · exact Or.inl ⟨hcyc1 ▸ hoa, hcyc2 ▸ hob⟩
    · exact Or.inr ⟨hcyc1 ▸ hoa, hcyc2 ▸ hob⟩
  have hcram : d₁ • u₁ + d₃ • u₃ = d₂ • u₂ + d₄ • u₄ := by
    have h0 := det3_cramer_four_vec u₁ u₂ u₃ u₄
    have h1 : d₁ • u₁ + d₃ • u₃ - (d₂ • u₂ + d₄ • u₄) = 0 := by
      rw [← h0]; abel
    exact sub_eq_zero.mp h1
  have h13 : (0 < d₁ ∧ 0 < d₃) ∨ (d₁ < 0 ∧ d₃ < 0) := same_strict_sign_trans h14 h43
  rcases h14 with ⟨hd1, hd4⟩ | ⟨hd1, hd4⟩
  · have hd3 : 0 < d₃ := by
      rcases h13 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · linarith
    have hd2 : 0 < d₂ := by
      rcases h21 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith
    exact ⟨d₁, d₂, d₃, d₄, hd1, hd2, hd3, hd4, hcram⟩
  · have hd3 : d₃ < 0 := by
      rcases h13 with ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · exact h
    have hd2 : d₂ < 0 := by
      rcases h21 with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    refine ⟨-d₁, -d₂, -d₃, -d₄, neg_pos.mpr hd1, neg_pos.mpr hd2,
      neg_pos.mpr hd3, neg_pos.mpr hd4, ?_⟩
    simp only [neg_smul]
    rw [← neg_add, ← neg_add, hcram]

/-! ### 2. Convex-body boundary characterization -/

private lemma octahedronSurface_subset_frontier {x : Fin 6 → Vec3}
    (hx : IsConvexOctahedron x) :
    octahedronSurface x ⊆ frontier (convexHull ℝ (Set.range x)) := by
  intro z hz
  rw [octahedronSurface_def, Set.mem_iUnion₂] at hz
  obtain ⟨⟨i, j, k⟩, hf_mem, hz_hull⟩ := hz
  rw [octFaces_def, Finset.mem_filter] at hf_mem
  obtain ⟨_, _, _, hf⟩ := hf_mem
  have hzK : z ∈ convexHull ℝ (Set.range x) :=
    convexHull_mono (by rintro _ (rfl | rfl | rfl) <;> exact Set.mem_range_self _) hz_hull
  rw [frontier, (isCompact_convexHull_range x).isClosed.closure_eq]
  refine ⟨hzK, fun hz_int ↦ ?_⟩
  let L : Vec3 →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ det3 (x j - x i) (x k - x i) w
      map_add' := fun u v ↦ by simp only [det3_def, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        simp only [det3_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hL_face : ({x i, x j, x k} : Set Vec3) ⊆ {w | L w = L (x i)} := by
    rintro w (rfl | rfl | rfl)
    · rfl
    · rw [Set.mem_ofPred_eq, ← sub_eq_zero, ← map_sub]; exact det3_self_mid _ _
    · rw [Set.mem_ofPred_eq, ← sub_eq_zero, ← map_sub]; exact det3_self_right _ _
  have hLz : L z = L (x i) :=
    convexHull_min hL_face ((convex_singleton (L (x i))).linear_preimage L) hz_hull
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
  let v : Vec3 := x i - x (opp i)
  let t : ℝ := ε / (2 * (‖v‖ + 1))
  have ht_pos : 0 < t := div_pos hε_pos (by positivity)
  let w₀ : Vec3 := z + t • v
  have hw₀K : w₀ ∈ convexHull ℝ (Set.range x) := by
    apply hε_ball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hlt1 : ‖v‖ / (2 * (‖v‖ + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [norm_nonneg v]
    calc
      t * ‖v‖ = ε * (‖v‖ / (2 * (‖v‖ + 1))) := by dsimp [t]; ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hlt1 hε_pos
      _ = ε := mul_one ε
  have hLw₀ : L w₀ = L (x i) - t * L (x (opp i) - x i) := by
    simp only [w₀, v, map_add, map_smul, map_sub, smul_eq_mul, hLz]
    ring
  have hx_conv := isConvexOctahedron_iff.mp hx i j k hf
  dsimp only at hx_conv
  have hmem_case : ∀ m : Fin 6, m = i ∨ m = j ∨ m = k ∨
      m = opp i ∨ m = opp j ∨ m = opp k := fun m ↦ by
    have hm : m ∈ ({i, j, k} : Finset (Fin 6)) ∪ {opp i, opp j, opp k} := by
      rw [← (hf.univ_eq_union_opp).1]; exact Finset.mem_univ m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> tauto
  rcases hx_conv with ⟨hi_pos, hj_pos, hk_pos⟩ | ⟨hi_neg, hj_neg, hk_neg⟩
  · have hrange_ge : Set.range x ⊆ {w | L (x i) ≤ L w} := by
      rintro _ ⟨m, rfl⟩
      rw [Set.mem_ofPred_eq]
      rcases hmem_case m with rfl | rfl | rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact (hL_face (by simp)).symm.le
      · exact (hL_face (by simp)).symm.le
      · have : 0 < L (x (opp i)) - L (x i) := by rw [← map_sub]; exact hi_pos
        linarith
      · have : 0 < L (x (opp j)) - L (x i) := by rw [← map_sub]; exact hj_pos
        linarith
      · have : 0 < L (x (opp k)) - L (x i) := by rw [← map_sub]; exact hk_pos
        linarith
    have hKw₀ := convexHull_min hrange_ge ((convex_Ici (L (x i))).linear_preimage L) hw₀K
    have hdi : L (x (opp i) - x i) = det3 (x j - x i) (x k - x i) (x (opp i) - x i) := rfl
    rw [Set.mem_ofPred_eq, hLw₀, hdi] at hKw₀
    nlinarith
  · have hrange_le : Set.range x ⊆ {w | L w ≤ L (x i)} := by
      rintro _ ⟨m, rfl⟩
      rw [Set.mem_ofPred_eq]
      rcases hmem_case m with rfl | rfl | rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact (hL_face (by simp)).le
      · exact (hL_face (by simp)).le
      · have : L (x (opp i)) - L (x i) < 0 := by rw [← map_sub]; exact hi_neg
        linarith
      · have : L (x (opp j)) - L (x i) < 0 := by rw [← map_sub]; exact hj_neg
        linarith
      · have : L (x (opp k)) - L (x i) < 0 := by rw [← map_sub]; exact hk_neg
        linarith
    have hKw₀ := convexHull_min hrange_le ((convex_Iic (L (x i))).linear_preimage L) hw₀K
    have hdi : L (x (opp i) - x i) = det3 (x j - x i) (x k - x i) (x (opp i) - x i) := rfl
    rw [Set.mem_ofPred_eq, hLw₀, hdi] at hKw₀
    nlinarith

private lemma finset_octFace_of_card_ge_three_of_not_opp {S : Finset (Fin 6)}
    (hcard : 3 ≤ S.card) (hno : ∀ m ∈ S, opp m ∉ S) :
    ∃ f ∈ octFaces, S = {f.1, f.2.1, f.2.2} := by
  have hpart : S = (S ∩ {0, 5}) ∪ ((S ∩ {1, 4}) ∪ (S ∩ {2, 3})) := by
    ext m; fin_cases m <;> simp
  have hle_pair : ∀ p : Fin 6, (S ∩ {p, opp p}).card ≤ 1 := by
    intro p
    by_contra hgt
    have hge2 : 2 ≤ (S ∩ {p, opp p}).card := by omega
    have hsub : S ∩ {p, opp p} ⊆ {p, opp p} := Finset.inter_subset_right
    have heq : S ∩ {p, opp p} = {p, opp p} :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair (self_ne_opp p)]; exact hge2)
    have hpS : p ∈ S := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self p {opp p})).1
    have hoppS : opp p ∈ S :=
      (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (opp p)))).1
    exact hno p hpS hoppS
  have hc0 : (S ∩ {0, 5}).card ≤ 1 := by simpa [opp_apply] using hle_pair 0
  have hc1 : (S ∩ {1, 4}).card ≤ 1 := by simpa [opp_apply] using hle_pair 1
  have hc2 : (S ∩ {2, 3}).card ≤ 1 := by simpa [opp_apply] using hle_pair 2
  have hsum : S.card ≤ (S ∩ {0, 5}).card + (S ∩ {1, 4}).card + (S ∩ {2, 3}).card := by
    have h1 := Finset.card_union_le (S ∩ {0, 5}) ((S ∩ {1, 4}) ∪ (S ∩ {2, 3}))
    have h2 := Finset.card_union_le (S ∩ {1, 4}) (S ∩ {2, 3})
    rw [← hpart] at h1
    omega
  have h0eq : (S ∩ {0, 5}).card = 1 := by omega
  have h1eq : (S ∩ {1, 4}).card = 1 := by omega
  have h2eq : (S ∩ {2, 3}).card = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ {0, 5}).card)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ {1, 4}).card)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ {2, 3}).card)
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  have hsub3 : ({a, b, c} : Finset (Fin 6)) ⊆ S := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact ha.1
    · rcases Finset.mem_insert.mp hm' with rfl | hm''
      · exact hb.1
      · rw [Finset.mem_singleton] at hm''; exact hm'' ▸ hc.1
  have hcard3 : ({a, b, c} : Finset (Fin 6)).card = 3 := by
    have hab : a ≠ b := by
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl <;> decide
    have hac : a ≠ c := by
      rcases ha.2 with rfl | rfl <;> rcases hc.2 with rfl | rfl <;> decide
    have hbc : b ≠ c := by
      rcases hb.2 with rfl | rfl <;> rcases hc.2 with rfl | rfl <;> decide
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hS_eq : S = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
  rw [hS_eq]
  rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl <;> rcases hc.2 with rfl | rfl
  · exact ⟨(0, 1, 2), by decide, by decide⟩
  · exact ⟨(0, 1, 3), by decide, by decide⟩
  · exact ⟨(0, 2, 4), by decide, by decide⟩
  · exact ⟨(0, 3, 4), by decide, by decide⟩
  · exact ⟨(1, 2, 5), by decide, by decide⟩
  · exact ⟨(1, 3, 5), by decide, by decide⟩
  · exact ⟨(2, 4, 5), by decide, by decide⟩
  · exact ⟨(3, 4, 5), by decide, by decide⟩

/-- The polyhedral surface of a convex octahedron `x` coincides with the topological frontier
of the convex hull of its six vertices. -/
theorem octahedronSurface_eq_frontier_convexHull {x : Fin 6 → Vec3}
    (hx : IsConvexOctahedron x) :
    octahedronSurface x = frontier (convexHull ℝ (Set.range x)) := by
  classical
  refine Set.Subset.antisymm (octahedronSurface_subset_frontier hx) fun z hz ↦ ?_
  let K : Set Vec3 := convexHull ℝ (Set.range x)
  rw [frontier, (isCompact_convexHull_range x).isClosed.closure_eq] at hz
  obtain ⟨hzK, hz_nint⟩ := hz
  have hKne : K.Nonempty := ⟨x 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
  have hKpoly : Convex.IsPolytope K :=
    ⟨Finset.univ.image x, by simp [K]⟩
  have hKcp : Convex.IsCompactPolyhedron K :=
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hKne, hKpoly⟩
  have hKspan : affineSpan ℝ K = ⊤ :=
    (convex_convexHull_range x).interior_nonempty_iff_affineSpan_eq_top.mp
      hx.interior_convexHull_nonempty
  have hz_niint : z ∉ intrinsicInterior ℝ K := by
    intro hzi
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hzi
    apply hz_nint
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hzi.2] with y hy
    exact hy (hKspan ▸ AffineSubspace.mem_top ℝ Vec3 y)
  let F : Set Vec3 := Convex.minimalFace K z
  have hF_face : Convex.IsFace K F := Convex.isFace_minimalFace hKpoly hzK
  have hF_ne : F.Nonempty := Convex.minimalFace_nonempty K z
  have hFK_ne : F ≠ K := fun hFK ↦
    hz_niint (hFK ▸ Convex.mem_intrinsicInterior_minimalFace hKpoly hzK)
  obtain ⟨H, hH_facet, hFH⟩ := Convex.exists_isFacet_superset hKpoly hF_face hF_ne hFK_ne
  have hzH : z ∈ H := hFH (Convex.mem_minimalFace K z)
  obtain ⟨hH_face, hH_ne, hHK_ne, hH_dim⟩ := (Convex.isFacet_iff).mp hH_facet
  have hK_dim : Convex.affineDim K = 3 := by
    rw [Convex.affineDim_eq_finrank_direction_affineSpan, hKspan,
      AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  have hH_dim2 : Convex.affineDim H = 2 := by omega
  have htfae := ((Convex.IsCompactPolyhedron.isFace_tfae hKcp hH_ne).out 1 3).mp hH_face
  rcases htfae with rfl | ⟨l, c, hl_ne, hK_sub, hH_eq⟩
  · exact (hHK_ne rfl).elim
  have hH_eq' : H = {w ∈ K | l w = c} := by
    rw [hH_eq, ContinuousLinearMap.frontier_supportingHalfspace hl_ne c]
    rfl
  have hK_le : ∀ w ∈ K, l w ≤ c := fun w hw ↦
    ContinuousLinearMap.mem_supportingHalfspace_iff.mp (hK_sub hw)
  let S : Finset (Fin 6) := Finset.univ.filter fun m : Fin 6 ↦ l (x m) = c
  have hH_hull : H = convexHull ℝ (x '' (S : Set (Fin 6))) := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [Convex.IsFace.eq_convexHull_extremePoints hKpoly hH_face]
      refine convexHull_min (fun w ⟨hw_ext, hwH⟩ ↦ ?_) (convex_convexHull ℝ _)
      obtain ⟨m, hm_eq⟩ := extremePoints_convexHull_subset hw_ext
      refine subset_convexHull ℝ _ ⟨m, ?_, hm_eq⟩
      rw [hH_eq'] at hwH
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_eq ▸ hwH.2⟩
    · refine convexHull_min ?_ (hH_face.convex hKpoly.convex)
      rintro _ ⟨m, hmS, rfl⟩
      rw [hH_eq']
      exact ⟨subset_convexHull ℝ _ (Set.mem_range_self m), (Finset.mem_filter.mp hmS).2⟩
  have hS_card : 3 ≤ S.card := by
    by_contra hlt
    have hle2 : S.card ≤ 2 := by omega
    rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
    · rw [hS_emp, Finset.coe_empty, Set.image_empty, convexHull_empty] at hH_hull
      obtain ⟨w, hw⟩ := hH_ne
      rw [hH_hull] at hw
      exact hw
    · have hdim_le : Convex.affineDim H ≤ S.card - 1 := by
        rw [hH_hull, Convex.affineDim_def, ← direction_affineSpan, affineSpan_convexHull,
          direction_affineSpan, ← Finset.coe_image]
        have := finrank_vectorSpan_image_finset_le ℝ x S (n := S.card - 1)
          (Nat.succ_pred_eq_of_pos hS_ne.card_pos).symm
        simpa using this
      omega
  have hS_no_opp : ∀ m ∈ S, opp m ∉ S := by
    intro m hmS hopp_m
    have hnot_sub : ¬ S ⊆ ({m, opp m} : Finset (Fin 6)) := by
      intro hsub
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    obtain ⟨a, haS, ha_not⟩ := Finset.not_subset.mp hnot_sub
    have hma_ne : m ≠ a := fun h ↦ ha_not (Finset.mem_insert.mpr (Or.inl h.symm))
    have hoa_ne : a ≠ opp m := fun h ↦ ha_not (by simp [h])
    have hma_edge : isOctEdge m a := (isOctEdge_iff m a).mpr ⟨hma_ne, hoa_ne⟩
    obtain ⟨b, hf_mab⟩ := hma_edge.exists_face
    have hxm : l (x m) = c := (Finset.mem_filter.mp hmS).2
    have hxom : l (x (opp m)) = c := (Finset.mem_filter.mp hopp_m).2
    have hxa : l (x a) = c := (Finset.mem_filter.mp haS).2
    have hxb_le : l (x b) ≤ c := hK_le _ (subset_convexHull ℝ _ (Set.mem_range_self b))
    have hxob_le : l (x (opp b)) ≤ c :=
      hK_le _ (subset_convexHull ℝ _ (Set.mem_range_self (opp b)))
    have hxoa_le : l (x (opp a)) ≤ c :=
      hK_le _ (subset_convexHull ℝ _ (Set.mem_range_self (opp a)))
    obtain ⟨α₁, α₂, α₃, α₄, _, hα₂, _, hα₄, hrel₁⟩ :=
      vertex_four_ray_relation hx hf_mab.perm12
    have hl1 := congr_arg l hrel₁
    simp only [map_add, map_smul, map_sub, smul_eq_mul, hxm, hxom, hxa] at hl1
    have hxb : l (x b) = c := by nlinarith
    have hxob : l (x (opp b)) = c := by nlinarith
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb⟩
    have hobS : opp b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (opp b), hxob⟩
    obtain ⟨β₁, β₂, β₃, β₄, _, _, hβ₃, _, hrel₂⟩ :=
      vertex_four_ray_relation hx hf_mab
    have hl2 := congr_arg l hrel₂
    simp only [map_add, map_smul, map_sub, smul_eq_mul, hxm, hxa, hxb, hxob] at hl2
    have hxoa : l (x (opp a)) = c := by nlinarith
    have hoaS : opp a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (opp a), hxoa⟩
    have hS_univ : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun k ↦ by
      have hk : k ∈ ({m, a, b} : Finset (Fin 6)) ∪ {opp m, opp a, opp b} := by
        rw [← (hf_mab.univ_eq_union_opp).1]; exact Finset.mem_univ k
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> assumption
    have himg_univ : x '' (S : Set (Fin 6)) = Set.range x := by
      rw [hS_univ, Finset.coe_univ, Set.image_univ]
    exact hHK_ne (by rw [hH_hull, himg_univ])
  obtain ⟨f, hf_mem, hS_eq⟩ := finset_octFace_of_card_ge_three_of_not_opp hS_card hS_no_opp
  rw [octahedronSurface_def, Set.mem_iUnion₂]
  refine ⟨f, hf_mem, ?_⟩
  have himg : x '' (S : Set (Fin 6)) = {x f.1, x f.2.1, x f.2.2} := by
    rw [hS_eq]
    ext w
    simp
  rw [← himg, ← hH_hull]
  exact hzH

/-! ### 3. Congruence extension, affine equivalence of simplices, and Cauchy rigidity -/

private lemma inner_vsub_eq_dist_sq (u v w : Vec3) :
    ⟪u - w, v - w⟫ = (dist u w ^ 2 + dist v w ^ 2 - dist u v ^ 2) / 2 := by
  have h : dist u v ^ 2 = dist u w ^ 2 - 2 * ⟪u - w, v - w⟫ + dist v w ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show u - v = (u - w) - (v - w) by abel,
      norm_sub_sq_real]
  linarith

/-- Any distance-preserving correspondence between the vertices of a geometric octahedron `x`
and another configuration `y` in `ℝ³` extends to a global affine isometry of `ℝ³`. -/
theorem exists_affineIsometryEquiv_of_forall_dist_eq {x y : Fin 6 → Vec3}
    (hx : IsOctahedron x) (hdist : ∀ i j : Fin 6, dist (x i) (x j) = dist (y i) (y j)) :
    ∃ F : Vec3 ≃ᵃⁱ[ℝ] Vec3, ∀ i : Fin 6, F (x i) = y i := by
  let idx : Fin 4 → Fin 6 := ![0, 1, 2, 3]
  let p : Fin 4 → Vec3 := x ∘ idx
  let q : Fin 4 → Vec3 := y ∘ idx
  have hp_eq : p = ![x 0, x 1, x 2, x 3] := by ext i; fin_cases i <;> rfl
  have hp : AffineIndependent ℝ p := by
    rw [hp_eq]
    exact (det3_ne_zero_iff_affineIndependent _ _ _ _).mp (hx.adj_det3_ne_zero (by decide))
  have hp_span : affineSpan ℝ (Set.range p) = ⊤ :=
    hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  let bp : AffineBasis (Fin 4) ℝ Vec3 := ⟨p, hp, hp_span⟩
  let b : Module.Basis {j : Fin 4 // j ≠ 0} ℝ Vec3 := bp.basisOf 0
  let f : Vec3 →ₗ[ℝ] Vec3 := b.constr ℝ fun j ↦ q j.1 - q 0
  have hfb (i j : {k : Fin 4 // k ≠ 0}) : ⟪f (b i), f (b j)⟫ = ⟪b i, b j⟫ := by
    rw [b.constr_basis, b.constr_basis]
    change ⟪q i.1 - q 0, q j.1 - q 0⟫ = ⟪bp.basisOf 0 i, bp.basisOf 0 j⟫
    rw [AffineBasis.basisOf_apply, AffineBasis.basisOf_apply, vsub_eq_sub, vsub_eq_sub,
      inner_vsub_eq_dist_sq, inner_vsub_eq_dist_sq]
    change (dist (y (idx i.1)) (y (idx 0)) ^ 2 + dist (y (idx j.1)) (y (idx 0)) ^ 2 -
        dist (y (idx i.1)) (y (idx j.1)) ^ 2) / 2 =
      (dist (x (idx i.1)) (x (idx 0)) ^ 2 + dist (x (idx j.1)) (x (idx 0)) ^ 2 -
        dist (x (idx i.1)) (x (idx j.1)) ^ 2) / 2
    rw [← hdist (idx i.1) (idx 0), ← hdist (idx j.1) (idx 0), ← hdist (idx i.1) (idx j.1)]
  have hinner_left (u : Vec3) (j : {k : Fin 4 // k ≠ 0}) : ⟪f u, f (b j)⟫ = ⟪u, b j⟫ := by
    rw [real_inner_comm (f (b j)) (f u), real_inner_comm (b j) u]
    have hmap : (innerSL ℝ (f (b j))).toLinearMap.comp f = (innerSL ℝ (b j)).toLinearMap :=
      b.ext fun i ↦ by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.toLinearMap_innerSL_apply,
          innerₛₗ_apply_apply]
        exact hfb j i
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun hmap u
  have hinner (u v : Vec3) : ⟪f u, f v⟫ = ⟪u, v⟫ := by
    have hmap : (innerSL ℝ (f u)).toLinearMap.comp f = (innerSL ℝ u).toLinearMap :=
      b.ext fun j ↦ by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.toLinearMap_innerSL_apply,
          innerₛₗ_apply_apply]
        exact hinner_left u j
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun hmap v
  let f_iso : Vec3 →ₗᵢ[ℝ] Vec3 := f.isometryOfInner hinner
  let f_equiv : Vec3 ≃ₗ[ℝ] Vec3 := LinearMap.linearEquivOfInjective f f_iso.injective rfl
  let f_lin_iso : Vec3 ≃ₗᵢ[ℝ] Vec3 := f_equiv.isometryOfInner hinner
  let F : Vec3 ≃ᵃⁱ[ℝ] Vec3 :=
    ((AffineIsometryEquiv.vaddConst ℝ (p 0)).symm.trans f_lin_iso.toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.vaddConst ℝ (q 0))
  have hF_apply (w : Vec3) : F w = f (w - p 0) + q 0 := rfl
  have hFp (i : Fin 4) : F (p i) = q i := by
    rw [hF_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · have hb_apply : b ⟨i, hi⟩ = p i - p 0 := by
        change bp.basisOf 0 ⟨i, hi⟩ = p i - p 0
        rw [AffineBasis.basisOf_apply, vsub_eq_sub]; rfl
      rw [← hb_apply, b.constr_basis, sub_add_cancel]
  refine ⟨F, fun m ↦ ?_⟩
  let w : Vec3 := F (x m)
  let z : Vec3 := y m
  have hwz_dist (i : Fin 4) : dist w (q i) = dist z (q i) := by
    have h1 : dist w (q i) = dist (F (x m)) (F (p i)) := by rw [hFp i]
    rw [h1, F.dist_map]
    exact hdist m (idx i)
  have horth (j : {k : Fin 4 // k ≠ 0}) : ⟪w - z, f (b j)⟫ = 0 := by
    have hbj : f (b j) = q j.1 - q 0 := b.constr_basis ℝ (fun k ↦ q k.1 - q 0) j
    have hdiff : w - z = (w - q 0) - (z - q 0) := by abel
    rw [hbj, hdiff, inner_sub_left, inner_vsub_eq_dist_sq, inner_vsub_eq_dist_sq,
      hwz_dist j.1, hwz_dist 0, sub_self]
  have horth_all (v : Vec3) : ⟪w - z, f v⟫ = 0 := by
    have hmap : (innerSL ℝ (w - z)).toLinearMap.comp f = 0 := b.ext fun j ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.toLinearMap_innerSL_apply,
        innerₛₗ_apply_apply, LinearMap.zero_apply]
      exact horth j
    have hev := DFunLike.congr_fun hmap v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.toLinearMap_innerSL_apply,
      innerₛₗ_apply_apply, LinearMap.zero_apply] at hev
    exact hev
  have hself : ⟪w - z, w - z⟫ = 0 := by
    have heq := horth_all (f_equiv.symm (w - z))
    have hfv : f (f_equiv.symm (w - z)) = w - z := f_equiv.apply_symm_apply (w - z)
    rwa [hfv] at heq
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Any two nondegenerate tetrahedra (`AffineIndependent ℝ p` and `AffineIndependent ℝ q`) in
`ℝ³` are related by a global invertible affine transformation. -/
theorem exists_affineEquiv_of_affineIndependent {p q : Fin 4 → Vec3}
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) :
    ∃ A : Vec3 ≃ᵃ[ℝ] Vec3, ∀ i : Fin 4, A (p i) = q i := by
  have hp_span : affineSpan ℝ (Set.range p) = ⊤ :=
    hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  have hq_span : affineSpan ℝ (Set.range q) = ⊤ :=
    hq.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  let bp : AffineBasis (Fin 4) ℝ Vec3 := ⟨p, hp, hp_span⟩
  let bq : AffineBasis (Fin 4) ℝ Vec3 := ⟨q, hq, hq_span⟩
  let L : Vec3 ≃ₗ[ℝ] Vec3 := (bp.basisOf 0).equiv (bq.basisOf 0) (Equiv.refl _)
  let A : Vec3 ≃ᵃ[ℝ] Vec3 :=
    ((AffineEquiv.vaddConst ℝ (p 0)).symm.trans L.toAffineEquiv).trans
      (AffineEquiv.vaddConst ℝ (q 0))
  refine ⟨A, fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst hi; simp [A]
  · have hL : L (p i - p 0) = q i - q 0 := by
      have h1 := (bp.basisOf 0).equiv_apply ⟨i, hi⟩ (bq.basisOf 0) (Equiv.refl _)
      simp only [Equiv.refl_apply, AffineBasis.basisOf_apply, vsub_eq_sub] at h1
      exact h1
    change L (p i - p 0) + q 0 = q i
    rw [hL, sub_add_cancel]

private lemma four_ray_norm_sq_expand (α₁ α₂ α₃ α₄ : ℝ) (u₁ u₂ u₃ u₄ : Vec3) :
    ‖(α₁ • u₁ + α₃ • u₃) - (α₂ • u₂ + α₄ • u₄)‖ ^ 2 =
      α₁ ^ 2 * ‖u₁‖ ^ 2 + α₂ ^ 2 * ‖u₂‖ ^ 2 + α₃ ^ 2 * ‖u₃‖ ^ 2 + α₄ ^ 2 * ‖u₄‖ ^ 2 +
        α₁ * α₃ * (2 * ⟪u₁, u₃⟫) + α₂ * α₄ * (2 * ⟪u₂, u₄⟫) -
        α₁ * α₂ * (2 * ⟪u₁, u₂⟫) - α₁ * α₄ * (2 * ⟪u₁, u₄⟫) -
        α₃ * α₂ * (2 * ⟪u₃, u₂⟫) - α₃ * α₄ * (2 * ⟪u₃, u₄⟫) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  rw [real_inner_comm u₂ u₁, real_inner_comm u₃ u₁, real_inner_comm u₄ u₁,
    real_inner_comm u₃ u₂, real_inner_comm u₄ u₂, real_inner_comm u₄ u₃]
  ring

private lemma four_ray_diag_ineq {x y : Fin 6 → Vec3} (hx : IsConvexOctahedron x)
    (hedge : ∀ i j : Fin 6, isOctEdge i j → dist (x i) (x j) = dist (y i) (y j))
    {v a b : Fin 6} (hf : isOctFace v a b) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      c₁ * (dist (y a) (y (opp a)) ^ 2 - dist (x a) (x (opp a)) ^ 2) +
        c₂ * (dist (y b) (y (opp b)) ^ 2 - dist (x b) (x (opp b)) ^ 2) ≤ 0 := by
  obtain ⟨α₁, α₂, α₃, α₄, hα₁, hα₂, hα₃, hα₄, hrel⟩ := vertex_four_ray_relation hx hf
  let u₁ : Vec3 := x a - x v
  let u₂ : Vec3 := x b - x v
  let u₃ : Vec3 := x (opp a) - x v
  let u₄ : Vec3 := x (opp b) - x v
  let w₁ : Vec3 := y a - y v
  let w₂ : Vec3 := y b - y v
  let w₃ : Vec3 := y (opp a) - y v
  let w₄ : Vec3 := y (opp b) - y v
  have hzero : ‖(α₁ • u₁ + α₃ • u₃) - (α₂ • u₂ + α₄ • u₄)‖ ^ 2 = 0 := by
    rw [sub_eq_zero.mpr hrel, norm_zero, sq, mul_zero]
  have hf2 : isOctFace v b (opp a) := hf.perm23.opp_third
  have hf3 : isOctFace v (opp a) (opp b) := hf2.perm23.opp_third
  have hf4 : isOctFace v a (opp b) := hf.opp_third
  have e_av : dist (x a) (x v) = dist (y a) (y v) := hedge a v hf.1.symm
  have e_bv : dist (x b) (x v) = dist (y b) (y v) := hedge b v hf.2.2.symm
  have e_oav : dist (x (opp a)) (x v) = dist (y (opp a)) (y v) := hedge (opp a) v hf2.2.2.symm
  have e_obv : dist (x (opp b)) (x v) = dist (y (opp b)) (y v) := hedge (opp b) v hf4.2.2.symm
  have e_ab : dist (x a) (x b) = dist (y a) (y b) := hedge a b hf.2.1
  have e_aob : dist (x a) (x (opp b)) = dist (y a) (y (opp b)) := hedge a (opp b) hf4.2.1
  have e_oab : dist (x (opp a)) (x b) = dist (y (opp a)) (y b) := hedge (opp a) b hf2.2.1.symm
  have e_oaob : dist (x (opp a)) (x (opp b)) = dist (y (opp a)) (y (opp b)) :=
    hedge (opp a) (opp b) hf3.2.1
  have hn1 : ‖w₁‖ ^ 2 = ‖u₁‖ ^ 2 := by simpa [w₁, u₁, dist_eq_norm] using e_av.symm
  have hn2 : ‖w₂‖ ^ 2 = ‖u₂‖ ^ 2 := by simpa [w₂, u₂, dist_eq_norm] using e_bv.symm
  have hn3 : ‖w₃‖ ^ 2 = ‖u₃‖ ^ 2 := by simpa [w₃, u₃, dist_eq_norm] using e_oav.symm
  have hn4 : ‖w₄‖ ^ 2 = ‖u₄‖ ^ 2 := by simpa [w₄, u₄, dist_eq_norm] using e_obv.symm
  have hi12 : 2 * ⟪w₁, w₂⟫ = 2 * ⟪u₁, u₂⟫ := by
    rw [inner_vsub_eq_dist_sq, inner_vsub_eq_dist_sq, e_av, e_bv, e_ab]
  have hi14 : 2 * ⟪w₁, w₄⟫ = 2 * ⟪u₁, u₄⟫ := by
    rw [inner_vsub_eq_dist_sq, inner_vsub_eq_dist_sq, e_av, e_obv, e_aob]
  have hi32 : 2 * ⟪w₃, w₂⟫ = 2 * ⟪u₃, u₂⟫ := by
    rw [inner_vsub_eq_dist_sq, inner_vsub_eq_dist_sq, e_oav, e_bv, e_oab]
  have hi34 : 2 * ⟪w₃, w₄⟫ = 2 * ⟪u₃, u₄⟫ := by
    rw [inner_vsub_eq_dist_sq, inner_vsub_eq_dist_sq, e_oav, e_obv, e_oaob]
  have hi13 : 2 * ⟪w₁, w₃⟫ - 2 * ⟪u₁, u₃⟫ =
      dist (x a) (x (opp a)) ^ 2 - dist (y a) (y (opp a)) ^ 2 := by
    rw [inner_vsub_eq_dist_sq, inner_vsub_eq_dist_sq, e_av, e_oav]; ring
  have hi24 : 2 * ⟪w₂, w₄⟫ - 2 * ⟪u₂, u₄⟫ =
      dist (x b) (x (opp b)) ^ 2 - dist (y b) (y (opp b)) ^ 2 := by
    rw [inner_vsub_eq_dist_sq, inner_vsub_eq_dist_sq, e_bv, e_obv]; ring
  have hdiff : ‖(α₁ • w₁ + α₃ • w₃) - (α₂ • w₂ + α₄ • w₄)‖ ^ 2 -
      ‖(α₁ • u₁ + α₃ • u₃) - (α₂ • u₂ + α₄ • u₄)‖ ^ 2 =
      α₁ * α₃ * (dist (x a) (x (opp a)) ^ 2 - dist (y a) (y (opp a)) ^ 2) +
        α₂ * α₄ * (dist (x b) (x (opp b)) ^ 2 - dist (y b) (y (opp b)) ^ 2) := by
    rw [four_ray_norm_sq_expand α₁ α₂ α₃ α₄ w₁ w₂ w₃ w₄,
      four_ray_norm_sq_expand α₁ α₂ α₃ α₄ u₁ u₂ u₃ u₄,
      hn1, hn2, hn3, hn4, hi12, hi14, hi32, hi34, ← hi13, ← hi24]
    ring
  have hnonneg : 0 ≤ ‖(α₁ • w₁ + α₃ • w₃) - (α₂ • w₂ + α₄ • w₄)‖ ^ 2 := sq_nonneg _
  rw [hzero, sub_zero] at hdiff
  refine ⟨α₁ * α₃, α₂ * α₄, mul_pos hα₁ hα₃, mul_pos hα₂ hα₄, ?_⟩
  linarith

private lemma opposite_sign_or_zero_of_pair_ineq {x y : Fin 6 → Vec3}
    (hx : IsConvexOctahedron x) (hy : IsConvexOctahedron y)
    (hedge : ∀ i j : Fin 6, isOctEdge i j → dist (x i) (x j) = dist (y i) (y j))
    {v a b : Fin 6} (hf : isOctFace v a b) :
    let da := dist (y a) (y (opp a)) ^ 2 - dist (x a) (x (opp a)) ^ 2
    let db := dist (y b) (y (opp b)) ^ 2 - dist (x b) (x (opp b)) ^ 2
    (0 < da → db < 0) ∧ (da < 0 → 0 < db) ∧ (da = 0 → db = 0) := by
  have hedge' : ∀ i j : Fin 6, isOctEdge i j → dist (y i) (y j) = dist (x i) (x j) :=
    fun i j hij ↦ (hedge i j hij).symm
  obtain ⟨c₁, c₂, hc₁, hc₂, hc_le⟩ := four_ray_diag_ineq hx hedge hf
  obtain ⟨d₁, d₂, hd₁, hd₂, hd_le⟩ := four_ray_diag_ineq hy hedge' hf
  dsimp only
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun hzero ↦ ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- **Cauchy's rigidity theorem for convex octahedra**: if two convex octahedra in `ℝ³` have
equal lengths on all 12 corresponding edges, they are congruent via an affine isometry of `ℝ³`. -/
theorem cauchy_rigidity_convexOctahedron {x y : Fin 6 → Vec3}
    (hx : IsConvexOctahedron x) (hy : IsConvexOctahedron y)
    (hedge : ∀ i j : Fin 6, isOctEdge i j → dist (x i) (x j) = dist (y i) (y j)) :
    ∃ F : Vec3 ≃ᵃⁱ[ℝ] Vec3, ∀ i : Fin 6, F (x i) = y i := by
  let d05 := dist (y 0) (y 5) ^ 2 - dist (x 0) (x 5) ^ 2
  let d14 := dist (y 1) (y 4) ^ 2 - dist (x 1) (x 4) ^ 2
  let d23 := dist (y 2) (y 3) ^ 2 - dist (x 2) (x 3) ^ 2
  have h012 := opposite_sign_or_zero_of_pair_ineq hx hy hedge (by decide : isOctFace 0 1 2)
  have h102 := opposite_sign_or_zero_of_pair_ineq hx hy hedge (by decide : isOctFace 1 0 2)
  have h201 := opposite_sign_or_zero_of_pair_ineq hx hy hedge (by decide : isOctFace 2 0 1)
  change (0 < d14 → d23 < 0) ∧ (d14 < 0 → 0 < d23) ∧ (d14 = 0 → d23 = 0) at h012
  change (0 < d05 → d23 < 0) ∧ (d05 < 0 → 0 < d23) ∧ (d05 = 0 → d23 = 0) at h102
  change (0 < d05 → d14 < 0) ∧ (d05 < 0 → 0 < d14) ∧ (d05 = 0 → d14 = 0) at h201
  have hd05 : d05 = 0 := by
    rcases lt_trichotomy d05 0 with hneg | hzero | hpos
    · have h23_pos : 0 < d23 := h102.2.1 hneg
      have h14_pos : 0 < d14 := h201.2.1 hneg
      have h23_neg : d23 < 0 := h012.1 h14_pos
      linarith
    · exact hzero
    · have h23_neg : d23 < 0 := h102.1 hpos
      have h14_neg : d14 < 0 := h201.1 hpos
      have h23_pos : 0 < d23 := h012.2.1 h14_neg
      linarith
  have hd23 : d23 = 0 := h102.2.2 hd05
  have hd14 : d14 = 0 := h201.2.2 hd05
  have hdiag_sq (i : Fin 6) : dist (x i) (x (opp i)) = dist (y i) (y (opp i)) := by
    have hsq : dist (x i) (x (opp i)) ^ 2 = dist (y i) (y (opp i)) ^ 2 := by
      fin_cases i
      · change dist (x 0) (x 5) ^ 2 = dist (y 0) (y 5) ^ 2; linarith
      · change dist (x 1) (x 4) ^ 2 = dist (y 1) (y 4) ^ 2; linarith
      · change dist (x 2) (x 3) ^ 2 = dist (y 2) (y 3) ^ 2; linarith
      · change dist (x 3) (x 2) ^ 2 = dist (y 3) (y 2) ^ 2
        rw [dist_comm (x 3) (x 2), dist_comm (y 3) (y 2)]; linarith
      · change dist (x 4) (x 1) ^ 2 = dist (y 4) (y 1) ^ 2
        rw [dist_comm (x 4) (x 1), dist_comm (y 4) (y 1)]; linarith
      · change dist (x 5) (x 0) ^ 2 = dist (y 5) (y 0) ^ 2
        rw [dist_comm (x 5) (x 0), dist_comm (y 5) (y 0)]; linarith
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hdist : ∀ i j : Fin 6, dist (x i) (x j) = dist (y i) (y j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases he : isOctEdge i j
      · exact hedge i j he
      · have hj : j = opp i :=
          (isOctDiagonal_iff i j).mp ((isOctDiagonal_iff_ne_and_not_edge i j).mpr ⟨hij, he⟩)
        subst hj
        exact hdiag_sq i
  exact exists_affineIsometryEquiv_of_forall_dist_eq hx.toIsOctahedron hdist

/-- Two convex octahedra in `ℝ³` with matching edge lengths are affinely equivalent. -/
theorem cauchy_rigidity_affinelyEquivalent {x y : Fin 6 → Vec3}
    (hx : IsConvexOctahedron x) (hy : IsConvexOctahedron y)
    (hedge : ∀ i j : Fin 6, isOctEdge i j → dist (x i) (x j) = dist (y i) (y j)) :
    AffinelyEquivalentOctahedra x y := by
  obtain ⟨F, hF⟩ := cauchy_rigidity_convexOctahedron hx hy hedge
  exact affinelyEquivalentOctahedra_iff.mpr ⟨F.toAffineEquiv, hF⟩

end Papers.arxiv_2203_05305
