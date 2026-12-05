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
public import Papers.arxiv_2208_04304.EuclideanPreliminaries
public import Papers.arxiv_2208_04304.StarSeparationCore
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Subcomplex Ball-Covering Estimates for Uniformly Nondegenerate Embeddings

This module formalizes, in Lean with standard axioms, the universal subcomplex ball-containment
estimates for uniformly nondegenerate planar geodesic embeddings `IsGeodesicEmbedding T φ` and
geodesic homeomorphisms `IsGeodesicHomeomorphism T φ` on locally finite triangulated surfaces
`IsLocallyFiniteSurface T`, building on `Papers.«arxiv-2208.04304».StarSeparationCore` and
`Papers.«arxiv-2208.04304».EuclideanPreliminaries`.

## Main declarations

- Explicit subcomplex ball-covering constant (in `namespace Papers.«arxiv-2208.04304»`):
  `subcomplexBallConst`, `subcomplexBallConst_def`, `one_lt_subcomplexBallConst`,
  `subcomplexBallConst_pos`.
- Explicit subcomplex ball-covering and two-sided disk sandwich bounds:
  `subcomplex_ball_subset_of_uniformlyNondegenerate`,
  `subcomplex_ball_subset_of_uniformlyNondegenerate_center`,
  `subcomplex_ball_subset_of_geodesicHomeomorphism`,
  `subcomplex_ball_subset_of_geodesicHomeomorphism_center`,
  `subcomplex_ball_sandwich_of_uniformlyNondegenerate`,
  `subcomplex_ball_sandwich_of_geodesicHomeomorphism`.
- Universal subcomplex ball-containment theorems:
  `exists_subcomplex_ball_const_of_uniformlyNondegenerate`,
  `exists_subcomplex_ball_const_of_geodesicHomeomorphism`.

## Source correspondence

- `Delaunay.tex` (`arXiv:2208.04304v1`), Section 4, lines 284–288:
  subcomplex ball-covering prerequisite for the conformal-modulus boundedness lemma
  `\label{boundedness}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Real

/-! ### 1. Explicit Subcomplex Ball-Covering Constant -/

section SubcomplexBallConstant

/-- Explicit universal subcomplex ball-covering constant `C(ε) > 1` depending only on `ε : ℝ`. -/
noncomputable def subcomplexBallConst (ε : ℝ) : ℝ :=
  let ε₀ := min ε (Real.pi / 3)
  let δ := starSepConst ε₀
  let ρ₀ := δ / (1 + δ)
  1 + 2 / (ρ₀ * Real.sin ε₀)

/-- Definitional unfolding of `subcomplexBallConst`. -/
lemma subcomplexBallConst_def (ε : ℝ) :
    subcomplexBallConst ε =
      (let ε₀ := min ε (Real.pi / 3)
       let δ := starSepConst ε₀
       let ρ₀ := δ / (1 + δ)
       1 + 2 / (ρ₀ * Real.sin ε₀)) := rfl

/-- For every `ε > 0`, the subcomplex ball-covering constant `subcomplexBallConst ε` is strictly
greater than `1`. -/
lemma one_lt_subcomplexBallConst {ε : ℝ} (hε : 0 < ε) : 1 < subcomplexBallConst ε := by
  rw [subcomplexBallConst_def]
  set ε₀ : ℝ := min ε (Real.pi / 3)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by positivity)
  have hsin_ε₀ : 0 < Real.sin ε₀ := Real.sin_pos_of_pos_of_lt_pi hε₀_pos
    (by linarith [min_le_right ε (Real.pi / 3), Real.pi_pos])
  set δ : ℝ := starSepConst ε₀
  have hδ_pos : 0 < δ := starSepConst_pos hε₀_pos
  have hρ₀_pos : 0 < δ / (1 + δ) := by positivity
  linarith [div_pos two_pos (mul_pos hρ₀_pos hsin_ε₀)]

/-- For every `ε > 0`, the subcomplex ball-covering constant `subcomplexBallConst ε` is strictly
positive. -/
lemma subcomplexBallConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < subcomplexBallConst ε :=
  zero_lt_one.trans (one_lt_subcomplexBallConst hε)

end SubcomplexBallConstant

/-! ### 2. Interior Vertex Star Separation and Open-Diamond Edge Neighborhoods -/

section SubcomplexBallProof

private lemma inner_neg_I_mul_eq_triangleDet (a b : ℂ) :
    inner ℝ (-Complex.I * a) b = TauCeti.Green.triangleDet 0 b a := by
  rw [Complex.inner, TauCeti.Green.triangleDet_def]
  simp only [sub_zero, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring

private lemma sin_ge_sin_of_ge_of_le_pi_sub {ε θ : ℝ} (hε : 0 ≤ ε)
    (h1 : ε ≤ θ) (h2 : θ ≤ Real.pi - ε) : Real.sin ε ≤ Real.sin θ := by
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle h1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

private lemma vertex_notMem_interior_image_closedStar_of_ne {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {a j : V} (hlink : (T.vertexLink a).IsLinkCycle) (haj : a ≠ j) :
    φ (T.vertex a) ∉ interior (φ '' closedStar T j) := by
  classical
  intro hint
  obtain ⟨m, hm3, c, hc_inj, -, hadj, -, -⟩ := hφ.exists_ccw_cyclic_enum hlink
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  obtain ⟨r, hr_not⟩ : ∃ r : Fin m, j ≠ c r ∧ j ≠ c (nxt r) := by
    by_cases hj_rng : ∃ r₀ : Fin m, j = c r₀
    · obtain ⟨r₀, rfl⟩ := hj_rng
      refine ⟨nxt r₀, fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hv := congrArg Fin.val (hc_inj heq); simp only [nxt, cycNext_val] at hv
        rcases lt_or_ge (r₀.val + 1) m with h | h
        · rw [Nat.mod_eq_of_lt h] at hv; omega
        · rw [show r₀.val + 1 = m by omega, Nat.mod_self] at hv; omega
      · have hv := congrArg Fin.val (hc_inj heq); simp only [nxt, cycNext_val] at hv
        rw [Nat.mod_add_mod] at hv
        rcases lt_or_ge (r₀.val + 2) m with h | h
        · rw [Nat.mod_eq_of_lt h] at hv; omega
        · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · push Not at hj_rng; exact ⟨⟨0, hm0⟩, hj_rng _, hj_rng _⟩
  have htri_r : IsTriangle T a (c r) (c (nxt r)) := vertexLink_oneSkeleton_adj_iff_isTriangle.mp
    ((hadj r (nxt r)).mpr (cycAdj_iff.mpr (Or.inl (cycNext_val hm0 r))))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  let M : ℝ := max (‖φ (T.vertex (c r)) - φ (T.vertex a)‖)
    (‖φ (T.vertex (c (nxt r))) - φ (T.vertex a)‖) + 1
  set t : ℝ := min (1 / 2 : ℝ) (δ / (2 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  let p : ℂ := (1 - t) • φ (T.vertex a) + (t / 2) • φ (T.vertex (c r)) +
    (t / 2) • φ (T.vertex (c (nxt r)))
  have hp_dist : dist p (φ (T.vertex a)) < δ := by
    have hp_sub : p - φ (T.vertex a) = (t / 2) • (φ (T.vertex (c r)) - φ (T.vertex a)) +
        (t / 2) • (φ (T.vertex (c (nxt r))) - φ (T.vertex a)) := by
      simp only [p, Complex.real_smul]; push_cast; ring
    rw [dist_eq_norm, hp_sub]
    have h1 : ‖(t / 2) • (φ (T.vertex (c r)) - φ (T.vertex a))‖ ≤ (t / 2) * M := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (by linarith)) (by positivity)
    have h2 : ‖(t / 2) • (φ (T.vertex (c (nxt r))) - φ (T.vertex a))‖ ≤ (t / 2) * M := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (by linarith)) (by positivity)
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp
      (min_le_right (1 / 2 : ℝ) (δ / (2 * M)))
    linarith [norm_add_le ((t / 2) • (φ (T.vertex (c r)) - φ (T.vertex a)))
      ((t / 2) • (φ (T.vertex (c (nxt r))) - φ (T.vertex a)))]
  have hp_star : p ∈ φ '' closedStar T j := interior_subset (hδ_sub (Metric.mem_ball.mpr hp_dist))
  have hp_open : p ∈ φ '' openSimplex T {a, c r, c (nxt r)} := by
    rw [hφ.image_openSimplex_eq_interior_convexHull Complex.finrank_real_complex htri_r
      (isTriangle_iff.mp htri_r).2.2.2 (by simp),
      ← TauCeti.Green.affineMap_image_interior_standardTriangle _ _ _
        (hφ.triangleDet_ne_zero htri_r)]
    let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}
    have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
    refine ⟨⟨t / 2, t / 2⟩, interior_maximal (fun z (hz : z ∈ U) ↦
      TauCeti.Green.mem_standardTriangle.mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
      hU_open ⟨by positivity, by positivity, by linarith⟩, ?_⟩
    rw [TauCeti.Green.affineMap_apply, show (⟨t / 2, t / 2⟩ : ℂ) =
      (t / 2) • (1 : ℂ) + (t / 2) • Complex.I by apply Complex.ext <;> simp,
      map_add, map_smul, map_smul]
    simp only [ContinuousLinearEquiv.coe_coe, TauCeti.Green.triangleCoordinates_one,
      TauCeti.Green.triangleCoordinates_I, p, Complex.real_smul]; push_cast; ring
  obtain ⟨x, hx_open, hfx⟩ := hp_open; obtain ⟨y, hy_star, hfy⟩ := hp_star
  have hxy := hφ.injective (hfx.trans hfy.symm); subst hxy
  obtain ⟨σ, hσ_T, hjσ, hx_sub⟩ := hy_star; rw [mem_openSimplex_iff] at hx_open
  obtain ⟨τ, -, hστ, hτ_card⟩ := PreAbstractSimplicialComplex.isPure_iff.mp hsurf.1 σ hσ_T
  have hj_not : j ∉ ({a, c r, c (nxt r)} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨haj.symm, hr_not⟩
  have h4 : 4 ≤ (insert j ({a, c r, c (nxt r)} : Finset V)).card := by
    rw [Finset.card_insert_of_notMem hj_not, Finset.card_insert_of_notMem
      (by simp [htri_r.1, htri_r.2.2.1.symm]), Finset.card_pair htri_r.2.1]
  have hsub4 : insert j ({a, c r, c (nxt r)} : Finset V) ⊆ τ :=
    Finset.insert_subset_iff.mpr ⟨hστ hjσ, (hx_open ▸ hx_sub).trans hστ⟩
  have := (Finset.card_le_card hsub4).trans_eq hτ_card; omega

private lemma dist_point_segment_ge_of_angle {a b c p : ℂ}
    (ha_ne : a ≠ b) (hc_ne : c ≠ a) (hseg : p ∈ segment ℝ a b) {ε : ℝ}
    (hsin_le : Real.sin ε ≤ |TauCeti.Green.triangleDet a b c| / (‖b - a‖ * ‖c - a‖)) :
    ‖p - a‖ * Real.sin ε ≤ Metric.infDist p (segment ℝ a c) := by
  have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha_ne.symm)
  have hca : 0 < ‖c - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne)
  rw [segment_eq_image] at hseg
  obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hseg
  have hp_sub : ((1 - t) • a + t • b) - a = t • (b - a) := by module
  let n : ℂ := ((‖c - a‖)⁻¹ : ℝ) • (-Complex.I * (c - a))
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hca.le), norm_mul, norm_neg,
      Complex.norm_I, one_mul, inv_mul_cancel₀ hca.ne']
  have hn_seg : ∀ q ∈ segment ℝ a c, inner ℝ n (q - a) = 0 := by
    rintro q hq
    rw [segment_eq_image] at hq
    obtain ⟨s, -, rfl⟩ := hq
    rw [show (1 - s) • a + s • c - a = s • (c - a) by module, real_inner_smul_right,
      show n = ((‖c - a‖)⁻¹ : ℝ) • (-Complex.I * (c - a)) from rfl,
      real_inner_smul_left, inner_neg_I_mul_eq_triangleDet]
    simp only [TauCeti.Green.triangleDet_def, sub_zero]; ring
  have hn_b : ‖b - a‖ * Real.sin ε ≤ |inner ℝ n (b - a)| := by
    have hin : |inner ℝ n (b - a)| = |TauCeti.Green.triangleDet a b c| / ‖c - a‖ := by
      rw [show n = ((‖c - a‖)⁻¹ : ℝ) • (-Complex.I * (c - a)) from rfl,
        real_inner_smul_left, inner_neg_I_mul_eq_triangleDet, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hca.le),
        show TauCeti.Green.triangleDet 0 (b - a) (c - a) = TauCeti.Green.triangleDet a b c by
          simp [TauCeti.Green.triangleDet_def],
        div_eq_inv_mul, mul_comm]
    rw [hin, le_div_iff₀ hca]
    linarith [(le_div_iff₀ (mul_pos hba hca)).mp hsin_le]
  refine (Metric.le_infDist ⟨a, left_mem_segment ℝ a c⟩).mpr fun q hq ↦ ?_
  have hin_q : inner ℝ n (((1 - t) • a + t • b) - q) = t * inner ℝ n (b - a) := by
    rw [show ((1 - t) • a + t • b) - q = t • (b - a) - (q - a) by module,
      inner_sub_right, real_inner_smul_right, hn_seg q hq, sub_zero]
  have hcs := abs_real_inner_le_norm n (((1 - t) • a + t • b) - q)
  rw [hn_norm, one_mul, hin_q, abs_mul, abs_of_nonneg ht0, ← dist_eq_norm] at hcs
  have hnorm_p : ‖((1 - t) • a + t • b) - a‖ * Real.sin ε = t * (‖b - a‖ * Real.sin ε) := by
    rw [hp_sub, norm_smul, Real.norm_of_nonneg ht0, mul_assoc]
  exact (hnorm_p.le.trans (mul_le_mul_of_nonneg_left hn_b ht0)).trans hcs

private lemma dist_point_edge_ge_of_uniformlyNondegenerate {V : Type*}
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    {u w v : V} (htri : IsTriangle T u w v) {p : ℂ}
    (hp_seg : p ∈ segment ℝ (φ (T.vertex u)) (φ (T.vertex w))) :
    ‖p - φ (T.vertex u)‖ * Real.sin ε ≤
      Metric.infDist p (segment ℝ (φ (T.vertex u)) (φ (T.vertex v))) := by
  have harea := hφ.half_abs_triangleDet_eq_triArea htri
  rw [triArea_def, inducedMetric_symm (i := u) (j := w), inducedMetric_apply,
    inducedMetric_symm (i := u) (j := v), inducedMetric_apply] at harea
  have hdiv : |TauCeti.Green.triangleDet (φ (T.vertex u)) (φ (T.vertex w)) (φ (T.vertex v))| /
      (‖φ (T.vertex w) - φ (T.vertex u)‖ * ‖φ (T.vertex v) - φ (T.vertex u)‖) =
      Real.sin (triAngle (inducedMetric T φ) u w v) := by
    have hpos : 0 < ‖φ (T.vertex w) - φ (T.vertex u)‖ * ‖φ (T.vertex v) - φ (T.vertex u)‖ :=
      mul_pos (hφ.inducedMetric_pos_of_adj htri.adj_12.symm)
        (hφ.inducedMetric_pos_of_adj htri.adj_13.symm)
    rw [div_eq_iff hpos.ne']; linarith
  have hsin_le : Real.sin ε ≤
      |TauCeti.Green.triangleDet (φ (T.vertex u)) (φ (T.vertex w)) (φ (T.vertex v))| /
        (‖φ (T.vertex w) - φ (T.vertex u)‖ * ‖φ (T.vertex v) - φ (T.vertex u)‖) := by
    rw [hdiv]
    refine sin_ge_sin_of_ge_of_le_pi_sub hnd.1.le (hnd.2 u w v htri) ?_
    linarith [triAngle_sum_eq_pi hφ.isPLMetric_inducedMetric htri,
      hnd.2 w v u htri.rot, hnd.2 v u w htri.rot', hnd.1]
  have huw_ne : φ (T.vertex u) ≠ φ (T.vertex w) :=
    hφ.injective.ne (T.vertex_injective.ne htri.1)
  have hvu_ne : φ (T.vertex v) ≠ φ (T.vertex u) :=
    hφ.injective.ne (T.vertex_injective.ne htri.2.2.1)
  exact dist_point_segment_ge_of_angle huw_ne hvu_ne hp_seg hsin_le

private lemma exists_other_triangle_of_mem_interior_range {V : Type*} [DecidableEq V]
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {u w v₃ : V} (htri : IsTriangle T u w v₃) {p : ℂ}
    (hp_open : p ∈ φ '' openSimplex T {u, w}) (hp_int : p ∈ interior (Set.range φ)) :
    ∃ w' : V, w' ≠ v₃ ∧ IsTriangle T u w w' ∧
      ∀ v : V, IsTriangle T u w v → v = v₃ ∨ v = w' := by
  have huw_lk : w ∈ (T.vertexLink u).vertices := T.mem_vertices_vertexLink_iff.mpr htri.adj_12
  have hv₃_adj : (T.vertexLink u).oneSkeleton.Adj w v₃ :=
    vertexLink_oneSkeleton_adj_iff_isTriangle.mpr htri
  have hdeg_le : ({v : V | (T.vertexLink u).oneSkeleton.Adj w v}).ncard ≤ 2 := by
    rcases hsurf.2 u with hcyc | hpath
    · exact ((isLinkCycle_iff.mp hcyc).2.2.2.2 w huw_lk).le
    · rcases (isLinkPath_iff.mp hpath).2.2.2.2.1 w huw_lk with h1 | h2 <;> omega
  have hfin_lk : (T.vertexLink u).IsFinite := by
    rcases hsurf.2 u with hcyc | hpath
    · exact (isLinkCycle_iff.mp hcyc).1
    · exact (isLinkPath_iff.mp hpath).1
  have hfin_nbr : {v : V | (T.vertexLink u).oneSkeleton.Adj w v}.Finite :=
    PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfin_lk w
  have hdeg_ne1 : ({v : V | (T.vertexLink u).oneSkeleton.Adj w v}).ncard ≠ 1 := by
    intro h1
    obtain ⟨v₀, hv₀⟩ := Set.ncard_eq_one.mp h1
    have hv₃_eq : v₃ = v₀ := (Set.ext_iff.mp hv₀ v₃).mp hv₃_adj
    subst hv₃_eq
    obtain ⟨U, hU_open, hU_pre⟩ := hφ.isEmbedding.isOpen_iff.mp
      ((isOpen_openStar T u).inter (isOpen_openStar T w))
    obtain ⟨x, hx_open, rfl⟩ := hp_open
    have hx_stars : x ∈ openStar T u ∩ openStar T w := by
      rw [mem_openSimplex_iff] at hx_open
      refine ⟨?_, ?_⟩
      · change 0 < x.1 u
        have hu_mem : u ∈ x.1.support := by rw [hx_open]; simp
        exact lt_of_le_of_ne (Realization.nonneg T x u) (Finsupp.mem_support_iff.mp hu_mem).symm
      · change 0 < x.1 w
        have hw_mem : w ∈ x.1.support := by rw [hx_open]; simp
        exact lt_of_le_of_ne (Realization.nonneg T x w) (Finsupp.mem_support_iff.mp hw_mem).symm
    have hx_sub : openStar T u ∩ openStar T w ⊆ closedSimplex T {u, w, v₃} := by
      intro y ⟨hyu, hyw⟩ z hz
      by_cases hzu : z = u
      · simp [hzu]
      · by_cases hzw : z = w
        · simp [hzw]
        · have hy_supp := support_mem T y
          have hu_supp : u ∈ y.1.support := Finsupp.mem_support_iff.mpr hyu.ne'
          have hw_supp : w ∈ y.1.support := Finsupp.mem_support_iff.mpr hyw.ne'
          have hy_erase : y.1.support.erase u ∈ T.vertexLink u :=
            T.mem_vertexLink_iff.mpr ⟨⟨w, Finset.mem_erase.mpr ⟨htri.1.symm, hw_supp⟩⟩,
              Finset.notMem_erase u _, by rw [Finset.insert_erase hu_supp]; exact hy_supp⟩
          have hpure_u : (T.vertexLink u).IsPure 1 := by
            rcases hsurf.2 u with hc | hp
            · exact (isLinkCycle_iff.mp hc).2.1
            · exact (isLinkPath_iff.mp hp).2.1
          obtain ⟨ρ, hρ_mem, hsub_ρ, hρ_card⟩ := hpure_u.exists_coface hy_erase
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hρ_card
          have hadj_ab : (T.vertexLink u).oneSkeleton.Adj a b :=
            PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, hρ_mem⟩
          have hw_ab : w = a ∨ w = b := by
            simpa using hsub_ρ (Finset.mem_erase.mpr ⟨htri.1.symm, hw_supp⟩)
          have hnbr_eq : ∀ y', (T.vertexLink u).oneSkeleton.Adj w y' → y' = v₃ := fun y' hy' ↦
            (Set.ext_iff.mp hv₀ y').mp hy'
          have hother_eq : a = v₃ ∨ b = v₃ := by
            rcases hw_ab with rfl | rfl
            · exact Or.inr (hnbr_eq b hadj_ab)
            · exact Or.inl (hnbr_eq a hadj_ab.symm)
          have hz_ab := hsub_ρ (Finset.mem_erase.mpr ⟨hzu, hz⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_ab ⊢
          rcases hw_ab with rfl | rfl
          · have hb_eq : b = v₃ := by
              rcases hother_eq with h | h
              · exact absurd (hnbr_eq b hadj_ab) (by rw [← h]; exact hab.symm)
              · exact h
            rcases hz_ab with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hb_eq)
          · have ha_eq : a = v₃ := by
              rcases hother_eq with h | h
              · exact h
              · exact absurd (hnbr_eq a hadj_ab.symm) (by rw [← h]; exact hab)
            rcases hz_ab with rfl | rfl
            · exact Or.inr (Or.inr ha_eq)
            · exact Or.inr (Or.inl rfl)
    have hmem_int : φ x ∈ interior (φ '' closedSimplex T {u, w, v₃}) := by
      refine mem_interior.mpr ⟨U ∩ interior (Set.range φ), fun y ⟨hyU, hyint⟩ ↦ ?_,
        hU_open.inter isOpen_interior, ?_⟩
      · obtain ⟨y', rfl⟩ := interior_subset hyint
        exact ⟨y', hx_sub (hU_pre ▸ hyU), rfl⟩
      · refine ⟨?_, hp_int⟩
        change x ∈ φ ⁻¹' U
        rw [hU_pre]; exact hx_stars
    rw [hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri
      (isTriangle_iff.mp htri).2.2.2 (by simp),
      ← hφ.image_openSimplex_eq_interior_convexHull Complex.finrank_real_complex htri
      (isTriangle_iff.mp htri).2.2.2 (by simp)] at hmem_int
    obtain ⟨y', hy'_open, hy'_eq⟩ := hmem_int
    have hxy := hφ.injective hy'_eq; subst hxy
    rw [mem_openSimplex_iff] at hx_open hy'_open
    have heq_set : ({u, w} : Finset V) = {u, w, v₃} := hx_open.symm.trans hy'_open
    have hmem_v₃ : v₃ ∈ ({u, w} : Finset V) := by rw [heq_set]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_v₃
    rcases hmem_v₃ with rfl | rfl
    · exact htri.2.2.1 rfl
    · exact htri.2.1 rfl
  have hdeg_two : ({v : V | (T.vertexLink u).oneSkeleton.Adj w v}).ncard = 2 := by
    have hpos : 0 < ({v : V | (T.vertexLink u).oneSkeleton.Adj w v}).ncard :=
      (Set.ncard_pos hfin_nbr).mpr ⟨v₃, hv₃_adj⟩
    omega
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp hdeg_two
  have hmem_all (v : V) : IsTriangle T u w v ↔ v = a ∨ v = b := by
    rw [← vertexLink_oneSkeleton_adj_iff_isTriangle]
    simpa [Set.ext_iff] using Set.ext_iff.mp hset v
  rcases (hmem_all v₃).mp htri with rfl | rfl
  · exact ⟨b, hab.symm, (hmem_all b).mpr (Or.inr rfl), fun v hv ↦ (hmem_all v).mp hv⟩
  · exact ⟨a, hab, (hmem_all a).mpr (Or.inl rfl), fun v hv ↦ ((hmem_all v).mp hv).symm⟩

private lemma open_ball_subset_two_triangles_of_edge {V : Type*} [DecidableEq V]
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {u w v₁ v₂ : V} (htri₁ : IsTriangle T u w v₁) (htri₂ : IsTriangle T u w v₂)
    (hall : ∀ v : V, IsTriangle T u w v → v = v₁ ∨ v = v₂)
    {p : ℂ} (hp_open : p ∈ φ '' openSimplex T {u, w}) {s : ℝ} (hs_pos : 0 < s)
    (hball_rng : Metric.ball p s ⊆ Set.range φ)
    (hs_edge₁ : s ≤ Metric.infDist p (segment ℝ (φ (T.vertex u)) (φ (T.vertex v₁))))
    (hs_edge₂ : s ≤ Metric.infDist p (segment ℝ (φ (T.vertex w)) (φ (T.vertex v₁))))
    (hs_edge₃ : s ≤ Metric.infDist p (segment ℝ (φ (T.vertex u)) (φ (T.vertex v₂))))
    (hs_edge₄ : s ≤ Metric.infDist p (segment ℝ (φ (T.vertex w)) (φ (T.vertex v₂)))) :
    Metric.ball p s ⊆
      φ '' (closedSimplex T {u, w, v₁} ∪ closedSimplex T {u, w, v₂}) := by
  let K : Set ℂ := φ '' (closedSimplex T {u, w, v₁} ∪ closedSimplex T {u, w, v₂})
  have hK_closed : IsClosed K := by
    have hcpct : IsCompact (closedSimplex T {u, w, v₁} ∪ closedSimplex T {u, w, v₂}) :=
      (isCompact_closedSimplex (isTriangle_iff.mp htri₁).2.2.2).union
        (isCompact_closedSimplex (isTriangle_iff.mp htri₂).2.2.2)
    exact (hcpct.image hφ.continuous).isClosed
  obtain ⟨U, hU_open, hU_pre⟩ := hφ.isEmbedding.isOpen_iff.mp
    ((isOpen_openStar T u).inter (isOpen_openStar T w))
  have hopenStar_sub : openStar T u ∩ openStar T w ⊆
      closedSimplex T {u, w, v₁} ∪ closedSimplex T {u, w, v₂} := by
    intro y ⟨hyu, hyw⟩
    have hu_supp : u ∈ y.1.support := Finsupp.mem_support_iff.mpr hyu.ne'
    have hw_supp : w ∈ y.1.support := Finsupp.mem_support_iff.mpr hyw.ne'
    have hy_erase : y.1.support.erase u ∈ T.vertexLink u :=
      T.mem_vertexLink_iff.mpr ⟨⟨w, Finset.mem_erase.mpr ⟨htri₁.1.symm, hw_supp⟩⟩,
        Finset.notMem_erase u _, by rw [Finset.insert_erase hu_supp]; exact support_mem T y⟩
    have hpure_u : (T.vertexLink u).IsPure 1 := by
      rcases hsurf.2 u with hc | hp
      · exact (isLinkCycle_iff.mp hc).2.1
      · exact (isLinkPath_iff.mp hp).2.1
    obtain ⟨ρ, hρ_mem, hsub_ρ, hρ_card⟩ := hpure_u.exists_coface hy_erase
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hρ_card
    have hadj_ab : (T.vertexLink u).oneSkeleton.Adj a b :=
      PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, hρ_mem⟩
    have hw_ab : w = a ∨ w = b := by
      simpa using hsub_ρ (Finset.mem_erase.mpr ⟨htri₁.1.symm, hw_supp⟩)
    have hex_tri : ∃ v : V, IsTriangle T u w v ∧ ({a, b} : Finset V) ⊆ {w, v} := by
      rcases hw_ab with rfl | rfl
      · exact ⟨b, vertexLink_oneSkeleton_adj_iff_isTriangle.mp hadj_ab,
          fun z hz ↦ by simpa using hz⟩
      · exact ⟨a, vertexLink_oneSkeleton_adj_iff_isTriangle.mp hadj_ab.symm, fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
    obtain ⟨v, htri_v, hv_sub⟩ := hex_tri
    have hsub_uwv : y.1.support ⊆ {u, w, v} := by
      intro z hz
      by_cases hzu : z = u
      · simp [hzu]
      · have := hv_sub (hsub_ρ (Finset.mem_erase.mpr ⟨hzu, hz⟩))
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    rcases hall v htri_v with rfl | rfl
    · exact Or.inl hsub_uwv
    · exact Or.inr hsub_uwv
  obtain ⟨xp, hxp_open, rfl⟩ := hp_open
  let W : Set ℂ := Metric.ball (φ xp) s ∩ U
  have hW_open : IsOpen W := Metric.isOpen_ball.inter hU_open
  have hW_sub : W ⊆ Metric.ball (φ xp) s := Set.inter_subset_left
  have hxp_stars : xp ∈ openStar T u ∩ openStar T w := by
    rw [mem_openSimplex_iff] at hxp_open
    refine ⟨?_, ?_⟩
    · change 0 < xp.1 u
      have hu_mem : u ∈ xp.1.support := by rw [hxp_open]; simp
      exact lt_of_le_of_ne (Realization.nonneg T xp u) (Finsupp.mem_support_iff.mp hu_mem).symm
    · change 0 < xp.1 w
      have hw_mem : w ∈ xp.1.support := by rw [hxp_open]; simp
      exact lt_of_le_of_ne (Realization.nonneg T xp w) (Finsupp.mem_support_iff.mp hw_mem).symm
  have hW_ne : W.Nonempty := ⟨φ xp, Metric.mem_ball_self hs_pos, by
    change xp ∈ φ ⁻¹' U; rw [hU_pre]; exact hxp_stars⟩
  have hW_sub_K : W ⊆ K := fun y ⟨hy_ball, hy_U⟩ ↦ by
    obtain ⟨y', hy'_eq⟩ := hball_rng hy_ball; subst hy'_eq
    exact ⟨y', hopenStar_sub (hU_pre ▸ hy_U), rfl⟩
  have hinter : W ∩ Metric.ball (φ xp) s = K ∩ Metric.ball (φ xp) s := by
    refine Set.Subset.antisymm (Set.inter_subset_inter_left _ hW_sub_K) ?_
    rintro y ⟨⟨y', hy', rfl⟩, hy_ball⟩
    have hy_not_seg (a b : V) (hadj : T.oneSkeleton.Adj a b)
        (hs_le : s ≤ Metric.infDist (φ xp) (segment ℝ (φ (T.vertex a)) (φ (T.vertex b)))) :
        y' ∉ closedSimplex T {a, b} := fun hmem ↦ by
      have hseg_mem : φ y' ∈ segment ℝ (φ (T.vertex a)) (φ (T.vertex b)) := by
        rw [← hφ.image_closedSimplex_of_adj hadj]; exact ⟨y', hmem, rfl⟩
      have hle := Metric.infDist_le_dist_of_mem (x := φ xp) hseg_mem
      have hlt : dist (φ xp) (φ y') < s := by
        simpa [Metric.mem_ball, dist_comm] using hy_ball
      linarith [dist_comm (φ y') (φ xp)]
    have hnot₁ : y' ∉ closedSimplex T {u, v₁} := hy_not_seg u v₁ htri₁.adj_13 hs_edge₁
    have hnot₂ : y' ∉ closedSimplex T {w, v₁} := hy_not_seg w v₁ htri₁.adj_23 hs_edge₂
    have hnot₃ : y' ∉ closedSimplex T {u, v₂} := hy_not_seg u v₂ htri₂.adj_13 hs_edge₃
    have hnot₄ : y' ∉ closedSimplex T {w, v₂} := hy_not_seg w v₂ htri₂.adj_23 hs_edge₄
    have hmem_stars : y' ∈ openStar T u ∩ openStar T w := by
      rcases hy' with hy₁ | hy₂
      · by_contra hnot
        simp only [Set.mem_inter_iff, mem_openStar_iff, not_and, not_lt] at hnot
        by_cases hyu : 0 < y'.1 u
        · have hyw0 : y'.1 w = 0 := le_antisymm (hnot hyu) (Realization.nonneg T y' w)
          apply hnot₁; intro z hz
          have := hy₁ hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Finsupp.mem_support_iff.mp hz) (by simp [hyw0])
          · exact Or.inr rfl
        · have hyu0 : y'.1 u = 0 := le_antisymm (not_lt.mp hyu) (Realization.nonneg T y' u)
          apply hnot₂; intro z hz
          have := hy₁ hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd (Finsupp.mem_support_iff.mp hz) (by simp [hyu0])
          · exact Or.inl rfl
          · exact Or.inr rfl
      · by_contra hnot
        simp only [Set.mem_inter_iff, mem_openStar_iff, not_and, not_lt] at hnot
        by_cases hyu : 0 < y'.1 u
        · have hyw0 : y'.1 w = 0 := le_antisymm (hnot hyu) (Realization.nonneg T y' w)
          apply hnot₃; intro z hz
          have := hy₂ hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Finsupp.mem_support_iff.mp hz) (by simp [hyw0])
          · exact Or.inr rfl
        · have hyu0 : y'.1 u = 0 := le_antisymm (not_lt.mp hyu) (Realization.nonneg T y' u)
          apply hnot₄; intro z hz
          have := hy₂ hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd (Finsupp.mem_support_iff.mp hz) (by simp [hyu0])
          · exact Or.inl rfl
          · exact Or.inr rfl
    exact ⟨⟨hy_ball, by change y' ∈ φ ⁻¹' U; rw [hU_pre]; exact hmem_stars⟩, hy_ball⟩
  have hWeq : W = Metric.ball (φ xp) s := by
    have hpre := (convex_ball (φ xp) s).isPreconnected
    let hpre_inst : PreconnectedSpace ↥(Metric.ball (φ xp) s) :=
      isPreconnected_iff_preconnectedSpace.mp hpre
    have hopen : IsOpen (Subtype.val ⁻¹' W : Set ↥(Metric.ball (φ xp) s)) :=
      hW_open.preimage continuous_subtype_val
    have hclosed : IsClosed (Subtype.val ⁻¹' W : Set ↥(Metric.ball (φ xp) s)) := by
      have hsub_eq : (Subtype.val ⁻¹' W : Set ↥(Metric.ball (φ xp) s)) = Subtype.val ⁻¹' K := by
        ext ⟨y, hy⟩; change y ∈ W ↔ y ∈ K; simpa [hy] using Set.ext_iff.mp hinter y
      rw [hsub_eq]; exact hK_closed.preimage continuous_subtype_val
    have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
      (let ⟨y, hy⟩ := hW_ne; ⟨⟨y, hW_sub hy⟩, hy⟩)
    refine Set.Subset.antisymm hW_sub fun y hy ↦ ?_
    have hy_univ : (⟨y, hy⟩ : ↥(Metric.ball (φ xp) s)) ∈ Set.univ := trivial
    rwa [← huniv] at hy_univ
  exact hWeq ▸ hW_sub_K

private lemma vertex_lower_bound_of_exit_triangle {V : Type*} [DecidableEq V]
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    {a i j k : V} (htri : IsTriangle T i j k)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball (φ (T.vertex a)) r ⊆ Set.range φ)
    (hi_out : r ≤ dist (φ (T.vertex i)) (φ (T.vertex a)))
    (ha_not_tri : a ∉ ({i, j, k} : Finset V))
    {v : V} (hv_mem : v ∈ ({i, j, k} : Finset V)) :
    let δ := starSepConst ε
    (δ / (1 + δ)) * r ≤ dist (φ (T.vertex a)) (φ (T.vertex v)) := by
  intro δ
  have hδ_pos : 0 < δ := starSepConst_pos hnd.1
  by_cases hv_in : dist (φ (T.vertex a)) (φ (T.vertex v)) < r
  · have hv_int : φ (T.vertex v) ∈ interior (Set.range φ) :=
      interior_maximal hball Metric.isOpen_ball (by simpa [Metric.mem_ball, dist_comm] using hv_in)
    have hv_cyc : (T.vertexLink v).IsLinkCycle :=
      hφ.isLinkCycle_of_mem_interior_range Complex.finrank_real_complex hsurf hv_int
    have ha_cyc : (T.vertexLink a).IsLinkCycle :=
      hφ.isLinkCycle_of_mem_interior_range Complex.finrank_real_complex hsurf
        (interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hr))
    have hav : a ≠ v := fun h ↦ ha_not_tri (h ▸ hv_mem)
    have hnot_star : φ (T.vertex a) ∉ interior (φ '' closedStar T v) :=
      vertex_notMem_interior_image_closedStar_of_ne hsurf hφ ha_cyc hav
    have htri_perm : ∃ u w : V, IsTriangle T v u w ∧ ({i, j, k} : Finset V) = {v, u, w} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
      rcases hv_mem with rfl | rfl | rfl
      · exact ⟨j, k, htri, rfl⟩
      · exact ⟨k, i, htri.rot, by ext; simp; tauto⟩
      · exact ⟨i, j, htri.rot', by ext; simp; tauto⟩
    obtain ⟨u, w, htri_v, hset_v⟩ := htri_perm
    have hsep := star_sep_of_isLinkCycle_vertex hφ hnd htri_v hv_cyc hnot_star
      (lam_i := 1) (lam_j := 0) (lam_k := 0) (by norm_num) le_rfl le_rfl (by norm_num)
      (by module)
    have hcpct : IsCompact (φ '' closedSimplex T {v, u, w}) :=
      (isCompact_closedSimplex (isTriangle_iff.mp htri_v).2.2.2).image hφ.continuous
    have hdiam_le : dist (φ (T.vertex v)) (φ (T.vertex i)) ≤
        Metric.diam (φ '' closedSimplex T {v, u, w}) :=
      Metric.dist_le_diam_of_mem hcpct.isBounded
        ⟨T.vertex v, mem_closedSimplex_iff.mpr
          (by rw [AbstractSimplicialComplex.support_vertex]; simp), rfl⟩
        ⟨T.vertex i, mem_closedSimplex_iff.mpr (by
          rw [AbstractSimplicialComplex.support_vertex]
          intro z hz
          rw [Finset.mem_singleton] at hz
          rw [hz, ← hset_v]; simp), rfl⟩
    have htri_d : r ≤ dist (φ (T.vertex a)) (φ (T.vertex v)) +
        dist (φ (T.vertex v)) (φ (T.vertex i)) := by
      calc r ≤ dist (φ (T.vertex i)) (φ (T.vertex a)) := hi_out
        _ = dist (φ (T.vertex a)) (φ (T.vertex i)) := dist_comm _ _
        _ ≤ _ := dist_triangle _ _ _
    have h1 : δ * (r - dist (φ (T.vertex a)) (φ (T.vertex v))) ≤
        dist (φ (T.vertex a)) (φ (T.vertex v)) := by
      calc δ * (r - dist (φ (T.vertex a)) (φ (T.vertex v)))
          ≤ δ * dist (φ (T.vertex v)) (φ (T.vertex i)) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        _ ≤ δ * Metric.diam (φ '' closedSimplex T {v, u, w}) :=
            mul_le_mul_of_nonneg_left hdiam_le hδ_pos.le
        _ ≤ dist (φ (T.vertex a)) (φ (T.vertex v)) := hsep
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · push Not at hv_in
    have hlt : δ / (1 + δ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc (δ / (1 + δ)) * r ≤ 1 * r := mul_le_mul_of_nonneg_right hlt hr.le
      _ = r := one_mul r
      _ ≤ dist (φ (T.vertex a)) (φ (T.vertex v)) := hv_in

private lemma exit_point_on_edge {V : Type*} [DecidableEq V]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {i j k : V} (htri : IsTriangle T i j k) {z a_pt : ℂ}
    (hz : z ∈ φ '' closedSimplex T {i, j, k}) (ha : a_pt ∉ φ '' closedSimplex T {i, j, k}) :
    ∃ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
      ((1 - t) • z + t • a_pt) ∈
        φ '' (closedSimplex T {i, j} ∪ closedSimplex T {j, k} ∪ closedSimplex T {k, i}) := by
  set S : Set ℂ := φ '' closedSimplex T {i, j, k}
  have hS_cpct : IsCompact S :=
    (isCompact_closedSimplex (isTriangle_iff.mp htri).2.2.2).image hφ.continuous
  let f : ℝ → ℂ := fun t ↦ (1 - t) • z + t • a_pt
  have hf_cont : Continuous f := by fun_prop
  set E : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' S
  have hE_cpct : IsCompact E :=
    isCompact_Icc.inter_right (hS_cpct.isClosed.preimage hf_cont)
  have hE_ne : E.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f, hz]⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hE_cpct.exists_isMaxOn hE_ne continuousOn_id
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ by
    have hf1 : f t₀ = a_pt := by dsimp [f]; rw [h1]; simp
    have hmem1 : f t₀ ∈ S := ht₀_mem.2
    rw [hf1] at hmem1
    exact ha hmem1
  have hp_not_int : f t₀ ∉ interior S := by
    intro hint
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (f t₀) hint
    set M : ℝ := ‖a_pt - z‖ + 1
    set η : ℝ := min (1 - t₀) (δ / (2 * M))
    have hη_pos : 0 < η := lt_min (sub_pos.mpr ht₀_lt) (by positivity)
    have ht1_mem : t₀ + η ∈ E := by
      refine ⟨⟨by linarith [ht₀_mem.1.1], by linarith [min_le_left (1 - t₀) (δ / (2 * M))]⟩, ?_⟩
      change f (t₀ + η) ∈ S
      apply interior_subset; apply hδ_ball; rw [Metric.mem_ball, dist_eq_norm]
      have hsub : f (t₀ + η) - f t₀ = η • (a_pt - z) := by
        dsimp [f]; push_cast; ring
      rw [hsub, norm_smul, Real.norm_of_nonneg hη_pos.le]
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp
        (min_le_right (1 - t₀) (δ / (2 * M)))
      have hleM : ‖a_pt - z‖ ≤ M := by dsimp [M]; linarith
      linarith [mul_le_mul_of_nonneg_left hleM hη_pos.le]
    have hle_t₀ : t₀ + η ≤ t₀ := ht₀_max ht1_mem
    linarith
  have hp_diff : f t₀ ∈ S \ interior S := ⟨ht₀_mem.2, hp_not_int⟩
  have hSint : interior S = φ '' openSimplex T {i, j, k} := by
    dsimp [S]
    rw [hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri
      (isTriangle_iff.mp htri).2.2.2 (by simp),
      hφ.image_openSimplex_eq_interior_convexHull Complex.finrank_real_complex htri
      (isTriangle_iff.mp htri).2.2.2 (by simp)]
  have hcs_sdiff : closedSimplex T {i, j, k} \ openSimplex T {i, j, k} =
      closedSimplex T {i, j} ∪ closedSimplex T {j, k} ∪ closedSimplex T {k, i} := by
    ext x; simp only [Set.mem_sdiff, mem_closedSimplex_iff, mem_openSimplex_iff, Set.mem_union]
    refine ⟨fun ⟨hsub, hne⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨v, hv, hvn⟩ := Finset.not_subset.mp fun h ↦ hne (Finset.Subset.antisymm hsub h)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl (Or.inr fun w hw ↦ by
          have hw' := hsub hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
          rcases hw' with rfl | rfl | rfl
          · exact absurd hw hvn
          · exact Or.inl rfl
          · exact Or.inr rfl)
      · exact Or.inr fun w hw ↦ by
          have hw' := hsub hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
          rcases hw' with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd hw hvn
          · exact Or.inl rfl
      · exact Or.inl (Or.inl fun w hw ↦ by
          have hw' := hsub hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
          rcases hw' with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hw hvn)
    · rcases h with (h | h) | h
      · refine ⟨h.trans fun v hv ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
        · have hk := h (heq ▸ by simp : k ∈ x.1.support)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with hk | hk
          · exact htri.2.2.1 hk
          · exact htri.2.1 hk.symm
      · refine ⟨h.trans fun v hv ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
        · have hi := h (heq ▸ by simp : i ∈ x.1.support)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with hi | hi
          · exact htri.1 hi
          · exact htri.2.2.1 hi.symm
      · refine ⟨h.trans fun v hv ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
        · have hj := h (heq ▸ by simp : j ∈ x.1.support)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj
          · exact htri.2.1 hj
          · exact htri.1 hj.symm
  rw [hSint, show S \ φ '' openSimplex T {i, j, k} =
      φ '' (closedSimplex T {i, j, k} \ openSimplex T {i, j, k}) from
      (Set.image_sdiff hφ.injective _ _).symm, hcs_sdiff] at hp_diff
  exact ⟨t₀, ht₀_mem.1, hp_diff⟩

/-! ### 3. Subcomplex Ball-Containment Theorems -/

/-- Explicit subcomplex ball-covering bound for planar geodesic embeddings: if `φ` is an
`ε`-uniformly nondegenerate planar geodesic embedding of a locally finite triangulated surface `T`
into `ℂ` such that `φ '' closedStar T a ⊆ Metric.ball (φ (T.vertex a)) r ⊆ Set.range φ` with
`0 < r`, then `Metric.ball (φ (T.vertex a)) (r / subcomplexBallConst ε)` is contained in the image
under `φ` of the polyhedron of the induced subcomplex on
`{v : V | φ (T.vertex v) ∈ Metric.ball (φ (T.vertex a)) r}`. -/
theorem subcomplex_ball_subset_of_uniformlyNondegenerate {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (a : V) {r : ℝ} (hr : 0 < r)
    (hstar : φ '' closedStar T a ⊆ Metric.ball (φ (T.vertex a)) r)
    (hball : Metric.ball (φ (T.vertex a)) r ⊆ Set.range φ) :
    Metric.ball (φ (T.vertex a)) (r / subcomplexBallConst ε) ⊆
      φ '' subcomplexPolyhedron T
        (inducedSubcomplex T {v : V | φ (T.vertex v) ∈ Metric.ball (φ (T.vertex a)) r}) := by
  classical
  let ε₀ : ℝ := min ε (Real.pi / 3)
  have hε₀_pos : 0 < ε₀ := lt_min hnd.1 (by positivity)
  have hsin_ε₀ : 0 < Real.sin ε₀ := Real.sin_pos_of_pos_of_lt_pi hε₀_pos
    (by linarith [min_le_right ε (Real.pi / 3), Real.pi_pos])
  let δ := starSepConst ε₀
  have hδ_pos : 0 < δ := starSepConst_pos hε₀_pos
  let ρ₀ : ℝ := δ / (1 + δ)
  have hρ₀_pos : 0 < ρ₀ := by positivity
  set C : ℝ := subcomplexBallConst ε
  have hC_eq : C = 1 + 2 / (ρ₀ * Real.sin ε₀) := subcomplexBallConst_def ε
  have hC_gt_one : 1 < C := one_lt_subcomplexBallConst hnd.1
  intro z hz
  obtain ⟨x, rfl⟩ := hball (Metric.ball_subset_ball (div_le_self hr.le hC_gt_one.le) hz)
  by_contra hx_not
  have hx_not_sub : ¬ ((x.1.support : Set V) ⊆
      {v : V | φ (T.vertex v) ∈ Metric.ball (φ (T.vertex a)) r}) := fun hsub ↦
    hx_not ⟨x, mem_subcomplexPolyhedron_iff.mpr
      (mem_inducedSubcomplex_iff.mpr ⟨support_mem T x, hsub⟩), rfl⟩
  obtain ⟨i, hi_supp, hi_not⟩ := Set.not_subset.mp hx_not_sub
  obtain ⟨τ, hτ_T, hsub_τ, hτ_card⟩ :=
    PreAbstractSimplicialComplex.isPure_iff.mp hsurf.1 x.1.support (support_mem T x)
  have hi_τ : i ∈ τ := hsub_τ hi_supp
  obtain ⟨j, k, hjk, hij, hik, rfl⟩ : ∃ j k : V, j ≠ k ∧ i ≠ j ∧ i ≠ k ∧ τ = {i, j, k} := by
    obtain ⟨j, k, hjk, her⟩ :=
      Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hi_τ, hτ_card])
    exact ⟨j, k, hjk, (Finset.mem_erase.mp (her ▸ Finset.mem_insert_self j {k})).1.symm,
      (Finset.mem_erase.mp (her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))).1.symm,
      by rw [← Finset.insert_erase hi_τ, her]⟩
  have htri : IsTriangle T i j k := isTriangle_iff.mpr ⟨hij, hjk, hik.symm, hτ_T⟩
  have hε_le : ε ≤ Real.pi / 3 := by
    linarith [triAngle_sum_eq_pi hφ.isPLMetric_inducedMetric htri,
      hnd.2 i j k htri, hnd.2 j k i htri.rot, hnd.2 k i j htri.rot']
  have hε₀_eq : ε₀ = ε := min_eq_left hε_le
  have hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ) ε₀ := by rwa [hε₀_eq]
  have ha_ne_i : a ≠ i := by rintro rfl; exact hi_not (Metric.mem_ball_self hr)
  have ha_ne_j : a ≠ j := by rintro rfl; exact hi_not (hstar ⟨T.vertex i, ⟨{i, a, k}, hτ_T,
    by simp, by simp [AbstractSimplicialComplex.support_vertex]⟩, rfl⟩)
  have ha_ne_k : a ≠ k := by rintro rfl; exact hi_not (hstar ⟨T.vertex i, ⟨{i, j, a}, hτ_T,
    by simp, by simp [AbstractSimplicialComplex.support_vertex]⟩, rfl⟩)
  have ha_not_tri : a ∉ ({i, j, k} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha_ne_i, ha_ne_j, ha_ne_k⟩
  have ha_not_simp : φ (T.vertex a) ∉ φ '' closedSimplex T {i, j, k} := by
    rintro ⟨y, hy, hy_eq⟩
    have hya := hφ.injective hy_eq; subst hya
    exact ha_not_tri (hy (by simp [AbstractSimplicialComplex.support_vertex]))
  have hri : r ≤ dist (φ (T.vertex i)) (φ (T.vertex a)) := by simpa [Metric.mem_ball] using hi_not
  have hv_bd : ∀ v ∈ ({i, j, k} : Finset V), ρ₀ * r ≤ dist (φ (T.vertex a)) (φ (T.vertex v)) :=
    fun v hv ↦ vertex_lower_bound_of_exit_triangle hsurf hφ hnd₀ htri hr hball hri ha_not_tri hv
  obtain ⟨t, ht_Icc, hp_edges⟩ := exit_point_on_edge hφ htri
    ⟨x, mem_closedSimplex_iff.mpr hsub_τ, rfl⟩ ha_not_simp
  set p : ℂ := (1 - t) • φ x + t • φ (T.vertex a)
  have hp_ball_C : p ∈ Metric.ball (φ (T.vertex a)) (r / C) := by
    rw [Metric.mem_ball] at hz ⊢
    have hsub : p - φ (T.vertex a) = (1 - t) • (φ x - φ (T.vertex a)) := by
      dsimp [p]; push_cast; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_Icc.2)]
    calc (1 - t) * ‖φ x - φ (T.vertex a)‖
        ≤ 1 * ‖φ x - φ (T.vertex a)‖ := mul_le_mul_of_nonneg_right (by linarith [ht_Icc.1])
          (norm_nonneg _)
      _ < r / C := by simpa [dist_eq_norm] using hz
  have hp_dist_a : dist p (φ (T.vertex a)) < r / C := Metric.mem_ball.mp hp_ball_C
  have hp_ball_r : p ∈ Metric.ball (φ (T.vertex a)) r :=
    Metric.ball_subset_ball (div_le_self hr.le hC_gt_one.le) hp_ball_C
  have hp_int : p ∈ interior (Set.range φ) :=
    interior_maximal hball Metric.isOpen_ball hp_ball_r
  have hC_pos : 0 < C := zero_lt_one.trans hC_gt_one
  have hs_pos : 0 < r / C := div_pos hr hC_pos
  have hρ₀_sin_lt : (ρ₀ * Real.sin ε₀) * C = ρ₀ * Real.sin ε₀ + 2 := by
    rw [hC_eq]; field_simp [(mul_pos hρ₀_pos hsin_ε₀).ne']
  have hs_mul_sin : r / C < (ρ₀ - 1 / C) * r * Real.sin ε₀ := by
    have hdiff : (ρ₀ - 1 / C) * r * Real.sin ε₀ - r / C =
        (r / C) * ((ρ₀ * Real.sin ε₀) * C - Real.sin ε₀ - 1) := by
      field_simp [hC_pos.ne']
    have hsin_le : Real.sin ε₀ ≤ 1 := Real.sin_le_one _
    have hgt1 : 0 < (ρ₀ * Real.sin ε₀) * C - Real.sin ε₀ - 1 := by
      linarith [hρ₀_sin_lt, mul_pos hρ₀_pos hsin_ε₀]
    have hpos_diff : 0 < (ρ₀ - 1 / C) * r * Real.sin ε₀ - r / C := by
      rw [hdiff]; exact mul_pos hs_pos hgt1
    linarith
  have hs_lt_r : (ρ₀ - 1 / C) * r * Real.sin ε₀ + r / C ≤ r := by
    have hρ_le1 : ρ₀ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hsin_le : Real.sin ε₀ ≤ 1 := Real.sin_le_one _
    have hC_ge2 : 2 < C := by
      have hprod_le : ρ₀ * Real.sin ε₀ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hρ_le1 hsin_ε₀.le).trans (by linarith)
      have hdiv_ge : 2 ≤ 2 / (ρ₀ * Real.sin ε₀) :=
        (le_div_iff₀ (mul_pos hρ₀_pos hsin_ε₀)).mpr (by nlinarith)
      linarith [hC_eq]
    have hsub_le1 : ρ₀ - 1 / C ≤ 1 := by
      have : 0 < 1 / C := by positivity
      linarith
    have h1 : (ρ₀ - 1 / C) * Real.sin ε₀ + 1 / C ≤ 1 := by
      have hdiv2 : 1 / C ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hC_pos (by norm_num)]; linarith
      have hprod : (ρ₀ - 1 / C) * Real.sin ε₀ ≤ 1 - 1 / C := by
        nlinarith [hsin_ε₀.le, hsin_le, hsub_le1, show (0 : ℝ) ≤ 1 / C by positivity, hdiv2]
      linarith
    calc (ρ₀ - 1 / C) * r * Real.sin ε₀ + r / C
        = ((ρ₀ - 1 / C) * Real.sin ε₀ + 1 / C) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right h1 hr.le
      _ = r := one_mul r
  have hp_edge : ∃ u w v₃ : V, IsTriangle T u w v₃ ∧ ({u, w, v₃} : Finset V) = {i, j, k} ∧
      p ∈ φ '' openSimplex T {u, w} := by
    have hnot_vtx (v : V) (hv : v ∈ ({i, j, k} : Finset V)) : p ≠ φ (T.vertex v) := fun heq ↦ by
      have hle := hv_bd v hv
      have hlt : dist (φ (T.vertex a)) (φ (T.vertex v)) < r / C := by
        simpa [← heq, dist_comm] using hp_dist_a
      have hsin_le : Real.sin ε₀ ≤ 1 := Real.sin_le_one _
      have hsub_pos : 0 < ρ₀ - 1 / C := by
        have h1 : 0 < (ρ₀ - 1 / C) * r * Real.sin ε₀ := lt_trans hs_pos hs_mul_sin
        exact pos_of_mul_pos_left (pos_of_mul_pos_left h1 hsin_ε₀.le) hr.le
      have hsub_r : (ρ₀ - 1 / C) * r ≤ ρ₀ * r := by
        linarith [hs_pos.le, show (ρ₀ - 1 / C) * r = ρ₀ * r - r / C by ring]
      have hmul_sin : (ρ₀ - 1 / C) * r * Real.sin ε₀ ≤ (ρ₀ - 1 / C) * r :=
        mul_le_of_le_one_right (mul_nonneg hsub_pos.le hr.le) hsin_le
      linarith [hs_mul_sin]
    have hed (u w v₃ : V) (htri' : IsTriangle T u w v₃)
        (hset' : ({u, w, v₃} : Finset V) = {i, j, k})
        (hp_cl : p ∈ φ '' closedSimplex T {u, w}) : p ∈ φ '' openSimplex T {u, w} := by
      obtain ⟨yp, hyp_cl, hyp_eq⟩ := hp_cl
      refine ⟨yp, ?_, hyp_eq⟩
      rw [mem_openSimplex_iff]
      refine Finset.Subset.antisymm hyp_cl fun z hz ↦ ?_
      by_contra hz_not
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have hsupp_sub : yp.1.support ⊆ ({if z = u then w else u} : Finset V) := by
        intro q hq
        have := hyp_cl hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases hz with rfl | rfl
        · simp only [↓reduceIte]
          rcases this with rfl | rfl
          · exact absurd hq hz_not
          · rfl
        · simp only [htri'.1.symm, ↓reduceIte]
          rcases this with rfl | rfl
          · rfl
          · exact absurd hq hz_not
      have hsum := Realization.sum_eq_one T yp
      rw [Finsupp.sum, Finset.sum_subset hsupp_sub
        (fun q _ hq ↦ Finsupp.notMem_support_iff.mp hq), Finset.sum_singleton] at hsum
      have hyp_vtx := (Realization.eq_vertex_iff T yp (if z = u then w else u)).mpr hsum
      rw [hyp_vtx] at hyp_eq
      apply hnot_vtx (if z = u then w else u)
      · rw [← hset']; split_ifs <;> simp
      · exact hyp_eq.symm
    rcases hp_edges with ⟨y, (hy | hy) | hy, hy_eq⟩
    · exact ⟨i, j, k, htri, rfl, hed i j k htri rfl ⟨y, hy, hy_eq⟩⟩
    · exact ⟨j, k, i, htri.rot, by ext; simp; tauto, hed j k i htri.rot (by ext; simp; tauto)
        ⟨y, hy, hy_eq⟩⟩
    · exact ⟨k, i, j, htri.rot', by ext; simp; tauto, hed k i j htri.rot' (by ext; simp; tauto)
        ⟨y, hy, hy_eq⟩⟩
  obtain ⟨u, w, v₃, htri₁, hset₁, hp_open⟩ := hp_edge
  obtain ⟨w', -, htri₂, hall⟩ :=
    exists_other_triangle_of_mem_interior_range hsurf hφ htri₁ hp_open hp_int
  have hp_seg : p ∈ segment ℝ (φ (T.vertex u)) (φ (T.vertex w)) := by
    rw [← hφ.image_closedSimplex_of_adj htri₁.adj_12]
    obtain ⟨yp, hyp, hyp_eq⟩ := hp_open
    exact ⟨yp, openSimplex_subset_closedSimplex T _ hyp, hyp_eq⟩
  have hp_seg_rev : p ∈ segment ℝ (φ (T.vertex w)) (φ (T.vertex u)) :=
    segment_symm ℝ (φ (T.vertex u)) (φ (T.vertex w)) ▸ hp_seg
  have hp_norm_ge {v : V} (hv : v ∈ ({i, j, k} : Finset V)) :
      (ρ₀ - 1 / C) * r ≤ ‖p - φ (T.vertex v)‖ := by
    have h1 := hv_bd v hv
    have h2 : dist (φ (T.vertex a)) (φ (T.vertex v)) ≤
        dist (φ (T.vertex a)) p + dist p (φ (T.vertex v)) := dist_triangle _ _ _
    rw [← dist_eq_norm, dist_comm p (φ (T.vertex v))]
    have : ρ₀ * r - r / C = (ρ₀ - 1 / C) * r := by ring
    linarith [hp_dist_a, dist_comm p (φ (T.vertex a)), dist_comm (φ (T.vertex v)) p]
  have hu_in_ijk : u ∈ ({i, j, k} : Finset V) := by rw [← hset₁]; simp
  have hw_in_ijk : w ∈ ({i, j, k} : Finset V) := by rw [← hset₁]; simp
  set s : ℝ := (ρ₀ - 1 / C) * r * Real.sin ε₀
  have hs_pos' : 0 < s := lt_trans hs_pos hs_mul_sin
  have hs_edge₁ : s ≤ Metric.infDist p (segment ℝ (φ (T.vertex u)) (φ (T.vertex v₃))) :=
    (mul_le_mul_of_nonneg_right (hp_norm_ge hu_in_ijk) hsin_ε₀.le).trans
      (dist_point_edge_ge_of_uniformlyNondegenerate hφ hnd₀ htri₁ hp_seg)
  have hs_edge₂ : s ≤ Metric.infDist p (segment ℝ (φ (T.vertex w)) (φ (T.vertex v₃))) :=
    (mul_le_mul_of_nonneg_right (hp_norm_ge hw_in_ijk) hsin_ε₀.le).trans
      (dist_point_edge_ge_of_uniformlyNondegenerate hφ hnd₀ htri₁.swap_12 hp_seg_rev)
  have hs_edge₃ : s ≤ Metric.infDist p (segment ℝ (φ (T.vertex u)) (φ (T.vertex w'))) :=
    (mul_le_mul_of_nonneg_right (hp_norm_ge hu_in_ijk) hsin_ε₀.le).trans
      (dist_point_edge_ge_of_uniformlyNondegenerate hφ hnd₀ htri₂ hp_seg)
  have hs_edge₄ : s ≤ Metric.infDist p (segment ℝ (φ (T.vertex w)) (φ (T.vertex w'))) :=
    (mul_le_mul_of_nonneg_right (hp_norm_ge hw_in_ijk) hsin_ε₀.le).trans
      (dist_point_edge_ge_of_uniformlyNondegenerate hφ hnd₀ htri₂.swap_12 hp_seg_rev)
  have hball_ps_rng : Metric.ball p s ⊆ Set.range φ := by
    intro q hq
    apply hball
    rw [Metric.mem_ball] at hq ⊢
    calc dist q (φ (T.vertex a)) ≤ dist q p + dist p (φ (T.vertex a)) := dist_triangle _ _ _
      _ < s + r / C := add_lt_add hq hp_dist_a
      _ ≤ r := hs_lt_r
  have hdiam_cov := open_ball_subset_two_triangles_of_edge hsurf hφ htri₁ htri₂ hall hp_open hs_pos'
    hball_ps_rng hs_edge₁ hs_edge₂ hs_edge₃ hs_edge₄
  have ha_in_ps : φ (T.vertex a) ∈ Metric.ball p s := by
    rw [Metric.mem_ball, dist_comm]; exact lt_trans hp_dist_a hs_mul_sin
  obtain ⟨ya, hya_un, hya_eq⟩ := hdiam_cov ha_in_ps
  have hya_a := hφ.injective hya_eq; subst hya_a
  have hya_supp : a ∈ ({u, w, v₃} : Finset V) ∨ a ∈ ({u, w, w'} : Finset V) := by
    rcases hya_un with h1 | h2
    · exact Or.inl (h1 (by simp [AbstractSimplicialComplex.support_vertex]))
    · exact Or.inr (h2 (by simp [AbstractSimplicialComplex.support_vertex]))
  rcases hya_supp with h1 | h2
  · rw [hset₁] at h1; exact ha_not_tri h1
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl
    · exact ha_not_tri (by rw [← hset₁]; simp)
    · exact ha_not_tri (by rw [← hset₁]; simp)
    · have hle_seg : s ≤ dist p (φ (T.vertex a)) :=
        hs_edge₃.trans (Metric.infDist_le_dist_of_mem (right_mem_segment ℝ _ _))
      linarith [hp_dist_a]

/-- Centered-ball form of `subcomplex_ball_subset_of_uniformlyNondegenerate` for an explicit center
`z₀ : ℂ` satisfying `φ (T.vertex a) = z₀`. -/
theorem subcomplex_ball_subset_of_uniformlyNondegenerate_center {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    {a : V} {z₀ : ℂ} (hz₀ : φ (T.vertex a) = z₀) {r : ℝ} (hr : 0 < r)
    (hstar : φ '' closedStar T a ⊆ Metric.ball z₀ r)
    (hball : Metric.ball z₀ r ⊆ Set.range φ) :
    Metric.ball z₀ (r / subcomplexBallConst ε) ⊆
      φ '' subcomplexPolyhedron T
        (inducedSubcomplex T {v : V | φ (T.vertex v) ∈ Metric.ball z₀ r}) := by
  subst hz₀
  exact subcomplex_ball_subset_of_uniformlyNondegenerate hsurf hφ hnd a hr hstar hball

/-- Explicit subcomplex ball-covering bound for planar geodesic homeomorphisms: if `φ` is an
`ε`-uniformly nondegenerate planar geodesic homeomorphism of a locally finite triangulated surface
`T` onto `ℂ` such that `φ '' closedStar T a ⊆ Metric.ball (φ (T.vertex a)) r` with `0 < r`, then
`Metric.ball (φ (T.vertex a)) (r / subcomplexBallConst ε)` is contained in the image under `φ` of
the polyhedron of the induced subcomplex on
`{v : V | φ (T.vertex v) ∈ Metric.ball (φ (T.vertex a)) r}`. -/
theorem subcomplex_ball_subset_of_geodesicHomeomorphism {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicHomeomorphism T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (a : V) {r : ℝ} (hr : 0 < r)
    (hstar : φ '' closedStar T a ⊆ Metric.ball (φ (T.vertex a)) r) :
    Metric.ball (φ (T.vertex a)) (r / subcomplexBallConst ε) ⊆
      φ '' subcomplexPolyhedron T
        (inducedSubcomplex T {v : V | φ (T.vertex v) ∈ Metric.ball (φ (T.vertex a)) r}) :=
  subcomplex_ball_subset_of_uniformlyNondegenerate hsurf hφ.isGeodesicEmbedding hnd a hr hstar
    fun y _ ↦ hφ.surjective y

/-- Centered-ball form of `subcomplex_ball_subset_of_geodesicHomeomorphism` for an explicit center
`z₀ : ℂ` satisfying `φ (T.vertex a) = z₀`. -/
theorem subcomplex_ball_subset_of_geodesicHomeomorphism_center {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicHomeomorphism T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    {a : V} {z₀ : ℂ} (hz₀ : φ (T.vertex a) = z₀) {r : ℝ} (hr : 0 < r)
    (hstar : φ '' closedStar T a ⊆ Metric.ball z₀ r) :
    Metric.ball z₀ (r / subcomplexBallConst ε) ⊆
      φ '' subcomplexPolyhedron T
        (inducedSubcomplex T {v : V | φ (T.vertex v) ∈ Metric.ball z₀ r}) := by
  subst hz₀
  exact subcomplex_ball_subset_of_geodesicHomeomorphism hsurf hφ hnd a hr hstar

/-- Two-sided disk sandwich for the subcomplex induced by vertices in `Metric.ball z₀ r` under an
`ε`-uniformly nondegenerate planar geodesic embedding covering `Metric.ball z₀ r` around
`z₀ = φ (T.vertex a)`: the subcomplex is a sub-precomplex of `T`, its `φ`-image covers
`Metric.ball z₀ (r / subcomplexBallConst ε)`, and its `φ`-image is contained in `Metric.ball z₀ r`.
-/
theorem subcomplex_ball_sandwich_of_uniformlyNondegenerate {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    {a : V} {z₀ : ℂ} (hz₀ : φ (T.vertex a) = z₀) {r : ℝ} (hr : 0 < r)
    (hstar : φ '' closedStar T a ⊆ Metric.ball z₀ r)
    (hball : Metric.ball z₀ r ⊆ Set.range φ) :
    let T₀ := inducedSubcomplex T {v : V | φ (T.vertex v) ∈ Metric.ball z₀ r}
    T₀ ≤ T.toPreAbstractSimplicialComplex ∧
      Metric.ball z₀ (r / subcomplexBallConst ε) ⊆ φ '' subcomplexPolyhedron T T₀ ∧
      φ '' subcomplexPolyhedron T T₀ ⊆ Metric.ball z₀ r :=
  ⟨inducedSubcomplex_le T _,
   subcomplex_ball_subset_of_uniformlyNondegenerate_center hsurf hφ hnd hz₀ hr hstar hball,
   image_subcomplexPolyhedron_inducedSubcomplex_subset_convex hsurf.1 hφ (convex_ball z₀ r)
     fun _ hv ↦ hv⟩

/-- Two-sided disk sandwich for the subcomplex induced by vertices in `Metric.ball z₀ r` under an
`ε`-uniformly nondegenerate planar geodesic homeomorphism onto `ℂ` around `z₀ = φ (T.vertex a)`. -/
theorem subcomplex_ball_sandwich_of_geodesicHomeomorphism {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → ℂ} (hφ : IsGeodesicHomeomorphism T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    {a : V} {z₀ : ℂ} (hz₀ : φ (T.vertex a) = z₀) {r : ℝ} (hr : 0 < r)
    (hstar : φ '' closedStar T a ⊆ Metric.ball z₀ r) :
    let T₀ := inducedSubcomplex T {v : V | φ (T.vertex v) ∈ Metric.ball z₀ r}
    T₀ ≤ T.toPreAbstractSimplicialComplex ∧
      Metric.ball z₀ (r / subcomplexBallConst ε) ⊆ φ '' subcomplexPolyhedron T T₀ ∧
      φ '' subcomplexPolyhedron T T₀ ⊆ Metric.ball z₀ r :=
  subcomplex_ball_sandwich_of_uniformlyNondegenerate hsurf hφ.isGeodesicEmbedding hnd hz₀ hr hstar
    fun y _ ↦ hφ.surjective y

/-- Universal subcomplex ball-containment estimate for `ε`-uniformly nondegenerate planar geodesic
embeddings of locally finite triangulated surfaces: for every `ε > 0`, there exists a constant
`C > 1` depending only on `ε` such that whenever `φ : T.Realization → ℂ` is an `ε`-uniformly
nondegenerate geodesic embedding of a locally finite surface `T`, `a : V`, `0 < r`,
`φ '' closedStar T a ⊆ Metric.ball (φ (T.vertex a)) r`, and
`Metric.ball (φ (T.vertex a)) r ⊆ Set.range φ`, the shrunken disk
`Metric.ball (φ (T.vertex a)) (r / C)` is covered by the `φ`-image of the polyhedron of the
induced subcomplex on `{v : V | φ (T.vertex v) ∈ Metric.ball (φ (T.vertex a)) r}`. -/
theorem exists_subcomplex_ball_const_of_uniformlyNondegenerate (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 < C ∧ ∀ {V : Type*} {T : AbstractSimplicialComplex V},
      IsLocallyFiniteSurface T →
      ∀ {φ : T.Realization → ℂ}, IsGeodesicEmbedding T φ →
      IsUniformlyNondegenerate T (inducedMetric T φ) ε →
      ∀ (a : V) {r : ℝ}, 0 < r →
        φ '' closedStar T a ⊆ Metric.ball (φ (T.vertex a)) r →
        Metric.ball (φ (T.vertex a)) r ⊆ Set.range φ →
        Metric.ball (φ (T.vertex a)) (r / C) ⊆
          φ '' subcomplexPolyhedron T
            (inducedSubcomplex T {v : V | φ (T.vertex v) ∈ Metric.ball (φ (T.vertex a)) r}) :=
  ⟨subcomplexBallConst ε, one_lt_subcomplexBallConst hε,
    fun {_} _ hsurf _ hφ hnd a _ hr hstar hball ↦
      subcomplex_ball_subset_of_uniformlyNondegenerate hsurf hφ hnd a hr hstar hball⟩

/-- Universal subcomplex ball-containment estimate for `ε`-uniformly nondegenerate planar geodesic
homeomorphisms of locally finite triangulated surfaces: for every `ε > 0`, there exists a constant
`C > 1` depending only on `ε` such that whenever `φ : T.Realization → ℂ` is an `ε`-uniformly
nondegenerate geodesic homeomorphism of a locally finite surface `T`, `a : V`, `0 < r`, and
`φ '' closedStar T a ⊆ Metric.ball (φ (T.vertex a)) r`, the shrunken disk
`Metric.ball (φ (T.vertex a)) (r / C)` is covered by the `φ`-image of the polyhedron of the
induced subcomplex on `{v : V | φ (T.vertex v) ∈ Metric.ball (φ (T.vertex a)) r}`. -/
theorem exists_subcomplex_ball_const_of_geodesicHomeomorphism (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 < C ∧ ∀ {V : Type*} {T : AbstractSimplicialComplex V},
      IsLocallyFiniteSurface T →
      ∀ {φ : T.Realization → ℂ}, IsGeodesicHomeomorphism T φ →
      IsUniformlyNondegenerate T (inducedMetric T φ) ε →
      ∀ (a : V) {r : ℝ}, 0 < r →
        φ '' closedStar T a ⊆ Metric.ball (φ (T.vertex a)) r →
        Metric.ball (φ (T.vertex a)) (r / C) ⊆
          φ '' subcomplexPolyhedron T
            (inducedSubcomplex T {v : V | φ (T.vertex v) ∈ Metric.ball (φ (T.vertex a)) r}) :=
  ⟨subcomplexBallConst ε, one_lt_subcomplexBallConst hε,
    fun {_} _ hsurf _ hφ hnd a _ hr hstar ↦
      subcomplex_ball_subset_of_geodesicHomeomorphism hsurf hφ hnd a hr hstar⟩

end SubcomplexBallProof

end Papers.arxiv_2208_04304
