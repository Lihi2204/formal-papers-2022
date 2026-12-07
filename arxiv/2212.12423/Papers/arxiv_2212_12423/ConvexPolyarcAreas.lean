module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Circular
   Figures in Elamite Mathematics", arXiv:2212.12423 (v2), https://arxiv.org/abs/2212.12423.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12423.PlanarWedgeArea

import Mathlib.Algebra.Order.Round

/-!
# Planar Lebesgue Area of Regular Convex Polyarcs

Exact planar Lebesgue measure (`volume.real`) formula `measureReal_regularConvexPolyarc` for
Section 2.2 and general inscribed regular `n`-gon decomposition (Section 2.2,
Figure 1d, and Remark 1) of Nasser Heydari and Kazuo Muroi, *Circular Figures in Elamite
Mathematics* (`arXiv:2212.12423v2`), in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2212_12423.measureReal_regularConvexPolyarc`: exact area
  `volume.real (regularConvexPolyarc n c r θ₀) = convexPolyarcArea n r`.
* `Papers.arxiv_2212_12423.convexPolyarcInradius`,
  `Papers.arxiv_2212_12423.convexPolyarcInradius_def`,
  `Papers.arxiv_2212_12423.convexPolyarcInradius_pos`: circumradius
  `R_v = (r / √2) * (√(1 + cos(π/n)^2) - cos(π/n))` of the inscribed regular `n`-gon.
* `Papers.arxiv_2212_12423.convexPolyarcInscribedPolygon_hull_subset_and_area`: inscribed regular
  `n`-gon `Polygon.regular n c R_v (θ₀ + π + π/n)` inside `regularConvexPolyarc n c r θ₀`,
  vertex disk bounds, hull area, and complement area identity (Figure 1d, Remark 1).
-/

public section

namespace Papers.arxiv_2212_12423

open EuclideanGeometry MeasureTheory Metric Polygon Set
open scoped Real RealInnerProductSpace

/-! ### Area of a Regular Convex Polyarc (`\S 2.2`, ) -/

section ConvexPolyarcArea

private lemma isClosed_planarWedge (φ : ℝ) : IsClosed (planarWedge φ) := by
  rw [planarWedge_def]
  exact isClosed_le (continuous_norm.mul continuous_const) (PiLp.continuous_apply 2 _ 0)

private lemma mem_planarRot_planarWedge_iff (ψ φ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarRot ψ '' planarWedge φ ↔ ‖p‖ * Real.cos φ ≤ ⟪unitDir ψ, p⟫ := by
  have himg : p ∈ planarRot ψ '' planarWedge φ ↔ (planarRot ψ).symm p ∈ planarWedge φ := by
    simp only [Set.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩; rw [(planarRot ψ).symm_apply_apply]; exact hq
    · intro hp; exact ⟨(planarRot ψ).symm p, hp, (planarRot ψ).apply_symm_apply p⟩
  rw [himg, mem_planarWedge_iff, (planarRot ψ).symm.norm_map]
  have h0 : ((planarRot ψ).symm p) 0 = ⟪unitDir ψ, p⟫ := by
    have h1 : ((planarRot ψ).symm p) 0 = ⟪unitDir 0, (planarRot ψ).symm p⟫ := by
      rw [inner_fin2, unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero]; ring
    rw [h1, ← (planarRot ψ).inner_map_map, (planarRot ψ).apply_symm_apply, planarRot_unitDir,
      add_zero]
  rw [h0]

private lemma voronoi_wedge_cover {n : ℕ} (hn : 2 ≤ n) (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ k : Fin n, p ∈ planarRot (2 * Real.pi * (k : ℕ) / n + Real.pi) ''
      planarWedge (Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases exists_polar_unitDir p with ⟨φ, hp⟩
  by_cases hp0 : p = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [mem_planarRot_planarWedge_iff, hp0]; simp
  · set t := (φ - Real.pi) * n / (2 * Real.pi)
    set m : ℤ := round t
    have hmt : |t - (m : ℝ)| ≤ 1 / 2 := abs_sub_round t
    have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
    have hmod_lt : m % (n : ℤ) < n := Int.emod_lt_of_pos m (by omega)
    set k : Fin n := ⟨(m % (n : ℤ)).toNat, by omega⟩
    refine ⟨k, ?_⟩
    rw [mem_planarRot_planarWedge_iff, hp, norm_smul, norm_unitDir, mul_one,
      Real.norm_of_nonneg (norm_nonneg p), inner_smul_right, inner_unitDir_unitDir]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg p)
    set q : ℤ := m / (n : ℤ)
    have hmq : (m : ℝ) = (q : ℝ) * n + (k : ℕ) := by
      have hk_int : ((k : ℕ) : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hcast : ((k : ℕ) : ℤ) + (n : ℤ) * q = m := by
        rw [hk_int]; exact Int.emod_add_mul_ediv m n
      have hcastR : (((k : ℕ) : ℤ) + (n : ℤ) * q : ℝ) = (m : ℝ) := by exact_mod_cast hcast
      push_cast at hcastR; linarith
    have hang : 2 * Real.pi * (k : ℕ) / n + Real.pi - φ =
        2 * Real.pi * ((m : ℝ) - t) / n - (q : ℝ) * (2 * Real.pi) := by
      have ht_eq : φ = Real.pi + 2 * Real.pi * t / n := by
        dsimp only [t]; field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
      rw [ht_eq, hmq]; field_simp [hn_pos.ne']; ring
    rw [hang, Real.cos_sub_int_mul_two_pi, ← Real.cos_abs (2 * Real.pi * ((m : ℝ) - t) / n)]
    have habs_le : |2 * Real.pi * ((m : ℝ) - t) / n| ≤ Real.pi / n := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hn_pos,
        abs_sub_comm, div_le_div_iff_of_pos_right hn_pos]
      nlinarith [Real.pi_pos]
    have hpin_le : Real.pi / n ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpin_le habs_le

private lemma voronoi_wedge_maximality {n : ℕ} (hn : 2 ≤ n) {k j : Fin n}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ planarRot (2 * Real.pi * (k : ℕ) / n + Real.pi) '' planarWedge (Real.pi / n)) :
    ⟪unitDir (2 * Real.pi * (j : ℕ) / n + Real.pi), p⟫ ≤
      ⟪unitDir (2 * Real.pi * (k : ℕ) / n + Real.pi), p⟫ := by
  by_cases hjk : j = k
  · simp [hjk]
  by_cases hp0 : p = 0
  · simp [hp0]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  rcases exists_polar_unitDir p with ⟨φ, hp_eq⟩
  rw [mem_planarRot_planarWedge_iff, hp_eq, norm_smul, norm_unitDir, mul_one,
    Real.norm_of_nonneg (norm_nonneg p), inner_smul_right, inner_unitDir_unitDir] at hp
  have hcos_ge := le_of_mul_le_mul_left hp hnorm_pos
  rw [hp_eq, inner_smul_right, inner_smul_right, inner_unitDir_unitDir, inner_unitDir_unitDir]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg p)
  set ψk := 2 * Real.pi * (k : ℕ) / n + Real.pi
  set ψj := 2 * Real.pi * (j : ℕ) / n + Real.pi
  set qk : ℤ := round ((ψk - φ) / (2 * Real.pi))
  set qj : ℤ := round ((ψj - φ) / (2 * Real.pi))
  set γ := (ψk - φ) - (qk : ℝ) * (2 * Real.pi)
  set δ := (ψj - φ) - (qj : ℝ) * (2 * Real.pi)
  have hγ_abs : |γ| ≤ Real.pi := by
    have hr : |(ψk - φ) / (2 * Real.pi) - (qk : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hγ_eq : γ = ((ψk - φ) / (2 * Real.pi) - (qk : ℝ)) * (2 * Real.pi) := by
      dsimp only [γ]; field_simp [Real.pi_ne_zero]
    rw [hγ_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hδ_abs : |δ| ≤ Real.pi := by
    have hr : |(ψj - φ) / (2 * Real.pi) - (qj : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hδ_eq : δ = ((ψj - φ) / (2 * Real.pi) - (qj : ℝ)) * (2 * Real.pi) := by
      dsimp only [δ]; field_simp [Real.pi_ne_zero]
    rw [hδ_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hcosγ : Real.cos (Real.pi / n) ≤ Real.cos |γ| := by
    rw [Real.cos_abs]; simpa only [γ, Real.cos_sub_int_mul_two_pi] using hcos_ge
  have hγ_le : |γ| ≤ Real.pi / n := by
    by_contra hlt; push Not at hlt
    have hlt_cos := Real.strictAntiOn_cos
      ⟨by positivity, div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))⟩
      ⟨abs_nonneg _, hγ_abs⟩ hlt
    linarith
  set z : ℤ := (j : ℤ) - (k : ℤ) + (n : ℤ) * (qk - qj)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hdiv : (j : ℤ) - (k : ℤ) = (n : ℤ) * (qj - qk) := by dsimp only [z] at hz0; linarith
    have hlt : |(j : ℤ) - (k : ℤ)| < (n : ℤ) := by rw [abs_lt]; constructor <;> omega
    by_cases hq : qj - qk = 0
    · rw [hq, mul_zero] at hdiv; exact hjk (Fin.ext (by omega))
    · have h1 : (1 : ℤ) ≤ |qj - qk| := Int.one_le_abs hq
      have h2 : |(j : ℤ) - (k : ℤ)| = (n : ℤ) * |qj - qk| := by
        rw [hdiv, abs_mul, abs_of_pos (by omega : (0 : ℤ) < n)]
      nlinarith
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
  have hdiff : δ - γ = 2 * Real.pi / n * (z : ℝ) := by
    dsimp only [δ, γ, ψj, ψk, z]; push_cast; field_simp [hn_pos.ne']; ring
  have hdiff_ge : 2 * Real.pi / n ≤ |δ - γ| := by
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / n)]
    nlinarith [div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hn_pos]
  have hγ_le_δ : |γ| ≤ |δ| := by
    have htri : |δ - γ| ≤ |δ| + |γ| := abs_sub δ γ
    have h2 : 2 * Real.pi / n = 2 * (Real.pi / n) := by ring
    linarith
  have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hδ_abs hγ_le_δ
  simpa only [δ, γ, Real.cos_abs, Real.cos_sub_int_mul_two_pi] using hcos_le

private lemma unitDir_regular_ne {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j ≠ k) :
    unitDir (2 * Real.pi * (j : ℕ) / n + Real.pi) ≠
      unitDir (2 * Real.pi * (k : ℕ) / n + Real.pi) := by
  intro heq
  have hnorm : ‖unitDir (2 * Real.pi * (j : ℕ) / n + Real.pi) -
      unitDir (2 * Real.pi * (k : ℕ) / n + Real.pi)‖ = 0 := by rw [heq, sub_self, norm_zero]
  rw [norm_sub_unitDir] at hnorm
  have hsin0 : Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / n) = 0 := by
    rw [show (2 * Real.pi * (j : ℕ) / n + Real.pi - (2 * Real.pi * (k : ℕ) / n + Real.pi)) / 2 =
      Real.pi * ((j : ℝ) - (k : ℝ)) / n by ring] at hnorm
    exact abs_eq_zero.mp (by linarith)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpos_sin : ∀ a b : Fin n, a.1 < b.1 →
      0 < Real.sin (Real.pi * ((b : ℝ) - (a : ℝ)) / n) := fun a b hab ↦ by
    have hltR : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hab
    have hbR : (b.1 : ℝ) < n := by exact_mod_cast b.2
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (by linarith)) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr
        (by nlinarith [Real.pi_pos, show (0 : ℝ) ≤ a.1 from Nat.cast_nonneg _]))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · rw [show Real.pi * ((j : ℝ) - (k : ℝ)) / n = -(Real.pi * ((k : ℝ) - (j : ℝ)) / n) by ring,
      Real.sin_neg, neg_eq_zero] at hsin0
    exact (hpos_sin j k hlt).ne' hsin0
  · exact (hpos_sin k j hgt).ne' hsin0

/-- Exact planar Lebesgue area of a regular convex polyarc (`\S 2.2`, ):
`volume.real (regularConvexPolyarc n c r θ₀) = convexPolyarcArea n r`. -/
theorem measureReal_regularConvexPolyarc {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    volume.real (regularConvexPolyarc n c r θ₀) = convexPolyarcArea n r := by
  set d := r / Real.sqrt 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd : 0 < d := div_pos hr hsqrt2_pos
  have hdr : d < r := (div_lt_iff₀ hsqrt2_pos).mpr (by nlinarith)
  have hreg_v : ∀ k : Fin n,
      Polygon.regular n c d θ₀ k = c + planarRot θ₀ (Polygon.regular n 0 d 0 k) :=
    fun k ↦ regular_eq_vadd_planarRot n c d θ₀ k
  have hred : regularConvexPolyarc n c r θ₀ =
      (fun p ↦ c + p) '' (planarRot θ₀ '' regularConvexPolyarc n 0 r 0) := by
    ext q
    simp only [regularConvexPolyarc_def, Set.mem_image, Set.mem_iInter, Metric.mem_closedBall]
    constructor
    · intro hq
      refine ⟨planarRot θ₀ ((planarRot θ₀).symm (q - c)),
        ⟨(planarRot θ₀).symm (q - c), fun k ↦ ?_, rfl⟩,
        by rw [(planarRot θ₀).apply_symm_apply]; abel⟩
      have hdist : dist ((planarRot θ₀).symm (q - c)) (Polygon.regular n 0 d 0 k) =
          dist q (Polygon.regular n c d θ₀ k) := by
        rw [hreg_v k, dist_eq_norm, dist_eq_norm, ← (planarRot θ₀).norm_map,
          map_sub, (planarRot θ₀).apply_symm_apply]
        congr 1; abel
      exact hdist ▸ hq k
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩ k
      have hk := hp k
      have hdist : dist (c + planarRot θ₀ p) (Polygon.regular n c d θ₀ k) =
          dist p (Polygon.regular n 0 d 0 k) := by
        rw [hreg_v k, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
          ← map_sub, (planarRot θ₀).norm_map]
      exact hdist ▸ hk
  rw [hred, volume_real_vadd_image, volume_real_planarRot_image]
  set Q := regularConvexPolyarc n 0 r 0
  set C : Fin n → EuclideanSpace ℝ (Fin 2) := fun k ↦ Polygon.regular n 0 d 0 k
  set ψ : Fin n → ℝ := fun k ↦ 2 * Real.pi * (k : ℕ) / n + Real.pi
  set W : Fin n → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ planarRot (ψ k) '' planarWedge (Real.pi / n)
  have hC_eq : ∀ k : Fin n, C k = (-d) • unitDir (ψ k) := fun k ↦ by
    ext i; fin_cases i <;>
      simp [C, ψ, regular_apply_eq, unitDir_apply_zero, unitDir_apply_one,
        Real.cos_add_pi, Real.sin_add_pi]
  have hpiece_eq : ∀ k : Fin n, Q ∩ W k = Metric.closedBall (C k) r ∩ W k := fun k ↦ by
    refine Set.Subset.antisymm (Set.inter_subset_inter_left (W k) (Set.iInter_subset _ k)) ?_
    intro p ⟨hpC, hpW⟩
    refine ⟨?_, hpW⟩
    rw [show Q = ⋂ j : Fin n, Metric.closedBall (C j) r from regularConvexPolyarc_def n 0 r 0,
      Set.mem_iInter]
    intro j
    rw [Metric.mem_closedBall] at hpC ⊢
    have hmax := voronoi_wedge_maximality hn (j := j) hpW
    have hmax' : ⟪p, unitDir (ψ j)⟫ ≤ ⟪p, unitDir (ψ k)⟫ := by
      dsimp only [ψ]
      rw [← real_inner_comm p, ← real_inner_comm p]
      exact hmax
    have hnormC : ∀ m : Fin n, ‖C m‖ = d := fun m ↦ by
      rw [hC_eq, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hd]
    have hsq : dist p (C j) ^ 2 ≤ dist p (C k) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hnormC j, hnormC k,
        hC_eq j, hC_eq k, inner_smul_right, inner_smul_right]
      nlinarith
    have hle : dist p (C j) ≤ dist p (C k) :=
      le_of_sq_le_sq hsq (dist_nonneg (x := p) (y := C k))
    exact hle.trans hpC
  have hQ_cov : Q = ⋃ k ∈ (Finset.univ : Finset (Fin n)), (Q ∩ W k) := by
    ext p
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hp ↦ let ⟨k, hk⟩ := voronoi_wedge_cover hn p; ⟨k, hp, hk⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
  have hW_closed : ∀ k : Fin n, IsClosed (W k) := fun k ↦
    (planarRot (ψ k)).toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp
      (isClosed_planarWedge (Real.pi / n))
  have hQ_closed : IsClosed Q := isClosed_iInter fun _ ↦ Metric.isClosed_closedBall
  have hQ_fin : volume Q ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall _ r).measure_lt_top.ne
    (measure_mono (Set.iInter_subset _ ⟨0, by omega⟩))
  have hvol_Q : volume.real Q = ∑ k : Fin n, volume.real (Metric.closedBall (C k) r ∩ W k) := by
    conv_lhs => rw [hQ_cov]
    rw [measureReal_biUnion_of_inter_null Finset.univ _
      (fun k _ ↦ hQ_closed.measurableSet.inter (hW_closed k).measurableSet)
      (fun k _ ↦ ne_top_of_le_ne_top hQ_fin (measure_mono Set.inter_subset_left))
      (fun j _ k _ hjk ↦ ?_)]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hpiece_eq k]
    · have hne : unitDir (ψ j) 0 - unitDir (ψ k) 0 ≠ 0 ∨
          unitDir (ψ j) 1 - unitDir (ψ k) 1 ≠ 0 := by
        by_contra hboth; push Not at hboth; apply unitDir_regular_ne hn hjk
        ext i; fin_cases i <;> exact sub_eq_zero.mp (by tauto)
      refine measure_mono_null (fun p ⟨⟨_, hpj⟩, ⟨_, hpk⟩⟩ ↦ ?_) (volume_ker_linear_eq_zero hne)
      have heq := le_antisymm (voronoi_wedge_maximality hn hpk) (voronoi_wedge_maximality hn hpj)
      rw [inner_fin2, inner_fin2] at heq
      change (unitDir (ψ j) 0 - unitDir (ψ k) 0) * p 0 +
        (unitDir (ψ j) 1 - unitDir (ψ k) 1) * p 1 = 0
      linarith
  have hpiece_rot : ∀ k : Fin n,
      volume.real (Metric.closedBall (C k) r ∩ W k) =
        volume.real (Metric.closedBall (planarPoint (-d) 0) r ∩ planarWedge (Real.pi / n)) := by
    intro k
    have himg : planarRot (ψ k) ''
        (Metric.closedBall (planarPoint (-d) 0) r ∩ planarWedge (Real.pi / n)) =
        Metric.closedBall (C k) r ∩ W k := by
      rw [Set.image_inter (planarRot (ψ k)).injective]
      congr 1
      have hpt : planarRot (ψ k) (planarPoint (-d) 0) = C k := by
        have h0 : planarPoint (-d) 0 = (-d) • unitDir 0 := by
          ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one,
            planarPoint_apply_zero, planarPoint_apply_one]
        rw [h0, map_smul, planarRot_unitDir, add_zero, hC_eq]
      ext q
      simp only [Set.mem_image, Metric.mem_closedBall]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [← hpt, dist_eq_norm, ← map_sub, (planarRot (ψ k)).norm_map, ← dist_eq_norm]
        exact hp
      · intro hq
        refine ⟨(planarRot (ψ k)).symm q, ?_, (planarRot (ψ k)).apply_symm_apply q⟩
        rw [dist_eq_norm, ← (planarRot (ψ k)).norm_map, map_sub,
          (planarRot (ψ k)).apply_symm_apply, hpt, ← dist_eq_norm]
        exact hq
    rw [← himg, volume_real_planarRot_image]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hφ0 : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
  have hφ : Real.pi / n ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  rw [hvol_Q, Finset.sum_congr rfl fun k _ ↦ hpiece_rot k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, measureReal_closedBall_inter_planarWedge hd hdr hφ0 hφ,
    convexPolyarcArea_def]
  set φ := Real.pi / n
  set S := Real.sqrt (1 + Real.cos φ ^ 2)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_simp : Real.sqrt (r ^ 2 - d ^ 2 * Real.sin φ ^ 2) = r / Real.sqrt 2 * S := by
    have hrad : r ^ 2 - d ^ 2 * Real.sin φ ^ 2 = (r / Real.sqrt 2) ^ 2 * (1 + Real.cos φ ^ 2) := by
      dsimp only [d]; rw [div_pow, hsq2]; nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  have hsin2φ : Real.sin (2 * Real.pi / n) = 2 * Real.sin φ * Real.cos φ := by
    rw [show 2 * Real.pi / n = 2 * φ by dsimp only [φ]; ring, Real.sin_two_mul]
  have harg : (Real.sqrt (r ^ 2 - d ^ 2 * Real.sin φ ^ 2) - d * Real.cos φ) * Real.sin φ / r =
      1 / Real.sqrt 2 * Real.sin φ * S - 1 / (2 * Real.sqrt 2) * Real.sin (2 * Real.pi / n) := by
    rw [hsqrt_simp, hsin2φ]; dsimp only [d]; field_simp [hr.ne', hsqrt2_pos.ne']
  have hlin : d * (Real.sqrt (r ^ 2 - d ^ 2 * Real.sin φ ^ 2) - d * Real.cos φ) * Real.sin φ =
      (1 / 2 * Real.sin φ * S - 1 / 4 * Real.sin (2 * Real.pi / n)) * r ^ 2 := by
    rw [hsqrt_simp, hsin2φ]
    dsimp only [d]
    have hmul : (r / Real.sqrt 2) * (r / Real.sqrt 2) = r ^ 2 / 2 := by
      rw [← sq, div_pow, hsq2]
    calc (r / Real.sqrt 2) * (r / Real.sqrt 2 * S - (r / Real.sqrt 2) * Real.cos φ) * Real.sin φ
        = ((r / Real.sqrt 2) * (r / Real.sqrt 2)) *
            (Real.sin φ * S - Real.sin φ * Real.cos φ) := by ring
      _ = (r ^ 2 / 2) * (Real.sin φ * S - Real.sin φ * Real.cos φ) := by rw [hmul]
      _ = (1 / 2 * Real.sin φ * S - 1 / 4 * (2 * Real.sin φ * Real.cos φ)) * r ^ 2 := by ring
  rw [harg, hlin]
  ring

end ConvexPolyarcArea

/-! ### Inscribed Regular n-Gon (`\S 2.2`, Figure 1d, Remark 1) -/

section InscribedRegularPolygon

/-- Circumradius `R_v = (r / √2) * (√(1 + cos(π/n)^2) - cos(π/n))` of the inscribed regular
`n`-gon of `regularConvexPolyarc n c r θ₀` (`\S 2.2`, Figure 1d). -/
noncomputable def convexPolyarcInradius (n : ℕ) (r : ℝ) : ℝ :=
  r / Real.sqrt 2 * (Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) - Real.cos (Real.pi / n))

/-- Definitional unfolding of `convexPolyarcInradius`. -/
theorem convexPolyarcInradius_def (n : ℕ) (r : ℝ) :
    convexPolyarcInradius n r =
      r / Real.sqrt 2 *
        (Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) - Real.cos (Real.pi / n)) := by
  rfl

/-- Positivity of `convexPolyarcInradius n r` for `3 ≤ n` and `0 < r` (`\S 2.2`, Figure 1d). -/
theorem convexPolyarcInradius_pos {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < convexPolyarcInradius n r := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcos_nn : 0 ≤ Real.cos (Real.pi / n) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos], ?_⟩
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      (by exact_mod_cast (by omega : 2 ≤ n))
  have hlt : Real.cos (Real.pi / n) < Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) :=
    calc Real.cos (Real.pi / n)
        = Real.sqrt (Real.cos (Real.pi / n) ^ 2) := (Real.sqrt_sq hcos_nn).symm
      _ < Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [convexPolyarcInradius_def]
  exact mul_pos (div_pos hr (Real.sqrt_pos.mpr two_pos)) (sub_pos.mpr hlt)

private lemma cos_odd_pi_div_le_cos_pi_div {n : ℕ} (hn : 3 ≤ n) (m : ℤ) :
    Real.cos (((2 * m + 1 : ℤ) : ℝ) * (Real.pi / n)) ≤ Real.cos (Real.pi / n) := by
  have hnZ : (0 : ℤ) < 2 * n := by omega
  set q : ℤ := (2 * m + 1) / (2 * (n : ℤ))
  set t : ℤ := (2 * m + 1) % (2 * (n : ℤ))
  have ht_nn : 0 ≤ t := Int.emod_nonneg _ hnZ.ne'
  have ht_lt : t < 2 * (n : ℤ) := Int.emod_lt_of_pos _ hnZ
  have hdiv_eq : 2 * m + 1 = t + 2 * (n : ℤ) * q :=
    (Int.emod_add_mul_ediv (2 * m + 1) (2 * (n : ℤ))).symm
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_add] at hdiv_eq
    have h2 : 2 * m + 1 = 2 * ((n : ℤ) * q) := by linarith
    omega
  have ht_pos : 1 ≤ t := by omega
  have ht_le : t ≤ 2 * (n : ℤ) - 1 := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpin_nn : 0 ≤ Real.pi / n := by positivity
  have hang : ((2 * m + 1 : ℤ) : ℝ) * (Real.pi / n) =
      (t : ℝ) * (Real.pi / n) + (q : ℝ) * (2 * Real.pi) := by
    have hR : ((2 * m + 1 : ℤ) : ℝ) = (t : ℝ) + 2 * (n : ℝ) * (q : ℝ) := by
      exact_mod_cast hdiv_eq
    rw [hR]
    field_simp [hn_pos.ne']
  rw [hang, Real.cos_add_int_mul_two_pi]
  by_cases htn : t ≤ (n : ℤ)
  · have hge : Real.pi / n ≤ (t : ℝ) * (Real.pi / n) :=
      le_mul_of_one_le_left hpin_nn (by exact_mod_cast ht_pos)
    have hle : (t : ℝ) * (Real.pi / n) ≤ Real.pi := by
      calc (t : ℝ) * (Real.pi / n) ≤ (n : ℝ) * (Real.pi / n) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast htn) hpin_nn
        _ = Real.pi := mul_div_cancel₀ Real.pi hn_pos.ne'
    exact Real.cos_le_cos_of_nonneg_of_le_pi hpin_nn hle hge
  · set s : ℤ := 2 * (n : ℤ) - t
    have hs_pos : 1 ≤ s := by omega
    have hs_le : s ≤ (n : ℤ) := by omega
    have hs_eq : (t : ℝ) * (Real.pi / n) = 2 * Real.pi - (s : ℝ) * (Real.pi / n) := by
      have hsR : (s : ℝ) = 2 * (n : ℝ) - (t : ℝ) := by exact_mod_cast rfl
      rw [hsR]
      field_simp [hn_pos.ne']
      ring
    rw [hs_eq, Real.cos_two_pi_sub]
    have hge : Real.pi / n ≤ (s : ℝ) * (Real.pi / n) :=
      le_mul_of_one_le_left hpin_nn (by exact_mod_cast hs_pos)
    have hle : (s : ℝ) * (Real.pi / n) ≤ Real.pi := by
      calc (s : ℝ) * (Real.pi / n) ≤ (n : ℝ) * (Real.pi / n) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hs_le) hpin_nn
        _ = Real.pi := mul_div_cancel₀ Real.pi hn_pos.ne'
    exact Real.cos_le_cos_of_nonneg_of_le_pi hpin_nn hle hge

/-- General inscribed regular `n`-gon decomposition of `regularConvexPolyarc n c r θ₀` for
`3 ≤ n` (`\S 2.2`, line 287, Figure 1d; Remark 1, line 803): for `Rv := convexPolyarcInradius n r`
and `poly := Polygon.regular n c Rv (θ₀ + Real.pi + Real.pi / n)`, we have `0 < Rv`, every vertex
of `poly` lies within distance `r` of every disk center of `regularConvexPolyarc n c r θ₀`,
`poly.hull ℝ ⊆ regularConvexPolyarc n c r θ₀`, `poly.hull ℝ` has positive planar Lebesgue area
`(n : ℝ) / 2 * Rv ^ 2 * Real.sin (2 * Real.pi / n)`, and the complement of the inscribed `n`-gon
has area `convexPolyarcArea n r - volume.real (poly.hull ℝ)`. -/
theorem convexPolyarcInscribedPolygon_hull_subset_and_area {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    let Rv := convexPolyarcInradius n r
    let poly := Polygon.regular n c Rv (θ₀ + Real.pi + Real.pi / n)
    0 < Rv ∧
      (∀ j k : Fin n, dist (poly j) (Polygon.regular n c (r / Real.sqrt 2) θ₀ k) ≤ r) ∧
      poly.hull ℝ ⊆ regularConvexPolyarc n c r θ₀ ∧
      volume.real (poly.hull ℝ) = (n : ℝ) / 2 * Rv ^ 2 * Real.sin (2 * Real.pi / n) ∧
      volume.real (regularConvexPolyarc n c r θ₀ \ poly.hull ℝ) =
        convexPolyarcArea n r - volume.real (poly.hull ℝ) ∧
      0 < volume.real (poly.hull ℝ) := by
  dsimp only
  set Rv := convexPolyarcInradius n r
  set poly := Polygon.regular n c Rv (θ₀ + Real.pi + Real.pi / n)
  have hRv_pos : 0 < Rv := convexPolyarcInradius_pos hn hr
  set d := r / Real.sqrt 2
  set φ := Real.pi / n
  have hd_pos : 0 < d := div_pos hr (Real.sqrt_pos.mpr two_pos)
  have hcircle : (Rv * Real.cos φ + d) ^ 2 + (Rv * Real.sin φ) ^ 2 = r ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hS : Real.sqrt (1 + Real.cos φ ^ 2) ^ 2 = 1 + Real.cos φ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hd_sq : d ^ 2 = r ^ 2 / 2 := by dsimp only [d]; rw [div_pow, h2]
    have hRv_eq : Rv = d * (Real.sqrt (1 + Real.cos φ ^ 2) - Real.cos φ) :=
      convexPolyarcInradius_def n r
    calc (Rv * Real.cos φ + d) ^ 2 + (Rv * Real.sin φ) ^ 2
        = Rv ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + 2 * Rv * d * Real.cos φ + d ^ 2 := by
            ring
      _ = Rv ^ 2 * 1 + 2 * Rv * d * Real.cos φ + d ^ 2 := by
            rw [Real.cos_sq_add_sin_sq]
      _ = d ^ 2 * ((Real.sqrt (1 + Real.cos φ ^ 2) - Real.cos φ) ^ 2 +
            2 * (Real.sqrt (1 + Real.cos φ ^ 2) - Real.cos φ) * Real.cos φ + 1) := by
            rw [hRv_eq]; ring
      _ = d ^ 2 * (Real.sqrt (1 + Real.cos φ ^ 2) ^ 2 - Real.cos φ ^ 2 + 1) := by ring
      _ = (r ^ 2 / 2) * (1 + Real.cos φ ^ 2 - Real.cos φ ^ 2 + 1) := by rw [hd_sq, hS]
      _ = r ^ 2 := by ring
  have hquad : Rv ^ 2 + d ^ 2 + 2 * Rv * d * Real.cos φ = r ^ 2 := by
    calc Rv ^ 2 + d ^ 2 + 2 * Rv * d * Real.cos φ
        = Rv ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + 2 * Rv * d * Real.cos φ + d ^ 2 := by
            rw [Real.cos_sq_add_sin_sq]; ring
      _ = (Rv * Real.cos φ + d) ^ 2 + (Rv * Real.sin φ) ^ 2 := by ring
      _ = r ^ 2 := hcircle
  have hdist : ∀ j k : Fin n,
      dist (poly j) (Polygon.regular n c d θ₀ k) ≤ r := by
    intro j k
    refine (sq_le_sq₀ dist_nonneg hr.le).mp ?_
    have hj_eq : poly j - c =
        Rv • unitDir (θ₀ + Real.pi + φ + 2 * Real.pi * (j : ℕ) / n) := by
      rw [show poly j = c + Rv • unitDir (θ₀ + Real.pi + φ + 2 * Real.pi * (j : ℕ) / n) from
        regular_apply_eq n c Rv (θ₀ + Real.pi + φ) j, add_sub_cancel_left]
    have hk_eq : Polygon.regular n c d θ₀ k - c =
        d • unitDir (θ₀ + 2 * Real.pi * (k : ℕ) / n) := by
      rw [show Polygon.regular n c d θ₀ k =
        c + d • unitDir (θ₀ + 2 * Real.pi * (k : ℕ) / n) from
        regular_apply_eq n c d θ₀ k, add_sub_cancel_left]
    have hdiff : poly j - Polygon.regular n c d θ₀ k =
        (poly j - c) - (Polygon.regular n c d θ₀ k - c) := by abel
    have hnorm1 : ‖poly j - c‖ = Rv := by
      rw [hj_eq, norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg hRv_pos.le]
    have hnorm2 : ‖Polygon.regular n c d θ₀ k - c‖ = d := by
      rw [hk_eq, norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg hd_pos.le]
    have hinner : ⟪poly j - c, Polygon.regular n c d θ₀ k - c⟫ =
        -(Rv * d * Real.cos (((2 * ((j : ℤ) - (k : ℤ)) + 1 : ℤ) : ℝ) * φ)) := by
      rw [hj_eq, hk_eq, real_inner_smul_left, real_inner_smul_right, inner_unitDir_unitDir]
      have hang : (θ₀ + Real.pi + φ + 2 * Real.pi * (j : ℕ) / n) -
            (θ₀ + 2 * Real.pi * (k : ℕ) / n) =
          (((2 * ((j : ℤ) - (k : ℤ)) + 1 : ℤ) : ℝ) * φ) + Real.pi := by
        dsimp only [φ]
        push_cast
        ring
      rw [hang, Real.cos_add_pi]
      ring
    have hcos_le := cos_odd_pi_div_le_cos_pi_div hn ((j : ℤ) - (k : ℤ))
    rw [dist_eq_norm, hdiff, norm_sub_sq_real, hnorm1, hnorm2, hinner]
    have hbound := mul_le_mul_of_nonneg_left hcos_le (by positivity : 0 ≤ 2 * Rv * d)
    linarith
  have hhull_sub : poly.hull ℝ ⊆ regularConvexPolyarc n c r θ₀ := by
    rw [Polygon.hull_def]
    refine convexHull_min ?_ (regularConvexPolyarc_convex n c r θ₀)
    rintro _ ⟨j, rfl⟩
    rw [regularConvexPolyarc_def, Set.mem_iInter]
    intro k
    rw [Metric.mem_closedBall]
    exact hdist j k
  have harea : volume.real (poly.hull ℝ) =
      (n : ℝ) / 2 * Rv ^ 2 * Real.sin (2 * Real.pi / n) := by
    rw [Polygon.measureReal_hull_regular hn c hRv_pos (θ₀ + Real.pi + Real.pi / n),
      Polygon.signedArea_regular]
    ring
  have hpoly_compact : IsCompact (poly.hull ℝ) := by
    rw [Polygon.hull_def, Polygon.vertexSet_def]
    exact (Set.finite_range poly.vertices).isCompact_convexHull (𝕜 := ℝ)
  have hpoly_meas : MeasurableSet (poly.hull ℝ) := hpoly_compact.isClosed.measurableSet
  have hQ_fin : volume (regularConvexPolyarc n c r θ₀) ≠ ⊤ :=
    (isCompact_regularConvexPolyarc (by omega : 1 ≤ n) c r θ₀).measure_lt_top.ne
  have hsdiff :
      volume.real (regularConvexPolyarc n c r θ₀ \ poly.hull ℝ) =
        convexPolyarcArea n r - volume.real (poly.hull ℝ) := by
    rw [MeasureTheory.measureReal_sdiff hhull_sub hpoly_meas hQ_fin,
      measureReal_regularConvexPolyarc (by omega : 2 ≤ n) c hr θ₀]
  have harea_pos : 0 < volume.real (poly.hull ℝ) := by
    rw [harea]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hsin_pos : 0 < Real.sin (2 * Real.pi / n) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hn_pos) ?_
      rw [div_lt_iff₀ hn_pos]
      nlinarith [Real.pi_pos]
    positivity
  exact ⟨hRv_pos, hdist, hhull_sub, harea, hsdiff, harea_pos⟩

end InscribedRegularPolygon

end Papers.arxiv_2212_12423
