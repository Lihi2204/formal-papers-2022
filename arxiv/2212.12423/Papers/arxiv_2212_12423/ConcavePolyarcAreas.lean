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

import Mathlib.Algebra.Field.GeomSum

/-!
# Planar Lebesgue Area of Regular Concave Polyarcs

Exact planar Lebesgue measure (`volume.real`) formulas `measureReal_regularConcavePolyarc` and
`measureReal_regularConcavePolyarc_of_arc` for Section 2.1 of Nasser Heydari
and Kazuo Muroi, *Circular Figures in Elamite Mathematics* (`arXiv:2212.12423v2`), proving
`volume.real (regularConcavePolyarc n c r θ₀) = concavePolyarcArea n (concaveInteriorAngle n * r)`
and `volume.real (regularConcavePolyarc n c (concaveRadius n a) θ₀) = concavePolyarcArea n a`
in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace Papers.arxiv_2212_12423

open EuclideanGeometry MeasureTheory Metric Polygon Set
open scoped Real RealInnerProductSpace

/-! ### Area of a Regular Concave Polyarc (`\S 2.1`, ) -/

section ConcavePolyarcArea

private lemma sin_pi_div_le_abs_sin_chord {n : ℕ} (hn : 3 ≤ n) {j k : Fin n} (hjk : j ≠ k) :
    Real.sin (Real.pi / n) ≤ |Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / n)| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcase : ∀ a b : Fin n, a.1 < b.1 →
      Real.sin (Real.pi / n) ≤ |Real.sin (Real.pi * ((b : ℝ) - (a : ℝ)) / n)| := by
    intro a b hab
    set x := Real.pi * ((b : ℝ) - (a : ℝ)) / n
    have hba1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : ((a.1 + 1 : ℕ) : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hab
      push_cast at this; linarith
    have hban : (b : ℝ) - (a : ℝ) ≤ (n : ℝ) - 1 := by
      have : ((b.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast b.2
      push_cast at this; linarith [show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg _]
    have hx_lo : Real.pi / n ≤ x := by
      rw [show x = Real.pi * ((b : ℝ) - (a : ℝ)) / n from rfl, div_le_div_iff_of_pos_right hn_pos]
      nlinarith [Real.pi_pos]
    have hx_hi : x ≤ Real.pi - Real.pi / n := by
      have : Real.pi - Real.pi / n = Real.pi * ((n : ℝ) - 1) / n := by field_simp [hn_pos.ne']
      rw [this, show x = Real.pi * ((b : ℝ) - (a : ℝ)) / n from rfl,
        div_le_div_iff_of_pos_right hn_pos]
      nlinarith [Real.pi_pos]
    have hsin_le : Real.sin (Real.pi / n) ≤ Real.sin x := by
      by_cases hx2 : x ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos]) hx2 hx_lo
      · push Not at hx2
        rw [← Real.sin_pi_sub x]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos]) (by linarith) (by linarith)
    exact hsin_le.trans (le_abs_self _)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · rw [show Real.pi * ((j : ℝ) - (k : ℝ)) / n = -(Real.pi * ((k : ℝ) - (j : ℝ)) / n) by ring,
      Real.sin_neg, abs_neg]
    exact hcase j k hlt
  · exact hcase k j hgt

private lemma dist_concaveCenter_zero_ge_two_mul {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    {j k : Fin n} (hjk : j ≠ k) :
    2 * r ≤ dist (Polygon.regular n 0 (concaveCenterRadius n r) 0 j)
      (Polygon.regular n 0 (concaveCenterRadius n r) 0 k) := by
  set R := concaveCenterRadius n r
  have hR : 0 < R := concaveCenterRadius_pos hn hr
  have hdiff : Polygon.regular n 0 R 0 j - Polygon.regular n 0 R 0 k =
      R • (unitDir (2 * Real.pi * (j : ℕ) / n) - unitDir (2 * Real.pi * (k : ℕ) / n)) := by
    simp only [regular_apply_eq, zero_add, smul_sub]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hR.le, norm_sub_unitDir]
  have hang : (2 * Real.pi * (j : ℕ) / n - 2 * Real.pi * (k : ℕ) / n) / 2 =
      Real.pi * ((j : ℝ) - (k : ℝ)) / n := by ring
  rw [hang]
  have hsin := sin_pi_div_le_abs_sin_chord hn hjk
  have hRmul : R * Real.sin (Real.pi / n) = r := div_mul_cancel₀ r (sin_pi_div_pos hn).ne'
  nlinarith

private lemma zero_mem_hull_regular_zero {n : ℕ} (hn : 3 ≤ n) (R : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (Polygon.regular n 0 R 0).hull ℝ := by
  set P := Polygon.regular n 0 R 0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let ζ : ℂ := Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have hre : 2 * Real.pi / n = (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa using this
    have hmn : (m : ℝ) * n = 1 := by
      have h1 : (2 * Real.pi) * (1 - (m : ℝ) * n) = 0 := by
        have : 2 * Real.pi = (m : ℝ) * (2 * Real.pi) * n := (div_eq_iff hn_pos.ne').mp hre
        linarith
      linarith [(mul_eq_zero.mp h1).resolve_left (by positivity)]
    have hmint : m * (n : ℤ) = 1 := by exact_mod_cast hmn
    have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨m, by linarith⟩
    omega
  have hζn : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((2 * Real.pi / n : ℝ) * Complex.I) = 2 * Real.pi * Complex.I := by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hnC]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hsum_exp : ∑ j : Fin n, Complex.exp (((2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) * Complex.I) =
      0 := by
    have hterm : ∀ j : Fin n,
        Complex.exp (((2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) * Complex.I) = ζ ^ (j : ℕ) := by
      intro j; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j) n, geom_sum_eq hζ_ne, hζn, sub_self,
      zero_div]
  have hsum_u : ∑ j : Fin n, unitDir (2 * Real.pi * (j : ℕ) / n) = 0 := by
    have hcos : ∑ j : Fin n, Real.cos (2 * Real.pi * (j : ℕ) / n) = 0 := by
      have hre : (∑ j : Fin n, Complex.exp (((2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) *
          Complex.I)).re = 0 := by rw [hsum_exp, Complex.zero_re]
      simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re] using hre
    have hsin : ∑ j : Fin n, Real.sin (2 * Real.pi * (j : ℕ) / n) = 0 := by
      have him : (∑ j : Fin n, Complex.exp (((2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) *
          Complex.I)).im = 0 := by rw [hsum_exp, Complex.zero_im]
      simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im] using him
    ext i; fin_cases i
    · simp [unitDir_apply_zero, hcos]
    · simp [unitDir_apply_one, hsin]
  have hsum_w : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hcm : (Finset.univ : Finset (Fin n)).centerMass (fun _ ↦ (n : ℝ)⁻¹) P.vertices = 0 := by
    rw [(Finset.univ : Finset (Fin n)).centerMass_eq_of_sum_1 P.vertices hsum_w]
    simp only [P, regular_apply_eq, zero_add, smul_smul, ← Finset.smul_sum, hsum_u, smul_zero]
  rw [← hcm, Polygon.hull_def]
  exact (Finset.univ : Finset (Fin n)).centerMass_mem_convexHull
    (fun _ _ ↦ by positivity) (by rw [hsum_w]; exact zero_lt_one) (fun j _ ↦ ⟨j, rfl⟩)

private lemma barycentric_mem_hull_regular_zero {n : ℕ} (hn : 3 ≤ n) {r x y : ℝ}
    (hr : 0 < r) (hxy : x ^ 2 + y ^ 2 ≤ r ^ 2)
    (hcone : |y| * Real.sin (Real.pi / n) ≤ x * Real.cos (Real.pi / n)) :
    planarPoint (concaveCenterRadius n r - x) y ∈
      (Polygon.regular n 0 (concaveCenterRadius n r) 0).hull ℝ := by
  set R := concaveCenterRadius n r
  set P := Polygon.regular n 0 R 0
  set s := Real.sin (Real.pi / n)
  set t := Real.cos (Real.pi / n)
  have hs_pos : 0 < s := sin_pi_div_pos hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht_pos : 0 < t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos],
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 2 < n))⟩
  have hst : s ^ 2 + t ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi / n)
  have hRs : R * s = r := div_mul_cancel₀ r hs_pos.ne'
  set k0 : Fin n := ⟨0, by omega⟩
  set k1 : Fin n := ⟨1, by omega⟩
  set kn1 : Fin n := ⟨n - 1, by omega⟩
  set mp := (2⁻¹ : ℝ) • (P k0 + P k1)
  set mm := (2⁻¹ : ℝ) • (P k0 + P kn1)
  have hmp_mem : mp ∈ P.hull ℝ := by
    have := P.convex_hull ℝ (P.apply_mem_hull ℝ k0) (P.apply_mem_hull ℝ k1)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simpa only [mp, smul_add] using this
  have hmm_mem : mm ∈ P.hull ℝ := by
    have := P.convex_hull ℝ (P.apply_mem_hull ℝ k0) (P.apply_mem_hull ℝ kn1)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simpa only [mm, smul_add] using this
  have hcos2 : 1 - Real.cos (2 * Real.pi / n) = 2 * s ^ 2 := by
    have := Real.cos_two_mul' (Real.pi / n)
    rw [show 2 * (Real.pi / n) = 2 * Real.pi / n by ring] at this; nlinarith [hst]
  have hsin2 : Real.sin (2 * Real.pi / n) = 2 * s * t := by
    rw [show 2 * Real.pi / n = 2 * (Real.pi / n) by ring, Real.sin_two_mul]
  have hPk0 : P k0 = planarPoint R 0 := by
    ext i; fin_cases i
    · change P k0 0 = (planarPoint R 0) 0
      simp [P, k0, regular_apply_eq, unitDir_apply_zero, planarPoint_apply_zero]
    · change P k0 1 = (planarPoint R 0) 1
      simp [P, k0, regular_apply_eq, unitDir_apply_one, planarPoint_apply_one]
  have hmp_coords : mp = planarPoint (R - r * s) (r * t) := by
    ext i; fin_cases i
    · change mp 0 = (planarPoint (R - r * s) (r * t)) 0
      simp only [mp, P, k0, k1, regular_apply_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, mul_one, unitDir_apply_zero,
        Real.cos_zero, planarPoint_apply_zero]
      nlinarith [hcos2, hRs]
    · change mp 1 = (planarPoint (R - r * s) (r * t)) 1
      simp only [mp, P, k0, k1, regular_apply_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, mul_one, unitDir_apply_one,
        Real.sin_zero, planarPoint_apply_one, add_zero]
      rw [hsin2]
      calc 2⁻¹ * (R * (2 * s * t))
          = (R * s) * t := by ring
        _ = r * t := by rw [hRs]
  have hmm_coords : mm = planarPoint (R - r * s) (-(r * t)) := by
    have hang : 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / n = 2 * Real.pi - 2 * Real.pi / n := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_pos.ne']
    have hcos_kn1 : Real.cos (2 * Real.pi * ((n - 1 : ℕ) : ℝ) / n) =
        Real.cos (2 * Real.pi / n) := by
      rw [hang, Real.cos_two_pi_sub]
    have hsin_kn1 : Real.sin (2 * Real.pi * ((n - 1 : ℕ) : ℝ) / n) =
        -Real.sin (2 * Real.pi / n) := by
      rw [hang, Real.sin_two_pi_sub]
    ext i; fin_cases i
    · change mm 0 = (planarPoint (R - r * s) (-(r * t))) 0
      simp only [mm, P, k0, kn1, regular_apply_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        zero_add, Nat.cast_zero, mul_zero, zero_div, unitDir_apply_zero, Real.cos_zero, hcos_kn1,
        planarPoint_apply_zero]
      nlinarith [hcos2, hRs]
    · change mm 1 = (planarPoint (R - r * s) (-(r * t))) 1
      simp only [mm, P, k0, kn1, regular_apply_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        zero_add, Nat.cast_zero, mul_zero, zero_div, unitDir_apply_one, Real.sin_zero, hsin_kn1,
        planarPoint_apply_one, add_zero]
      rw [hsin2]
      calc 2⁻¹ * (R * -(2 * s * t))
          = -((R * s) * t) := by ring
        _ = -(r * t) := by rw [hRs]
  have hcs : x * s + |y| * t ≤ r := by
    have hsq : (x * s + |y| * t) ^ 2 ≤ r ^ 2 := by
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      have hmul1 : (x ^ 2 + y ^ 2) * (s ^ 2 + t ^ 2) ≤ r ^ 2 := by
        rw [hst, mul_one]; exact hxy
      have hid : (x * s + |y| * t) ^ 2 =
          (x ^ 2 + y ^ 2) * (s ^ 2 + t ^ 2) - (x * t - |y| * s) ^ 2 := by
        calc (x * s + |y| * t) ^ 2
            = (x ^ 2 + |y| ^ 2) * (s ^ 2 + t ^ 2) - (x * t - |y| * s) ^ 2 := by ring
          _ = (x ^ 2 + y ^ 2) * (s ^ 2 + t ^ 2) - (x * t - |y| * s) ^ 2 := by rw [hy2]
      have hsq_nn : 0 ≤ (x * t - |y| * s) ^ 2 := sq_nonneg _
      linarith
    nlinarith [hr, mul_nonneg (abs_nonneg y) ht_pos.le]
  set m := if 0 ≤ y then mp else mm
  have hm_mem : m ∈ P.hull ℝ := by dsimp only [m]; split_ifs <;> assumption
  set b := |y| / (r * t)
  set w := s * (x * t - |y| * s) / (r * t)
  set a := 1 - b - w
  have hrt : 0 < r * t := mul_pos hr ht_pos
  have hb0 : 0 ≤ b := div_nonneg (abs_nonneg y) hrt.le
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg hs_pos.le (by linarith)) hrt.le
  have hbw : b + w = (x * s + |y| * t) / r := by
    dsimp only [b, w]; field_simp [hr.ne', ht_pos.ne']
    calc |y| + s * (t * x - |y| * s)
        = |y| * (s ^ 2 + t ^ 2) + s * (t * x - |y| * s) := by rw [hst, mul_one]
      _ = t * (s * x + |y| * t) := by ring
  have ha0 : 0 ≤ a := by
    dsimp only [a]; rw [show 1 - b - w = 1 - (b + w) by ring, hbw, sub_nonneg, div_le_one hr]
    exact hcs
  have hcomb : a • P k0 + b • m + w • (0 : EuclideanSpace ℝ (Fin 2)) = planarPoint (R - x) y := by
    have hm0 : m 0 = R - r * s := by
      dsimp only [m]; split_ifs <;> simp [hmp_coords, hmm_coords, planarPoint_apply_zero]
    have hm1 : b * m 1 = y := by
      dsimp only [m, b]; split_ifs with hy
      · rw [hmp_coords, planarPoint_apply_one, abs_of_nonneg hy]; field_simp [hr.ne', ht_pos.ne']
      · push Not at hy
        rw [hmm_coords, planarPoint_apply_one, abs_of_neg hy]; field_simp [hr.ne', ht_pos.ne']
    ext i; fin_cases i
    · change (a • P k0 + b • m + w • (0 : EuclideanSpace ℝ (Fin 2))) 0 = (planarPoint (R - x) y) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
        add_zero, hPk0, planarPoint_apply_zero, hm0]
      dsimp only [a, b, w]; field_simp [hr.ne', ht_pos.ne']; rw [← hRs]; ring
    · change (a • P k0 + b • m + w • (0 : EuclideanSpace ℝ (Fin 2))) 1 = (planarPoint (R - x) y) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
        add_zero, hPk0, planarPoint_apply_one, zero_add, hm1]
  have hp_tri := mem_convexHull_triple ha0 hb0 hw0 (by ring) hcomb
  exact convexHull_min
    (by rintro z (rfl | rfl | rfl)
        · exact P.apply_mem_hull ℝ k0
        · exact hm_mem
        · exact zero_mem_hull_regular_zero hn R)
    (P.convex_hull ℝ) hp_tri

private lemma hull_regular_zero_inter_closedBall_zero {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    let R := concaveCenterRadius n r
    let P := Polygon.regular n 0 R 0
    let k0 : Fin n := ⟨0, by omega⟩
    P.hull ℝ ∩ Metric.closedBall (P k0) r =
      annularSector (P k0) 0 r Real.pi (concaveInteriorAngle n) := by
  intro R P k0
  set s := Real.sin (Real.pi / n)
  set t := Real.cos (Real.pi / n)
  have hR : 0 < R := concaveCenterRadius_pos hn hr
  have hs_pos : 0 < s := sin_pi_div_pos hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht_pos : 0 < t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos],
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 2 < n))⟩
  have hst : s ^ 2 + t ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi / n)
  have hcos_half : Real.cos (concaveInteriorAngle n / 2) = s := by
    have hang : concaveInteriorAngle n / 2 = Real.pi / 2 - Real.pi / n := by
      rw [concaveInteriorAngle_def]; field_simp [hn_pos.ne']
    rw [hang, Real.cos_pi_div_two_sub]
  have hPk0 : P k0 = planarPoint R 0 := by
    ext i; fin_cases i <;> simp [P, k0, regular_apply_eq, unitDir_apply_zero, unitDir_apply_one,
      planarPoint_apply_zero, planarPoint_apply_one]
  apply Set.Subset.antisymm
  · intro p ⟨hpH, hpB⟩
    rw [mem_annularSector_iff, hcos_half]
    refine ⟨dist_nonneg, hpB, ?_⟩
    have hverts : P.vertexSet ⊆
        {q : EuclideanSpace ℝ (Fin 2) | ‖q - P k0‖ * s ≤ ⟪unitDir Real.pi, q - P k0⟫} := by
      rintro _ ⟨j, rfl⟩
      change ‖P j - P k0‖ * s ≤ ⟪unitDir Real.pi, P j - P k0⟫
      by_cases hjk : j = k0
      · simp [hjk]
      · set αj := 2 * Real.pi * (j : ℕ) / n
        have hdiff : P j - P k0 = R • (unitDir αj - unitDir 0) := by
          simp only [P, k0, regular_apply_eq, αj, zero_add, Nat.cast_zero, mul_zero, zero_div,
            smul_sub]
        have hnorm : ‖P j - P k0‖ = 2 * R * |Real.sin (αj / 2)| := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg hR.le, norm_sub_unitDir, sub_zero]; ring
        have hinner : ⟪unitDir Real.pi, P j - P k0⟫ = 2 * R * Real.sin (αj / 2) ^ 2 := by
          rw [hdiff, inner_smul_right, inner_sub_right, inner_unitDir_unitDir,
            inner_unitDir_unitDir, sub_zero, Real.cos_pi, Real.cos_pi_sub]
          have hcos := Real.cos_two_mul' (αj / 2)
          rw [show 2 * (αj / 2) = αj by ring] at hcos
          nlinarith [Real.sin_sq_add_cos_sq (αj / 2)]
        have hang : αj / 2 = Real.pi * ((j : ℝ) - (k0 : ℝ)) / n := by
          dsimp only [αj, k0]; simp; ring
        rw [hnorm, hinner, hang, ← sq_abs]
        have hle := sin_pi_div_le_abs_sin_chord hn hjk
        have habs_nn : 0 ≤ |Real.sin (Real.pi * ((j : ℝ) - (k0 : ℝ)) / n)| := abs_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg (by positivity : 0 ≤ 2 * R) habs_nn)]
    rw [Polygon.hull_def] at hpH
    exact convexHull_min hverts (convex_cone (P k0) (unitDir Real.pi) hs_pos.le) hpH
  · intro p hp
    rw [mem_annularSector_iff, hcos_half] at hp
    refine ⟨?_, hp.2.1⟩
    set x := R - p 0
    set y := p 1
    have hinner_eq : ⟪unitDir Real.pi, p - P k0⟫ = x := by
      rw [inner_fin2, unitDir_apply_zero, unitDir_apply_one, Real.cos_pi, Real.sin_pi, hPk0]
      simp [x, planarPoint_apply_zero, planarPoint_apply_one]
    have hnorm_eq : ‖p - P k0‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [norm_sq_fin2, hPk0]; simp [x, y, planarPoint_apply_zero, planarPoint_apply_one]; ring
    have hxy_le : x ^ 2 + y ^ 2 ≤ r ^ 2 := by
      rw [← hnorm_eq]; have := hp.2.1; rw [dist_eq_norm] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have hx_nn : 0 ≤ x := by
      rw [← hinner_eq]; exact le_trans (mul_nonneg (norm_nonneg _) hs_pos.le) hp.2.2
    have hcone_xy : |y| * s ≤ x * t := by
      have hsq : (x ^ 2 + y ^ 2) * s ^ 2 ≤ x ^ 2 := by
        rw [← hnorm_eq, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hs_pos.le) (hinner_eq ▸ hp.2.2) 2
      have hsq2 : (|y| * s) ^ 2 ≤ (x * t) ^ 2 := by
        rw [mul_pow, sq_abs, mul_pow]; nlinarith [hst]
      nlinarith [mul_nonneg (abs_nonneg y) hs_pos.le, mul_nonneg hx_nn ht_pos.le]
    have hp_eq : p = planarPoint (R - x) y := by
      ext i; fin_cases i
      · simp [x, planarPoint_apply_zero]
      · simp [y, planarPoint_apply_one]
    rw [hp_eq]
    exact barycentric_mem_hull_regular_zero hn hr hxy_le hcone_xy

/-- Exact planar Lebesgue area of a regular concave polyarc (`\S 2.1`, ):
`volume.real (regularConcavePolyarc n c r θ₀) = concavePolyarcArea n (concaveInteriorAngle n * r)`.
-/
theorem measureReal_regularConcavePolyarc {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    volume.real (regularConcavePolyarc n c r θ₀) =
      concavePolyarcArea n (concaveInteriorAngle n * r) := by
  set R := concaveCenterRadius n r
  have hred : regularConcavePolyarc n c r θ₀ =
      (fun p ↦ c + p) '' (planarRot θ₀ '' regularConcavePolyarc n 0 r 0) := by
    let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (planarRot θ₀).toLinearMap.toAffineMap + AffineMap.const ℝ _ c
    have hf_apply : ∀ p, f p = c + planarRot θ₀ p := fun p ↦ by simp [f, add_comm]
    have hf_vert : f '' (Polygon.regular n 0 R 0).vertexSet =
        (Polygon.regular n c R θ₀).vertexSet := by
      ext q; simp only [Set.mem_image, Polygon.vertexSet_def, Set.mem_range, hf_apply]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, regular_eq_vadd_planarRot n c R θ₀ k⟩
      · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, (regular_eq_vadd_planarRot n c R θ₀ k).symm⟩
    have hf_hull : f '' (Polygon.regular n 0 R 0).hull ℝ = (Polygon.regular n c R θ₀).hull ℝ := by
      rw [Polygon.hull_def, Polygon.hull_def, AffineMap.image_convexHull, hf_vert]
    have hf_inj : Function.Injective f := fun p q h ↦ by
      rw [hf_apply, hf_apply] at h; exact (planarRot θ₀).injective (add_left_cancel h)
    have hf_comp : (fun p ↦ c + p) '' (planarRot θ₀ '' regularConcavePolyarc n 0 r 0) =
        f '' regularConcavePolyarc n 0 r 0 := by
      ext q; simp only [Set.mem_image, hf_apply]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨planarRot θ₀ p, ⟨p, hp, rfl⟩, rfl⟩
    rw [hf_comp, regularConcavePolyarc_def, regularConcavePolyarc_def, Set.image_sdiff hf_inj,
      hf_hull, Set.image_iUnion]
    congr 1; ext q; simp only [Set.mem_iUnion, Set.mem_image, Metric.mem_ball, hf_apply]
    have hreg_v : ∀ k : Fin n,
        Polygon.regular n c R θ₀ k = c + planarRot θ₀ (Polygon.regular n 0 R 0 k) :=
      fun k ↦ regular_eq_vadd_planarRot n c R θ₀ k
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, (planarRot θ₀).symm (q - c), ?_, by rw [(planarRot θ₀).apply_symm_apply]; abel⟩
      have hdist : dist ((planarRot θ₀).symm (q - c)) (Polygon.regular n 0 R 0 k) =
          dist q (Polygon.regular n c R θ₀ k) := by
        rw [hreg_v k, dist_eq_norm, dist_eq_norm, ← (planarRot θ₀).norm_map,
          map_sub, (planarRot θ₀).apply_symm_apply]
        congr 1; abel
      exact hdist ▸ hk
    · rintro ⟨k, p, hp, rfl⟩
      refine ⟨k, ?_⟩
      have hdist : dist (c + planarRot θ₀ p) (Polygon.regular n c R θ₀ k) =
          dist p (Polygon.regular n 0 R 0 k) := by
        rw [hreg_v k, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
          ← map_sub, (planarRot θ₀).norm_map]
      exact hdist ▸ hp
  rw [hred, volume_real_vadd_image, volume_real_planarRot_image]
  set P := Polygon.regular n 0 R 0
  set H := P.hull ℝ
  have hH_compact : IsCompact H := by
    rw [show H = convexHull ℝ P.vertexSet from Polygon.hull_def ℝ P, Polygon.vertexSet_def]
    exact (Set.finite_range P.vertices).isCompact_convexHull (𝕜 := ℝ)
  have hH_meas : MeasurableSet H := hH_compact.isClosed.measurableSet
  have hH_fin : volume H ≠ ⊤ := hH_compact.measure_lt_top.ne
  have hset : regularConcavePolyarc n 0 r 0 = H \ ⋃ k : Fin n, (H ∩ Metric.ball (P k) r) := by
    rw [regularConcavePolyarc_def]; ext p
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, H, P, R]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨k, _, hk⟩ ↦ h2 ⟨k, hk⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨k, hk⟩ ↦ h2 ⟨k, h1, hk⟩⟩⟩
  have hsub : (⋃ k : Fin n, (H ∩ Metric.ball (P k) r)) ⊆ H :=
    Set.iUnion_subset fun _ ↦ Set.inter_subset_left
  have hunion_meas : MeasurableSet (⋃ k : Fin n, (H ∩ Metric.ball (P k) r)) :=
    MeasurableSet.iUnion fun _ ↦ hH_meas.inter Metric.isOpen_ball.measurableSet
  have hdiff : volume.real (regularConcavePolyarc n 0 r 0) =
      volume.real H - volume.real (⋃ k : Fin n, (H ∩ Metric.ball (P k) r)) := by
    rw [hset, Measure.real_def, Measure.real_def, Measure.real_def,
      measure_sdiff hsub hunion_meas.nullMeasurableSet
        (ne_top_of_le_ne_top hH_fin (measure_mono hsub)),
      ENNReal.toReal_sub_of_le (measure_mono hsub) hH_fin]
  have hsum : volume.real (⋃ k : Fin n, (H ∩ Metric.ball (P k) r)) =
      ∑ k : Fin n, volume.real (H ∩ Metric.ball (P k) r) := by
    rw [show (⋃ k : Fin n, (H ∩ Metric.ball (P k) r)) =
        ⋃ k ∈ (Finset.univ : Finset (Fin n)), (H ∩ Metric.ball (P k) r) by simp]
    refine measureReal_biUnion_of_inter_null Finset.univ _
      (fun _ _ ↦ hH_meas.inter Metric.isOpen_ball.measurableSet)
      (fun _ _ ↦ ne_top_of_le_ne_top hH_fin (measure_mono Set.inter_subset_left))
      (fun j _ k _ hjk ↦ ?_)
    have hdisj : (H ∩ Metric.ball (P j) r) ∩ (H ∩ Metric.ball (P k) r) = ∅ := by
      ext p; simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hpj⟩, ⟨_, hpk⟩⟩
      have h1 := dist_concaveCenter_zero_ge_two_mul hn hr hjk
      have h2 := dist_triangle (P j) p (P k)
      rw [dist_comm] at hpj; linarith
    rw [hdisj, measure_empty]
  have hpiece : ∀ k : Fin n,
      volume.real (H ∩ Metric.ball (P k) r) = concaveInteriorAngle n / 2 * r ^ 2 := by
    intro k
    have hvol_eq : volume (H ∩ Metric.ball (P k) r) = volume (H ∩ Metric.closedBall (P k) r) := by
      refine le_antisymm
        (measure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)) ?_
      have hcov : H ∩ Metric.closedBall (P k) r ⊆
          (H ∩ Metric.ball (P k) r) ∪ Metric.sphere (P k) r := by
        intro p ⟨hpH, hpC⟩
        by_cases hlt : dist p (P k) < r
        · exact Or.inl ⟨hpH, hlt⟩
        · exact Or.inr (le_antisymm hpC (not_lt.mp hlt))
      calc volume (H ∩ Metric.closedBall (P k) r)
          ≤ volume ((H ∩ Metric.ball (P k) r) ∪ Metric.sphere (P k) r) := measure_mono hcov
        _ ≤ volume (H ∩ Metric.ball (P k) r) + volume (Metric.sphere (P k) r) :=
            measure_union_le _ _
        _ = volume (H ∩ Metric.ball (P k) r) := by
            rw [Measure.addHaar_sphere volume (P k) r, add_zero]
    set θk := 2 * Real.pi * (k : ℕ) / n
    have hrot_P : ∀ j : Fin n, planarRot θk (P j) =
      P ⟨(j.1 + k.1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro j
      dsimp only [P]
      simp only [regular_apply_eq, zero_add, map_smul, planarRot_unitDir]
      congr 1
      by_cases hlt : j.1 + k.1 < n
      · have hmod : (j.1 + k.1) % n = j.1 + k.1 := Nat.mod_eq_of_lt hlt
        rw [hmod]; congr 1; dsimp only [θk]; push_cast; ring
      · have hsub_lt : j.1 + k.1 - n < n := by omega
        have hmod : (j.1 + k.1) % n = j.1 + k.1 - n := by
          conv_lhs =>
            rw [show j.1 + k.1 = n + (j.1 + k.1 - n) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt hsub_lt]
        rw [hmod, Nat.cast_sub (by omega : n ≤ j.1 + k.1), Nat.cast_add]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hang : θk + 2 * Real.pi * (j : ℕ) / n =
            2 * Real.pi * ((j.1 : ℝ) + (k.1 : ℝ) - n) / n + 2 * Real.pi := by
          dsimp only [θk]; field_simp [hn0]; ring
        rw [hang, unitDir_add_two_pi]
    have hrot_H : planarRot θk '' H = H := by
      have himg_conv := (planarRot θk).toLinearIsometry.toLinearMap.image_convexHull P.vertexSet
      change planarRot θk '' convexHull ℝ P.vertexSet =
        convexHull ℝ (planarRot θk '' P.vertexSet) at himg_conv
      rw [show H = convexHull ℝ P.vertexSet from Polygon.hull_def ℝ P, himg_conv]
      congr 1; ext q; simp only [Set.mem_image, Polygon.vertexSet_def, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨_, (hrot_P j).symm⟩
      · rintro ⟨j, rfl⟩
        refine ⟨P ⟨(j.1 + n - k.1) % n, Nat.mod_lt _ (by omega)⟩, ⟨_, rfl⟩, ?_⟩
        rw [hrot_P]; congr 1; ext; dsimp only
        rw [Nat.mod_add_mod, show j.1 + n - k.1 + k.1 = j.1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have himg : planarRot θk '' (H ∩ Metric.closedBall (P ⟨0, by omega⟩) r) =
        H ∩ Metric.closedBall (P k) r := by
      rw [Set.image_inter (planarRot θk).injective, hrot_H]
      congr 1; ext q
      simp only [Set.mem_image, Metric.mem_closedBall]
      have hPk : planarRot θk (P ⟨0, by omega⟩) = P k := by
        rw [hrot_P]; congr 1; ext; simp [Nat.mod_eq_of_lt k.2]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [← hPk, dist_eq_norm, ← map_sub, (planarRot θk).norm_map, ← dist_eq_norm]
        exact hp
      · intro hq
        refine ⟨(planarRot θk).symm q, ?_, (planarRot θk).apply_symm_apply q⟩
        rw [dist_eq_norm, ← (planarRot θk).norm_map, map_sub,
          (planarRot θk).apply_symm_apply, hPk, ← dist_eq_norm]
        exact hq
    have hα0 : 0 ≤ concaveInteriorAngle n := by
      rw [concaveInteriorAngle_def]
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) (by linarith)
    have hα2 : concaveInteriorAngle n ≤ 2 * Real.pi := by
      rw [concaveInteriorAngle_def]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    rw [Measure.real_def, hvol_eq, ← Measure.real_def, ← himg, volume_real_planarRot_image,
      hull_regular_zero_inter_closedBall_zero hn hr,
      measureReal_annularSector_zero _ hr.le hα0 hα2]
  rw [hdiff, hsum, Finset.sum_congr rfl fun k _ ↦ hpiece k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, measureReal_hull_concaveNGon hn 0 hr 0,
    concavePolyarcArea_of_radius hn r, concaveInteriorAngle_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Exact planar Lebesgue area of `regularConcavePolyarc n c (concaveRadius n a) θ₀` in terms
of the common arc length `a` (`0 < a`) for `3 ≤ n` (`\S 2.1`, ). -/
theorem measureReal_regularConcavePolyarc_of_arc {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : 0 < a) (θ₀ : ℝ) :
    volume.real (regularConcavePolyarc n c (concaveRadius n a) θ₀) = concavePolyarcArea n a := by
  rw [measureReal_regularConcavePolyarc hn c (concaveRadius_pos hn ha) θ₀,
    concaveInteriorAngle_mul_concaveRadius hn a]

end ConcavePolyarcArea

end Papers.arxiv_2212_12423
