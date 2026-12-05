module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2201_00980.GrassmannianCounterexampleDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local Analytic Certificates for the Theorem 3.8 Banach Grassmannian Counterexample

This module proves three local analytic ingredients for the counterexample to Theorem 3.8 of
`arXiv:2201.00980` at `(d, n) = (2, 3)` over `ℝ`, using standard Lean axioms only:
1. `ceUWit_admissible_and_lt_mCap`: the explicit dyadic configuration `ceUWit` satisfies
   `0 < ceDetS φ < 9 / 4` and has maximal off-diagonal correlation strictly below `ceMCap`.
2. `ceS00_gt_three_halves_of_ceInULoc`: everywhere on the open box `ceInULoc`, the top-left
   frame-operator entry satisfies `S₀₀ > 3 / 2`, hence the frame operator is non-scalar.
3. `exists_strictly_better_of_ceInUBnb`: every admissible configuration in the inner box `ceInUBnb`
   admits an arbitrarily small perturbation along `(1, -1, 0)` that remains admissible and strictly
   decreases the maximal off-diagonal correlation.
-/

public section

namespace Papers.arxiv_2201_00980

/-! ### Section 1: Scaled integer interval arithmetic -/

private abbrev ceScale : ℕ := 1000000000000

private structure IVal where
  lo : ℤ
  hi : ℤ

private structure IVal.Contains (I : IVal) (x : ℝ) : Prop where
  lo_le : (I.lo : ℝ) / (ceScale : ℝ) ≤ x
  le_hi : x ≤ (I.hi : ℝ) / (ceScale : ℝ)

private def IVal.ofRat (p : ℤ) (q : ℕ) : IVal :=
  let v := (p * (ceScale : ℤ)) / (q : ℤ)
  ⟨v, v + 1⟩

private def IVal.add (I J : IVal) : IVal := ⟨I.lo + J.lo, I.hi + J.hi⟩
private def IVal.sub (I J : IVal) : IVal := ⟨I.lo - J.hi, I.hi - J.lo⟩
private def IVal.neg (I : IVal) : IVal := ⟨-I.hi, -I.lo⟩
private def IVal.widen (I : IVal) (r : ℤ) : IVal := ⟨I.lo - r, I.hi + r⟩
private def IVal.absMax (I : IVal) : ℤ := max |I.lo| |I.hi|

private def IVal.mul (I J : IVal) : IVal :=
  let a := I.lo * J.lo; let b := I.lo * J.hi; let c := I.hi * J.lo; let d := I.hi * J.hi
  ⟨min (min a b) (min c d) / (ceScale : ℤ), max (max a b) (max c d) / (ceScale : ℤ) + 1⟩

private def IVal.invPos (I : IVal) : IVal :=
  let s2 : ℤ := (ceScale : ℤ) * (ceScale : ℤ)
  ⟨s2 / I.hi, s2 / I.lo + 1⟩

private def IVal.divPos (I J : IVal) : IVal := I.mul J.invPos

private lemma ceScale_pos_real : (0 : ℝ) < (ceScale : ℝ) := by norm_num [ceScale]

private lemma ediv_cast_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Int.cast_pos.mpr hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private lemma le_ediv_add_one_cast (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℤ) : ℝ) := by
  rw [div_le_iff₀ (Int.cast_pos.mpr hb)]
  exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le

private lemma IVal.ofRat_contains (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (IVal.ofRat p q).Contains ((p : ℝ) / (q : ℝ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hS : (0 : ℝ) < (ceScale : ℝ) := ceScale_pos_real
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨?_, ?_⟩
  · change (((p * (ceScale : ℤ)) / (q : ℤ) : ℤ) : ℝ) / (ceScale : ℝ) ≤ (p : ℝ) / (q : ℝ)
    rw [div_le_div_iff₀ hS hqR]
    simpa [Int.cast_mul, Int.cast_natCast] using
      (le_div_iff₀ (Int.cast_pos.mpr hqZ)).mp (ediv_cast_le (p * (ceScale : ℤ)) hqZ)
  · change (p : ℝ) / (q : ℝ) ≤ (((p * (ceScale : ℤ)) / (q : ℤ) + 1 : ℤ) : ℝ) / (ceScale : ℝ)
    rw [div_le_div_iff₀ hqR hS]
    simpa [Int.cast_mul, Int.cast_natCast] using
      (div_le_iff₀ (Int.cast_pos.mpr hqZ)).mp (le_ediv_add_one_cast (p * (ceScale : ℤ)) hqZ)

private lemma IVal.Contains.add {I J : IVal} {x y : ℝ}
    (hI : I.Contains x) (hJ : J.Contains y) : (I.add J).Contains (x + y) :=
  ⟨by simpa [IVal.add, add_div] using add_le_add hI.lo_le hJ.lo_le,
   by simpa [IVal.add, add_div] using add_le_add hI.le_hi hJ.le_hi⟩

private lemma IVal.Contains.sub {I J : IVal} {x y : ℝ}
    (hI : I.Contains x) (hJ : J.Contains y) : (I.sub J).Contains (x - y) :=
  ⟨by simpa [IVal.sub, sub_div] using sub_le_sub hI.lo_le hJ.le_hi,
   by simpa [IVal.sub, sub_div] using sub_le_sub hI.le_hi hJ.lo_le⟩

private lemma IVal.Contains.neg {I : IVal} {x : ℝ} (hI : I.Contains x) : I.neg.Contains (-x) :=
  ⟨by simpa [IVal.neg, neg_div] using neg_le_neg hI.le_hi,
   by simpa [IVal.neg, neg_div] using neg_le_neg hI.lo_le⟩

private lemma bilinear_bounds {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy | hy
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hy),
        le_trans (mul_le_mul_of_nonneg_right hx2 hy) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hy),
        le_trans (mul_le_mul_of_nonpos_right hx1 hy) (le_max_left _ _)⟩
  have h2 : ∀ u : ℝ, min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
    intro u; rcases le_total 0 u with hu | hu
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 hu),
        le_trans (mul_le_mul_of_nonneg_left hy2 hu) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 hu),
        le_trans (mul_le_mul_of_nonpos_left hy1 hu) (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min (h2 a).1 (h2 b).1) h1.1,
    le_trans h1.2 (max_le_max (h2 a).2 (h2 b).2)⟩

private lemma IVal.Contains.mul {I J : IVal} {x y : ℝ}
    (hI : I.Contains x) (hJ : J.Contains y) : (I.mul J).Contains (x * y) := by
  have hS : (0 : ℝ) < (ceScale : ℝ) := ceScale_pos_real
  have hSZ : (0 : ℤ) < (ceScale : ℤ) := by decide
  have hb := bilinear_bounds ((div_le_iff₀ hS).mp hI.lo_le) ((le_div_iff₀ hS).mp hI.le_hi)
    ((div_le_iff₀ hS).mp hJ.lo_le) ((le_div_iff₀ hS).mp hJ.le_hi)
  set mn : ℤ := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
  set mx : ℤ := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))
  have hmn : (mn : ℝ) ≤ x * y * ((ceScale : ℝ) * (ceScale : ℝ)) := by
    have hc : (mn : ℝ) = min (min ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi))
        (min ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi)) := by
          simp only [mn, Int.cast_min, Int.cast_mul]
    rw [hc]; linarith [hb.1]
  have hmx : x * y * ((ceScale : ℝ) * (ceScale : ℝ)) ≤ (mx : ℝ) := by
    have hc : (mx : ℝ) = max (max ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi))
        (max ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi)) := by
          simp only [mx, Int.cast_max, Int.cast_mul]
    rw [hc]; linarith [hb.2]
  have hS2 : (0 : ℝ) < (ceScale : ℝ) * (ceScale : ℝ) := mul_pos hS hS
  refine ⟨?_, ?_⟩
  · change ((mn / (ceScale : ℤ) : ℤ) : ℝ) / (ceScale : ℝ) ≤ x * y
    have h1 : ((mn / (ceScale : ℤ) : ℤ) : ℝ) ≤ (mn : ℝ) / (ceScale : ℝ) := by
      simpa using ediv_cast_le mn hSZ
    have h2 : ((mn / (ceScale : ℤ) : ℤ) : ℝ) / (ceScale : ℝ) ≤
        (mn : ℝ) / ((ceScale : ℝ) * (ceScale : ℝ)) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right h1 hS.le
    exact h2.trans ((div_le_iff₀ hS2).mpr hmn)
  · change x * y ≤ ((mx / (ceScale : ℤ) + 1 : ℤ) : ℝ) / (ceScale : ℝ)
    have h1 : (mx : ℝ) / (ceScale : ℝ) ≤ ((mx / (ceScale : ℤ) + 1 : ℤ) : ℝ) := by
      simpa using le_ediv_add_one_cast mx hSZ
    have h2 : (mx : ℝ) / ((ceScale : ℝ) * (ceScale : ℝ)) ≤
        ((mx / (ceScale : ℤ) + 1 : ℤ) : ℝ) / (ceScale : ℝ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right h1 hS.le
    exact ((le_div_iff₀ hS2).mpr hmx).trans h2

private lemma IVal.Contains.invPos {I : IVal} {x : ℝ} (hI : I.Contains x) (hpos : 0 < I.lo) :
    I.invPos.Contains (x⁻¹) := by
  have hS : (0 : ℝ) < (ceScale : ℝ) := ceScale_pos_real
  have hloR : (0 : ℝ) < (I.lo : ℝ) := Int.cast_pos.mpr hpos
  have hle : (I.lo : ℝ) ≤ (I.hi : ℝ) :=
    (div_le_div_iff_of_pos_right hS).mp (hI.lo_le.trans hI.le_hi)
  have hhiZ : 0 < I.hi := by exact_mod_cast (hloR.trans_le hle)
  have hhiR : (0 : ℝ) < (I.hi : ℝ) := Int.cast_pos.mpr hhiZ
  have hxpos : 0 < x := (div_pos hloR hS).trans_le hI.lo_le
  set s2 : ℤ := (ceScale : ℤ) * (ceScale : ℤ)
  have hs2R : (s2 : ℝ) = (ceScale : ℝ) * (ceScale : ℝ) := by norm_num [s2, ceScale]
  refine ⟨?_, ?_⟩
  · change ((s2 / I.hi : ℤ) : ℝ) / (ceScale : ℝ) ≤ x⁻¹
    have h2 : ((s2 / I.hi : ℤ) : ℝ) / (ceScale : ℝ) ≤ (ceScale : ℝ) / (I.hi : ℝ) := by
      rw [div_le_iff₀ hS]; exact (ediv_cast_le s2 hhiZ).trans_eq (by rw [hs2R]; ring)
    refine h2.trans ?_
    rw [div_le_iff₀ hhiR, ← mul_le_mul_iff_right₀ hxpos]
    have h3 : x * (x⁻¹ * (I.hi : ℝ)) = (I.hi : ℝ) := by field_simp [hxpos.ne']
    rw [h3]; linarith [(le_div_iff₀ hS).mp hI.le_hi]
  · change x⁻¹ ≤ ((s2 / I.lo + 1 : ℤ) : ℝ) / (ceScale : ℝ)
    have h2 : (ceScale : ℝ) / (I.lo : ℝ) ≤ ((s2 / I.lo + 1 : ℤ) : ℝ) / (ceScale : ℝ) := by
      rw [le_div_iff₀ hS]
      exact (by rw [hs2R]; ring : (ceScale : ℝ) / (I.lo : ℝ) * ceScale = (s2 : ℝ) / I.lo).trans_le
        (le_ediv_add_one_cast s2 hpos)
    refine le_trans ?_ h2
    rw [le_div_iff₀ hloR, ← mul_le_mul_iff_right₀ hxpos]
    have h3 : x * (x⁻¹ * (I.lo : ℝ)) = (I.lo : ℝ) := by field_simp [hxpos.ne']
    rw [h3]; linarith [(div_le_iff₀ hS).mp hI.lo_le]

private lemma IVal.Contains.divPos {I J : IVal} {x y : ℝ}
    (hI : I.Contains x) (hJ : J.Contains y) (hpos : 0 < J.lo) :
    (I.divPos J).Contains (x / y) := by
  rw [div_eq_mul_inv]; exact hI.mul (hJ.invPos hpos)

private lemma IVal.Contains.widen {I : IVal} {x y : ℝ} {r : ℤ}
    (hI : I.Contains x) (hxy : |y - x| ≤ (r : ℝ) / (ceScale : ℝ)) : (I.widen r).Contains y := by
  rw [abs_le] at hxy
  exact ⟨by simp only [IVal.widen, Int.cast_sub, sub_div]; linarith [hI.lo_le],
    by simp only [IVal.widen, Int.cast_add, add_div]; linarith [hI.le_hi]⟩

private lemma IVal.Contains.abs_le_absMax {I : IVal} {x : ℝ} (hI : I.Contains x) :
    |x| ≤ (I.absMax : ℝ) / (ceScale : ℝ) := by
  have hS : (0 : ℝ) < (ceScale : ℝ) := ceScale_pos_real
  have hlo : -(I.absMax : ℝ) ≤ (I.lo : ℝ) := by
    exact_mod_cast (abs_le.mp (le_max_left |I.lo| |I.hi|)).1
  have hhi : (I.hi : ℝ) ≤ (I.absMax : ℝ) := by
    exact_mod_cast (abs_le.mp (le_max_right |I.lo| |I.hi|)).2
  have h1 : -(I.absMax : ℝ) / (ceScale : ℝ) ≤ (I.lo : ℝ) / (ceScale : ℝ) :=
    (div_le_div_iff_of_pos_right hS).mpr hlo
  have h2 : (I.hi : ℝ) / (ceScale : ℝ) ≤ (I.absMax : ℝ) / (ceScale : ℝ) :=
    (div_le_div_iff_of_pos_right hS).mpr hhi
  rw [abs_le]
  exact ⟨by rw [← neg_div]; exact h1.trans hI.lo_le, hI.le_hi.trans h2⟩

private lemma IVal.Contains.lt_of_hi_lt {I : IVal} {x : ℝ} {p : ℤ} {q : ℕ}
    (hI : I.Contains x) (hq : 0 < q) (h : I.hi * (q : ℤ) < p * (ceScale : ℤ)) :
    x < (p : ℝ) / (q : ℝ) := by
  have hR : (I.hi : ℝ) * (q : ℝ) < (p : ℝ) * (ceScale : ℝ) := by exact_mod_cast h
  exact lt_of_le_of_lt hI.le_hi ((div_lt_div_iff₀ ceScale_pos_real (Nat.cast_pos.mpr hq)).mpr hR)

private lemma IVal.Contains.gt_of_lo_gt {I : IVal} {x : ℝ} {p : ℤ} {q : ℕ}
    (hI : I.Contains x) (hq : 0 < q) (h : p * (ceScale : ℤ) < I.lo * (q : ℤ)) :
    (p : ℝ) / (q : ℝ) < x := by
  have hR : (p : ℝ) * (ceScale : ℝ) < (I.lo : ℝ) * (q : ℝ) := by exact_mod_cast h
  exact lt_of_lt_of_le ((div_lt_div_iff₀ (Nat.cast_pos.mpr hq) ceScale_pos_real).mpr hR) hI.lo_le

private lemma IVal.Contains.abs_lt_of_bounds {I : IVal} {x : ℝ} {p : ℤ} {q : ℕ}
    (hI : I.Contains x) (hq : 0 < q)
    (h1 : I.hi * (q : ℤ) < p * (ceScale : ℤ)) (h2 : -p * (ceScale : ℤ) < I.lo * (q : ℤ)) :
    |x| < (p : ℝ) / (q : ℝ) := by
  rw [abs_lt]; refine ⟨?_, hI.lt_of_hi_lt hq h1⟩
  simpa [neg_div] using hI.gt_of_lo_gt (p := -p) hq h2

/-! ### Section 2: Unified trigonometric polynomial and Weierstrass / Chebyshev evaluators -/

private noncomputable def trigPoly (a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10 : ℤ) (φ : ℝ) : ℝ :=
  (a0 : ℝ) / 500
    + (c2 : ℝ) / 500 * Real.cos (2 * φ) + (s2 : ℝ) / 500 * Real.sin (2 * φ)
    + (c4 : ℝ) / 500 * Real.cos (4 * φ) + (s4 : ℝ) / 500 * Real.sin (4 * φ)
    + (c6 : ℝ) / 500 * Real.cos (6 * φ) + (s6 : ℝ) / 500 * Real.sin (6 * φ)
    + (c8 : ℝ) / 500 * Real.cos (8 * φ) + (s8 : ℝ) / 500 * Real.sin (8 * φ)
    + (c10 : ℝ) / 500 * Real.cos (10 * φ) + (s10 : ℝ) / 500 * Real.sin (10 * φ)

private noncomputable def ceG''' (φ : ℝ) : ℝ :=
  trigPoly 0 0 440 (-704) 64 864 (-864) 512 (-1024) (-1000) (-1000) φ

private lemma ceG_eq_trigPoly (φ : ℝ) :
    ceG φ = trigPoly 500 55 0 1 11 (-4) (-4) (-2) (-1) (-1) 1 φ := by
  rw [ceG_def]; dsimp only [trigPoly]; norm_num; ring

private lemma ceG'_eq_trigPoly (φ : ℝ) :
    ceG' φ = trigPoly 0 0 (-110) 44 (-4) (-24) 24 (-8) 16 10 10 φ := by
  rw [ceG'_def]; dsimp only [trigPoly]; norm_num; ring

private lemma ceG''_eq_trigPoly (φ : ℝ) :
    ceG'' φ = trigPoly 0 (-220) 0 (-16) (-176) 144 144 128 64 100 (-100) φ := by
  rw [ceG''_def]; dsimp only [trigPoly]; norm_num; ring

private def ivWeierstrass (h : Bool) (p : ℤ) (q : ℕ) : IVal × IVal :=
  if h then
    let r : ℤ := (q : ℤ) - p; let d : ℕ := q * q + Int.natAbs (r * r)
    (IVal.ofRat (r * r - (q : ℤ) * (q : ℤ)) d, IVal.ofRat (2 * r * (q : ℤ)) d)
  else
    let d : ℕ := q * q + Int.natAbs (p * p)
    (IVal.ofRat ((q : ℤ) * (q : ℤ) - p * p) d, IVal.ofRat (2 * p * (q : ℤ)) d)

private def ivCosSin2k (c s : IVal) :
    IVal × IVal × IVal × IVal × IVal × IVal × IVal × IVal × IVal × IVal :=
  let two := IVal.ofRat 2 1
  let c2 := (c.mul c).sub (s.mul s); let s2 := two.mul (c.mul s)
  let c4 := (c2.mul c2).sub (s2.mul s2); let s4 := two.mul (c2.mul s2)
  let c6 := (c4.mul c2).sub (s4.mul s2); let s6 := (s4.mul c2).add (c4.mul s2)
  let c8 := (c4.mul c4).sub (s4.mul s4); let s8 := two.mul (c4.mul s4)
  let c10 := (c8.mul c2).sub (s8.mul s2); let s10 := (s8.mul c2).add (c8.mul s2)
  (c2, s2, c4, s4, c6, s6, c8, s8, c10, s10)

private def ivTrigPoly (a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10 : ℤ) (c s : IVal) : IVal :=
  let (C2, S2, C4, S4, C6, S6, C8, S8, C10, S10) := ivCosSin2k c s
  let t1 := ((IVal.ofRat a0 500).add ((IVal.ofRat c2 500).mul C2)).add
    ((IVal.ofRat s2 500).mul S2)
  let t2 := (t1.add ((IVal.ofRat c4 500).mul C4)).add ((IVal.ofRat s4 500).mul S4)
  let t3 := (t2.add ((IVal.ofRat c6 500).mul C6)).add ((IVal.ofRat s6 500).mul S6)
  let t4 := (t3.add ((IVal.ofRat c8 500).mul C8)).add ((IVal.ofRat s8 500).mul S8)
  (t4.add ((IVal.ofRat c10 500).mul C10)).add ((IVal.ofRat s10 500).mul S10)

private def ivCeG (c s : IVal) : IVal := ivTrigPoly 500 55 0 1 11 (-4) (-4) (-2) (-1) (-1) 1 c s
private def ivCeG' (c s : IVal) : IVal := ivTrigPoly 0 0 (-110) 44 (-4) (-24) 24 (-8) 16 10 10 c s
private def ivCeG'' (c s : IVal) : IVal :=
  ivTrigPoly 0 (-220) 0 (-16) (-176) 144 144 128 64 100 (-100) c s

private def ivCeA (cs1 cs2 : IVal × IVal) : IVal :=
  let g1 := ivCeG cs1.1 cs1.2; let gp1 := ivCeG' cs1.1 cs1.2; let g2 := ivCeG cs2.1 cs2.2
  (((g1.mul cs1.1).sub (gp1.mul cs1.2)).mul (cs2.1.divPos g2)).add
    (((g1.mul cs1.2).add (gp1.mul cs1.1)).mul (cs2.2.divPos g2))

private def ivCeDetS (cs : Fin 3 → IVal × IVal) : IVal :=
  (IVal.ofRat 3 1).sub
    ((((ivCeA (cs 0) (cs 1)).mul (ivCeA (cs 1) (cs 0))).add
      ((ivCeA (cs 0) (cs 2)).mul (ivCeA (cs 2) (cs 0)))).add
      ((ivCeA (cs 1) (cs 2)).mul (ivCeA (cs 2) (cs 1))))

private def ivCeS00Term (cs : IVal × IVal) : IVal :=
  let g := ivCeG cs.1 cs.2; let gp := ivCeG' cs.1 cs.2
  (cs.1.divPos g).mul ((g.mul cs.1).sub (gp.mul cs.2))

private lemma cos_two_arctan (x : ℝ) :
    Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_arctan, one_div, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  field_simp [hpos.ne']; ring

private lemma sin_two_arctan (x : ℝ) :
    Real.sin (2 * Real.arctan x) = (2 * x) / (1 + x ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
  rw [Real.sq_sqrt hpos.le]

private lemma cos_ceHalfPhi (h : Bool) (u : ℝ) :
    Real.cos (ceHalfPhi h u) =
      if h then ((1 - u) ^ 2 - 1) / (1 + (1 - u) ^ 2) else (1 - u ^ 2) / (1 + u ^ 2) := by
  cases h
  · simp [ceHalfPhi_false, cos_two_arctan]
  · simp only [ceHalfPhi_true, Real.cos_pi_sub, cos_two_arctan, ↓reduceIte]; ring

private lemma sin_ceHalfPhi (h : Bool) (u : ℝ) :
    Real.sin (ceHalfPhi h u) =
      if h then (2 * (1 - u)) / (1 + (1 - u) ^ 2) else (2 * u) / (1 + u ^ 2) := by
  cases h
  · simp [ceHalfPhi_false, sin_two_arctan]
  · simp [ceHalfPhi_true, Real.sin_pi_sub, sin_two_arctan]

private lemma ivWeierstrass_contains (h : Bool) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    let cs := ivWeierstrass h p q
    cs.1.Contains (Real.cos (ceHalfPhi h ((p : ℝ) / (q : ℝ)))) ∧
      cs.2.Contains (Real.sin (ceHalfPhi h ((p : ℝ) / (q : ℝ)))) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  cases h
  · dsimp only [ivWeierstrass, Bool.false_eq_true, ↓reduceIte]
    have hd_pos : 0 < q * q + Int.natAbs (p * p) := Nat.add_pos_left (Nat.mul_pos hq hq) _
    have hnat : ((Int.natAbs (p * p) : ℕ) : ℝ) = (p : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg p)]; push_cast; ring
    have h1 : Real.cos (ceHalfPhi false ((p : ℝ) / (q : ℝ))) =
        (((q : ℤ) * (q : ℤ) - p * p : ℤ) : ℝ) / ((q * q + Int.natAbs (p * p) : ℕ) : ℝ) := by
      rw [cos_ceHalfPhi]; simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast [hnat]; field_simp [hqR.ne']
    have h2 : Real.sin (ceHalfPhi false ((p : ℝ) / (q : ℝ))) =
        ((2 * p * (q : ℤ) : ℤ) : ℝ) / ((q * q + Int.natAbs (p * p) : ℕ) : ℝ) := by
      rw [sin_ceHalfPhi]; simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast [hnat]; field_simp [hqR.ne']
    rw [h1, h2]; exact ⟨IVal.ofRat_contains _ hd_pos, IVal.ofRat_contains _ hd_pos⟩
  · dsimp only [ivWeierstrass, ↓reduceIte]
    set r : ℤ := (q : ℤ) - p
    have hd_pos : 0 < q * q + Int.natAbs (r * r) := Nat.add_pos_left (Nat.mul_pos hq hq) _
    have hr : (r : ℝ) = (q : ℝ) - (p : ℝ) := by simp [r]
    have hnat : ((Int.natAbs (r * r) : ℕ) : ℝ) = ((q : ℝ) - (p : ℝ)) ^ 2 := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg r)]; push_cast; rw [hr]; ring
    have h1 : Real.cos (ceHalfPhi true ((p : ℝ) / (q : ℝ))) =
        ((r * r - (q : ℤ) * (q : ℤ) : ℤ) : ℝ) / ((q * q + Int.natAbs (r * r) : ℕ) : ℝ) := by
      rw [cos_ceHalfPhi]; simp only [↓reduceIte]; push_cast [hnat, hr]; field_simp [hqR.ne']
    have h2 : Real.sin (ceHalfPhi true ((p : ℝ) / (q : ℝ))) =
        ((2 * r * (q : ℤ) : ℤ) : ℝ) / ((q * q + Int.natAbs (r * r) : ℕ) : ℝ) := by
      rw [sin_ceHalfPhi]; simp only [↓reduceIte]; push_cast [hnat, hr]; field_simp [hqR.ne']
    rw [h1, h2]; exact ⟨IVal.ofRat_contains _ hd_pos, IVal.ofRat_contains _ hd_pos⟩

private lemma ivCosSin2k_contains {c s : IVal} {φ : ℝ}
    (hc : c.Contains (Real.cos φ)) (hs : s.Contains (Real.sin φ)) :
    let t := ivCosSin2k c s
    t.1.Contains (Real.cos (2 * φ)) ∧ t.2.1.Contains (Real.sin (2 * φ)) ∧
    t.2.2.1.Contains (Real.cos (4 * φ)) ∧ t.2.2.2.1.Contains (Real.sin (4 * φ)) ∧
    t.2.2.2.2.1.Contains (Real.cos (6 * φ)) ∧ t.2.2.2.2.2.1.Contains (Real.sin (6 * φ)) ∧
    t.2.2.2.2.2.2.1.Contains (Real.cos (8 * φ)) ∧ t.2.2.2.2.2.2.2.1.Contains (Real.sin (8 * φ)) ∧
    t.2.2.2.2.2.2.2.2.1.Contains (Real.cos (10 * φ)) ∧
      t.2.2.2.2.2.2.2.2.2.Contains (Real.sin (10 * φ)) := by
  have h2 : (IVal.ofRat 2 1).Contains (2 : ℝ) := by
    simpa using IVal.ofRat_contains 2 (q := 1) (by decide)
  have hdup : ∀ {a b : IVal} {θ : ℝ}, a.Contains (Real.cos θ) → b.Contains (Real.sin θ) →
      ((a.mul a).sub (b.mul b)).Contains (Real.cos (2 * θ)) ∧
      ((IVal.ofRat 2 1).mul (a.mul b)).Contains (Real.sin (2 * θ)) := fun ha hb ↦
    ⟨by rw [Real.cos_two_mul', sq, sq]; exact (ha.mul ha).sub (hb.mul hb),
     by rw [Real.sin_two_mul, mul_assoc, mul_comm (Real.sin _)]; exact h2.mul (ha.mul hb)⟩
  have hadd : ∀ {ca sa cb sb : IVal} {α β : ℝ},
      ca.Contains (Real.cos α) → sa.Contains (Real.sin α) →
      cb.Contains (Real.cos β) → sb.Contains (Real.sin β) →
      ((ca.mul cb).sub (sa.mul sb)).Contains (Real.cos (α + β)) ∧
      ((sa.mul cb).add (ca.mul sb)).Contains (Real.sin (α + β)) := fun hca hsa hcb hsb ↦
    ⟨by rw [Real.cos_add]; exact (hca.mul hcb).sub (hsa.mul hsb),
     by rw [Real.sin_add]; exact (hsa.mul hcb).add (hca.mul hsb)⟩
  obtain ⟨hc2, hs2⟩ := hdup hc hs
  obtain ⟨hc4, hs4⟩ := hdup hc2 hs2
  rw [show 2 * (2 * φ) = 4 * φ by ring] at hc4 hs4
  obtain ⟨hc6, hs6⟩ := hadd hc4 hs4 hc2 hs2
  rw [show 4 * φ + 2 * φ = 6 * φ by ring] at hc6 hs6
  obtain ⟨hc8, hs8⟩ := hdup hc4 hs4
  rw [show 2 * (4 * φ) = 8 * φ by ring] at hc8 hs8
  obtain ⟨hc10, hs10⟩ := hadd hc8 hs8 hc2 hs2
  rw [show 8 * φ + 2 * φ = 10 * φ by ring] at hc10 hs10
  exact ⟨hc2, hs2, hc4, hs4, hc6, hs6, hc8, hs8, hc10, hs10⟩

private lemma ivTrigPoly_contains {a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10 : ℤ} {c s : IVal} {φ : ℝ}
    (hc : c.Contains (Real.cos φ)) (hs : s.Contains (Real.sin φ)) :
    (ivTrigPoly a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10 c s).Contains
      (trigPoly a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10 φ) := by
  obtain ⟨hC2, hS2, hC4, hS4, hC6, hS6, hC8, hS8, hC10, hS10⟩ := ivCosSin2k_contains hc hs
  have hr : ∀ p : ℤ, (IVal.ofRat p 500).Contains ((p : ℝ) / 500) :=
    fun p ↦ by simpa using IVal.ofRat_contains p (q := 500) (by decide)
  dsimp only [ivTrigPoly, trigPoly]
  exact (((((((((hr a0).add ((hr c2).mul hC2)).add ((hr s2).mul hS2)).add
    ((hr c4).mul hC4)).add ((hr s4).mul hS4)).add ((hr c6).mul hC6)).add
    ((hr s6).mul hS6)).add ((hr c8).mul hC8)).add ((hr s8).mul hS8)).add
    ((hr c10).mul hC10) |>.add ((hr s10).mul hS10)

private lemma ivCeG_contains {c s : IVal} {φ : ℝ}
    (hc : c.Contains (Real.cos φ)) (hs : s.Contains (Real.sin φ)) :
    (ivCeG c s).Contains (ceG φ) := by rw [ceG_eq_trigPoly]; exact ivTrigPoly_contains hc hs

private lemma ivCeG'_contains {c s : IVal} {φ : ℝ}
    (hc : c.Contains (Real.cos φ)) (hs : s.Contains (Real.sin φ)) :
    (ivCeG' c s).Contains (ceG' φ) := by rw [ceG'_eq_trigPoly]; exact ivTrigPoly_contains hc hs

private lemma ivCeG''_contains {c s : IVal} {φ : ℝ}
    (hc : c.Contains (Real.cos φ)) (hs : s.Contains (Real.sin φ)) :
    (ivCeG'' c s).Contains (ceG'' φ) := by rw [ceG''_eq_trigPoly]; exact ivTrigPoly_contains hc hs

private lemma ivCeA_contains {cs1 cs2 : IVal × IVal} {φ θ : ℝ}
    (h1 : cs1.1.Contains (Real.cos φ) ∧ cs1.2.Contains (Real.sin φ))
    (h2 : cs2.1.Contains (Real.cos θ) ∧ cs2.2.Contains (Real.sin θ))
    (hpos : 0 < (ivCeG cs2.1 cs2.2).lo) : (ivCeA cs1 cs2).Contains (ceA φ θ) := by
  rw [ceA_def, cePsi_fst, cePsi_snd, ceU_fst, ceU_snd]
  have hg1 := ivCeG_contains h1.1 h1.2; have hgp1 := ivCeG'_contains h1.1 h1.2
  have hg2 := ivCeG_contains h2.1 h2.2
  exact (((hg1.mul h1.1).sub (hgp1.mul h1.2)).mul (h2.1.divPos hg2 hpos)).add
    (((hg1.mul h1.2).add (hgp1.mul h1.1)).mul (h2.2.divPos hg2 hpos))

private lemma ivCeDetS_contains {cs : Fin 3 → IVal × IVal} {φ : Fin 3 → ℝ}
    (hcs : ∀ i, (cs i).1.Contains (Real.cos (φ i)) ∧ (cs i).2.Contains (Real.sin (φ i)))
    (hpos : ∀ i, 0 < (ivCeG (cs i).1 (cs i).2).lo) : (ivCeDetS cs).Contains (ceDetS φ) := by
  rw [ceDetS_def]
  have h3 : (IVal.ofRat 3 1).Contains (3 : ℝ) := by
    simpa using IVal.ofRat_contains 3 (q := 1) (by decide)
  have hA : ∀ j k, (ivCeA (cs j) (cs k)).Contains (ceA (φ j) (φ k)) :=
    fun j k ↦ ivCeA_contains (hcs j) (hcs k) (hpos k)
  exact h3.sub ((((hA 0 1).mul (hA 1 0)).add ((hA 0 2).mul (hA 2 0))).add ((hA 1 2).mul (hA 2 1)))

private lemma ivCeS00Term_contains {cs : IVal × IVal} {φ : ℝ}
    (hcs : cs.1.Contains (Real.cos φ) ∧ cs.2.Contains (Real.sin φ))
    (hpos : 0 < (ivCeG cs.1 cs.2).lo) :
    (ivCeS00Term cs).Contains ((ceU φ).1 * (cePsi φ).1) := by
  rw [ceU_fst, cePsi_fst]
  have hg := ivCeG_contains hcs.1 hcs.2; have hgp := ivCeG'_contains hcs.1 hcs.2
  exact (hcs.1.divPos hg hpos).mul ((hg.mul hcs.1).sub (hgp.mul hcs.2))

/-! ### Section 3: Theorem 1 — Explicit admissible witness `ceUWit` -/

private def ivWitCS : Fin 3 → IVal × IVal :=
  ![ivWeierstrass false 9905 16384, ivWeierstrass true 12449 32768, ivWeierstrass true 31913 32768]

private lemma ivWitCS_contains (i : Fin 3) :
    let φ := fun j ↦ ceHalfPhi (![false, true, true] j) (ceUWit j)
    (ivWitCS i).1.Contains (Real.cos (φ i)) ∧ (ivWitCS i).2.Contains (Real.sin (φ i)) := by
  fin_cases i
  · simpa [ivWitCS, ceUWit_def] using ivWeierstrass_contains false 9905 (q := 16384) (by decide)
  · simpa [ivWitCS, ceUWit_def] using ivWeierstrass_contains true 12449 (q := 32768) (by decide)
  · simpa [ivWitCS, ceUWit_def] using ivWeierstrass_contains true 31913 (q := 32768) (by decide)

private lemma ivWitG_pos (i : Fin 3) : 0 < (ivCeG (ivWitCS i).1 (ivWitCS i).2).lo := by
  fin_cases i <;> decide

/-- The explicit dyadic configuration `ceUWit` is admissible (`0 < ceDetS φ < 9 / 4`) and has
maximal off-diagonal Gram correlation strictly below `ceMCap`. -/
theorem ceUWit_admissible_and_lt_mCap :
    let φ := fun i ↦ ceHalfPhi (![false, true, true] i) (ceUWit i)
    0 < ceDetS φ ∧ ceDetS φ < 9 / 4 ∧
      discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) < ceMCap := by
  intro φ
  have hdet := ivCeDetS_contains ivWitCS_contains ivWitG_pos
  have hpos : 0 < ceDetS φ := by
    simpa using hdet.gt_of_lo_gt (p := 0) (q := 1) (by decide) (by decide)
  have hlt : ceDetS φ < 9 / 4 := hdet.lt_of_hi_lt (p := 9) (q := 4) (by decide) (by decide)
  have hmax : discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) < ceMCap := by
    obtain ⟨j, k, hjk, heq⟩ :=
      exists_eq_discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|)
    rw [← heq, ceMCap_eq]
    have hA := ivCeA_contains (ivWitCS_contains j) (ivWitCS_contains k) (ivWitG_pos k)
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact hA.abs_lt_of_bounds (p := 53534) (q := 100000) (by decide) (by decide) (by decide)
    · exact hA.abs_lt_of_bounds (p := 53534) (q := 100000) (by decide) (by decide) (by decide)
    · exact hA.abs_lt_of_bounds (p := 53534) (q := 100000) (by decide) (by decide) (by decide)
    · exact absurd rfl hjk
    · exact hA.abs_lt_of_bounds (p := 53534) (q := 100000) (by decide) (by decide) (by decide)
    · exact hA.abs_lt_of_bounds (p := 53534) (q := 100000) (by decide) (by decide) (by decide)
    · exact hA.abs_lt_of_bounds (p := 53534) (q := 100000) (by decide) (by decide) (by decide)
    · exact absurd rfl hjk
  exact ⟨hpos, hlt, hmax⟩

/-! ### Section 4: Derivatives, global bounds, and Lipschitz estimates -/

private lemma hasDerivAt_cos_mul (k φ : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (k * x)) (-k * Real.sin (k * φ)) φ := by
  have h := (Real.hasDerivAt_cos (k * φ)).comp φ ((hasDerivAt_id φ).const_mul k)
  convert h using 1
  · ext x; rfl
  · ring

private lemma hasDerivAt_sin_mul (k φ : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (k * x)) (k * Real.cos (k * φ)) φ := by
  have h := (Real.hasDerivAt_sin (k * φ)).comp φ ((hasDerivAt_id φ).const_mul k)
  convert h using 1
  · ext x; rfl
  · ring

private lemma hasDerivAt_trigPoly (a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10 : ℤ) (φ : ℝ) :
    HasDerivAt (trigPoly a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10)
      (trigPoly 0 (2 * s2) (-2 * c2) (4 * s4) (-4 * c4) (6 * s6) (-6 * c6)
        (8 * s8) (-8 * c8) (10 * s10) (-10 * c10) φ) φ := by
  have h :=
    (((((((((hasDerivAt_const φ ((a0 : ℝ) / 500)).add
      ((hasDerivAt_cos_mul 2 φ).const_mul ((c2 : ℝ) / 500))).add
      ((hasDerivAt_sin_mul 2 φ).const_mul ((s2 : ℝ) / 500))).add
      ((hasDerivAt_cos_mul 4 φ).const_mul ((c4 : ℝ) / 500))).add
      ((hasDerivAt_sin_mul 4 φ).const_mul ((s4 : ℝ) / 500))).add
      ((hasDerivAt_cos_mul 6 φ).const_mul ((c6 : ℝ) / 500))).add
      ((hasDerivAt_sin_mul 6 φ).const_mul ((s6 : ℝ) / 500))).add
      ((hasDerivAt_cos_mul 8 φ).const_mul ((c8 : ℝ) / 500))).add
      ((hasDerivAt_sin_mul 8 φ).const_mul ((s8 : ℝ) / 500))).add
      ((hasDerivAt_cos_mul 10 φ).const_mul ((c10 : ℝ) / 500)) |>.add
      ((hasDerivAt_sin_mul 10 φ).const_mul ((s10 : ℝ) / 500))
  convert h using 1
  · ext x; simp only [trigPoly, Pi.add_apply]
  · dsimp only [trigPoly]; push_cast; ring

private lemma abs_trigPoly_sub_const_le (a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10 : ℤ) (φ : ℝ) :
    |trigPoly a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10 φ - (a0 : ℝ) / 500| ≤
      (|(c2 : ℝ)| + |(s2 : ℝ)| + |(c4 : ℝ)| + |(s4 : ℝ)| + |(c6 : ℝ)| + |(s6 : ℝ)| +
        |(c8 : ℝ)| + |(s8 : ℝ)| + |(c10 : ℝ)| + |(s10 : ℝ)|) / 500 := by
  have hb : ∀ (a : ℤ) (x : ℝ), |x| ≤ 1 → |(a : ℝ) / 500 * x| ≤ |(a : ℝ)| / 500 := fun a x hx ↦ by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 500)]
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num)) hx
  have h10 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : ℝ,
      |a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀| ≤
        |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| + |a₈| + |a₉| + |a₁₀| := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀
    linarith [abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉) a₁₀,
      abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈) a₉,
      abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇) a₈,
      abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) a₇, abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆,
      abs_add_le (a₁ + a₂ + a₃ + a₄) a₅, abs_add_le (a₁ + a₂ + a₃) a₄,
      abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]
  have heq : trigPoly a0 c2 s2 c4 s4 c6 s6 c8 s8 c10 s10 φ - (a0 : ℝ) / 500 =
      (c2 : ℝ) / 500 * Real.cos (2 * φ) + (s2 : ℝ) / 500 * Real.sin (2 * φ) +
      (c4 : ℝ) / 500 * Real.cos (4 * φ) + (s4 : ℝ) / 500 * Real.sin (4 * φ) +
      (c6 : ℝ) / 500 * Real.cos (6 * φ) + (s6 : ℝ) / 500 * Real.sin (6 * φ) +
      (c8 : ℝ) / 500 * Real.cos (8 * φ) + (s8 : ℝ) / 500 * Real.sin (8 * φ) +
      (c10 : ℝ) / 500 * Real.cos (10 * φ) + (s10 : ℝ) / 500 * Real.sin (10 * φ) := by
    dsimp only [trigPoly]; ring
  rw [heq]
  linarith [h10 ((c2 : ℝ) / 500 * Real.cos (2 * φ)) ((s2 : ℝ) / 500 * Real.sin (2 * φ))
    ((c4 : ℝ) / 500 * Real.cos (4 * φ)) ((s4 : ℝ) / 500 * Real.sin (4 * φ))
    ((c6 : ℝ) / 500 * Real.cos (6 * φ)) ((s6 : ℝ) / 500 * Real.sin (6 * φ))
    ((c8 : ℝ) / 500 * Real.cos (8 * φ)) ((s8 : ℝ) / 500 * Real.sin (8 * φ))
    ((c10 : ℝ) / 500 * Real.cos (10 * φ)) ((s10 : ℝ) / 500 * Real.sin (10 * φ)),
    hb c2 _ (Real.abs_cos_le_one (2 * φ)), hb s2 _ (Real.abs_sin_le_one (2 * φ)),
    hb c4 _ (Real.abs_cos_le_one (4 * φ)), hb s4 _ (Real.abs_sin_le_one (4 * φ)),
    hb c6 _ (Real.abs_cos_le_one (6 * φ)), hb s6 _ (Real.abs_sin_le_one (6 * φ)),
    hb c8 _ (Real.abs_cos_le_one (8 * φ)), hb s8 _ (Real.abs_sin_le_one (8 * φ)),
    hb c10 _ (Real.abs_cos_le_one (10 * φ)), hb s10 _ (Real.abs_sin_le_one (10 * φ))]

private lemma hasDerivAt_ceG (φ : ℝ) : HasDerivAt ceG (ceG' φ) φ := by
  convert hasDerivAt_trigPoly 500 55 0 1 11 (-4) (-4) (-2) (-1) (-1) 1 φ using 1
  · ext x; exact ceG_eq_trigPoly x
  · rw [ceG'_eq_trigPoly]; norm_num

private lemma hasDerivAt_ceG' (φ : ℝ) : HasDerivAt ceG' (ceG'' φ) φ := by
  convert hasDerivAt_trigPoly 0 0 (-110) 44 (-4) (-24) 24 (-8) 16 10 10 φ using 1
  · ext x; exact ceG'_eq_trigPoly x
  · rw [ceG''_eq_trigPoly]; norm_num

private lemma hasDerivAt_ceG'' (φ : ℝ) : HasDerivAt ceG'' (ceG''' φ) φ := by
  convert hasDerivAt_trigPoly 0 (-220) 0 (-16) (-176) 144 144 128 64 100 (-100) φ using 1
  · ext x; exact ceG''_eq_trigPoly x
  · dsimp only [ceG''']; norm_num

private lemma ceG_bounds (φ : ℝ) : (21 / 25 : ℝ) ≤ ceG φ ∧ ceG φ ≤ 29 / 25 := by
  have h := abs_trigPoly_sub_const_le 500 55 0 1 11 (-4) (-4) (-2) (-1) (-1) 1 φ
  rw [← ceG_eq_trigPoly] at h; norm_num at h; rw [abs_le] at h; constructor <;> linarith

private lemma ceG_pos (φ : ℝ) : 0 < ceG φ := by linarith [(ceG_bounds φ).1]

private lemma abs_ceG'_le (φ : ℝ) : |ceG' φ| ≤ (1 / 2 : ℝ) := by
  have h := abs_trigPoly_sub_const_le 0 0 (-110) 44 (-4) (-24) 24 (-8) 16 10 10 φ
  rw [← ceG'_eq_trigPoly] at h; norm_num at h; linarith

private lemma abs_ceG''_le (φ : ℝ) : |ceG'' φ| ≤ (11 / 5 : ℝ) := by
  have h := abs_trigPoly_sub_const_le 0 (-220) 0 (-16) (-176) 144 144 128 64 100 (-100) φ
  rw [← ceG''_eq_trigPoly] at h; norm_num at h; linarith

private lemma abs_ceG'''_le (φ : ℝ) : |ceG''' φ| ≤ (13 : ℝ) := by
  have h := abs_trigPoly_sub_const_le 0 0 440 (-704) 64 864 (-864) 512 (-1024) (-1000) (-1000) φ
  dsimp only [ceG''']; norm_num at h; linarith

private lemma abs_sub_le_of_hasDerivAt_on_Icc {f f' : ℝ → ℝ} {C a b x y : ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Set.Icc a b, |f' t| ≤ C)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |f x - f y| ≤ C * |x - y| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := Set.Icc a b) (C := C)
    (fun t ht ↦ (hd t ht).hasDerivWithinAt) (fun t ht ↦ by simpa using hb t ht)
    (convex_Icc a b) hy hx

private lemma abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t, |f' t| ≤ C) (x y : ℝ) :
    |f x - f y| ≤ C * |x - y| :=
  abs_sub_le_of_hasDerivAt_on_Icc (a := min x y) (b := max x y)
    (fun t _ ↦ hd t) (fun t _ ↦ hb t) ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩

private lemma abs_ceG_sub_le (x y : ℝ) : |ceG x - ceG y| ≤ (1 / 2 : ℝ) * |x - y| :=
  abs_sub_le_of_hasDerivAt hasDerivAt_ceG abs_ceG'_le x y

private lemma abs_ceG'_sub_le (x y : ℝ) : |ceG' x - ceG' y| ≤ (11 / 5 : ℝ) * |x - y| :=
  abs_sub_le_of_hasDerivAt hasDerivAt_ceG' abs_ceG''_le x y

private lemma abs_ceG''_sub_le (x y : ℝ) : |ceG'' x - ceG'' y| ≤ (13 : ℝ) * |x - y| :=
  abs_sub_le_of_hasDerivAt hasDerivAt_ceG'' abs_ceG'''_le x y

private lemma hasDerivAt_ceHalfPhi (h : Bool) (u : ℝ) :
    HasDerivAt (ceHalfPhi h) (if h then 2 / (1 + (1 - u) ^ 2) else 2 / (1 + u ^ 2)) u := by
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    convert (Real.hasDerivAt_arctan u).const_mul 2 using 1
    · ext x; exact ceHalfPhi_false x
    · ring
  · simp only [↓reduceIte]
    have h1 : HasDerivAt (fun x ↦ Real.arctan (1 - x)) (1 / (1 + (1 - u) ^ 2) * (-1)) u :=
      (Real.hasDerivAt_arctan (1 - u)).comp u ((hasDerivAt_id u).const_sub 1)
    convert (h1.const_mul 2).const_sub Real.pi using 1
    · ext x; exact ceHalfPhi_true x
    · ring

private lemma abs_ceHalfPhi_sub_le (h : Bool) (u v : ℝ) :
    |ceHalfPhi h u - ceHalfPhi h v| ≤ 2 * |u - v| := by
  refine abs_sub_le_of_hasDerivAt (hasDerivAt_ceHalfPhi h) (fun t ↦ ?_) u v
  cases h <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [abs_of_pos (by positivity)]
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by nlinarith)
  · rw [abs_of_pos (by positivity)]
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by nlinarith)

private lemma abs_ceHalfPhi_false_sub_le_tight {u v : ℝ} (hu : (3 / 5 : ℝ) ≤ u)
    (hv : (3 / 5 : ℝ) ≤ v) : |ceHalfPhi false u - ceHalfPhi false v| ≤ (3 / 2 : ℝ) * |u - v| := by
  refine abs_sub_le_of_hasDerivAt_on_Icc (a := 3 / 5) (b := max u v)
    (fun t _ ↦ hasDerivAt_ceHalfPhi false t) (fun t ht ↦ ?_)
    ⟨hu, le_max_left _ _⟩ ⟨hv, le_max_right _ _⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith [ht.1]

private lemma abs_ceHalfPhi_true_sub_le_tight {u v : ℝ} (hu : u ≤ (2 / 5 : ℝ))
    (hv : v ≤ (2 / 5 : ℝ)) : |ceHalfPhi true u - ceHalfPhi true v| ≤ (3 / 2 : ℝ) * |u - v| := by
  refine abs_sub_le_of_hasDerivAt_on_Icc (a := min u v) (b := 2 / 5)
    (fun t _ ↦ hasDerivAt_ceHalfPhi true t) (fun t ht ↦ ?_)
    ⟨min_le_left _ _, hu⟩ ⟨min_le_right _ _, hv⟩
  simp only [↓reduceIte]
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith [ht.2]

private lemma ceA_eq_trig (φ θ : ℝ) :
    ceA φ θ = (ceG φ * Real.cos (θ - φ) + ceG' φ * Real.sin (θ - φ)) / ceG θ := by
  rw [ceA_def, cePsi_fst, cePsi_snd, ceU_fst, ceU_snd, Real.cos_sub, Real.sin_sub]
  field_simp [(ceG_pos θ).ne']; ring

private noncomputable def ceDAdp (φ θ : ℝ) : ℝ :=
  (ceG φ + ceG'' φ) * Real.sin (θ - φ) / ceG θ

private noncomputable def ceDAdt (φ θ : ℝ) : ℝ :=
  ((-ceG φ * Real.sin (θ - φ) + ceG' φ * Real.cos (θ - φ)) * ceG θ -
    (ceG φ * Real.cos (θ - φ) + ceG' φ * Real.sin (θ - φ)) * ceG' θ) / (ceG θ) ^ 2

private lemma hasDerivAt_ceA_fst (φ θ : ℝ) : HasDerivAt (fun x ↦ ceA x θ) (ceDAdp φ θ) φ := by
  have hcos : HasDerivAt (fun x ↦ Real.cos (θ - x)) (Real.sin (θ - φ)) φ := by
    have h := (Real.hasDerivAt_cos (θ - φ)).comp φ ((hasDerivAt_id φ).const_sub θ)
    convert h using 1
    · ext x; rfl
    · ring
  have hsin : HasDerivAt (fun x ↦ Real.sin (θ - x)) (-Real.cos (θ - φ)) φ := by
    have h := (Real.hasDerivAt_sin (θ - φ)).comp φ ((hasDerivAt_id φ).const_sub θ)
    convert h using 1
    · ext x; rfl
    · ring
  have hquot := (((hasDerivAt_ceG φ).mul hcos).add ((hasDerivAt_ceG' φ).mul hsin)).div_const
    (ceG θ)
  convert hquot using 1
  · ext x; simp only [ceA_eq_trig, Pi.add_apply, Pi.mul_apply]
  · dsimp only [ceDAdp]; ring

private lemma hasDerivAt_ceA_snd (φ θ : ℝ) : HasDerivAt (fun y ↦ ceA φ y) (ceDAdt φ θ) θ := by
  have hcos : HasDerivAt (fun y ↦ Real.cos (y - φ)) (-Real.sin (θ - φ)) θ := by
    have h := (Real.hasDerivAt_cos (θ - φ)).comp θ ((hasDerivAt_id θ).sub_const φ)
    convert h using 1
    · ext y; simp only [Function.comp_apply, id_eq]
    · ring
  have hsin : HasDerivAt (fun y ↦ Real.sin (y - φ)) (Real.cos (θ - φ)) θ := by
    have h := (Real.hasDerivAt_sin (θ - φ)).comp θ ((hasDerivAt_id θ).sub_const φ)
    convert h using 1
    · ext y; simp only [Function.comp_apply, id_eq]
    · ring
  have hquot := ((hcos.const_mul (ceG φ)).add (hsin.const_mul (ceG' φ))).div
    (hasDerivAt_ceG θ) (ceG_pos θ).ne'
  convert hquot using 1
  · ext y; simp only [ceA_eq_trig, Pi.add_apply, Pi.div_apply]
  · dsimp only [ceDAdt, Pi.add_apply]; ring

/-! ### Section 5: Theorem 2 — Non-scalar frame operator on `ceInULoc` -/

private noncomputable def ceS00Term (φ : ℝ) : ℝ := (ceU φ).1 * (cePsi φ).1

private lemma ceS00Term_eq (φ : ℝ) :
    ceS00Term φ = Real.cos φ * Real.cos φ - (ceG' φ / ceG φ) * (Real.sin φ * Real.cos φ) := by
  dsimp only [ceS00Term]; rw [ceU_fst, cePsi_fst]; field_simp [(ceG_pos φ).ne']

private lemma abs_ceS00Term_sub_le (x y : ℝ) : |ceS00Term x - ceS00Term y| ≤ 4 * |x - y| := by
  have hd : ∀ φ : ℝ, HasDerivAt ceS00Term
      (-Real.sin (2 * φ) -
        ((ceG'' φ * ceG φ - ceG' φ * ceG' φ) / (ceG φ) ^ 2 * (Real.sin φ * Real.cos φ) +
          (ceG' φ / ceG φ) * Real.cos (2 * φ))) φ := by
    intro φ
    have h1 := (Real.hasDerivAt_cos φ).mul (Real.hasDerivAt_cos φ)
    have h2 := (hasDerivAt_ceG' φ).div (hasDerivAt_ceG φ) (ceG_pos φ).ne'
    have h3 := (Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)
    convert h1.sub (h2.mul h3) using 1
    · ext t; simp only [ceS00Term_eq, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
    · rw [Real.sin_two_mul, Real.cos_two_mul']; simp only [Pi.mul_apply, Pi.div_apply]; ring
  refine abs_sub_le_of_hasDerivAt hd (fun φ ↦ ?_) x y
  have hG := ceG_bounds φ; have hGp := abs_ceG'_le φ; have hGpp := abs_ceG''_le φ
  have hs2 := Real.abs_sin_le_one (2 * φ); have hc2 := Real.abs_cos_le_one (2 * φ)
  have hsc : |Real.sin φ * Real.cos φ| ≤ 1 / 2 := by
    have habs : |2 * (Real.sin φ * Real.cos φ)| ≤ 1 := by
      rw [← mul_assoc, ← Real.sin_two_mul]; exact hs2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs; linarith
  have hq1 : |ceG' φ / ceG φ| ≤ 25 / 42 := by
    rw [abs_div, abs_of_pos (ceG_pos φ), div_le_iff₀ (ceG_pos φ)]; linarith [hG.1]
  have hq2 : |(ceG'' φ * ceG φ - ceG' φ * ceG' φ) / (ceG φ) ^ 2| ≤ 4 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos (ceG_pos φ)), div_le_iff₀ (sq_pos_of_pos (ceG_pos φ))]
    have h1 : |ceG'' φ * ceG φ| ≤ (11 / 5) * (29 / 25) := by
      rw [abs_mul, abs_of_pos (ceG_pos φ)]
      exact mul_le_mul hGpp hG.2 (ceG_pos φ).le (by norm_num)
    have h2 : |ceG' φ * ceG' φ| ≤ (1 / 2) * (1 / 2) := by
      rw [abs_mul]; exact mul_le_mul hGp hGp (abs_nonneg _) (by norm_num)
    have hnum := (abs_sub _ _).trans (add_le_add h1 h2)
    have hden : (21 / 25 : ℝ) ^ 2 ≤ (ceG φ) ^ 2 := by nlinarith [hG.1]
    nlinarith
  have ht1 : |((ceG'' φ * ceG φ - ceG' φ * ceG' φ) / (ceG φ) ^ 2) *
      (Real.sin φ * Real.cos φ)| ≤ 2 := by
    rw [abs_mul]; linarith [mul_le_mul hq2 hsc (abs_nonneg _) (by norm_num)]
  have ht2 : |(ceG' φ / ceG φ) * Real.cos (2 * φ)| ≤ 25 / 42 := by
    rw [abs_mul]; linarith [mul_le_mul hq1 hc2 (abs_nonneg _) (by norm_num)]
  have htri : |-Real.sin (2 * φ) -
      ((ceG'' φ * ceG φ - ceG' φ * ceG' φ) / (ceG φ) ^ 2 * (Real.sin φ * Real.cos φ) +
        (ceG' φ / ceG φ) * Real.cos (2 * φ))| ≤
      |-Real.sin (2 * φ)| +
        (|(ceG'' φ * ceG φ - ceG' φ * ceG' φ) / (ceG φ) ^ 2 * (Real.sin φ * Real.cos φ)| +
          |(ceG' φ / ceG φ) * Real.cos (2 * φ)|) :=
    (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  rw [abs_neg] at htri; linarith

private def ivCenterCS : Fin 3 → IVal × IVal :=
  ![ivWeierstrass false 619 1024, ivWeierstrass true 389 1024, ivWeierstrass true 3989 4096]

private lemma ivCenterCS_contains (i : Fin 3) :
    let φc := fun j ↦ ceHalfPhi (![false, true, true] j) (ceUCenter j)
    (ivCenterCS i).1.Contains (Real.cos (φc i)) ∧ (ivCenterCS i).2.Contains (Real.sin (φc i)) := by
  fin_cases i
  · simpa [ivCenterCS, ceUCenter_def] using ivWeierstrass_contains false 619 (q := 1024) (by decide)
  · simpa [ivCenterCS, ceUCenter_def] using ivWeierstrass_contains true 389 (q := 1024) (by decide)
  · simpa [ivCenterCS, ceUCenter_def] using ivWeierstrass_contains true 3989 (q := 4096) (by decide)

private lemma ivCenterG_pos (i : Fin 3) : 0 < (ivCeG (ivCenterCS i).1 (ivCenterCS i).2).lo := by
  fin_cases i <;> decide

private def ivCenterS00 : IVal :=
  ((ivCeS00Term (ivCenterCS 0)).add (ivCeS00Term (ivCenterCS 1))).add (ivCeS00Term (ivCenterCS 2))

/-- Everywhere on the open box `ceInULoc`, the top-left frame-operator entry exceeds `3 / 2`, so
the frame operator cannot be a scalar multiple of the identity. -/
theorem ceS00_gt_three_halves_of_ceInULoc {h : Fin 3 → Bool} {u : Fin 3 → ℝ}
    (hloc : ceInULoc h u) :
    (3 / 2 : ℝ) <
      ∑ j : Fin 3, (ceU (ceHalfPhi (h j) (u j))).1 * (cePsi (ceHalfPhi (h j) (u j))).1 := by
  obtain ⟨hh, hu⟩ := ceInULoc_iff.mp hloc
  subst hh
  set φc : Fin 3 → ℝ := fun j ↦ ceHalfPhi (![false, true, true] j) (ceUCenter j)
  set φ : Fin 3 → ℝ := fun j ↦ ceHalfPhi (![false, true, true] j) (u j)
  have hS00c : ivCenterS00.Contains (∑ j : Fin 3, ceS00Term (φc j)) := by
    rw [Fin.sum_univ_three]
    exact ((ivCeS00Term_contains (ivCenterCS_contains 0) (ivCenterG_pos 0)).add
      (ivCeS00Term_contains (ivCenterCS_contains 1) (ivCenterG_pos 1))).add
      (ivCeS00Term_contains (ivCenterCS_contains 2) (ivCenterG_pos 2))
  have hc_gt : (155 / 100 : ℝ) < ∑ j : Fin 3, ceS00Term (φc j) :=
    hS00c.gt_of_lo_gt (p := 155) (q := 100) (by decide) (by decide)
  have hdiff : ∀ j : Fin 3, |ceS00Term (φ j) - ceS00Term (φc j)| ≤ 1 / 128 := fun j ↦ by
    linarith [abs_ceS00Term_sub_le (φ j) (φc j),
      abs_ceHalfPhi_sub_le (![false, true, true] j) (u j) (ceUCenter j), hu j]
  have hsum : |(∑ j : Fin 3, ceS00Term (φ j)) - ∑ j : Fin 3, ceS00Term (φc j)| ≤ 3 / 128 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin 3, (ceS00Term (φ j) - ceS00Term (φc j))|
        ≤ ∑ j : Fin 3, |ceS00Term (φ j) - ceS00Term (φc j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, (1 / 128 : ℝ) := Finset.sum_le_sum fun j _ ↦ hdiff j
      _ = 3 / 128 := by norm_num
  rw [abs_le] at hsum
  change (3 / 2 : ℝ) < ∑ j : Fin 3, ceS00Term (φ j)
  linarith

/-! ### Section 6: Theorem 3 — Local constant-vector descent on `ceInUBnb` -/

private def ivRPhi : Fin 3 → ℤ :=
  ![9 * (ceScale : ℤ) / 8192 + 1, 9 * (ceScale : ℤ) / 8192 + 1, 12 * (ceScale : ℤ) / 8192 + 1]

private def ivGBox (i : Fin 3) : IVal :=
  (ivCeG (ivCenterCS i).1 (ivCenterCS i).2).widen ((ivRPhi i + 1) / 2)

private def ivGpBox (i : Fin 3) : IVal :=
  (ivCeG' (ivCenterCS i).1 (ivCenterCS i).2).widen ((11 * ivRPhi i + 4) / 5)

private def ivGppBox (i : Fin 3) : IVal :=
  (ivCeG'' (ivCenterCS i).1 (ivCenterCS i).2).widen (13 * ivRPhi i)

private def ivSinDiffBox (j k : Fin 3) : IVal :=
  (((ivCenterCS k).2.mul (ivCenterCS j).1).sub ((ivCenterCS k).1.mul (ivCenterCS j).2)).widen
    (ivRPhi j + ivRPhi k)

private def ivCosDiffBox (j k : Fin 3) : IVal :=
  (((ivCenterCS k).1.mul (ivCenterCS j).1).add ((ivCenterCS k).2.mul (ivCenterCS j).2)).widen
    (ivRPhi j + ivRPhi k)

private def ivDAdpBox (j k : Fin 3) : IVal :=
  (((ivGBox j).add (ivGppBox j)).mul (ivSinDiffBox j k)).divPos (ivGBox k)

private def ivDAdtBox (j k : Fin 3) : IVal :=
  let num1 := ((ivGBox j).mul (ivSinDiffBox j k)).neg.add ((ivGpBox j).mul (ivCosDiffBox j k))
  let num2 := ((ivGBox j).mul (ivCosDiffBox j k)).add ((ivGpBox j).mul (ivSinDiffBox j k))
  ((num1.mul (ivGBox k)).sub (num2.mul (ivGpBox k))).divPos ((ivGBox k).mul (ivGBox k))

private def ivABox (j k : Fin 3) : IVal :=
  let drift := ((ivDAdpBox j k).absMax * ivRPhi j + (ivDAdtBox j k).absMax * ivRPhi k) /
    (ceScale : ℤ) + 1
  (ivCeA (ivCenterCS j) (ivCenterCS k)).widen drift

private lemma ivGBox_pos (i : Fin 3) : 0 < (ivGBox i).lo := by fin_cases i <;> decide
private lemma ivGBox_sq_pos (i : Fin 3) : 0 < ((ivGBox i).mul (ivGBox i)).lo := by
  fin_cases i <;> decide

private lemma phi_box_of_ceInUBnb {u : Fin 3 → ℝ}
    (hu : ∀ i : Fin 3, |u i - ceUCenter i| ≤ (3 : ℝ) / 4096) (i : Fin 3) :
    |ceHalfPhi (![false, true, true] i) (u i) -
      ceHalfPhi (![false, true, true] i) (ceUCenter i)| ≤ (ivRPhi i : ℝ) / (ceScale : ℝ) := by
  fin_cases i
  · change |ceHalfPhi false (u 0) - ceHalfPhi false (ceUCenter 0)| ≤ (ivRPhi 0 : ℝ) / (ceScale : ℝ)
    have hu0 : |u 0 - 619 / 1024| ≤ 3 / 4096 := by simpa [ceUCenter_def] using hu 0
    have hge : (3 / 5 : ℝ) ≤ u 0 := by rw [abs_le] at hu0; linarith
    have hcge : (3 / 5 : ℝ) ≤ ceUCenter 0 := by norm_num [ceUCenter_def]
    have h1 := abs_ceHalfPhi_false_sub_le_tight hge hcge
    have h3 : (9 : ℝ) / 8192 ≤ (ivRPhi 0 : ℝ) / (ceScale : ℝ) := by norm_num [ivRPhi, ceScale]
    linarith [hu 0]
  · change |ceHalfPhi true (u 1) - ceHalfPhi true (ceUCenter 1)| ≤ (ivRPhi 1 : ℝ) / (ceScale : ℝ)
    have hu1 : |u 1 - 389 / 1024| ≤ 3 / 4096 := by simpa [ceUCenter_def] using hu 1
    have hle : u 1 ≤ (2 / 5 : ℝ) := by rw [abs_le] at hu1; linarith
    have hcle : ceUCenter 1 ≤ (2 / 5 : ℝ) := by norm_num [ceUCenter_def]
    have h1 := abs_ceHalfPhi_true_sub_le_tight hle hcle
    have h3 : (9 : ℝ) / 8192 ≤ (ivRPhi 1 : ℝ) / (ceScale : ℝ) := by norm_num [ivRPhi, ceScale]
    linarith [hu 1]
  · change |ceHalfPhi true (u 2) - ceHalfPhi true (ceUCenter 2)| ≤ (ivRPhi 2 : ℝ) / (ceScale : ℝ)
    have h1 := abs_ceHalfPhi_sub_le true (u 2) (ceUCenter 2)
    have h3 : (12 : ℝ) / 8192 ≤ (ivRPhi 2 : ℝ) / (ceScale : ℝ) := by norm_num [ivRPhi, ceScale]
    linarith [hu 2]

private lemma ivBox_eval_contains {i : Fin 3} {p : ℝ}
    (hp : |p - ceHalfPhi (![false, true, true] i) (ceUCenter i)| ≤
      (ivRPhi i : ℝ) / (ceScale : ℝ)) :
    (ivGBox i).Contains (ceG p) ∧ (ivGpBox i).Contains (ceG' p) ∧
      (ivGppBox i).Contains (ceG'' p) := by
  set pc := ceHalfPhi (![false, true, true] i) (ceUCenter i)
  have hS : (0 : ℝ) < (ceScale : ℝ) := ceScale_pos_real
  have hcs := ivCenterCS_contains i
  refine ⟨(ivCeG_contains hcs.1 hcs.2).widen ?_,
    (ivCeG'_contains hcs.1 hcs.2).widen ?_,
    (ivCeG''_contains hcs.1 hcs.2).widen ?_⟩
  · have hi : (ivRPhi i : ℝ) ≤ 2 * (((ivRPhi i + 1) / 2 : ℤ) : ℝ) := by
      exact_mod_cast (show ivRPhi i ≤ 2 * ((ivRPhi i + 1) / 2) by fin_cases i <;> decide)
    have h2 : (1 / 2 : ℝ) * ((ivRPhi i : ℝ) / (ceScale : ℝ)) ≤
        (((ivRPhi i + 1) / 2 : ℤ) : ℝ) / (ceScale : ℝ) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hS]; linarith
    exact ((abs_ceG_sub_le p pc).trans (mul_le_mul_of_nonneg_left hp (by norm_num))).trans h2
  · have hi : 11 * (ivRPhi i : ℝ) ≤ 5 * (((11 * ivRPhi i + 4) / 5 : ℤ) : ℝ) := by
      exact_mod_cast (show 11 * ivRPhi i ≤ 5 * ((11 * ivRPhi i + 4) / 5) by fin_cases i <;> decide)
    have h2 : (11 / 5 : ℝ) * ((ivRPhi i : ℝ) / (ceScale : ℝ)) ≤
        (((11 * ivRPhi i + 4) / 5 : ℤ) : ℝ) / (ceScale : ℝ) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hS]; linarith
    exact ((abs_ceG'_sub_le p pc).trans (mul_le_mul_of_nonneg_left hp (by norm_num))).trans h2
  · convert (abs_ceG''_sub_le p pc).trans (mul_le_mul_of_nonneg_left hp (by norm_num)) using 1
    push_cast; ring

private lemma ivSinCosDiffBox_contains {j k : Fin 3} {p t : ℝ}
    (hp : |p - ceHalfPhi (![false, true, true] j) (ceUCenter j)| ≤
      (ivRPhi j : ℝ) / (ceScale : ℝ))
    (ht : |t - ceHalfPhi (![false, true, true] k) (ceUCenter k)| ≤
      (ivRPhi k : ℝ) / (ceScale : ℝ)) :
    (ivSinDiffBox j k).Contains (Real.sin (t - p)) ∧
      (ivCosDiffBox j k).Contains (Real.cos (t - p)) := by
  set pj := ceHalfPhi (![false, true, true] j) (ceUCenter j)
  set pk := ceHalfPhi (![false, true, true] k) (ceUCenter k)
  have hcsj := ivCenterCS_contains j; have hcsk := ivCenterCS_contains k
  have hdiff : |(t - p) - (pk - pj)| ≤ ((ivRPhi j + ivRPhi k : ℤ) : ℝ) / (ceScale : ℝ) := by
    rw [show (t - p) - (pk - pj) = (t - pk) - (p - pj) by ring]
    calc |(t - pk) - (p - pj)| ≤ |t - pk| + |p - pj| := abs_sub _ _
      _ ≤ (ivRPhi k : ℝ) / (ceScale : ℝ) + (ivRPhi j : ℝ) / (ceScale : ℝ) := add_le_add ht hp
      _ = ((ivRPhi j + ivRPhi k : ℤ) : ℝ) / (ceScale : ℝ) := by push_cast; ring
  have hsin_lip : |Real.sin (t - p) - Real.sin (pk - pj)| ≤ |(t - p) - (pk - pj)| := by
    simpa using abs_sub_le_of_hasDerivAt Real.hasDerivAt_sin Real.abs_cos_le_one (t - p) (pk - pj)
  have hcos_lip : |Real.cos (t - p) - Real.cos (pk - pj)| ≤ |(t - p) - (pk - pj)| := by
    have h := abs_sub_le_of_hasDerivAt Real.hasDerivAt_cos
      (fun x ↦ by simpa using Real.abs_sin_le_one x) (t - p) (pk - pj)
    simpa [one_mul] using h
  refine ⟨?_, ?_⟩
  · have hsc := (hcsk.2.mul hcsj.1).sub (hcsk.1.mul hcsj.2)
    rw [← Real.sin_sub] at hsc
    exact hsc.widen (hsin_lip.trans hdiff)
  · have hcc := (hcsk.1.mul hcsj.1).add (hcsk.2.mul hcsj.2)
    rw [← Real.cos_sub] at hcc
    exact hcc.widen (hcos_lip.trans hdiff)

private lemma ivDAdpBox_contains {j k : Fin 3} {p t : ℝ}
    (hp : |p - ceHalfPhi (![false, true, true] j) (ceUCenter j)| ≤
      (ivRPhi j : ℝ) / (ceScale : ℝ))
    (ht : |t - ceHalfPhi (![false, true, true] k) (ceUCenter k)| ≤
      (ivRPhi k : ℝ) / (ceScale : ℝ)) : (ivDAdpBox j k).Contains (ceDAdp p t) := by
  have ⟨hGj, _, hGppj⟩ := ivBox_eval_contains hp
  have ⟨hGk, _, _⟩ := ivBox_eval_contains ht
  have ⟨hsd, _⟩ := ivSinCosDiffBox_contains hp ht
  exact ((hGj.add hGppj).mul hsd).divPos hGk (ivGBox_pos k)

private lemma ivDAdtBox_contains {j k : Fin 3} {p t : ℝ}
    (hp : |p - ceHalfPhi (![false, true, true] j) (ceUCenter j)| ≤
      (ivRPhi j : ℝ) / (ceScale : ℝ))
    (ht : |t - ceHalfPhi (![false, true, true] k) (ceUCenter k)| ≤
      (ivRPhi k : ℝ) / (ceScale : ℝ)) : (ivDAdtBox j k).Contains (ceDAdt p t) := by
  have ⟨hGj, hGpj, _⟩ := ivBox_eval_contains hp
  have ⟨hGk, hGpk, _⟩ := ivBox_eval_contains ht
  have ⟨hsd, hcd⟩ := ivSinCosDiffBox_contains hp ht
  have hnum1 : (((ivGBox j).mul (ivSinDiffBox j k)).neg.add
      ((ivGpBox j).mul (ivCosDiffBox j k))).Contains
      (-ceG p * Real.sin (t - p) + ceG' p * Real.cos (t - p)) := by
    simpa [neg_mul] using ((hGj.mul hsd).neg).add (hGpj.mul hcd)
  have hnum2 := (hGj.mul hcd).add (hGpj.mul hsd)
  have hsq : ((ivGBox k).mul (ivGBox k)).Contains ((ceG t) ^ 2) := by rw [sq]; exact hGk.mul hGk
  exact ((hnum1.mul hGk).sub (hnum2.mul hGpk)).divPos hsq (ivGBox_sq_pos k)

private lemma ivABox_contains {j k : Fin 3} {p t : ℝ}
    (hp : |p - ceHalfPhi (![false, true, true] j) (ceUCenter j)| ≤
      (ivRPhi j : ℝ) / (ceScale : ℝ))
    (ht : |t - ceHalfPhi (![false, true, true] k) (ceUCenter k)| ≤
      (ivRPhi k : ℝ) / (ceScale : ℝ)) : (ivABox j k).Contains (ceA p t) := by
  set pj := ceHalfPhi (![false, true, true] j) (ceUCenter j)
  set pk := ceHalfPhi (![false, true, true] k) (ceUCenter k)
  have hS : (0 : ℝ) < (ceScale : ℝ) := ceScale_pos_real
  have hSZ : (0 : ℤ) < (ceScale : ℤ) := by decide
  have hAc := ivCeA_contains (ivCenterCS_contains j) (ivCenterCS_contains k) (ivCenterG_pos k)
  have hrj_nn : (0 : ℝ) ≤ (ivRPhi j : ℝ) / (ceScale : ℝ) :=
    div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ ivRPhi j by fin_cases j <;> decide)) hS.le
  have hrk_nn : (0 : ℝ) ≤ (ivRPhi k : ℝ) / (ceScale : ℝ) :=
    div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ ivRPhi k by fin_cases k <;> decide)) hS.le
  have h1 : |ceA p t - ceA pj t| ≤ ((ivDAdpBox j k).absMax : ℝ) / (ceScale : ℝ) * |p - pj| := by
    refine abs_sub_le_of_hasDerivAt_on_Icc (a := pj - (ivRPhi j : ℝ) / (ceScale : ℝ))
      (b := pj + (ivRPhi j : ℝ) / (ceScale : ℝ)) (fun x _ ↦ hasDerivAt_ceA_fst x t) (fun x hx ↦ ?_)
      (by rw [abs_le] at hp; exact ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
    have hx' : |x - pj| ≤ (ivRPhi j : ℝ) / (ceScale : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    exact (ivDAdpBox_contains hx' ht).abs_le_absMax
  have h2 : |ceA pj t - ceA pj pk| ≤ ((ivDAdtBox j k).absMax : ℝ) / (ceScale : ℝ) * |t - pk| := by
    have hpj : |pj - pj| ≤ (ivRPhi j : ℝ) / (ceScale : ℝ) := by simpa using hrj_nn
    refine abs_sub_le_of_hasDerivAt_on_Icc (a := pk - (ivRPhi k : ℝ) / (ceScale : ℝ))
      (b := pk + (ivRPhi k : ℝ) / (ceScale : ℝ)) (fun y _ ↦ hasDerivAt_ceA_snd pj y) (fun y hy ↦ ?_)
      (by rw [abs_le] at ht; exact ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
    have hy' : |y - pk| ≤ (ivRPhi k : ℝ) / (ceScale : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    exact (ivDAdtBox_contains hpj hy').abs_le_absMax
  have hlp_nn : (0 : ℝ) ≤ ((ivDAdpBox j k).absMax : ℝ) / (ceScale : ℝ) :=
    div_nonneg (by exact_mod_cast (le_trans (abs_nonneg _) (le_max_left _ _))) hS.le
  have hlt_nn : (0 : ℝ) ≤ ((ivDAdtBox j k).absMax : ℝ) / (ceScale : ℝ) :=
    div_nonneg (by exact_mod_cast (le_trans (abs_nonneg _) (le_max_left _ _))) hS.le
  refine hAc.widen ?_
  have htri : |ceA p t - ceA pj pk| ≤ |ceA p t - ceA pj t| + |ceA pj t - ceA pj pk| := by
    simpa [sub_add_sub_cancel] using abs_add_le (ceA p t - ceA pj t) (ceA pj t - ceA pj pk)
  set num : ℤ := (ivDAdpBox j k).absMax * ivRPhi j + (ivDAdtBox j k).absMax * ivRPhi k
  have hbound : |ceA p t - ceA pj pk| ≤ (num : ℝ) / ((ceScale : ℝ) * (ceScale : ℝ)) := by
    calc |ceA p t - ceA pj pk|
        ≤ ((ivDAdpBox j k).absMax : ℝ) / (ceScale : ℝ) * ((ivRPhi j : ℝ) / (ceScale : ℝ)) +
            ((ivDAdtBox j k).absMax : ℝ) / (ceScale : ℝ) * ((ivRPhi k : ℝ) / (ceScale : ℝ)) :=
          htri.trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hp hlp_nn))
            (h2.trans (mul_le_mul_of_nonneg_left ht hlt_nn)))
      _ = (num : ℝ) / ((ceScale : ℝ) * (ceScale : ℝ)) := by simp [num]; ring
  have hd : (num : ℝ) / (ceScale : ℝ) ≤ ((num / (ceScale : ℤ) + 1 : ℤ) : ℝ) := by
    simpa using le_ediv_add_one_cast num hSZ
  rw [← div_div] at hbound
  exact hbound.trans (div_le_div_of_nonneg_right hd hS.le)

private lemma eventually_abs_lt_of_neg_hasDerivAt_pos {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hf0 : f 0 < 0) (hd : 0 < d) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |f t| < |f 0| := by
  have hlt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f 0 < f t := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hx ↦ ne_of_gt hx
    have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (f t - f 0))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds d) := by
      simpa [smul_eq_mul, zero_add] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hf).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    filter_upwards [hslope.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with t ht htpos
    have hmul : 0 < t * (t⁻¹ * (f t - f 0)) := mul_pos htpos ht
    rw [mul_inv_cancel_left₀ (ne_of_gt htpos)] at hmul; linarith
  filter_upwards [hlt, hf.continuousAt.continuousWithinAt.eventually (gt_mem_nhds hf0)] with
    t h1 h2
  rw [abs_of_neg h2, abs_of_neg hf0]; linarith

private lemma eventually_abs_lt_of_pos_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hf0 : 0 < f 0) (hd : d < 0) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |f t| < |f 0| := by
  filter_upwards [eventually_abs_lt_of_neg_hasDerivAt_pos hf.neg (neg_lt_zero.mpr hf0)
    (neg_pos.mpr hd)] with t ht
  simpa [abs_neg] using ht

private lemma continuous_ceA_pair {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ ceA (f t) (g t)) := by
  have hG : Continuous ceG :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_ceG x).continuousAt
  have hGp : Continuous ceG' :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_ceG' x).continuousAt
  have heq : (fun t ↦ ceA (f t) (g t)) = fun t ↦
      (ceG (f t) * Real.cos (g t - f t) + ceG' (f t) * Real.sin (g t - f t)) / ceG (g t) := by
    ext t; exact ceA_eq_trig (f t) (g t)
  rw [heq]
  exact (((hG.comp hf).mul (Real.continuous_cos.comp (hg.sub hf))).add
    ((hGp.comp hf).mul (Real.continuous_sin.comp (hg.sub hf)))).div
    (hG.comp hg) (fun t ↦ (ceG_pos (g t)).ne')

/-- Every admissible configuration in the inner box `ceInUBnb` can be perturbed along `(1, -1, 0)`
to remain admissible while strictly reducing the maximal off-diagonal Gram correlation. -/
theorem exists_strictly_better_of_ceInUBnb {h : Fin 3 → Bool} {u : Fin 3 → ℝ}
    (hbnb : ceInUBnb h u)
    (hpos : 0 < ceDetS (fun i ↦ ceHalfPhi (h i) (u i)))
    (hlt : ceDetS (fun i ↦ ceHalfPhi (h i) (u i)) < 9 / 4) :
    ∃ φ' : Fin 3 → ℝ,
      0 < ceDetS φ' ∧ ceDetS φ' < 9 / 4 ∧
      discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ' j) (φ' k)|) <
        discreteOffDiagMax (by decide : 1 < 3)
          (fun j k ↦ |ceA (ceHalfPhi (h j) (u j)) (ceHalfPhi (h k) (u k))|) := by
  obtain ⟨hh, hu⟩ := ceInUBnb_iff.mp hbnb
  subst hh
  set φ : Fin 3 → ℝ := fun i ↦ ceHalfPhi (![false, true, true] i) (u i)
  have hbox := phi_box_of_ceInUBnb hu
  have hAbox : ∀ j k : Fin 3, (ivABox j k).Contains (ceA (φ j) (φ k)) :=
    fun j k ↦ ivABox_contains (hbox j) (hbox k)
  have hA01 : |ceA (φ 0) (φ 1)| < 531 / 1000 :=
    (hAbox 0 1).abs_lt_of_bounds (p := 531) (q := 1000) (by decide) (by decide) (by decide)
  have hA10 : |ceA (φ 1) (φ 0)| < 531 / 1000 :=
    (hAbox 1 0).abs_lt_of_bounds (p := 531) (q := 1000) (by decide) (by decide) (by decide)
  have hA12 : |ceA (φ 1) (φ 2)| < 531 / 1000 :=
    (hAbox 1 2).abs_lt_of_bounds (p := 531) (q := 1000) (by decide) (by decide) (by decide)
  have hA02_lt : ceA (φ 0) (φ 2) < (-532 : ℤ) / (1000 : ℕ) :=
    (hAbox 0 2).lt_of_hi_lt (p := -532) (q := 1000) (by decide) (by decide)
  have hA02_neg : ceA (φ 0) (φ 2) < 0 := by norm_num at hA02_lt; linarith
  have hA02_abs : (532 / 1000 : ℝ) < |ceA (φ 0) (φ 2)| := by
    rw [abs_of_neg hA02_neg]; norm_num at hA02_lt; linarith
  have hA20_neg : ceA (φ 2) (φ 0) < 0 := by
    simpa using (hAbox 2 0).lt_of_hi_lt (p := 0) (q := 1) (by decide) (by decide)
  have hA21_pos : 0 < ceA (φ 2) (φ 1) := by
    simpa using (hAbox 2 1).gt_of_lo_gt (p := 0) (q := 1) (by decide) (by decide)
  have hd02 : 0 < ceDAdp (φ 0) (φ 2) := by
    have h0 := (ivDAdpBox_contains (hbox 0) (hbox 2)).gt_of_lo_gt (p := 0) (q := 1)
      (by decide) (by decide)
    rw [Int.cast_zero, zero_div] at h0; exact h0
  have hd20 : 0 < ceDAdt (φ 2) (φ 0) := by
    have h0 := (ivDAdtBox_contains (hbox 2) (hbox 0)).gt_of_lo_gt (p := 0) (q := 1)
      (by decide) (by decide)
    rw [Int.cast_zero, zero_div] at h0; exact h0
  have hd21 : 0 < ceDAdt (φ 2) (φ 1) := by
    have h0 := (ivDAdtBox_contains (hbox 2) (hbox 1)).gt_of_lo_gt (p := 0) (q := 1)
      (by decide) (by decide)
    rw [Int.cast_zero, zero_div] at h0; exact h0
  let ψ : ℝ → Fin 3 → ℝ := fun t ↦ ![φ 0 + t, φ 1 - t, φ 2]
  have hψ0 : ψ 0 = φ := by ext i; fin_cases i <;> simp [ψ]
  have hψ_cont : ∀ i : Fin 3, Continuous (fun t ↦ ψ t i) := by
    intro i; fin_cases i
    · change Continuous (fun t ↦ φ 0 + t); fun_prop
    · change Continuous (fun t ↦ φ 1 - t); fun_prop
    · change Continuous (fun _ : ℝ ↦ φ 2); fun_prop
  have hA_cont : ∀ j k : Fin 3, Continuous (fun t ↦ ceA (ψ t j) (ψ t k)) :=
    fun j k ↦ continuous_ceA_pair (hψ_cont j) (hψ_cont k)
  have hdet_cont : Continuous (fun t ↦ ceDetS (ψ t)) := by
    have heq : (fun t ↦ ceDetS (ψ t)) = fun t ↦
        3 - (ceA (ψ t 0) (ψ t 1) * ceA (ψ t 1) (ψ t 0) +
          ceA (ψ t 0) (ψ t 2) * ceA (ψ t 2) (ψ t 0) +
          ceA (ψ t 1) (ψ t 2) * ceA (ψ t 2) (ψ t 1)) := by ext t; exact ceDetS_def (ψ t)
    rw [heq]
    exact continuous_const.sub ((((hA_cont 0 1).mul (hA_cont 1 0)).add
      ((hA_cont 0 2).mul (hA_cont 2 0))).add ((hA_cont 1 2).mul (hA_cont 2 1)))
  have hev_pos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ceDetS (ψ t) :=
    hdet_cont.continuousAt.continuousWithinAt.eventually (lt_mem_nhds (by simpa [hψ0] using hpos))
  have hev_lt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ceDetS (ψ t) < 9 / 4 :=
    hdet_cont.continuousAt.continuousWithinAt.eventually (gt_mem_nhds (by simpa [hψ0] using hlt))
  have hev_01 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |ceA (ψ t 0) (ψ t 1)| < |ceA (φ 0) (φ 2)| :=
    (hA_cont 0 1).abs.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [hψ0] using hA01.trans (by linarith)))
  have hev_10 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |ceA (ψ t 1) (ψ t 0)| < |ceA (φ 0) (φ 2)| :=
    (hA_cont 1 0).abs.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [hψ0] using hA10.trans (by linarith)))
  have hev_12 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |ceA (ψ t 1) (ψ t 2)| < |ceA (φ 0) (φ 2)| :=
    (hA_cont 1 2).abs.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [hψ0] using hA12.trans (by linarith)))
  have hev_02 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |ceA (ψ t 0) (ψ t 2)| < |ceA (φ 0) (φ 2)| := by
    have hd : HasDerivAt (fun t ↦ ceA (ψ t 0) (ψ t 2)) (ceDAdp (φ 0) (φ 2)) 0 := by
      have h1 := (hasDerivAt_ceA_fst (φ 0 + 0) (φ 2)).comp (0 : ℝ) ((hasDerivAt_id 0).const_add _)
      convert h1 using 1
      · ext t; simp [ψ]
      · simp
    simpa [hψ0] using eventually_abs_lt_of_neg_hasDerivAt_pos hd
      (by simpa [hψ0] using hA02_neg) hd02
  have hev_20 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |ceA (ψ t 2) (ψ t 0)| < |ceA (φ 2) (φ 0)| := by
    have hd : HasDerivAt (fun t ↦ ceA (ψ t 2) (ψ t 0)) (ceDAdt (φ 2) (φ 0)) 0 := by
      have h1 := (hasDerivAt_ceA_snd (φ 2) (φ 0 + 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_add _)
      convert h1 using 1
      · ext t; simp [ψ]
      · simp
    simpa [hψ0] using eventually_abs_lt_of_neg_hasDerivAt_pos hd
      (by simpa [hψ0] using hA20_neg) hd20
  have hev_21 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |ceA (ψ t 2) (ψ t 1)| < |ceA (φ 2) (φ 1)| := by
    have hd : HasDerivAt (fun t ↦ ceA (ψ t 2) (ψ t 1)) (-ceDAdt (φ 2) (φ 1)) 0 := by
      have h1 := (hasDerivAt_ceA_snd (φ 2) (φ 1 - 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_sub _)
      convert h1 using 1
      · ext t; simp [ψ]
      · simp
    simpa [hψ0] using eventually_abs_lt_of_pos_hasDerivAt_neg hd
      (by simpa [hψ0] using hA21_pos) (neg_lt_zero.mpr hd21)
  have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ceDetS (ψ t) ∧ ceDetS (ψ t) < 9 / 4 ∧
      |ceA (ψ t 0) (ψ t 1)| < |ceA (φ 0) (φ 2)| ∧
      |ceA (ψ t 1) (ψ t 0)| < |ceA (φ 0) (φ 2)| ∧
      |ceA (ψ t 1) (ψ t 2)| < |ceA (φ 0) (φ 2)| ∧
      |ceA (ψ t 0) (ψ t 2)| < |ceA (φ 0) (φ 2)| ∧
      |ceA (ψ t 2) (ψ t 0)| < |ceA (φ 2) (φ 0)| ∧
      |ceA (ψ t 2) (ψ t 1)| < |ceA (φ 2) (φ 1)| := by
    filter_upwards [hev_pos, hev_lt, hev_01, hev_10, hev_12, hev_02, hev_20, hev_21]
      with t h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, ht1, ht2, ht01, ht10, ht12, ht02, ht20, ht21⟩ := hall.exists
  refine ⟨ψ t, ht1, ht2, ?_⟩
  obtain ⟨j, k, hjk, heq⟩ :=
    exists_eq_discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (ψ t j) (ψ t k)|)
  rw [← heq]
  have hle02 : |ceA (φ 0) (φ 2)| ≤
      discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) :=
    le_discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) (by decide)
  have hle20 : |ceA (φ 2) (φ 0)| ≤
      discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) :=
    le_discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) (by decide)
  have hle21 : |ceA (φ 2) (φ 1)| ≤
      discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) :=
    le_discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) (by decide)
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact ht01.trans_le hle02
  · exact ht02.trans_le hle02
  · exact ht10.trans_le hle02
  · exact absurd rfl hjk
  · exact ht12.trans_le hle02
  · exact ht20.trans_le hle20
  · exact ht21.trans_le hle21
  · exact absurd rfl hjk

end Papers.arxiv_2201_00980
