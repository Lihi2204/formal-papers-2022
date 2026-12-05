module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mazen Bou Khuzam, "A Direct Proof of the
   2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals", arXiv:2202.01061v1,
   https://arxiv.org/abs/2202.01061v1. Original paper copyright (c) 2021-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01061.PlanarStandardForm
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Convex Quadrilateral Angles, Theorem 1, and Corollaries 1 & 2

This module formalizes the trigonometric angle expansion of the planar 4-point Atiyah determinant
and its two cosine lower bounds from Section 3 of Mazen Bou Khuzam's *"A Direct Proof of the 2nd
Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals"* (`arXiv:2202.01061`):

* **2D orientation and oriented angles**: we define `orient2 p q r = (star (q - p) * (r - p)).im`
  (twice the signed Euclidean area of $\triangle p q r$) and the oriented angle
  `vecAngle v w = Complex.arg (w * star v)`, proving `vecAngle v w ∈ (0, π)` when
  `0 < (star v * w).im`, additivity `vecAngle v₁ v₂ + vecAngle v₂ v₃ = vecAngle v₁ v₃`, and the
  triangle angle sum `α + β + γ = π`.
* **Convex quadrilaterals and the 12 angles**: `IsConvexQuad z` requires all four cyclic triples
  of `z : Fin 4 → ℂ` to be positively oriented. We define the twelve interior angles
  `alphaAngle z j`, `betaAngle z j`, and `gammaAngle z j` (`j : Fin 4`, corresponding to
  Figure 1, `main.tex` lines 297–365), proving `alphaAngle z j + betaAngle z j = gammaAngle z j`
  and `alphaAngle z (j + 1) + gammaAngle z (j + 2) + betaAngle z (j + 3) = π`.
* **Theorem 1 and Corollaries 1 & 2**: expanding the 24-permutation formula in terms of
  $\alpha_j, \beta_j, \gamma_j$ and splitting $\cos(\theta \pm \phi) = \cos \theta \cos \phi \mp
  \sin \theta \sin \phi$, we prove `angularDet z = 24 + 8 * S1 z + 2 * S2 z + sineTermE z`
  (Theorem 1, lines 540–548), the triangle cosine identity
  $\cos \alpha + \cos \beta + \cos \gamma = 1 + 4 \sin(\alpha/2)\sin(\beta/2)\sin(\gamma/2)$
  (line 564), Corollary 1 ($S_1 \ge 4$, line 556), and Corollary 2 ($8 S_1 + 2 S_2 \ge 40$,
  line 580).

## Main declarations

* `Papers.arxiv_2202_01061.orient2`, `Papers.arxiv_2202_01061.vecAngle`,
  `Papers.arxiv_2202_01061.IsConvexQuad`
* `Papers.arxiv_2202_01061.alphaAngle`, `Papers.arxiv_2202_01061.betaAngle`,
  `Papers.arxiv_2202_01061.gammaAngle`, `Papers.arxiv_2202_01061.alphaAngle_add_betaAngle`,
  `Papers.arxiv_2202_01061.triangle_angle_sum`
* `Papers.arxiv_2202_01061.S1`, `Papers.arxiv_2202_01061.S2`,
  `Papers.arxiv_2202_01061.sineBlockSide`, `Papers.arxiv_2202_01061.sineBlockDiag`,
  `Papers.arxiv_2202_01061.sineTermE`, `Papers.arxiv_2202_01061.angularDet_eq_theorem1`
* `Papers.arxiv_2202_01061.cos_add_cos_add_cos_of_sum_eq_pi`,
  `Papers.arxiv_2202_01061.corollary1_S1_ge_four`,
  `Papers.arxiv_2202_01061.corollary2_eight_S1_add_two_S2_ge_forty`

## Source correspondence

* Section 3 (`main.tex`, lines 294–624): Figure 1 convex
  quadrilateral angles, 24-permutation trigonometric grouping, Theorem 1 (`At_ang = 24 + 8 S_1 +
  2 S_2 + E`), identity `(*)`, Corollary 1 (`S_1 ≥ 4`), and Corollary 2 (`8 S_1 + 2 S_2 ≥ 40`).
-/

@[expose] public section

namespace Papers.arxiv_2202_01061

/-! ### 1. 2D Cross-Product Orientation and Oriented Angles -/

/-- Twice the signed Euclidean area of triangle `(p, q, r)` in `ℂ`: positive for counterclockwise
orientation. -/
def orient2 (p q r : ℂ) : ℝ :=
  (star (q - p) * (r - p)).im

/-- Definitional expansion of `orient2`. -/
theorem orient2_def (p q r : ℂ) :
    orient2 p q r = (star (q - p) * (r - p)).im := rfl

/-- Coordinate formula for `orient2`. -/
theorem orient2_eq_coord (p q r : ℂ) :
    orient2 p q r = (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re) := by
  simp only [orient2_def, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- Cyclic invariance of `orient2`. -/
theorem orient2_cyclic (p q r : ℂ) : orient2 p q r = orient2 q r p := by
  simp only [orient2_eq_coord]
  ring

/-- Antisymmetry of `orient2` under swapping the second and third vertices. -/
theorem orient2_swap (p q r : ℂ) : orient2 p r q = -orient2 p q r := by
  simp only [orient2_eq_coord]
  ring

/-- Strict positivity of `orient2 p q r` forces the three points to be distinct. -/
theorem orient2_ne_of_pos {p q r : ℂ} (h : 0 < orient2 p q r) :
    p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  rw [orient2_eq_coord] at h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; simp at h
  · rintro rfl; simp at h
  · rintro rfl; ring_nf at h; exact lt_irrefl 0 h

/-- Oriented angle `∠(v, w) ∈ (-π, π]` from `v` to `w` in `ℂ`. -/
noncomputable def vecAngle (v w : ℂ) : ℝ :=
  Complex.arg (w * star v)

/-- Definitional expansion of `vecAngle`. -/
theorem vecAngle_def (v w : ℂ) : vecAngle v w = Complex.arg (w * star v) := rfl

/-- When `(star v * w).im > 0`, the oriented angle `vecAngle v w` lies strictly in `(0, π)`. -/
theorem vecAngle_mem_Ioo {v w : ℂ} (h : 0 < (star v * w).im) :
    vecAngle v w ∈ Set.Ioo 0 Real.pi := by
  have him : 0 < (w * star v).im := by rwa [mul_comm]
  rw [vecAngle_def]
  refine ⟨?_, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) ?_
  intro h0
  have hzero := Complex.arg_eq_zero_iff.mp h0.symm
  linarith [hzero.2]

/-- Polar exponential identity: for nonzero `v, w : ℂ`,
`Complex.exp (vecAngle v w * I) = (w / ‖w‖) * star (v / ‖v‖)`. -/
theorem exp_vecAngle_mul_I {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    Complex.exp ((vecAngle v w : ℂ) * Complex.I) =
      (w / ((‖w‖ : ℝ) : ℂ)) * star (v / ((‖v‖ : ℝ) : ℂ)) := by
  have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have hpolar := Complex.norm_mul_exp_arg_mul_I (w * star v)
  have hnorm : (‖w * star v‖ : ℂ) = ((‖w‖ : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) := by
    rw [norm_mul, norm_star, Complex.ofReal_mul]
  rw [← vecAngle_def, hnorm] at hpolar
  have hdiv :
      (((‖w‖ : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ)) *
        ((w / ((‖w‖ : ℝ) : ℂ)) * star (v / ((‖v‖ : ℝ) : ℂ))) =
      w * star v := by
    simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
    field_simp [hnv, hnw]
  have hmul_ne : ((‖w‖ : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) ≠ 0 := mul_ne_zero hnw hnv
  apply mul_left_cancel₀ hmul_ne
  rw [hpolar, hdiv]

/-- Real part formula `cos (vecAngle v w) = ((w / ‖w‖) * star (v / ‖v‖)).re`. -/
theorem cos_vecAngle {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    Real.cos (vecAngle v w) = ((w / ((‖w‖ : ℝ) : ℂ)) * star (v / ((‖v‖ : ℝ) : ℂ))).re := by
  have h := congrArg Complex.re (exp_vecAngle_mul_I hv hw)
  rwa [Complex.exp_ofReal_mul_I_re] at h

/-- Imaginary part formula `sin (vecAngle v w) = ((w / ‖w‖) * star (v / ‖v‖)).im`. -/
theorem sin_vecAngle {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    Real.sin (vecAngle v w) = ((w / ((‖w‖ : ℝ) : ℂ)) * star (v / ((‖v‖ : ℝ) : ℂ))).im := by
  have h := congrArg Complex.im (exp_vecAngle_mul_I hv hw)
  rwa [Complex.exp_ofReal_mul_I_im] at h

/-- Positive-cone additivity of oriented angles in `(0, π)`. -/
theorem vecAngle_add {v₁ v₂ v₃ : ℂ}
    (h12 : 0 < (star v₁ * v₂).im) (h23 : 0 < (star v₂ * v₃).im) (h13 : 0 < (star v₁ * v₃).im) :
    vecAngle v₁ v₂ + vecAngle v₂ v₃ = vecAngle v₁ v₃ := by
  have hv1 : v₁ ≠ 0 := by rintro rfl; simp at h12
  have hv2 : v₂ ≠ 0 := by rintro rfl; simp at h12
  have hv3 : v₃ ≠ 0 := by rintro rfl; simp at h23
  have ha12 := vecAngle_mem_Ioo h12
  have ha23 := vecAngle_mem_Ioo h23
  have ha13 := vecAngle_mem_Ioo h13
  have hunit2 : (v₂ / ((‖v₂‖ : ℝ) : ℂ)) * star (v₂ / ((‖v₂‖ : ℝ) : ℂ)) = 1 := by
    have hnorm : ((‖v₂‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv2)
    simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← sq]
    exact div_self (pow_ne_zero 2 hnorm)
  have hexp :
      Complex.exp (((vecAngle v₁ v₂ + vecAngle v₂ v₃ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((vecAngle v₁ v₃ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add,
      exp_vecAngle_mul_I hv1 hv2, exp_vecAngle_mul_I hv2 hv3, exp_vecAngle_mul_I hv1 hv3]
    calc ((v₂ / ((‖v₂‖ : ℝ) : ℂ)) * star (v₁ / ((‖v₁‖ : ℝ) : ℂ))) *
            ((v₃ / ((‖v₃‖ : ℝ) : ℂ)) * star (v₂ / ((‖v₂‖ : ℝ) : ℂ)))
        = ((v₂ / ((‖v₂‖ : ℝ) : ℂ)) * star (v₂ / ((‖v₂‖ : ℝ) : ℂ))) *
            ((v₃ / ((‖v₃‖ : ℝ) : ℂ)) * star (v₁ / ((‖v₁‖ : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hunit2, one_mul]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : vecAngle v₁ v₂ + vecAngle v₂ v₃ = vecAngle v₁ v₃ + (k : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hk
    simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re] at h1
    have h2 :
        (((vecAngle v₁ v₃ : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) /
          Complex.I).re =
        vecAngle v₁ v₃ + (k : ℝ) * (2 * Real.pi) := by
      have hnum :
          (vecAngle v₁ v₃ : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          ((vecAngle v₁ v₃ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hnum, mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re]
    linarith
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
    nlinarith [ha12.1, ha23.1, ha13.2, Real.pi_pos]
  · simp [hk_real]
  · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    nlinarith [ha12.2, ha23.2, ha13.1, Real.pi_pos]

/-- Interior angle sum of any positively oriented triangle `(p, q, r)` equals `π`. -/
theorem triangle_vecAngle_sum {p q r : ℂ} (h : 0 < orient2 p q r) :
    vecAngle (q - p) (r - p) + vecAngle (r - q) (p - q) + vecAngle (p - r) (q - r) = Real.pi := by
  have h1 : 0 < (star (q - p) * (r - p)).im := h
  have h2 : 0 < (star (r - q) * (p - q)).im := by
    change 0 < orient2 q r p; rwa [← orient2_cyclic]
  have h3 : 0 < (star (p - r) * (q - r)).im := by
    change 0 < orient2 r p q; rwa [← orient2_cyclic, ← orient2_cyclic]
  have ⟨hpq, hpr, hqr⟩ := orient2_ne_of_pos h
  have ha1 := vecAngle_mem_Ioo h1
  have ha2 := vecAngle_mem_Ioo h2
  have ha3 := vecAngle_mem_Ioo h3
  have hexp :
      Complex.exp (((vecAngle (q - p) (r - p) + vecAngle (r - q) (p - q) +
        vecAngle (p - r) (q - r) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_pi_mul_I, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul,
      Complex.exp_add, Complex.exp_add,
      exp_vecAngle_mul_I (sub_ne_zero.mpr hpq.symm) (sub_ne_zero.mpr hpr.symm),
      exp_vecAngle_mul_I (sub_ne_zero.mpr hqr.symm) (sub_ne_zero.mpr hpq),
      exp_vecAngle_mul_I (sub_ne_zero.mpr hpr) (sub_ne_zero.mpr hqr)]
    have hnpq : (‖q - p‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))
    have hnpr : (‖r - p‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpr.symm))
    have hnqr : (‖r - q‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqr.symm))
    have hnorm_qp : (‖p - q‖ : ℂ) = (‖q - p‖ : ℂ) := by rw [norm_sub_rev]
    have hnorm_rp : (‖p - r‖ : ℂ) = (‖r - p‖ : ℂ) := by rw [norm_sub_rev]
    have hnorm_rq : (‖q - r‖ : ℂ) = (‖r - q‖ : ℂ) := by rw [norm_sub_rev]
    rw [hnorm_qp, hnorm_rp, hnorm_rq]
    simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
    have hc1 : (q - p) * starRingEnd ℂ (q - p) = ((‖q - p‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hc2 : (r - p) * starRingEnd ℂ (r - p) = ((‖r - p‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hc3 : (r - q) * starRingEnd ℂ (r - q) = ((‖r - q‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsub1 : p - q = -(q - p) := by ring
    have hsub2 : p - r = -(r - p) := by ring
    have hsub3 : q - r = -(r - q) := by ring
    rw [hsub1, hsub2, hsub3, map_neg]
    calc ((r - p) / ↑‖r - p‖ * (starRingEnd ℂ (q - p) / ↑‖q - p‖)) *
            (-(q - p) / ↑‖q - p‖ * (starRingEnd ℂ (r - q) / ↑‖r - q‖)) *
            (-(r - q) / ↑‖r - q‖ * (-starRingEnd ℂ (r - p) / ↑‖r - p‖))
        = -(((q - p) * starRingEnd ℂ (q - p)) * ((r - p) * starRingEnd ℂ (r - p)) *
            ((r - q) * starRingEnd ℂ (r - q))) /
            (((‖q - p‖ : ℝ) : ℂ) ^ 2 * ((‖r - p‖ : ℝ) : ℂ) ^ 2 * ((‖r - q‖ : ℝ) : ℂ) ^ 2) := by
          ring
      _ = -1 := by
          rw [hc1, hc2, hc3]
          field_simp [hnpq, hnpr, hnqr]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real :
      vecAngle (q - p) (r - p) + vecAngle (r - q) (p - q) + vecAngle (p - r) (q - r) =
      Real.pi + (k : ℝ) * (2 * Real.pi) := by
    have h_re := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hk
    simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re] at h_re
    have h2 :
        (((Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) /
          Complex.I).re =
        Real.pi + (k : ℝ) * (2 * Real.pi) := by
      have hnum :
          (Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          ((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hnum, mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re]
    linarith
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
    nlinarith [ha1.1, ha2.1, ha3.1, Real.pi_pos]
  · simp [hk_real]
  · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    nlinarith [ha1.2, ha2.2, ha3.2, Real.pi_pos]

/-! ### 2. Convex Quadrilaterals and the 12 Interior Angles -/

/-- A four-point planar configuration `z : Fin 4 → ℂ` forms a strictly convex counterclockwise
quadrilateral when all four cyclic triples `(z_{j+1}, z_{j+2}, z_{j+3})` are positively
oriented. -/
def IsConvexQuad (z : Fin 4 → ℂ) : Prop :=
  0 < orient2 (z 1) (z 2) (z 3) ∧
  0 < orient2 (z 2) (z 3) (z 0) ∧
  0 < orient2 (z 3) (z 0) (z 1) ∧
  0 < orient2 (z 0) (z 1) (z 2)

/-- Positivity of `orient2 (z j) (z (j + 1)) (z (j + 2))` for every vertex `j : Fin 4`. -/
theorem IsConvexQuad.orient2_succ_succ2 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    0 < orient2 (z j) (z (j + 1)) (z (j + 2)) := by
  fin_cases j
  · exact hz.2.2.2
  · exact hz.1
  · exact hz.2.1
  · exact hz.2.2.1

/-- Positivity of `orient2 (z j) (z (j + 2)) (z (j + 3))` for every vertex `j : Fin 4`. -/
theorem IsConvexQuad.orient2_succ2_succ3 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    0 < orient2 (z j) (z (j + 2)) (z (j + 3)) := by
  fin_cases j
  · change 0 < orient2 (z 0) (z 2) (z 3); rw [orient2_cyclic]; exact hz.2.1
  · change 0 < orient2 (z 1) (z 3) (z 0); rw [orient2_cyclic]; exact hz.2.2.1
  · change 0 < orient2 (z 2) (z 0) (z 1); rw [orient2_cyclic]; exact hz.2.2.2
  · change 0 < orient2 (z 3) (z 1) (z 2); rw [orient2_cyclic]; exact hz.1

/-- Positivity of `orient2 (z j) (z (j + 1)) (z (j + 3))` for every vertex `j : Fin 4`. -/
theorem IsConvexQuad.orient2_succ_succ3 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    0 < orient2 (z j) (z (j + 1)) (z (j + 3)) := by
  fin_cases j
  · rw [orient2_cyclic, orient2_cyclic]; exact hz.2.2.1
  · rw [orient2_cyclic, orient2_cyclic]; exact hz.2.2.2
  · rw [orient2_cyclic, orient2_cyclic]; exact hz.1
  · rw [orient2_cyclic, orient2_cyclic]; exact hz.2.1

/-- The four vertices of a convex quadrilateral are pairwise distinct. -/
theorem IsConvexQuad.injective {z : Fin 4 → ℂ} (hz : IsConvexQuad z) : Function.Injective z := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij (orient2_ne_of_pos hz.2.2.2).1
  · exact absurd hij (orient2_ne_of_pos hz.2.2.2).2.1
  · exact absurd hij.symm (orient2_ne_of_pos hz.2.2.1).1
  · exact absurd hij.symm (orient2_ne_of_pos hz.2.2.2).1
  · rfl
  · exact absurd hij (orient2_ne_of_pos hz.1).1
  · exact absurd hij (orient2_ne_of_pos hz.1).2.1
  · exact absurd hij.symm (orient2_ne_of_pos hz.2.2.2).2.1
  · exact absurd hij.symm (orient2_ne_of_pos hz.1).1
  · rfl
  · exact absurd hij (orient2_ne_of_pos hz.2.1).1
  · exact absurd hij (orient2_ne_of_pos hz.2.2.1).1
  · exact absurd hij.symm (orient2_ne_of_pos hz.1).2.1
  · exact absurd hij.symm (orient2_ne_of_pos hz.2.1).1
  · rfl

/-- Interior angle `α_j = ∠(z_{j+1} - z_j, z_{j+2} - z_j)` at vertex `j : Fin 4` (Figure 1). -/
noncomputable def alphaAngle (z : Fin 4 → ℂ) (j : Fin 4) : ℝ :=
  vecAngle (z (j + 1) - z j) (z (j + 2) - z j)

/-- Interior angle `β_j = ∠(z_{j+2} - z_j, z_{j+3} - z_j)` at vertex `j : Fin 4` (Figure 1). -/
noncomputable def betaAngle (z : Fin 4 → ℂ) (j : Fin 4) : ℝ :=
  vecAngle (z (j + 2) - z j) (z (j + 3) - z j)

/-- Full interior vertex angle `γ_j = ∠(z_{j+1} - z_j, z_{j+3} - z_j)` at vertex `j : Fin 4`
(Figure 1). -/
noncomputable def gammaAngle (z : Fin 4 → ℂ) (j : Fin 4) : ℝ :=
  vecAngle (z (j + 1) - z j) (z (j + 3) - z j)

theorem alphaAngle_mem_Ioo {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    alphaAngle z j ∈ Set.Ioo 0 Real.pi :=
  vecAngle_mem_Ioo (hz.orient2_succ_succ2 j)

theorem betaAngle_mem_Ioo {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    betaAngle z j ∈ Set.Ioo 0 Real.pi :=
  vecAngle_mem_Ioo (hz.orient2_succ2_succ3 j)

theorem gammaAngle_mem_Ioo {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    gammaAngle z j ∈ Set.Ioo 0 Real.pi :=
  vecAngle_mem_Ioo (hz.orient2_succ_succ3 j)

/-- At every vertex `j : Fin 4` of a convex quadrilateral, `α_j + β_j = γ_j`. -/
theorem alphaAngle_add_betaAngle {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    alphaAngle z j + betaAngle z j = gammaAngle z j :=
  vecAngle_add (hz.orient2_succ_succ2 j) (hz.orient2_succ2_succ3 j) (hz.orient2_succ_succ3 j)

/-- Angle sum of the triangle opposite vertex `j : Fin 4`:
`α_{j+1} + γ_{j+2} + β_{j+3} = π`. -/
theorem triangle_angle_sum {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    alphaAngle z (j + 1) + gammaAngle z (j + 2) + betaAngle z (j + 3) = Real.pi := by
  fin_cases j
  · simpa [alphaAngle, gammaAngle, betaAngle] using triangle_vecAngle_sum hz.1
  · simpa [alphaAngle, gammaAngle, betaAngle] using triangle_vecAngle_sum hz.2.1
  · simpa [alphaAngle, gammaAngle, betaAngle] using triangle_vecAngle_sum hz.2.2.1
  · simpa [alphaAngle, gammaAngle, betaAngle] using triangle_vecAngle_sum hz.2.2.2

/-- Direction ratio `u_{j, j+2} ū_{j, j+1} = exp (i α_j)`. -/
theorem dirRatio_alpha_pos {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    dirRatio z j (j + 2) (j + 1) = Complex.exp ((alphaAngle z j : ℂ) * Complex.I) := by
  have hv1 : z (j + 1) - z j ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (by fin_cases j <;> decide))
  have hv2 : z (j + 2) - z j ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (by fin_cases j <;> decide))
  rw [alphaAngle, exp_vecAngle_mul_I hv1 hv2, dirRatio_def, unitDir_def, unitDir_def,
    edgeLen_def, edgeLen_def]

/-- Direction ratio `u_{j, j+1} ū_{j, j+2} = exp (-i α_j)`. -/
theorem dirRatio_alpha_neg {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    dirRatio z j (j + 1) (j + 2) = Complex.exp (-(alphaAngle z j : ℂ) * Complex.I) := by
  rw [← dirRatio_conj, dirRatio_alpha_pos hz j, Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_ofReal]

/-- Direction ratio `u_{j, j+3} ū_{j, j+2} = exp (i β_j)`. -/
theorem dirRatio_beta_pos {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    dirRatio z j (j + 3) (j + 2) = Complex.exp ((betaAngle z j : ℂ) * Complex.I) := by
  have hv1 : z (j + 2) - z j ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (by fin_cases j <;> decide))
  have hv2 : z (j + 3) - z j ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (by fin_cases j <;> decide))
  rw [betaAngle, exp_vecAngle_mul_I hv1 hv2, dirRatio_def, unitDir_def, unitDir_def,
    edgeLen_def, edgeLen_def]

/-- Direction ratio `u_{j, j+2} ū_{j, j+3} = exp (-i β_j)`. -/
theorem dirRatio_beta_neg {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    dirRatio z j (j + 2) (j + 3) = Complex.exp (-(betaAngle z j : ℂ) * Complex.I) := by
  rw [← dirRatio_conj, dirRatio_beta_pos hz j, Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_ofReal]

/-- Direction ratio `u_{j, j+3} ū_{j, j+1} = exp (i γ_j)`. -/
theorem dirRatio_gamma_pos {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    dirRatio z j (j + 3) (j + 1) = Complex.exp ((gammaAngle z j : ℂ) * Complex.I) := by
  have hv1 : z (j + 1) - z j ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (by fin_cases j <;> decide))
  have hv2 : z (j + 3) - z j ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (by fin_cases j <;> decide))
  rw [gammaAngle, exp_vecAngle_mul_I hv1 hv2, dirRatio_def, unitDir_def, unitDir_def,
    edgeLen_def, edgeLen_def]

/-- Direction ratio `u_{j, j+1} ū_{j, j+3} = exp (-i γ_j)`. -/
theorem dirRatio_gamma_neg {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    dirRatio z j (j + 1) (j + 3) = Complex.exp (-(gammaAngle z j : ℂ) * Complex.I) := by
  rw [← dirRatio_conj, dirRatio_gamma_pos hz j, Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_ofReal]

/-! ### 3. Theorem 1: Trigonometric Expansion of `At_ang` -/

/-- First cosine sum `S₁ = ∑_{j=0}^3 (cos α_j + cos β_j + cos γ_j)` (Section 3, line 552). -/
noncomputable def S1 (z : Fin 4 → ℂ) : ℝ :=
  ∑ j : Fin 4,
    (Real.cos (alphaAngle z j) + Real.cos (betaAngle z j) + Real.cos (gammaAngle z j))

/-- Second cosine sum `S₂ = ∑_{j=0}^3 (cos α_j + cos β_j + cos γ_j) *
(cos α_{j+1} + cos γ_{j+2} + cos β_{j+3})` (Section 3, line 552). -/
noncomputable def S2 (z : Fin 4 → ℂ) : ℝ :=
  ∑ j : Fin 4,
    (Real.cos (alphaAngle z j) + Real.cos (betaAngle z j) + Real.cos (gammaAngle z j)) *
      (Real.cos (alphaAngle z (j + 1)) + Real.cos (gammaAngle z (j + 2)) +
        Real.cos (betaAngle z (j + 3)))

/-- Side sine-product block corresponding to side `z_{j+2} z_{j+3}` (for `j = 0`, side `z_2 z_3`,
which is `z_3 z_4` in 1-based indexing; Section 3, line 633 with the overall factor `2`). -/
noncomputable def sineBlockSide (z : Fin 4 → ℂ) (j : Fin 4) : ℝ :=
  2 * (Real.sin (betaAngle z j) * Real.sin (betaAngle z (j + 3)) +
    Real.sin (betaAngle z j) * Real.sin (gammaAngle z (j + 2)) +
    Real.sin (alphaAngle z (j + 1)) * Real.sin (alphaAngle z (j + 2)) +
    Real.sin (alphaAngle z (j + 1)) * Real.sin (gammaAngle z (j + 3)) -
    2 * Real.sin (alphaAngle z (j + 1)) * Real.sin (betaAngle z j))

/-- Diagonal sine-product block corresponding to diagonal `z_j z_{j+2}` (Section 3, lines 675 &
687 with the overall factor `2`). -/
noncomputable def sineBlockDiag (z : Fin 4 → ℂ) (j : Fin 4) : ℝ :=
  -2 * (Real.sin (gammaAngle z (j + 1)) * Real.sin (alphaAngle z (j + 2)) +
    Real.sin (gammaAngle z (j + 1)) * Real.sin (betaAngle z j) +
    Real.sin (gammaAngle z (j + 3)) * Real.sin (alphaAngle z j) +
    Real.sin (gammaAngle z (j + 3)) * Real.sin (betaAngle z (j + 2)) -
    2 * Real.sin (gammaAngle z (j + 1)) * Real.sin (gammaAngle z (j + 3)))

/-- Total sine-product expression `E` in Theorem 1 (Section 3, line 538). -/
noncomputable def sineTermE (z : Fin 4 → ℂ) : ℝ :=
  (∑ j : Fin 4, sineBlockSide z j) + sineBlockDiag z 0 + sineBlockDiag z 1

private def permFin4List : List (Equiv.Perm (Fin 4)) := [
  Equiv.refl _, Fin.revPerm.trans (Equiv.refl _),
  Equiv.swap 2 3, Fin.revPerm.trans (Equiv.swap 2 3),
  Equiv.swap 1 2, Fin.revPerm.trans (Equiv.swap 1 2),
  (Equiv.swap 2 3).trans (Equiv.swap 1 2),
  Fin.revPerm.trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2)),
  (Equiv.swap 1 2).trans (Equiv.swap 2 3),
  Fin.revPerm.trans ((Equiv.swap 1 2).trans (Equiv.swap 2 3)),
  Equiv.swap 1 3, Fin.revPerm.trans (Equiv.swap 1 3),
  Equiv.swap 0 1, Fin.revPerm.trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 2 3),
  Fin.revPerm.trans ((Equiv.swap 0 1).trans (Equiv.swap 2 3)),
  (Equiv.swap 0 2).trans (Equiv.swap 0 1),
  Fin.revPerm.trans ((Equiv.swap 0 2).trans (Equiv.swap 0 1)),
  (Equiv.swap 2 3).trans ((Equiv.swap 0 2).trans (Equiv.swap 0 1)),
  Fin.revPerm.trans ((Equiv.swap 2 3).trans ((Equiv.swap 0 2).trans (Equiv.swap 0 1))),
  ((Equiv.swap 0 2).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3),
  Fin.revPerm.trans (((Equiv.swap 0 2).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)),
  (Equiv.swap 0 3).trans (Equiv.swap 0 1),
  Fin.revPerm.trans ((Equiv.swap 0 3).trans (Equiv.swap 0 1))
]

private theorem sum_perm_fin4 (f : Equiv.Perm (Fin 4) → ℂ) :
    (∑ σ : Equiv.Perm (Fin 4), f σ) =
      (f (Equiv.refl _) + f (Fin.revPerm.trans (Equiv.refl _))) +
      (f (Equiv.swap 2 3) + f (Fin.revPerm.trans (Equiv.swap 2 3))) +
      (f (Equiv.swap 1 2) + f (Fin.revPerm.trans (Equiv.swap 1 2))) +
      (f ((Equiv.swap 2 3).trans (Equiv.swap 1 2)) +
        f (Fin.revPerm.trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2)))) +
      (f ((Equiv.swap 1 2).trans (Equiv.swap 2 3)) +
        f (Fin.revPerm.trans ((Equiv.swap 1 2).trans (Equiv.swap 2 3)))) +
      (f (Equiv.swap 1 3) + f (Fin.revPerm.trans (Equiv.swap 1 3))) +
      (f (Equiv.swap 0 1) + f (Fin.revPerm.trans (Equiv.swap 0 1))) +
      (f ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) +
        f (Fin.revPerm.trans ((Equiv.swap 0 1).trans (Equiv.swap 2 3)))) +
      (f ((Equiv.swap 0 2).trans (Equiv.swap 0 1)) +
        f (Fin.revPerm.trans ((Equiv.swap 0 2).trans (Equiv.swap 0 1)))) +
      (f ((Equiv.swap 2 3).trans ((Equiv.swap 0 2).trans (Equiv.swap 0 1))) +
        f (Fin.revPerm.trans
          ((Equiv.swap 2 3).trans ((Equiv.swap 0 2).trans (Equiv.swap 0 1))))) +
      (f (((Equiv.swap 0 2).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)) +
        f (Fin.revPerm.trans
          (((Equiv.swap 0 2).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)))) +
      (f ((Equiv.swap 0 3).trans (Equiv.swap 0 1)) +
        f (Fin.revPerm.trans ((Equiv.swap 0 3).trans (Equiv.swap 0 1)))) := by
  have hnodup : permFin4List.Nodup := by decide
  have hmem : ∀ σ : Equiv.Perm (Fin 4), σ ∈ permFin4List := by decide
  have huniv : Finset.univ = permFin4List.toFinset := by
    ext σ
    simp [hmem]
  rw [huniv, List.sum_toFinset _ hnodup]
  simp only [permFin4List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem re_perm_pair (z : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4)) :
    (angularPermTerm z σ).re + (angularPermTerm z (Fin.revPerm.trans σ)).re =
      2 * (angularPermTerm z σ).re := by
  rw [← star_angularPermTerm, Complex.star_def, Complex.conj_re]
  ring

/-- **Theorem 1** (`main.tex`, lines 540–548):
for every convex quadrilateral `z : Fin 4 → ℂ`,
`At_ang = 24 + 8 S₁ + 2 S₂ + E`. -/
theorem angularDet_eq_theorem1 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    angularDet z = ((24 + 8 * S1 z + 2 * S2 z + sineTermE z : ℝ) : ℂ) := by
  have him : (angularDet z).im = 0 := angularDet_im_eq_zero hz.injective
  apply Complex.ext
  · rw [Complex.ofReal_re, angularDet_eq_sum_perm hz.injective, sum_perm_fin4]
    simp only [Complex.add_re, re_perm_pair]
    have hpi0 := triangle_angle_sum hz 0
    have hpi1 := triangle_angle_sum hz 1
    have hpi2 := triangle_angle_sum hz 2
    have hpi3 := triangle_angle_sum hz 3
    have hg0 := alphaAngle_add_betaAngle hz 0
    have hg1 := alphaAngle_add_betaAngle hz 1
    have hg2 := alphaAngle_add_betaAngle hz 2
    have hg3 := alphaAngle_add_betaAngle hz 3
    simp only [Fin.zero_add, Fin.reduceAdd] at hpi0 hpi1 hpi2 hpi3
    have hcos_cancel1 :
        Real.cos (gammaAngle z 1 + gammaAngle z 2) +
          Real.cos (alphaAngle z 2 - alphaAngle z 0) = 0 := by
      have heq : gammaAngle z 1 + gammaAngle z 2 =
          (alphaAngle z 2 - alphaAngle z 0) + Real.pi := by linarith
      rw [heq, Real.cos_add_pi]
      ring
    have hcos_cancel2 :
        Real.cos (gammaAngle z 0 + gammaAngle z 1) +
          Real.cos (alphaAngle z 1 - alphaAngle z 3) = 0 := by
      have heq : gammaAngle z 0 + gammaAngle z 1 =
          (alphaAngle z 1 - alphaAngle z 3) + Real.pi := by linarith
      rw [heq, Real.cos_add_pi]
      ring
    have hcos_cancel3 :
        Real.cos (gammaAngle z 3 + gammaAngle z 0) +
          Real.cos (betaAngle z 1 - betaAngle z 3) = 0 := by
      have heq : (gammaAngle z 3 + gammaAngle z 0) + (betaAngle z 1 - betaAngle z 3) = Real.pi := by
        linarith
      rw [show gammaAngle z 3 + gammaAngle z 0 =
        Real.pi - (betaAngle z 1 - betaAngle z 3) by linarith, Real.cos_pi_sub]
      ring
    have hcos_cancel4 :
        Real.cos (gammaAngle z 2 + gammaAngle z 3) +
          Real.cos (betaAngle z 0 - betaAngle z 2) = 0 := by
      have heq : (gammaAngle z 2 + gammaAngle z 3) + (betaAngle z 0 - betaAngle z 2) = Real.pi := by
        linarith
      rw [show gammaAngle z 2 + gammaAngle z 3 =
        Real.pi - (betaAngle z 0 - betaAngle z 2) by linarith, Real.cos_pi_sub]
      ring
    have hcos_cancel5 :
        Real.cos (betaAngle z 2 + alphaAngle z 1) +
          Real.cos (alphaAngle z 0 + betaAngle z 1) = 0 := by
      have heq : (betaAngle z 2 + alphaAngle z 1) + (alphaAngle z 0 + betaAngle z 1) = Real.pi := by
        linarith
      rw [show betaAngle z 2 + alphaAngle z 1 =
        Real.pi - (alphaAngle z 0 + betaAngle z 1) by linarith, Real.cos_pi_sub]
      ring
    have hcos_cancel6 :
        Real.cos (alphaAngle z 2 + betaAngle z 3) +
          Real.cos (betaAngle z 0 + alphaAngle z 3) = 0 := by
      have heq : (alphaAngle z 2 + betaAngle z 3) + (betaAngle z 0 + alphaAngle z 3) = Real.pi := by
        linarith
      rw [show alphaAngle z 2 + betaAngle z 3 =
        Real.pi - (betaAngle z 0 + alphaAngle z 3) by linarith, Real.cos_pi_sub]
      ring
    simp only [angularPermTerm_def, Equiv.refl_apply, Equiv.trans_apply,
      Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte,
      Fin.zero_add, Fin.reduceAdd,
      S1, S2, sineTermE, sineBlockSide, sineBlockDiag, Fin.sum_univ_four]
    have ha0 := dirRatio_alpha_pos hz 0; have ha1 := dirRatio_alpha_pos hz 1
    have ha2 := dirRatio_alpha_pos hz 2
    have han0 := dirRatio_alpha_neg hz 0; have han1 := dirRatio_alpha_neg hz 1
    have han3 := dirRatio_alpha_neg hz 3
    have hb0 := dirRatio_beta_pos hz 0; have hb1 := dirRatio_beta_pos hz 1
    have hb3 := dirRatio_beta_pos hz 3
    have hbn0 := dirRatio_beta_neg hz 0
    have hbn2 := dirRatio_beta_neg hz 2; have hbn3 := dirRatio_beta_neg hz 3
    have hc0 := dirRatio_gamma_pos hz 0; have hc1 := dirRatio_gamma_pos hz 1
    have hc2 := dirRatio_gamma_pos hz 2
    have hcn0 := dirRatio_gamma_neg hz 0
    have hcn2 := dirRatio_gamma_neg hz 2; have hcn3 := dirRatio_gamma_neg hz 3
    simp only [Fin.zero_add, Fin.reduceAdd] at *
    simp only [ha0, ha1, ha2, han0, han1, han3,
      hb0, hb1, hb3, hbn0, hbn2, hbn3,
      hc0, hc1, hc2, hcn0, hcn2, hcn3]
    simp only [Real.cos_add, Real.cos_sub] at hcos_cancel1 hcos_cancel2 hcos_cancel3
    simp only [Real.cos_add, Real.cos_sub] at hcos_cancel4 hcos_cancel5 hcos_cancel6
    simp only [← Complex.ofReal_neg]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg]
    linear_combination
      2 * hcos_cancel1 + 2 * hcos_cancel2 + 2 * hcos_cancel3 +
      2 * hcos_cancel4 + 2 * hcos_cancel5 + 2 * hcos_cancel6
  · rw [him, Complex.ofReal_im]

/-! ### 4. Triangle Cosine Identity and Corollaries 1 & 2 -/

/-- Classical triangle cosine identity `(*)` (`main.tex`,
line 564): if `α + β + γ = π`, then
`cos α + cos β + cos γ = 1 + 4 sin(α/2) sin(β/2) sin(γ/2)`. -/
theorem cos_add_cos_add_cos_of_sum_eq_pi {α β γ : ℝ} (hsum : α + β + γ = Real.pi) :
    Real.cos α + Real.cos β + Real.cos γ =
      1 + 4 * Real.sin (α / 2) * Real.sin (β / 2) * Real.sin (γ / 2) := by
  have hγ : γ = Real.pi - (α + β) := by linarith
  have hcosγ : Real.cos γ = -Real.cos (α + β) := by rw [hγ, Real.cos_pi_sub]
  have hsinγ2 : Real.sin (γ / 2) = Real.cos ((α + β) / 2) := by
    have hdiv : γ / 2 = Real.pi / 2 - (α + β) / 2 := by linarith
    rw [hdiv]
    exact Real.sin_pi_div_two_sub ((α + β) / 2)
  have hcosα : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    have := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at this
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hcosβ : Real.cos β = Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 := by
    have := Real.cos_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at this
    linarith [Real.sin_sq_add_cos_sq (β / 2)]
  have hsinα : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have := Real.sin_two_mul (α / 2)
    rwa [show 2 * (α / 2) = α by ring] at this
  have hsinβ : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    have := Real.sin_two_mul (β / 2)
    rwa [show 2 * (β / 2) = β by ring] at this
  have hhalf : (α + β) / 2 = α / 2 + β / 2 := by ring
  rw [hcosγ, Real.cos_add, hsinγ2, hhalf, Real.cos_add, hcosα, hcosβ, hsinα, hsinβ]
  have hidα : Real.cos (α / 2) ^ 2 = 1 - Real.sin (α / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hidβ : Real.cos (β / 2) ^ 2 = 1 - Real.sin (β / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (β / 2)]
  rw [hidα, hidβ]
  ring

/-- Half-angle sine product for the `j`-th opposite triangle of a convex quadrilateral is
strictly positive. -/
theorem halfAngle_sin_prod_pos {z : Fin 4 → ℂ} (hz : IsConvexQuad z) (j : Fin 4) :
    0 < Real.sin (alphaAngle z (j + 1) / 2) *
      Real.sin (gammaAngle z (j + 2) / 2) *
      Real.sin (betaAngle z (j + 3) / 2) := by
  have ha := alphaAngle_mem_Ioo hz (j + 1)
  have hg := gammaAngle_mem_Ioo hz (j + 2)
  have hb := betaAngle_mem_Ioo hz (j + 3)
  exact mul_pos
    (mul_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) (by linarith [ha.2, Real.pi_pos]))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hg.1]) (by linarith [hg.2, Real.pi_pos])))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2, Real.pi_pos]))

/-- **Corollary 1** (`main.tex`, line 556):
`S₁ = ∑_{j=0}^3 (cos α_j + cos β_j + cos γ_j) ≥ 4`. -/
theorem corollary1_S1_ge_four {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    4 ≤ S1 z := by
  have hregroup :
      S1 z =
        ∑ j : Fin 4,
          (Real.cos (alphaAngle z (j + 1)) + Real.cos (gammaAngle z (j + 2)) +
            Real.cos (betaAngle z (j + 3))) := by
    simp only [S1, Fin.sum_univ_four, Fin.zero_add, Fin.reduceAdd]
    ring
  rw [hregroup]
  have hterm : ∀ j : Fin 4,
      1 ≤ Real.cos (alphaAngle z (j + 1)) + Real.cos (gammaAngle z (j + 2)) +
        Real.cos (betaAngle z (j + 3)) := by
    intro j
    rw [cos_add_cos_add_cos_of_sum_eq_pi (triangle_angle_sum hz j)]
    linarith [halfAngle_sin_prod_pos hz j]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
  simpa using hsum

/-- **Corollary 2** (`main.tex`, line 580):
`8 S₁ + 2 S₂ ≥ 40` for every convex quadrilateral `z : Fin 4 → ℂ`. -/
theorem corollary2_eight_S1_add_two_S2_ge_forty {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    40 ≤ 8 * S1 z + 2 * S2 z := by
  have hregroup :
      S1 z =
        ∑ j : Fin 4,
          (Real.cos (alphaAngle z (j + 1)) + Real.cos (gammaAngle z (j + 2)) +
            Real.cos (betaAngle z (j + 3))) := by
    simp only [S1, Fin.sum_univ_four, Fin.zero_add, Fin.reduceAdd]
    ring
  have hS1_eq :
      S1 z =
        4 + 4 * ∑ j : Fin 4,
          Real.sin (alphaAngle z (j + 1) / 2) *
            Real.sin (gammaAngle z (j + 2) / 2) *
            Real.sin (betaAngle z (j + 3) / 2) := by
    rw [hregroup]
    simp_rw [fun j ↦ cos_add_cos_add_cos_of_sum_eq_pi (triangle_angle_sum hz j)]
    simp only [Fin.sum_univ_four]
    ring
  have hS2_eq :
      S2 z =
        S1 z + 4 * ∑ j : Fin 4,
          (Real.cos (alphaAngle z j) + Real.cos (betaAngle z j) + Real.cos (gammaAngle z j)) *
            (Real.sin (alphaAngle z (j + 1) / 2) *
              Real.sin (gammaAngle z (j + 2) / 2) *
              Real.sin (betaAngle z (j + 3) / 2)) := by
    simp only [S2, S1]
    simp_rw [fun j ↦ cos_add_cos_add_cos_of_sum_eq_pi (triangle_angle_sum hz j)]
    simp only [Fin.sum_univ_four]
    ring
  have hid :
      8 * S1 z + 2 * S2 z =
        40 + 8 * ∑ j : Fin 4,
          (5 + Real.cos (alphaAngle z j) + Real.cos (betaAngle z j) + Real.cos (gammaAngle z j)) *
            (Real.sin (alphaAngle z (j + 1) / 2) *
              Real.sin (gammaAngle z (j + 2) / 2) *
              Real.sin (betaAngle z (j + 3) / 2)) := by
    rw [hS2_eq, hS1_eq]
    simp only [Fin.sum_univ_four]
    ring
  rw [hid]
  have hnonneg :
      0 ≤ ∑ j : Fin 4,
        (5 + Real.cos (alphaAngle z j) + Real.cos (betaAngle z j) + Real.cos (gammaAngle z j)) *
          (Real.sin (alphaAngle z (j + 1) / 2) *
            Real.sin (gammaAngle z (j + 2) / 2) *
            Real.sin (betaAngle z (j + 3) / 2)) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hc1 := Real.neg_one_le_cos (alphaAngle z j)
    have hc2 := Real.neg_one_le_cos (betaAngle z j)
    have hc3 := Real.neg_one_le_cos (gammaAngle z j)
    exact mul_nonneg (by linarith) (halfAngle_sin_prod_pos hz j).le
  linarith

end Papers.arxiv_2202_01061
