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

public import Papers.arxiv_2202_01061.ConvexAngles

/-!
# Bou Khuzam's Sine-Product Identities, Degree Six Inequality, and Main Theorem

This module completes the formalization of Section 3 of Mazen Bou Khuzam's *"A Direct Proof of the
2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals"* (`arXiv:2202.01061`):

* **Triangle areas and sine-product identities**: we define `triArea p q r = orient2 p q r / 2` and
  the four sub-triangle areas `area123`, `area124`, `area134`, `area234`, prove the twelve
  area-sine formulas `Area(△pqr) = ½ ‖q - p‖ ‖r - p‖ sin ∠(q - p, r - p)`, and deduce the six
  edge/diagonal identities relating `scalarPart z * sineTermE z` to Bou Khuzam's six terms
  `bouKhuzamE12`, `bouKhuzamE23`, `bouKhuzamE34`, `bouKhuzamE14`, `bouKhuzamE13`, `bouKhuzamE24`
  (`P * E = 8 (E₁₂ + E₂₃ + E₃₄ + E₁₄ - E₁₃ - E₂₄)`, resolving the factor-of-2 and scalar-factor
  omissions in lines 627–694 of `main.tex`).
* **Unconditional proof of Bou Khuzam's degree six inequality**: using the interior intersection
  point $O$ of the two diagonals $z_1 z_3$ and $z_2 z_4$, multiaffine interpolation on the
  triangle-inequality box $[|q - r|, q + r] \times [|p - q|, p + q] \times [|s - p|, s + p] \times
  [|r - s|, r + s]$, and dihedral symmetry, we prove unconditionally under standard Lean axioms
  that `0 ≤ bouKhuzamE12 z + bouKhuzamE23 z + bouKhuzamE34 z + bouKhuzamE14 z - bouKhuzamE13 z -
  bouKhuzamE24 z` for every convex quadrilateral `z : Fin 4 → ℂ`.
* **Main Theorem (2nd Atiyah--Sutcliffe Conjecture for Convex Quadrilaterals)**: combining
  Theorem 1, Corollary 2 (`8 S₁ + 2 S₂ ≥ 40`), and `0 ≤ E`, we prove
  `∏_{j < k} 2 ‖z_k - z_j‖ ≤ ‖atiyahDet (planarLift z)‖` and `atiyahDet (planarLift z) ≠ 0`
  for every convex quadrilateral `z : Fin 4 → ℂ`.

## Main declarations

* `Papers.arxiv_2202_01061.triArea`, `Papers.arxiv_2202_01061.area123`,
  `Papers.arxiv_2202_01061.area124`, `Papers.arxiv_2202_01061.area134`,
  `Papers.arxiv_2202_01061.area234`
* `Papers.arxiv_2202_01061.bouKhuzamE12`, `Papers.arxiv_2202_01061.bouKhuzamE23`,
  `Papers.arxiv_2202_01061.bouKhuzamE34`, `Papers.arxiv_2202_01061.bouKhuzamE14`,
  `Papers.arxiv_2202_01061.bouKhuzamE13`, `Papers.arxiv_2202_01061.bouKhuzamE24`
* `Papers.arxiv_2202_01061.scalarPart_mul_sineTermE`
* `Papers.arxiv_2202_01061.bouKhuzamCore`, `Papers.arxiv_2202_01061.bouKhuzam_degree_six_ineq`
* `Papers.arxiv_2202_01061.sineTermE_nonneg`
* `Papers.arxiv_2202_01061.atiyahSutcliffeConjecture2_convexQuad`,
  `Papers.arxiv_2202_01061.atiyahConjecture1_convexQuad`

## Source correspondence

* Section 3 (`main.tex`, lines 627–698): edge-by-edge sine-product
  factorization in terms of sub-triangle areas $A_{123}, A_{124}, A_{134}, A_{234}$, Bou Khuzam's
  degree six inequality $E_{12} + E_{23} + E_{34} + E_{14} - E_{13} - E_{24} \ge 0$, and the
  final proof of the second Atiyah--Sutcliffe conjecture for convex quadrilaterals. See
  `README.md#formalization-notes` for details on the exact factor `8 * P` in
  `scalarPart_mul_sineTermE`.
-/

@[expose] public section

namespace Papers.arxiv_2202_01061

/-! ### 1. Triangle Areas and the Twelve Area-Sine Identities -/

/-- Signed Euclidean area `½ orient2 p q r` of triangle `(p, q, r)` in `ℂ`. -/
noncomputable def triArea (p q r : ℂ) : ℝ :=
  orient2 p q r / 2

/-- Definitional expansion of `triArea`. -/
theorem triArea_def (p q r : ℂ) : triArea p q r = orient2 p q r / 2 := rfl

/-- Area-sine formula `Area(△pqr) = ½ ‖q - p‖ ‖r - p‖ sin ∠(q - p, r - p)`. -/
theorem triArea_eq_half_mul_sin {p q r : ℂ} (hpq : p ≠ q) (hpr : p ≠ r) :
    triArea p q r =
      (1 / 2 : ℝ) * ‖q - p‖ * ‖r - p‖ * Real.sin (vecAngle (q - p) (r - p)) := by
  have hv1 : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hv2 : r - p ≠ 0 := sub_ne_zero.mpr hpr.symm
  have hnq : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr hv1
  have hnr : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.mpr hv2
  rw [sin_vecAngle hv1 hv2, triArea_def, orient2_def]
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    ← Complex.ofReal_mul, Complex.div_ofReal_im]
  rw [mul_comm (r - p) (starRingEnd ℂ (q - p))]
  field_simp [hnq, hnr]

/-- Area `A₁₂₃ = Area(△ z₀ z₁ z₂)`. -/
noncomputable def area123 (z : Fin 4 → ℂ) : ℝ := triArea (z 0) (z 1) (z 2)

/-- Area `A₁₂₄ = Area(△ z₀ z₁ z₃)`. -/
noncomputable def area124 (z : Fin 4 → ℂ) : ℝ := triArea (z 0) (z 1) (z 3)

/-- Area `A₁₃₄ = Area(△ z₀ z₂ z₃)`. -/
noncomputable def area134 (z : Fin 4 → ℂ) : ℝ := triArea (z 0) (z 2) (z 3)

/-- Area `A₂₃₄ = Area(△ z₁ z₂ z₃)`. -/
noncomputable def area234 (z : Fin 4 → ℂ) : ℝ := triArea (z 1) (z 2) (z 3)

theorem area123_def (z : Fin 4 → ℂ) : area123 z = triArea (z 0) (z 1) (z 2) := rfl
theorem area124_def (z : Fin 4 → ℂ) : area124 z = triArea (z 0) (z 1) (z 3) := rfl
theorem area134_def (z : Fin 4 → ℂ) : area134 z = triArea (z 0) (z 2) (z 3) := rfl
theorem area234_def (z : Fin 4 → ℂ) : area234 z = triArea (z 1) (z 2) (z 3) := rfl

private theorem alphaAngle_eq (z : Fin 4 → ℂ) (j : Fin 4) :
    alphaAngle z j = vecAngle (z (j + 1) - z j) (z (j + 2) - z j) := rfl

private theorem betaAngle_eq (z : Fin 4 → ℂ) (j : Fin 4) :
    betaAngle z j = vecAngle (z (j + 2) - z j) (z (j + 3) - z j) := rfl

private theorem gammaAngle_eq (z : Fin 4 → ℂ) (j : Fin 4) :
    gammaAngle z j = vecAngle (z (j + 1) - z j) (z (j + 3) - z j) := rfl

private theorem sineBlockSide_eq (z : Fin 4 → ℂ) (j : Fin 4) :
    sineBlockSide z j =
      2 * (Real.sin (betaAngle z j) * Real.sin (betaAngle z (j + 3)) +
        Real.sin (betaAngle z j) * Real.sin (gammaAngle z (j + 2)) +
        Real.sin (alphaAngle z (j + 1)) * Real.sin (alphaAngle z (j + 2)) +
        Real.sin (alphaAngle z (j + 1)) * Real.sin (gammaAngle z (j + 3)) -
        2 * Real.sin (alphaAngle z (j + 1)) * Real.sin (betaAngle z j)) := rfl

private theorem sineBlockDiag_eq (z : Fin 4 → ℂ) (j : Fin 4) :
    sineBlockDiag z j =
      -2 * (Real.sin (gammaAngle z (j + 1)) * Real.sin (alphaAngle z (j + 2)) +
        Real.sin (gammaAngle z (j + 1)) * Real.sin (betaAngle z j) +
        Real.sin (gammaAngle z (j + 3)) * Real.sin (alphaAngle z j) +
        Real.sin (gammaAngle z (j + 3)) * Real.sin (betaAngle z (j + 2)) -
        2 * Real.sin (gammaAngle z (j + 1)) * Real.sin (gammaAngle z (j + 3))) := rfl

private theorem sineTermE_eq (z : Fin 4 → ℂ) :
    sineTermE z =
      (∑ j : Fin 4, sineBlockSide z j) + sineBlockDiag z 0 + sineBlockDiag z 1 := rfl

theorem area134_eq_beta0 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area134 z = (1 / 2 : ℝ) * edgeLen z 0 2 * edgeLen z 0 3 * Real.sin (betaAngle z 0) := by
  rw [area134, triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    betaAngle_eq]
  simp only [edgeLen_def, Fin.zero_add]

theorem area134_eq_alpha2 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area134 z = (1 / 2 : ℝ) * edgeLen z 0 2 * edgeLen z 2 3 * Real.sin (alphaAngle z 2) := by
  rw [area134, triArea_def, orient2_cyclic, ← triArea_def,
    triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    alphaAngle_eq]
  simp only [edgeLen_def, Fin.reduceAdd]
  rw [norm_sub_rev (z 0) (z 2)]
  ring

theorem area134_eq_gamma3 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area134 z = (1 / 2 : ℝ) * edgeLen z 0 3 * edgeLen z 2 3 * Real.sin (gammaAngle z 3) := by
  rw [area134, triArea_def, orient2_cyclic, orient2_cyclic, ← triArea_def,
    triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    gammaAngle_eq]
  simp only [edgeLen_def, Fin.reduceAdd]
  rw [norm_sub_rev (z 0) (z 3), norm_sub_rev (z 2) (z 3)]

theorem area234_eq_alpha1 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area234 z = (1 / 2 : ℝ) * edgeLen z 1 2 * edgeLen z 1 3 * Real.sin (alphaAngle z 1) := by
  rw [area234, triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    alphaAngle_eq]
  simp only [edgeLen_def, Fin.reduceAdd]

theorem area234_eq_gamma2 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area234 z = (1 / 2 : ℝ) * edgeLen z 1 2 * edgeLen z 2 3 * Real.sin (gammaAngle z 2) := by
  rw [area234, triArea_def, orient2_cyclic, ← triArea_def,
    triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    gammaAngle_eq]
  simp only [edgeLen_def, Fin.reduceAdd]
  rw [norm_sub_rev (z 1) (z 2)]
  ring

theorem area234_eq_beta3 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area234 z = (1 / 2 : ℝ) * edgeLen z 1 3 * edgeLen z 2 3 * Real.sin (betaAngle z 3) := by
  rw [area234, triArea_def, orient2_cyclic, orient2_cyclic, ← triArea_def,
    triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    betaAngle_eq]
  simp only [edgeLen_def, Fin.reduceAdd]
  rw [norm_sub_rev (z 1) (z 3), norm_sub_rev (z 2) (z 3)]

theorem area123_eq_alpha0 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area123 z = (1 / 2 : ℝ) * edgeLen z 0 1 * edgeLen z 0 2 * Real.sin (alphaAngle z 0) := by
  rw [area123, triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    alphaAngle_eq]
  simp only [edgeLen_def, Fin.zero_add]

theorem area123_eq_gamma1 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area123 z = (1 / 2 : ℝ) * edgeLen z 0 1 * edgeLen z 1 2 * Real.sin (gammaAngle z 1) := by
  rw [area123, triArea_def, orient2_cyclic, ← triArea_def,
    triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    gammaAngle_eq]
  simp only [edgeLen_def, Fin.reduceAdd]
  rw [norm_sub_rev (z 0) (z 1)]
  ring

theorem area123_eq_beta2 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area123 z = (1 / 2 : ℝ) * edgeLen z 0 2 * edgeLen z 1 2 * Real.sin (betaAngle z 2) := by
  rw [area123, triArea_def, orient2_cyclic, orient2_cyclic, ← triArea_def,
    triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    betaAngle_eq]
  simp only [edgeLen_def, Fin.reduceAdd]
  rw [norm_sub_rev (z 0) (z 2), norm_sub_rev (z 1) (z 2)]

theorem area124_eq_gamma0 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area124 z = (1 / 2 : ℝ) * edgeLen z 0 1 * edgeLen z 0 3 * Real.sin (gammaAngle z 0) := by
  rw [area124, triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    gammaAngle_eq]
  simp only [edgeLen_def, Fin.zero_add]

theorem area124_eq_beta1 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area124 z = (1 / 2 : ℝ) * edgeLen z 0 1 * edgeLen z 1 3 * Real.sin (betaAngle z 1) := by
  rw [area124, triArea_def, orient2_cyclic, ← triArea_def,
    triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    betaAngle_eq]
  simp only [edgeLen_def, Fin.reduceAdd]
  rw [norm_sub_rev (z 0) (z 1)]
  ring

theorem area124_eq_alpha3 {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    area124 z = (1 / 2 : ℝ) * edgeLen z 0 3 * edgeLen z 1 3 * Real.sin (alphaAngle z 3) := by
  rw [area124, triArea_def, orient2_cyclic, orient2_cyclic, ← triArea_def,
    triArea_eq_half_mul_sin (hz.injective.ne (by decide)) (hz.injective.ne (by decide)),
    alphaAngle_eq]
  simp only [edgeLen_def, Fin.reduceAdd]
  rw [norm_sub_rev (z 0) (z 3), norm_sub_rev (z 1) (z 3)]

/-! ### 2. Bou Khuzam's Six Terms and Exact Sine-Block Identities -/

/-- Term `E₁₂ = A₁₂₃ A₁₂₄ f (a + b + e + d - 2c)` (`main.tex` line 671). -/
noncomputable def bouKhuzamE12 (z : Fin 4 → ℂ) : ℝ :=
  area123 z * area124 z * edgeLen z 2 3 *
    (edgeLen z 1 2 + edgeLen z 0 2 + edgeLen z 1 3 + edgeLen z 0 3 - 2 * edgeLen z 0 1)

/-- Term `E₂₃ = A₁₂₃ A₂₃₄ d (c + b + e + f - 2a)` (`main.tex` line 683). -/
noncomputable def bouKhuzamE23 (z : Fin 4 → ℂ) : ℝ :=
  area123 z * area234 z * edgeLen z 0 3 *
    (edgeLen z 0 1 + edgeLen z 0 2 + edgeLen z 1 3 + edgeLen z 2 3 - 2 * edgeLen z 1 2)

/-- Term `E₃₄ = A₁₃₄ A₂₃₄ c (a + e + d + b - 2f)` (`main.tex` line 663). -/
noncomputable def bouKhuzamE34 (z : Fin 4 → ℂ) : ℝ :=
  area134 z * area234 z * edgeLen z 0 1 *
    (edgeLen z 1 2 + edgeLen z 1 3 + edgeLen z 0 3 + edgeLen z 0 2 - 2 * edgeLen z 2 3)

/-- Term `E₁₄ = A₁₂₄ A₁₃₄ a (c + e + b + f - 2d)` (`main.tex` line 679). -/
noncomputable def bouKhuzamE14 (z : Fin 4 → ℂ) : ℝ :=
  area124 z * area134 z * edgeLen z 1 2 *
    (edgeLen z 0 1 + edgeLen z 1 3 + edgeLen z 0 2 + edgeLen z 2 3 - 2 * edgeLen z 0 3)

/-- Term `E₁₃ = A₁₂₃ A₁₃₄ e (a + c + d + f - 2b)` (`main.tex` line 675). -/
noncomputable def bouKhuzamE13 (z : Fin 4 → ℂ) : ℝ :=
  area123 z * area134 z * edgeLen z 1 3 *
    (edgeLen z 1 2 + edgeLen z 0 1 + edgeLen z 0 3 + edgeLen z 2 3 - 2 * edgeLen z 0 2)

/-- Term `E₂₄ = A₁₂₄ A₂₃₄ b (c + d + f + a - 2e)` (`main.tex` line 687). -/
noncomputable def bouKhuzamE24 (z : Fin 4 → ℂ) : ℝ :=
  area124 z * area234 z * edgeLen z 0 2 *
    (edgeLen z 0 1 + edgeLen z 0 3 + edgeLen z 2 3 + edgeLen z 1 2 - 2 * edgeLen z 1 3)

theorem bouKhuzamE12_def (z : Fin 4 → ℂ) :
    bouKhuzamE12 z = area123 z * area124 z * edgeLen z 2 3 *
      (edgeLen z 1 2 + edgeLen z 0 2 + edgeLen z 1 3 + edgeLen z 0 3 - 2 * edgeLen z 0 1) := rfl

theorem bouKhuzamE23_def (z : Fin 4 → ℂ) :
    bouKhuzamE23 z = area123 z * area234 z * edgeLen z 0 3 *
      (edgeLen z 0 1 + edgeLen z 0 2 + edgeLen z 1 3 + edgeLen z 2 3 - 2 * edgeLen z 1 2) := rfl

theorem bouKhuzamE34_def (z : Fin 4 → ℂ) :
    bouKhuzamE34 z = area134 z * area234 z * edgeLen z 0 1 *
      (edgeLen z 1 2 + edgeLen z 1 3 + edgeLen z 0 3 + edgeLen z 0 2 - 2 * edgeLen z 2 3) := rfl

theorem bouKhuzamE14_def (z : Fin 4 → ℂ) :
    bouKhuzamE14 z = area124 z * area134 z * edgeLen z 1 2 *
      (edgeLen z 0 1 + edgeLen z 1 3 + edgeLen z 0 2 + edgeLen z 2 3 - 2 * edgeLen z 0 3) := rfl

theorem bouKhuzamE13_def (z : Fin 4 → ℂ) :
    bouKhuzamE13 z = area123 z * area134 z * edgeLen z 1 3 *
      (edgeLen z 1 2 + edgeLen z 0 1 + edgeLen z 0 3 + edgeLen z 2 3 - 2 * edgeLen z 0 2) := rfl

theorem bouKhuzamE24_def (z : Fin 4 → ℂ) :
    bouKhuzamE24 z = area124 z * area234 z * edgeLen z 0 2 *
      (edgeLen z 0 1 + edgeLen z 0 3 + edgeLen z 2 3 + edgeLen z 1 2 - 2 * edgeLen z 1 3) := rfl

/-- Side `z₃ z₄` (`j = 0`): `P * sineBlockSide z 0 = 8 * E₃₄` (`main.tex` lines 633–667). -/
theorem scalarPart_mul_sineBlockSide_zero {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    scalarPart z * sineBlockSide z 0 = 8 * bouKhuzamE34 z := by
  have hb0 := area134_eq_beta0 hz
  have ha2 := area134_eq_alpha2 hz
  have hg3 := area134_eq_gamma3 hz
  have ha1 := area234_eq_alpha1 hz
  have hg2 := area234_eq_gamma2 hz
  have hb3 := area234_eq_beta3 hz
  have h1 : 8 * (area134 z * area234 z * edgeLen z 0 1 * edgeLen z 1 2) =
      2 * scalarPart z * (Real.sin (betaAngle z 0) * Real.sin (betaAngle z 3)) := by
    rw [hb0, hb3, scalarPart_def]; ring
  have h2 : 8 * (area134 z * area234 z * edgeLen z 0 1 * edgeLen z 1 3) =
      2 * scalarPart z * (Real.sin (betaAngle z 0) * Real.sin (gammaAngle z 2)) := by
    rw [hb0, hg2, scalarPart_def]; ring
  have h3 : 8 * (area134 z * area234 z * edgeLen z 0 1 * edgeLen z 0 3) =
      2 * scalarPart z * (Real.sin (alphaAngle z 1) * Real.sin (alphaAngle z 2)) := by
    rw [ha2, ha1, scalarPart_def]; ring
  have h4 : 8 * (area134 z * area234 z * edgeLen z 0 1 * edgeLen z 0 2) =
      2 * scalarPart z * (Real.sin (alphaAngle z 1) * Real.sin (gammaAngle z 3)) := by
    rw [hg3, ha1, scalarPart_def]; ring
  have h5 : 8 * (area134 z * area234 z * edgeLen z 0 1 * (-2 * edgeLen z 2 3)) =
      2 * scalarPart z * (-2 * Real.sin (alphaAngle z 1) * Real.sin (betaAngle z 0)) := by
    rw [hb0, ha1, scalarPart_def]; ring
  rw [sineBlockSide_eq]
  simp only [bouKhuzamE34, Fin.zero_add]
  linear_combination -(h1 + h2 + h3 + h4 + h5)

/-- Side `z₁ z₂` (`j = 2`): `P * sineBlockSide z 2 = 8 * E₁₂` (`main.tex` line 671). -/
theorem scalarPart_mul_sineBlockSide_two {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    scalarPart z * sineBlockSide z 2 = 8 * bouKhuzamE12 z := by
  have hb2 := area123_eq_beta2 hz
  have ha0 := area123_eq_alpha0 hz
  have hg1 := area123_eq_gamma1 hz
  have ha3 := area124_eq_alpha3 hz
  have hg0 := area124_eq_gamma0 hz
  have hb1 := area124_eq_beta1 hz
  have h1 : 8 * (area123 z * area124 z * edgeLen z 2 3 * edgeLen z 0 3) =
      2 * scalarPart z * (Real.sin (betaAngle z 2) * Real.sin (betaAngle z 1)) := by
    rw [hb2, hb1, scalarPart_def]; ring
  have h2 : 8 * (area123 z * area124 z * edgeLen z 2 3 * edgeLen z 1 3) =
      2 * scalarPart z * (Real.sin (betaAngle z 2) * Real.sin (gammaAngle z 0)) := by
    rw [hb2, hg0, scalarPart_def]; ring
  have h3 : 8 * (area123 z * area124 z * edgeLen z 2 3 * edgeLen z 1 2) =
      2 * scalarPart z * (Real.sin (alphaAngle z 3) * Real.sin (alphaAngle z 0)) := by
    rw [ha0, ha3, scalarPart_def]; ring
  have h4 : 8 * (area123 z * area124 z * edgeLen z 2 3 * edgeLen z 0 2) =
      2 * scalarPart z * (Real.sin (alphaAngle z 3) * Real.sin (gammaAngle z 1)) := by
    rw [hg1, ha3, scalarPart_def]; ring
  have h5 : 8 * (area123 z * area124 z * edgeLen z 2 3 * (-2 * edgeLen z 0 1)) =
      2 * scalarPart z * (-2 * Real.sin (alphaAngle z 3) * Real.sin (betaAngle z 2)) := by
    rw [hb2, ha3, scalarPart_def]; ring
  rw [sineBlockSide_eq]
  simp only [bouKhuzamE12, Fin.reduceAdd]
  linear_combination -(h1 + h2 + h3 + h4 + h5)

/-- Side `z₁ z₄` (`j = 1`): `P * sineBlockSide z 1 = 8 * E₁₄` (`main.tex` line 679). -/
theorem scalarPart_mul_sineBlockSide_one {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    scalarPart z * sineBlockSide z 1 = 8 * bouKhuzamE14 z := by
  have hb1 := area124_eq_beta1 hz
  have ha3 := area124_eq_alpha3 hz
  have hg0 := area124_eq_gamma0 hz
  have ha2 := area134_eq_alpha2 hz
  have hg3 := area134_eq_gamma3 hz
  have hb0 := area134_eq_beta0 hz
  have h1 : 8 * (area124 z * area134 z * edgeLen z 1 2 * edgeLen z 2 3) =
      2 * scalarPart z * (Real.sin (betaAngle z 1) * Real.sin (betaAngle z 0)) := by
    rw [hb1, hb0, scalarPart_def]; ring
  have h2 : 8 * (area124 z * area134 z * edgeLen z 1 2 * edgeLen z 0 2) =
      2 * scalarPart z * (Real.sin (betaAngle z 1) * Real.sin (gammaAngle z 3)) := by
    rw [hb1, hg3, scalarPart_def]; ring
  have h3 : 8 * (area124 z * area134 z * edgeLen z 1 2 * edgeLen z 0 1) =
      2 * scalarPart z * (Real.sin (alphaAngle z 2) * Real.sin (alphaAngle z 3)) := by
    rw [ha3, ha2, scalarPart_def]; ring
  have h4 : 8 * (area124 z * area134 z * edgeLen z 1 2 * edgeLen z 1 3) =
      2 * scalarPart z * (Real.sin (alphaAngle z 2) * Real.sin (gammaAngle z 0)) := by
    rw [hg0, ha2, scalarPart_def]; ring
  have h5 : 8 * (area124 z * area134 z * edgeLen z 1 2 * (-2 * edgeLen z 0 3)) =
      2 * scalarPart z * (-2 * Real.sin (alphaAngle z 2) * Real.sin (betaAngle z 1)) := by
    rw [hb1, ha2, scalarPart_def]; ring
  rw [sineBlockSide_eq]
  simp only [bouKhuzamE14, Fin.reduceAdd]
  linear_combination -(h1 + h2 + h3 + h4 + h5)

/-- Side `z₂ z₃` (`j = 3`): `P * sineBlockSide z 3 = 8 * E₂₃` (`main.tex` line 683). -/
theorem scalarPart_mul_sineBlockSide_three {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    scalarPart z * sineBlockSide z 3 = 8 * bouKhuzamE23 z := by
  have hb3 := area234_eq_beta3 hz
  have ha1 := area234_eq_alpha1 hz
  have hg2 := area234_eq_gamma2 hz
  have ha0 := area123_eq_alpha0 hz
  have hg1 := area123_eq_gamma1 hz
  have hb2 := area123_eq_beta2 hz
  have h1 : 8 * (area123 z * area234 z * edgeLen z 0 3 * edgeLen z 0 1) =
      2 * scalarPart z * (Real.sin (betaAngle z 3) * Real.sin (betaAngle z 2)) := by
    rw [hb3, hb2, scalarPart_def]; ring
  have h2 : 8 * (area123 z * area234 z * edgeLen z 0 3 * edgeLen z 0 2) =
      2 * scalarPart z * (Real.sin (betaAngle z 3) * Real.sin (gammaAngle z 1)) := by
    rw [hb3, hg1, scalarPart_def]; ring
  have h3 : 8 * (area123 z * area234 z * edgeLen z 0 3 * edgeLen z 2 3) =
      2 * scalarPart z * (Real.sin (alphaAngle z 0) * Real.sin (alphaAngle z 1)) := by
    rw [ha1, ha0, scalarPart_def]; ring
  have h4 : 8 * (area123 z * area234 z * edgeLen z 0 3 * edgeLen z 1 3) =
      2 * scalarPart z * (Real.sin (alphaAngle z 0) * Real.sin (gammaAngle z 2)) := by
    rw [hg2, ha0, scalarPart_def]; ring
  have h5 : 8 * (area123 z * area234 z * edgeLen z 0 3 * (-2 * edgeLen z 1 2)) =
      2 * scalarPart z * (-2 * Real.sin (alphaAngle z 0) * Real.sin (betaAngle z 3)) := by
    rw [hb3, ha0, scalarPart_def]; ring
  rw [sineBlockSide_eq]
  simp only [bouKhuzamE23, Fin.reduceAdd]
  linear_combination -(h1 + h2 + h3 + h4 + h5)

/-- Diagonal `z₁ z₃` (`j = 0`): `P * sineBlockDiag z 0 = -8 * E₁₃` (`main.tex` line 675). -/
theorem scalarPart_mul_sineBlockDiag_zero {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    scalarPart z * sineBlockDiag z 0 = -8 * bouKhuzamE13 z := by
  have hg1 := area123_eq_gamma1 hz
  have hb2 := area123_eq_beta2 hz
  have ha0 := area123_eq_alpha0 hz
  have hg3 := area134_eq_gamma3 hz
  have hb0 := area134_eq_beta0 hz
  have ha2 := area134_eq_alpha2 hz
  have h1 : -8 * (area123 z * area134 z * edgeLen z 1 3 * edgeLen z 0 3) =
      -2 * scalarPart z * (Real.sin (gammaAngle z 1) * Real.sin (alphaAngle z 2)) := by
    rw [hg1, ha2, scalarPart_def]; ring
  have h2 : -8 * (area123 z * area134 z * edgeLen z 1 3 * edgeLen z 2 3) =
      -2 * scalarPart z * (Real.sin (gammaAngle z 1) * Real.sin (betaAngle z 0)) := by
    rw [hg1, hb0, scalarPart_def]; ring
  have h3 : -8 * (area123 z * area134 z * edgeLen z 1 3 * edgeLen z 1 2) =
      -2 * scalarPart z * (Real.sin (gammaAngle z 3) * Real.sin (alphaAngle z 0)) := by
    rw [ha0, hg3, scalarPart_def]; ring
  have h4 : -8 * (area123 z * area134 z * edgeLen z 1 3 * edgeLen z 0 1) =
      -2 * scalarPart z * (Real.sin (gammaAngle z 3) * Real.sin (betaAngle z 2)) := by
    rw [hb2, hg3, scalarPart_def]; ring
  have h5 : -8 * (area123 z * area134 z * edgeLen z 1 3 * (-2 * edgeLen z 0 2)) =
      -2 * scalarPart z * (-2 * Real.sin (gammaAngle z 1) * Real.sin (gammaAngle z 3)) := by
    rw [hg1, hg3, scalarPart_def]; ring
  rw [sineBlockDiag_eq]
  simp only [bouKhuzamE13, Fin.zero_add]
  linear_combination -(h1 + h2 + h3 + h4 + h5)

/-- Diagonal `z₂ z₄` (`j = 1`): `P * sineBlockDiag z 1 = -8 * E₂₄` (`main.tex` line 687). -/
theorem scalarPart_mul_sineBlockDiag_one {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    scalarPart z * sineBlockDiag z 1 = -8 * bouKhuzamE24 z := by
  have hg2 := area234_eq_gamma2 hz
  have hb3 := area234_eq_beta3 hz
  have ha1 := area234_eq_alpha1 hz
  have hg0 := area124_eq_gamma0 hz
  have hb1 := area124_eq_beta1 hz
  have ha3 := area124_eq_alpha3 hz
  have h1 : -8 * (area124 z * area234 z * edgeLen z 0 2 * edgeLen z 0 1) =
      -2 * scalarPart z * (Real.sin (gammaAngle z 2) * Real.sin (alphaAngle z 3)) := by
    rw [ha3, hg2, scalarPart_def]; ring
  have h2 : -8 * (area124 z * area234 z * edgeLen z 0 2 * edgeLen z 0 3) =
      -2 * scalarPart z * (Real.sin (gammaAngle z 2) * Real.sin (betaAngle z 1)) := by
    rw [hb1, hg2, scalarPart_def]; ring
  have h3 : -8 * (area124 z * area234 z * edgeLen z 0 2 * edgeLen z 2 3) =
      -2 * scalarPart z * (Real.sin (gammaAngle z 0) * Real.sin (alphaAngle z 1)) := by
    rw [hg0, ha1, scalarPart_def]; ring
  have h4 : -8 * (area124 z * area234 z * edgeLen z 0 2 * edgeLen z 1 2) =
      -2 * scalarPart z * (Real.sin (gammaAngle z 0) * Real.sin (betaAngle z 3)) := by
    rw [hg0, hb3, scalarPart_def]; ring
  have h5 : -8 * (area124 z * area234 z * edgeLen z 0 2 * (-2 * edgeLen z 1 3)) =
      -2 * scalarPart z * (-2 * Real.sin (gammaAngle z 2) * Real.sin (gammaAngle z 0)) := by
    rw [hg0, hg2, scalarPart_def]; ring
  rw [sineBlockDiag_eq]
  simp only [bouKhuzamE24, Fin.reduceAdd]
  linear_combination -(h1 + h2 + h3 + h4 + h5)

/-- **Total sine-product factorization** (`main.tex` lines 627–694, with exact factor `8 * P`):
`P * E = 8 * (E₁₂ + E₂₃ + E₃₄ + E₁₄ - E₁₃ - E₂₄)`. -/
theorem scalarPart_mul_sineTermE {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    scalarPart z * sineTermE z =
      8 * (bouKhuzamE12 z + bouKhuzamE23 z + bouKhuzamE34 z +
        bouKhuzamE14 z - bouKhuzamE13 z - bouKhuzamE24 z) := by
  have h0 := scalarPart_mul_sineBlockSide_zero hz
  have h1 := scalarPart_mul_sineBlockSide_one hz
  have h2 := scalarPart_mul_sineBlockSide_two hz
  have h3 := scalarPart_mul_sineBlockSide_three hz
  have hd0 := scalarPart_mul_sineBlockDiag_zero hz
  have hd1 := scalarPart_mul_sineBlockDiag_one hz
  rw [sineTermE_eq]
  simp only [Fin.sum_univ_four]
  linear_combination h0 + h1 + h2 + h3 + hd0 + hd1

/-! ### 3. Unconditional Proof of Bou Khuzam's Degree Six Inequality -/

/-- Normalized polynomial core `Q(p, q, r, s; a, c, d, f)` obtained after factoring out
`(D / 2)² / ((p + r)(q + s))` at the diagonal intersection point `O` of a convex quadrilateral. -/
def bouKhuzamCore (p q r s a c d f : ℝ) : ℝ :=
  let b := p + r
  let e := q + s
  p * q * f * (a + b + e + d - 2 * c) +
    q * r * d * (c + b + e + f - 2 * a) +
    r * s * c * (a + e + d + b - 2 * f) +
    s * p * a * (c + e + b + f - 2 * d) -
    q * s * b * (a + c + d + f - 2 * b) -
    p * r * e * (c + d + f + a - 2 * e)

theorem bouKhuzamCore_cycle (p q r s a c d f : ℝ) :
    bouKhuzamCore q r s p f a c d = bouKhuzamCore p q r s a c d f := by
  simp only [bouKhuzamCore]; ring

theorem bouKhuzamCore_swap_qs (p q r s a c d f : ℝ) :
    bouKhuzamCore p s r q f d c a = bouKhuzamCore p q r s a c d f := by
  simp only [bouKhuzamCore]; ring

private theorem affine_Icc_nonneg {f : ℝ → ℝ} (u v : ℝ)
    (hf : ∀ x, f x = u * x + v) {x₀ x₁ x : ℝ}
    (hx₀ : x₀ ≤ x) (hx₁ : x ≤ x₁) (h0 : 0 ≤ f x₀) (h1 : 0 ≤ f x₁) :
    0 ≤ f x := by
  rw [hf] at h0 h1 ⊢
  by_cases hu : 0 ≤ u
  · nlinarith
  · push Not at hu
    nlinarith

private theorem bouKhuzamCore_corner_ordered1 {d₀ d₁ d₂ d₃ : ℝ}
    (h0 : 0 ≤ d₀) (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (h3 : 0 ≤ d₃)
    (ea ec ed ef : Bool) :
    0 ≤ bouKhuzamCore d₀ (d₀ + d₁) (d₀ + d₁ + d₂) (d₀ + d₁ + d₂ + d₃)
      (if ea then (d₀ + d₁) + (d₀ + d₁ + d₂) else (d₀ + d₁ + d₂) - (d₀ + d₁))
      (if ec then d₀ + (d₀ + d₁) else (d₀ + d₁) - d₀)
      (if ed then (d₀ + d₁ + d₂ + d₃) + d₀ else (d₀ + d₁ + d₂ + d₃) - d₀)
      (if ef then (d₀ + d₁ + d₂) + (d₀ + d₁ + d₂ + d₃) else
        (d₀ + d₁ + d₂ + d₃) - (d₀ + d₁ + d₂)) := by
  cases ea <;> cases ec <;> cases ed <;> cases ef <;>
    simp only [bouKhuzamCore, Bool.false_eq_true, ↓reduceIte] <;>
    ring_nf <;>
    repeat (first | apply add_nonneg | positivity)

private theorem bouKhuzamCore_corner_ordered2 {d₀ d₁ d₂ d₃ : ℝ}
    (h0 : 0 ≤ d₀) (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (h3 : 0 ≤ d₃)
    (ea ec ed ef : Bool) :
    0 ≤ bouKhuzamCore d₀ (d₀ + d₁) (d₀ + d₁ + d₂ + d₃) (d₀ + d₁ + d₂)
      (if ea then (d₀ + d₁) + (d₀ + d₁ + d₂ + d₃) else (d₀ + d₁ + d₂ + d₃) - (d₀ + d₁))
      (if ec then d₀ + (d₀ + d₁) else (d₀ + d₁) - d₀)
      (if ed then (d₀ + d₁ + d₂) + d₀ else (d₀ + d₁ + d₂) - d₀)
      (if ef then (d₀ + d₁ + d₂ + d₃) + (d₀ + d₁ + d₂) else
        (d₀ + d₁ + d₂ + d₃) - (d₀ + d₁ + d₂)) := by
  cases ea <;> cases ec <;> cases ed <;> cases ef <;>
    simp only [bouKhuzamCore, Bool.false_eq_true, ↓reduceIte] <;>
    ring_nf <;>
    repeat (first | apply add_nonneg | positivity)

private theorem bouKhuzamCore_corner_ordered3 {d₀ d₁ d₂ d₃ : ℝ}
    (h0 : 0 ≤ d₀) (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (h3 : 0 ≤ d₃)
    (ea ec ed ef : Bool) :
    0 ≤ bouKhuzamCore d₀ (d₀ + d₁ + d₂) (d₀ + d₁) (d₀ + d₁ + d₂ + d₃)
      (if ea then (d₀ + d₁ + d₂) + (d₀ + d₁) else (d₀ + d₁ + d₂) - (d₀ + d₁))
      (if ec then d₀ + (d₀ + d₁ + d₂) else (d₀ + d₁ + d₂) - d₀)
      (if ed then (d₀ + d₁ + d₂ + d₃) + d₀ else (d₀ + d₁ + d₂ + d₃) - d₀)
      (if ef then (d₀ + d₁) + (d₀ + d₁ + d₂ + d₃) else
        (d₀ + d₁ + d₂ + d₃) - (d₀ + d₁)) := by
  cases ea <;> cases ec <;> cases ed <;> cases ef <;>
    simp only [bouKhuzamCore, Bool.false_eq_true, ↓reduceIte] <;>
    ring_nf <;>
    repeat (first | apply add_nonneg | positivity)

private theorem bouKhuzamCore_corner_of_min_p {p q r s : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hpr : p ≤ r) (hps : p ≤ s)
    (ea ec ed ef : Bool) :
    0 ≤ bouKhuzamCore p q r s
      (if ea then q + r else |q - r|)
      (if ec then p + q else |p - q|)
      (if ed then s + p else |s - p|)
      (if ef then r + s else |r - s|) := by
  have hc : |p - q| = q - p := by rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hpq)
  have hd : |s - p| = s - p := abs_of_nonneg (sub_nonneg.mpr hps)
  rw [hc, hd]
  rcases le_total q r with hqr | hrq
  · rw [abs_sub_comm q r, abs_of_nonneg (sub_nonneg.mpr hqr)]
    rcases le_total r s with hrs | hsr
    · rw [abs_sub_comm r s, abs_of_nonneg (sub_nonneg.mpr hrs)]
      have h := bouKhuzamCore_corner_ordered1 hp (sub_nonneg.mpr hpq)
        (sub_nonneg.mpr hqr) (sub_nonneg.mpr hrs) ea ec ed ef
      simpa [add_sub_cancel] using h
    · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
      rcases le_total q s with hqs | hsq
      · have h := bouKhuzamCore_corner_ordered2 hp (sub_nonneg.mpr hpq)
          (sub_nonneg.mpr hqs) (sub_nonneg.mpr hsr) ea ec ed ef
        simpa [add_sub_cancel] using h
      · have h := bouKhuzamCore_corner_ordered2 hp (sub_nonneg.mpr hps)
          (sub_nonneg.mpr hsq) (sub_nonneg.mpr hqr) ef ed ec ea
        rw [← bouKhuzamCore_swap_qs]
        simpa [add_sub_cancel, add_comm p s, add_comm s r, add_comm p q, add_comm q r] using h
  · rw [abs_of_nonneg (sub_nonneg.mpr hrq)]
    rcases le_total q s with hqs | hsq
    · rw [abs_sub_comm r s, abs_of_nonneg (sub_nonneg.mpr (le_trans hrq hqs))]
      have h := bouKhuzamCore_corner_ordered3 hp (sub_nonneg.mpr hpr)
        (sub_nonneg.mpr hrq) (sub_nonneg.mpr hqs) ea ec ed ef
      simpa [add_sub_cancel] using h
    · rcases le_total r s with hrs | hsr
      · rw [abs_sub_comm r s, abs_of_nonneg (sub_nonneg.mpr hrs)]
        have h := bouKhuzamCore_corner_ordered3 hp (sub_nonneg.mpr hpr)
          (sub_nonneg.mpr hrs) (sub_nonneg.mpr hsq) ef ed ec ea
        rw [← bouKhuzamCore_swap_qs]
        simpa [add_sub_cancel, add_comm p s, add_comm s r, add_comm p q, add_comm q r] using h
      · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
        have h := bouKhuzamCore_corner_ordered1 hp (sub_nonneg.mpr hps)
          (sub_nonneg.mpr hsr) (sub_nonneg.mpr hrq) ef ed ec ea
        rw [← bouKhuzamCore_swap_qs]
        simpa [add_sub_cancel, add_comm p s, add_comm s r, add_comm p q, add_comm q r] using h

private theorem bouKhuzamCore_corner_nonneg {p q r s : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ea ec ed ef : Bool) :
    0 ≤ bouKhuzamCore p q r s
      (if ea then q + r else |q - r|)
      (if ec then p + q else |p - q|)
      (if ed then s + p else |s - p|)
      (if ef then r + s else |r - s|) := by
  set m := min (min p q) (min r s)
  have hmp : m ≤ p := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmq : m ≤ q := le_trans (min_le_left _ _) (min_le_right _ _)
  have hmr : m ≤ r := le_trans (min_le_right _ _) (min_le_left _ _)
  have hms : m ≤ s := le_trans (min_le_right _ _) (min_le_right _ _)
  have hm : m = p ∨ m = q ∨ m = r ∨ m = s := by
    simp only [m, min_def]; split_ifs <;> simp
  rcases hm with hmp' | hmq' | hmr' | hms'
  · rw [hmp'] at hmq hmr hms
    exact bouKhuzamCore_corner_of_min_p hp hmq hmr hms ea ec ed ef
  · rw [hmq'] at hmr hms hmp
    rw [← bouKhuzamCore_cycle]
    exact bouKhuzamCore_corner_of_min_p hq hmr hms hmp ef ea ec ed
  · rw [hmr'] at hms hmp hmq
    rw [← bouKhuzamCore_cycle, ← bouKhuzamCore_cycle]
    exact bouKhuzamCore_corner_of_min_p hr hms hmp hmq ed ef ea ec
  · rw [hms'] at hmp hmq hmr
    rw [← bouKhuzamCore_cycle, ← bouKhuzamCore_cycle, ← bouKhuzamCore_cycle]
    exact bouKhuzamCore_corner_of_min_p hs hmp hmq hmr ec ed ef ea

/-- Nonnegativity of `bouKhuzamCore` on the entire triangle-inequality box
`[|q - r|, q + r] × [|p - q|, p + q] × [|s - p|, s + p] × [|r - s|, r + s]`. -/
theorem bouKhuzamCore_nonneg {p q r s a c d f : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha0 : |q - r| ≤ a) (ha1 : a ≤ q + r)
    (hc0 : |p - q| ≤ c) (hc1 : c ≤ p + q)
    (hd0 : |s - p| ≤ d) (hd1 : d ≤ s + p)
    (hf0 : |r - s| ≤ f) (hf1 : f ≤ r + s) :
    0 ≤ bouKhuzamCore p q r s a c d f := by
  have hstep_f : ∀ (ea ec ed : Bool),
      0 ≤ bouKhuzamCore p q r s
        (if ea then q + r else |q - r|)
        (if ec then p + q else |p - q|)
        (if ed then s + p else |s - p|) f := by
    intro ea ec ed
    set a' := if ea then q + r else |q - r|
    set c' := if ec then p + q else |p - q|
    set d' := if ed then s + p else |s - p|
    refine affine_Icc_nonneg
      (f := fun x ↦ bouKhuzamCore p q r s a' c' d' x)
      (p * q * (a' + (p + r) + (q + s) + d' - 2 * c') + q * r * d' -
        2 * r * s * c' + s * p * a' - q * s * (p + r) - p * r * (q + s))
      (q * r * d' * (c' + (p + r) + (q + s) - 2 * a') +
        r * s * c' * (a' + (q + s) + d' + (p + r)) +
        s * p * a' * (c' + (q + s) + (p + r) - 2 * d') -
        q * s * (p + r) * (a' + c' + d' - 2 * (p + r)) -
        p * r * (q + s) * (c' + d' + a' - 2 * (q + s)))
      (fun x ↦ by simp only [bouKhuzamCore]; ring) hf0 hf1
      (bouKhuzamCore_corner_nonneg hp hq hr hs ea ec ed false)
      (bouKhuzamCore_corner_nonneg hp hq hr hs ea ec ed true)
  have hstep_d : ∀ (ea ec : Bool),
      0 ≤ bouKhuzamCore p q r s
        (if ea then q + r else |q - r|)
        (if ec then p + q else |p - q|) d f := by
    intro ea ec
    set a' := if ea then q + r else |q - r|
    set c' := if ec then p + q else |p - q|
    refine affine_Icc_nonneg
      (f := fun x ↦ bouKhuzamCore p q r s a' c' x f)
      (p * q * f + q * r * (c' + (p + r) + (q + s) + f - 2 * a') +
        r * s * c' - 2 * s * p * a' - q * s * (p + r) - p * r * (q + s))
      (p * q * f * (a' + (p + r) + (q + s) - 2 * c') +
        r * s * c' * (a' + (q + s) + (p + r) - 2 * f) +
        s * p * a' * (c' + (q + s) + (p + r) + f) -
        q * s * (p + r) * (a' + c' + f - 2 * (p + r)) -
        p * r * (q + s) * (c' + f + a' - 2 * (q + s)))
      (fun x ↦ by simp only [bouKhuzamCore]; ring) hd0 hd1
      (hstep_f ea ec false) (hstep_f ea ec true)
  have hstep_c : ∀ (ea : Bool),
      0 ≤ bouKhuzamCore p q r s (if ea then q + r else |q - r|) c d f := by
    intro ea
    set a' := if ea then q + r else |q - r|
    refine affine_Icc_nonneg
      (f := fun x ↦ bouKhuzamCore p q r s a' x d f)
      (-2 * p * q * f + q * r * d +
        r * s * (a' + (q + s) + d + (p + r) - 2 * f) +
        s * p * a' - q * s * (p + r) - p * r * (q + s))
      (p * q * f * (a' + (p + r) + (q + s) + d) +
        q * r * d * ((p + r) + (q + s) + f - 2 * a') +
        s * p * a' * ((q + s) + (p + r) + f - 2 * d) -
        q * s * (p + r) * (a' + d + f - 2 * (p + r)) -
        p * r * (q + s) * (d + f + a' - 2 * (q + s)))
      (fun x ↦ by simp only [bouKhuzamCore]; ring) hc0 hc1
      (hstep_d ea false) (hstep_d ea true)
  refine affine_Icc_nonneg
    (f := fun x ↦ bouKhuzamCore p q r s x c d f)
    (p * q * f - 2 * q * r * d + r * s * c +
      s * p * (c + (q + s) + (p + r) + f - 2 * d) -
      q * s * (p + r) - p * r * (q + s))
    (p * q * f * ((p + r) + (q + s) + d - 2 * c) +
      q * r * d * (c + (p + r) + (q + s) + f) +
      r * s * c * ((q + s) + d + (p + r) - 2 * f) -
      q * s * (p + r) * (c + d + f - 2 * (p + r)) -
      p * r * (q + s) * (c + d + f - 2 * (q + s)))
    (fun x ↦ by simp only [bouKhuzamCore]; ring) ha0 ha1
    (hstep_c false) (hstep_c true)

private theorem orient2_sum_diag (z : Fin 4 → ℂ) :
    orient2 (z 0) (z 1) (z 2) + orient2 (z 2) (z 3) (z 0) =
      orient2 (z 1) (z 2) (z 3) + orient2 (z 3) (z 0) (z 1) := by
  simp only [orient2_eq_coord]; ring

private theorem diag_inter_point_eq (z : Fin 4 → ℂ) :
    ((orient2 (z 1) (z 2) (z 3) : ℝ) : ℂ) * z 0 +
      ((orient2 (z 3) (z 0) (z 1) : ℝ) : ℂ) * z 2 =
    ((orient2 (z 2) (z 3) (z 0) : ℝ) : ℂ) * z 1 +
      ((orient2 (z 0) (z 1) (z 2) : ℝ) : ℂ) * z 3 := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, orient2_eq_coord]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, orient2_eq_coord]; ring

/-- **Bou Khuzam's Degree Six Inequality** (`arXiv:2112.11765`, cited as `[M]` in `main.tex`
line 694): for every convex quadrilateral `z : Fin 4 → ℂ`,
`E₁₂ + E₂₃ + E₃₄ + E₁₄ - E₁₃ - E₂₄ ≥ 0`. -/
theorem bouKhuzam_degree_six_ineq {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    0 ≤ bouKhuzamE12 z + bouKhuzamE23 z + bouKhuzamE34 z +
      bouKhuzamE14 z - bouKhuzamE13 z - bouKhuzamE24 z := by
  set A1 := orient2 (z 0) (z 1) (z 2)
  set A2 := orient2 (z 1) (z 2) (z 3)
  set A3 := orient2 (z 2) (z 3) (z 0)
  set A4 := orient2 (z 3) (z 0) (z 1)
  have hA1 : 0 < A1 := hz.2.2.2
  have hA2 : 0 < A2 := hz.1
  have hA3 : 0 < A3 := hz.2.1
  have hA4 : 0 < A4 := hz.2.2.1
  set D := A1 + A3
  have hD : 0 < D := add_pos hA1 hA3
  have hD24 : A2 + A4 = D := (orient2_sum_diag z).symm
  set O : ℂ := ((A2 / D : ℝ) : ℂ) * z 0 + ((A4 / D : ℝ) : ℂ) * z 2
  have hO_alt : O = ((A3 / D : ℝ) : ℂ) * z 1 + ((A1 / D : ℝ) : ℂ) * z 3 := by
    have hmul : ((D : ℝ) : ℂ) * O =
        ((D : ℝ) : ℂ) * (((A3 / D : ℝ) : ℂ) * z 1 + ((A1 / D : ℝ) : ℂ) * z 3) := by
      have h1 : ((D : ℝ) : ℂ) * ((A2 / D : ℝ) : ℂ) = ((A2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hD.ne']
      have h2 : ((D : ℝ) : ℂ) * ((A4 / D : ℝ) : ℂ) = ((A4 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hD.ne']
      have h3 : ((D : ℝ) : ℂ) * ((A3 / D : ℝ) : ℂ) = ((A3 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hD.ne']
      have h4 : ((D : ℝ) : ℂ) * ((A1 / D : ℝ) : ℂ) = ((A1 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hD.ne']
      calc ((D : ℝ) : ℂ) * O
          = (((D : ℝ) : ℂ) * ((A2 / D : ℝ) : ℂ)) * z 0 +
              (((D : ℝ) : ℂ) * ((A4 / D : ℝ) : ℂ)) * z 2 := by dsimp [O]; ring
        _ = ((A2 : ℝ) : ℂ) * z 0 + ((A4 : ℝ) : ℂ) * z 2 := by rw [h1, h2]
        _ = ((A3 : ℝ) : ℂ) * z 1 + ((A1 : ℝ) : ℂ) * z 3 := diag_inter_point_eq z
        _ = (((D : ℝ) : ℂ) * ((A3 / D : ℝ) : ℂ)) * z 1 +
              (((D : ℝ) : ℂ) * ((A1 / D : ℝ) : ℂ)) * z 3 := by rw [h3, h4]
        _ = ((D : ℝ) : ℂ) * (((A3 / D : ℝ) : ℂ) * z 1 + ((A1 / D : ℝ) : ℂ) * z 3) := by ring
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hD.ne') hmul
  have hz0_O : O - z 0 = ((A4 / D : ℝ) : ℂ) * (z 2 - z 0) := by
    have hcoeff : ((A2 / D : ℝ) : ℂ) + ((A4 / D : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, ← add_div, hD24, div_self hD.ne', Complex.ofReal_one]
    calc O - z 0
        = ((A2 / D : ℝ) : ℂ) * z 0 + ((A4 / D : ℝ) : ℂ) * z 2 -
            (((A2 / D : ℝ) : ℂ) + ((A4 / D : ℝ) : ℂ)) * z 0 := by rw [hcoeff, one_mul]
      _ = ((A4 / D : ℝ) : ℂ) * (z 2 - z 0) := by ring
  have hz2_O : z 2 - O = ((A2 / D : ℝ) : ℂ) * (z 2 - z 0) := by
    have hcoeff : ((A2 / D : ℝ) : ℂ) + ((A4 / D : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, ← add_div, hD24, div_self hD.ne', Complex.ofReal_one]
    calc z 2 - O
        = (((A2 / D : ℝ) : ℂ) + ((A4 / D : ℝ) : ℂ)) * z 2 -
            (((A2 / D : ℝ) : ℂ) * z 0 + ((A4 / D : ℝ) : ℂ) * z 2) := by rw [hcoeff, one_mul]
      _ = ((A2 / D : ℝ) : ℂ) * (z 2 - z 0) := by ring
  have hz1_O : O - z 1 = ((A1 / D : ℝ) : ℂ) * (z 3 - z 1) := by
    have hcoeff : ((A3 / D : ℝ) : ℂ) + ((A1 / D : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, ← add_div, add_comm A3 A1, div_self hD.ne', Complex.ofReal_one]
    calc O - z 1
        = ((A3 / D : ℝ) : ℂ) * z 1 + ((A1 / D : ℝ) : ℂ) * z 3 -
            (((A3 / D : ℝ) : ℂ) + ((A1 / D : ℝ) : ℂ)) * z 1 := by rw [hO_alt, hcoeff, one_mul]
      _ = ((A1 / D : ℝ) : ℂ) * (z 3 - z 1) := by ring
  have hz3_O : z 3 - O = ((A3 / D : ℝ) : ℂ) * (z 3 - z 1) := by
    have hcoeff : ((A3 / D : ℝ) : ℂ) + ((A1 / D : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, ← add_div, add_comm A3 A1, div_self hD.ne', Complex.ofReal_one]
    calc z 3 - O
        = (((A3 / D : ℝ) : ℂ) + ((A1 / D : ℝ) : ℂ)) * z 3 -
            (((A3 / D : ℝ) : ℂ) * z 1 + ((A1 / D : ℝ) : ℂ) * z 3) := by rw [hO_alt, hcoeff, one_mul]
      _ = ((A3 / D : ℝ) : ℂ) * (z 3 - z 1) := by ring
  set p := ‖O - z 0‖
  set q := ‖O - z 1‖
  set r := ‖z 2 - O‖
  set s := ‖z 3 - O‖
  have hp : p = (A4 / D) * edgeLen z 0 2 := by
    rw [show p = ‖O - z 0‖ from rfl, hz0_O, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hA4.le hD.le), edgeLen_def]
  have hr : r = (A2 / D) * edgeLen z 0 2 := by
    rw [show r = ‖z 2 - O‖ from rfl, hz2_O, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hA2.le hD.le), edgeLen_def]
  have hq : q = (A1 / D) * edgeLen z 1 3 := by
    rw [show q = ‖O - z 1‖ from rfl, hz1_O, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hA1.le hD.le), edgeLen_def]
  have hs : s = (A3 / D) * edgeLen z 1 3 := by
    rw [show s = ‖z 3 - O‖ from rfl, hz3_O, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hA3.le hD.le), edgeLen_def]
  have hpr_eq : p + r = edgeLen z 0 2 := by
    rw [hp, hr, ← add_mul, ← add_div, add_comm A4 A2, hD24, div_self hD.ne', one_mul]
  have hqs_eq : q + s = edgeLen z 1 3 := by
    rw [hq, hs, ← add_mul, ← add_div, div_self hD.ne', one_mul]
  have hb_pos : 0 < p + r := by rw [hpr_eq]; exact edgeLen_pos hz.injective (by decide)
  have he_pos : 0 < q + s := by rw [hqs_eq]; exact edgeLen_pos hz.injective (by decide)
  have ha0 : |q - r| ≤ edgeLen z 1 2 := by
    have hsub : (O - z 1) - (-(z 2 - O)) = z 2 - z 1 := by ring
    have h1 := abs_norm_sub_norm_le (O - z 1) (-(z 2 - O))
    rw [norm_neg, hsub] at h1
    exact h1
  have ha1 : edgeLen z 1 2 ≤ q + r := by
    have hadd : (O - z 1) + (z 2 - O) = z 2 - z 1 := by ring
    have h1 := norm_add_le (O - z 1) (z 2 - O)
    rwa [hadd] at h1
  have hc0 : |p - q| ≤ edgeLen z 0 1 := by
    have hsub : (O - z 0) - (O - z 1) = z 1 - z 0 := by ring
    have h1 := abs_norm_sub_norm_le (O - z 0) (O - z 1)
    rwa [hsub] at h1
  have hc1 : edgeLen z 0 1 ≤ p + q := by
    have hadd : (O - z 0) + (-(O - z 1)) = z 1 - z 0 := by ring
    have h1 := norm_add_le (O - z 0) (-(O - z 1))
    rw [norm_neg, hadd] at h1
    exact h1
  have hd0 : |s - p| ≤ edgeLen z 0 3 := by
    have hsub' : (z 3 - O) - (-(O - z 0)) = z 3 - z 0 := by ring
    have h1 := abs_norm_sub_norm_le (z 3 - O) (-(O - z 0))
    rw [norm_neg, hsub'] at h1
    exact h1
  have hd1 : edgeLen z 0 3 ≤ s + p := by
    have hadd : (z 3 - O) + (O - z 0) = z 3 - z 0 := by ring
    have h1 := norm_add_le (z 3 - O) (O - z 0)
    rwa [hadd] at h1
  have hf0 : |r - s| ≤ edgeLen z 2 3 := by
    have hsub : (z 2 - O) - (z 3 - O) = z 2 - z 3 := by ring
    have h1 := abs_norm_sub_norm_le (z 2 - O) (z 3 - O)
    rw [hsub, norm_sub_rev (z 2) (z 3)] at h1
    exact h1
  have hf1 : edgeLen z 2 3 ≤ r + s := by
    have hadd : (-(z 2 - O)) + (z 3 - O) = z 3 - z 2 := by ring
    have h1 := norm_add_le (-(z 2 - O)) (z 3 - O)
    rw [norm_neg, hadd] at h1
    exact h1
  have hcore : 0 ≤ bouKhuzamCore p q r s (edgeLen z 1 2) (edgeLen z 0 1)
      (edgeLen z 0 3) (edgeLen z 2 3) :=
    bouKhuzamCore_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      ha0 ha1 hc0 hc1 hd0 hd1 hf0 hf1
  have hrel :
      bouKhuzamE12 z + bouKhuzamE23 z + bouKhuzamE34 z +
        bouKhuzamE14 z - bouKhuzamE13 z - bouKhuzamE24 z =
      (D / 2) ^ 2 / ((p + r) * (q + s)) *
        bouKhuzamCore p q r s (edgeLen z 1 2) (edgeLen z 0 1)
          (edgeLen z 0 3) (edgeLen z 2 3) := by
    have hA1_eq : orient2 (z 0) (z 1) (z 2) = A1 := rfl
    have hA2_eq : orient2 (z 1) (z 2) (z 3) = A2 := rfl
    have hA3_eq : orient2 (z 0) (z 2) (z 3) = A3 := orient2_cyclic (z 0) (z 2) (z 3)
    have hA4_eq : orient2 (z 0) (z 1) (z 3) = A4 := by
      rw [orient2_cyclic, orient2_cyclic]
    simp only [bouKhuzamE12, bouKhuzamE23, bouKhuzamE34, bouKhuzamE14,
      bouKhuzamE13, bouKhuzamE24, bouKhuzamCore,
      area123, area124, area134, area234, triArea_def,
      hA1_eq, hA2_eq, hA3_eq, hA4_eq]
    rw [hpr_eq, hqs_eq, hp, hq, hr, hs]
    have hb0 : edgeLen z 0 2 ≠ 0 := (edgeLen_pos hz.injective (by decide)).ne'
    have he0 : edgeLen z 1 3 ≠ 0 := (edgeLen_pos hz.injective (by decide)).ne'
    field_simp [hD.ne', hb0, he0]
  rw [hrel]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos hb_pos he_pos).le) hcore

/-! ### 4. Main Theorem: 2nd Atiyah--Sutcliffe Conjecture for Convex Quadrilaterals -/

/-- Nonnegativity of the total sine-product expression `E` for every convex quadrilateral
(`main.tex` lines 627 & 694). -/
theorem sineTermE_nonneg {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    0 ≤ sineTermE z := by
  have hprod := scalarPart_mul_sineTermE hz
  have hpos := scalarPart_pos hz.injective
  have h8 : 0 ≤ scalarPart z * sineTermE z := by
    rw [hprod]
    exact mul_nonneg (by norm_num) (bouKhuzam_degree_six_ineq hz)
  exact nonneg_of_mul_nonneg_right h8 hpos

/-- **Main Theorem** (`main.tex`, line 696):
the second Atiyah--Sutcliffe conjecture holds unconditionally for every four planar points
forming a convex quadrilateral:
`∏_{j < k} 2 ‖z_k - z_j‖ ≤ ‖At(z₀, z₁, z₂, z₃)‖`. -/
theorem atiyahSutcliffeConjecture2_convexQuad {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    ∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
      (2 * euclidNormR3 (planarLift z p.1.2 - planarLift z p.1.1)) ≤
      ‖atiyahDet (planarLift z)‖ := by
  have h1 := corollary2_eight_S1_add_two_S2_ge_forty hz
  have hE := sineTermE_nonneg hz
  have hang_ge : 64 ≤ 24 + 8 * S1 z + 2 * S2 z + sineTermE z := by linarith
  have hang_nonneg : 0 ≤ 24 + 8 * S1 z + 2 * S2 z + sineTermE z := by linarith
  have hpairs :
      (∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
        (2 * euclidNormR3 (planarLift z p.1.2 - planarLift z p.1.1))) =
      64 * scalarPart z := by
    simp only [euclidNormR3_planarLift_sub, prod_pairs_edgeLen]
  rw [hpairs, atiyahDet_planar_eq_standard hz.injective, angularDet_eq_theorem1 hz,
    ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (scalarPart_nonneg z) hang_nonneg)]
  nlinarith [scalarPart_nonneg z]

/-- **Corollary (Atiyah's First Conjecture for Convex Quadrilaterals)**:
the Atiyah determinant of any convex quadrilateral is nonzero. -/
theorem atiyahConjecture1_convexQuad {z : Fin 4 → ℂ} (hz : IsConvexQuad z) :
    atiyahDet (planarLift z) ≠ 0 := by
  have hpos :
      0 < ∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
        (2 * euclidNormR3 (planarLift z p.1.2 - planarLift z p.1.1)) := by
    refine Finset.prod_pos fun p _ ↦ ?_
    rw [euclidNormR3_planarLift_sub]
    exact mul_pos two_pos (edgeLen_pos hz.injective p.2.ne)
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos (atiyahSutcliffeConjecture2_convexQuad hz))

end Papers.arxiv_2202_01061
