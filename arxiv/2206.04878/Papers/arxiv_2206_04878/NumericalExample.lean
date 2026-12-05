/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projecting onto rectangular hyperbolic paraboloids in Hilbert space",
   arXiv:2206.04878, https://arxiv.org/abs/2206.04878, DOI:
   https://doi.org/10.23952/asvao.5.2023.2.04. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04878.StandardParaboloid

/-!
# Numerical Projections onto a Standard Rectangular Hyperbolic Paraboloid in $\mathbb{R}^3$

This module formalizes Example 3.2 of Bauschke, Lal, and Wang (*Projecting onto rectangular
hyperbolic paraboloids in Hilbert space*, `arXiv:2206.04878`, Section 3) under standard Lean
axioms, specializing Theorem 3.1 to $X = \mathbb{R}$, $\alpha = 5$, and $\beta = 1$:

- `example3_2_set_eq`: explicit description
  $\widetilde{C}_5 = \{(x, y, \gamma) \in \mathbb{R}^3 \mid x^2 - y^2 = 10\gamma\}$.
- `example3_2_point1`: projection of $(2, -3, 4)$ via the unique quintic root in $(-1, 1)$, with
  rigorous $5 \times 10^{-6}$ coordinate error bounds.
- `example3_2_point2`: projection of $(0, -3, 3)$ via the unique cubic root in $(-1, 1)$, with
  rigorous $5 \times 10^{-6}$ coordinate error bounds.
- `example3_2_point3` and `example3_2_point3_approx`: doubleton projection of $(0, \sqrt{32}, 6)$
  and $5$-decimal bounds for $\sqrt{18}$ and $\sqrt{8}$.
- `example3_2_point4` and `example3_2_point4_approx`: doubleton projection of $(0, 0, 6)$ and
  $5$-decimal bound for $\sqrt{10}$.
- `example3_2_point5`: singleton projection $\{0\}$ of $(0, 0, 4)$.

## Source correspondence

- `submitted.tex:1598-1699`: Example 3.2, set identification and points (1)–(5).
-/

public section

namespace Papers.arxiv_2206_04878

/-! ### Private Numerical Helpers -/

private lemma norm_sq_real (r : ℝ) : ‖r‖ ^ 2 = r ^ 2 := by
  rw [Real.norm_eq_abs, sq_abs]

private lemma inv_smul_real (a b : ℝ) : a⁻¹ • b = b / a := by
  rw [smul_eq_mul, inv_mul_eq_div]

private lemma sqrt_sub_abs_lt {x a eps : ℝ} (heps : 0 < eps) (hlo_nn : 0 ≤ a - eps)
    (hlo : (a - eps) ^ 2 < x) (hhi : x < (a + eps) ^ 2) :
    |√x - a| < eps := by
  have h1 : a - eps < √x := by
    rw [← Real.sqrt_sq hlo_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlo
  have h2 : √x < a + eps := (Real.sqrt_lt' (by linarith)).mpr hhi
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-! ### Example 3.2: Set Description and Five Projection Points -/

/-- For $X = \mathbb{R}$, $\alpha = 5$, and $\beta = 1$, the standard rectangular hyperbolic
paraboloid is the set of $(x, y, \gamma) \in \mathbb{R}^3$ satisfying
$x^2 - y^2 = 10\gamma$. -/
theorem example3_2_set_eq :
    stdHyperParaboloid ℝ (by norm_num : (0 : ℝ) < 1) 5 =
      {z : BetaSpace ℝ (by norm_num : (0 : ℝ) < 1) |
        z.x ^ 2 - z.y ^ 2 = 10 * z.γ} := by
  ext z
  rw [mem_stdHyperParaboloid_iff, Set.mem_ofPred_eq, norm_sq_real, norm_sq_real]
  norm_num

/-- Unique quintic-root projection of $(2, -3, 4)$ onto $\widetilde{C}_5$ in $\mathbb{R}^3$ with
explicit root bracket and $5$-decimal coordinate error bounds. -/
theorem example3_2_point1 :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
      quinticFun 5 1 (-5) 13 4 lam = 0 ∧
      -0.524165 < lam ∧ lam < -0.524155 ∧
      VariationalAnalysis.nearestPts (stdHyperParaboloid ℝ (by norm_num : (0 : ℝ) < 1) 5)
        ⟨2, -3, 4⟩ = {⟨2 / (1 + lam), -3 / (1 - lam), 4 + 5 * lam⟩} ∧
      |2 / (1 + lam) - 4.20311| < 5e-6 ∧
      |-3 / (1 - lam) - (-1.96830)| < 5e-6 ∧
      |4 + 5 * lam - 1.37919| < 5e-6 := by
  obtain ⟨lam, ⟨hlam, hroot, hnear⟩, huniq⟩ :=
    stdHyperParaboloid_nearestPts_case1 (X := ℝ) (β := 1) (hβ := (by norm_num : (0 : ℝ) < 1))
      (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (-3 : ℝ) ≠ 0) 4
  have hnorm_sub : ‖(2 : ℝ)‖ ^ 2 - ‖(-3 : ℝ)‖ ^ 2 = -5 := by
    rw [norm_sq_real, norm_sq_real]; norm_num
  have hnorm_add : ‖(2 : ℝ)‖ ^ 2 + ‖(-3 : ℝ)‖ ^ 2 = 13 := by
    rw [norm_sq_real, norm_sq_real]; norm_num
  rw [hnorm_sub, hnorm_add] at hroot
  rw [inv_smul_real, inv_smul_real, show (4 : ℝ) + lam * 5 / 1 ^ 2 = 4 + 5 * lam by ring] at hnear
  obtain ⟨⟨hlam_lo, hlam_hi⟩, hb1, hb2, hb3⟩ := ex1_pt1_root_bounds hlam hroot
  refine ⟨lam, ⟨hlam, hroot, hlam_lo, hlam_hi, hnear, hb1, hb2, hb3⟩, ?_⟩
  rintro mu ⟨hmu, hmu_root, _, _, hmu_near, _⟩
  apply huniq mu
  refine ⟨hmu, ?_, ?_⟩
  · rwa [hnorm_sub, hnorm_add]
  · rwa [inv_smul_real, inv_smul_real, show (4 : ℝ) + mu * 5 / 1 ^ 2 = 4 + 5 * mu by ring]

/-- Unique boundary-cubic projection of $(0, -3, 3)$ onto $\widetilde{C}_5$ in $\mathbb{R}^3$
with explicit root bracket and $5$-decimal coordinate error bounds. -/
theorem example3_2_point2 :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
      cubicFun₁ 5 1 9 3 lam = 0 ∧
      -0.66494 < lam ∧ lam < -0.66493 ∧
      VariationalAnalysis.nearestPts (stdHyperParaboloid ℝ (by norm_num : (0 : ℝ) < 1) 5)
        ⟨0, -3, 3⟩ = {⟨0, -3 / (1 - lam), 3 + 5 * lam⟩} ∧
      |-3 / (1 - lam) - (-1.80187)| < 5e-6 ∧
      |3 + 5 * lam - (-0.32467)| < 5e-6 := by
  have hcrit : (5 : ℝ) * (3 - 5 / 1 ^ 2) < -(‖(-3 : ℝ)‖ ^ 2 / 8) := by
    rw [norm_sq_real]; norm_num
  obtain ⟨lam, ⟨hlam, hroot, hnear⟩, huniq⟩ :=
    stdHyperParaboloid_nearestPts_case2a (X := ℝ) (β := 1) (hβ := (by norm_num : (0 : ℝ) < 1))
      (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (-3 : ℝ) ≠ 0) hcrit
  have hnorm_sq : ‖(-3 : ℝ)‖ ^ 2 = 9 := by rw [norm_sq_real]; norm_num
  rw [hnorm_sq] at hroot
  rw [inv_smul_real, show (3 : ℝ) + lam * 5 / 1 ^ 2 = 3 + 5 * lam by ring] at hnear
  obtain ⟨⟨hlam_lo, hlam_hi⟩, hb1, hb2⟩ := ex1_pt2_root_bounds hlam hroot
  refine ⟨lam, ⟨hlam, hroot, hlam_lo, hlam_hi, hnear, hb1, hb2⟩, ?_⟩
  rintro mu ⟨hmu, hmu_root, _, _, hmu_near, _⟩
  apply huniq mu
  refine ⟨hmu, ?_, ?_⟩
  · rwa [hnorm_sq]
  · rwa [inv_smul_real, show (3 : ℝ) + mu * 5 / 1 ^ 2 = 3 + 5 * mu by ring]

/-- Doubleton metric projection of $(0, \sqrt{32}, 6)$ onto $\widetilde{C}_5$ in $\mathbb{R}^3$.
-/
theorem example3_2_point3 :
    VariationalAnalysis.nearestPts (stdHyperParaboloid ℝ (by norm_num : (0 : ℝ) < 1) 5)
      ⟨0, √32, 6⟩ = {⟨√18, √8, 1⟩, ⟨-√18, √8, 1⟩} := by
  have hnorm32 : ‖√32‖ ^ 2 = 32 := by rw [norm_sq_real, Real.sq_sqrt (by norm_num)]
  have hcrit : -(‖√32‖ ^ 2 / 8) ≤ (5 : ℝ) * (6 - 5 / 1 ^ 2) := by rw [hnorm32]; norm_num
  rw [stdHyperParaboloid_nearestPts_case2b (X := ℝ) (β := 1) (hβ := (by norm_num : (0 : ℝ) < 1))
    (by norm_num : (5 : ℝ) ≠ 0) (by positivity) hcrit]
  have hr : 2 * (5 : ℝ) * (6 - 5 / 1 ^ 2) + ‖√32‖ ^ 2 / 4 = 18 := by rw [hnorm32]; norm_num
  have hy : (1 / 2 : ℝ) • √32 = √8 := by
    rw [smul_eq_mul, ← sq_eq_sq₀ (by positivity) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hγ : (6 : ℝ) - 5 / 1 ^ 2 = 1 := by norm_num
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hr, hy, hγ, Real.norm_eq_abs,
    abs_eq (Real.sqrt_nonneg 18), BetaSpace.ext_iff, BetaSpace.ext_iff]
  dsimp only
  tauto

/-- Five-decimal approximation bounds for the projection coordinates $\sqrt{18}$ and $\sqrt{8}$
of $(0, \sqrt{32}, 6)$ onto $\widetilde{C}_5$. -/
theorem example3_2_point3_approx :
    |√18 - 4.24264| < 5e-6 ∧ |√8 - 2.82843| < 5e-6 :=
  ⟨sqrt_sub_abs_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_sub_abs_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Doubleton metric projection of $(0, 0, 6)$ onto $\widetilde{C}_5$ in $\mathbb{R}^3$. -/
theorem example3_2_point4 :
    VariationalAnalysis.nearestPts (stdHyperParaboloid ℝ (by norm_num : (0 : ℝ) < 1) 5)
      ⟨0, 0, 6⟩ = {⟨√10, 0, 1⟩, ⟨-√10, 0, 1⟩} := by
  have heq := (stdHyperParaboloid_nearestPts_case4a (X := ℝ) (β := 1)
    (hβ := (by norm_num : (0 : ℝ) < 1)) (by norm_num : (5 : ℝ) ≠ 0) (γ₀ := 6) (by norm_num)).1
  rw [heq]
  have hr : 2 * (5 : ℝ) * (6 - 5 / 1 ^ 2) = 10 := by norm_num
  have hγ : (6 : ℝ) - 5 / 1 ^ 2 = 1 := by norm_num
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hr, hγ, Real.norm_eq_abs,
    abs_eq (Real.sqrt_nonneg 10), BetaSpace.ext_iff, BetaSpace.ext_iff]
  dsimp only
  tauto

/-- Five-decimal approximation bound for the projection coordinate $\sqrt{10}$ of $(0, 0, 6)$
onto $\widetilde{C}_5$. -/
theorem example3_2_point4_approx :
    |√10 - 3.16228| < 5e-6 :=
  sqrt_sub_abs_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Singleton projection $\{0\}$ of $(0, 0, 4)$ onto $\widetilde{C}_5$ in $\mathbb{R}^3$. -/
theorem example3_2_point5 :
    VariationalAnalysis.nearestPts (stdHyperParaboloid ℝ (by norm_num : (0 : ℝ) < 1) 5)
      ⟨0, 0, 4⟩ = {0} :=
  stdHyperParaboloid_nearestPts_case4b (by norm_num) (by norm_num)

end Papers.arxiv_2206_04878
