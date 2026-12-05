module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Connor, "A Ptolemaic Partitioning
   Mechanism", arXiv:2208.09324, https://arxiv.org/abs/2208.09324, DOI:
   https://doi.org/10.1007/978-3-031-17849-8_12. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09324.MetricClasses
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# 2D Planar Projection, Four-Point Lower Bound, and Circle–Hyperbola Geometry

This module formalizes the two-dimensional projection and planar geometric analysis from Richard
Connor's *A Ptolemaic Partitioning Mechanism* (`arXiv:2208.09324`, Sections 1.4, 2.1, and
Appendix A):

* **2D projection** (`proj2DX`, `proj2DY`, `proj2D`, `main.tex` Section 1.4, L187–209): maps any
  point `x` of a pseudometric space relative to distinct pivots `p₀, p₁` to the unique point in the
  upper half-plane of `EuclideanSpace ℝ (Fin 2)` preserving distances to `(0, 0)` and
  `(dist p₀ p₁, 0)` (`dist_proj2D_left`, `dist_proj2D_right`, `eq_proj2D_of_dist_eq`).
* **Four-point lower bound** (`dist_proj2D_le_dist`, `main.tex` L175–176, L193, L204–206): in any
  supermetric space, `dist (proj2D p₀ p₁ q) (proj2D p₀ p₁ s) ≤ dist q s`, combined with the planar
  Ptolemaic lower bound (`ptolemaic_lower_bound_proj2D`).
* **Planar circle–hyperbola geometry** (`main.tex` Section 2.1 L283–362 and Appendix A L615–658):
  for pivots `p₀ = (0, 0)`, `p₁ = (K, 0)`, bisector point `s = (K / 2, K √(τ² - 1 / 4))` with
  `τ > 1 / 2`, and `q` on the upper-left arc of the circumcircle of `p₀, p₁, s`:
  - Exact polynomial identity `ptolemy_circle_defect_identity` linking the Ptolemaic defect to the
    circumcircle equation.
  - Co-circular equality `dist q s = τ * (dist q p₁ - dist q p₀)`
    (`dist_eq_tau_mul_sub_of_cocircular`).
  - Unique closest point property of `q` on the left-hand hyperbola branch
    (`isUniqueMin_hyperbola_of_cocircular`).
  - Differentiability of the hyperbola defining function, strict negativity of its tangent slope,
    and perpendicularity of the segment `s - q` to the hyperbola tangent at `q`
    (`hasFDerivAt_hyperbolaFn`, `hyperbolaTangent_neg_slope`,
    `inner_bisector_sub_hyperbolaTangent_eq_zero`).
  - Appendix A radius comparison `dist q s < dist p₀ s`, slope comparison
    `slope(q, s) < slope(p₀, s)`, and non-intersection of the ball `B(q', dist q s)` with the
    static region `S` (`appendixA_radius_lt`, `appendixA_slope_lt`,
    `appendixA_ball_disjoint_static_region`), plus a concrete rational witness at `τ = 1.3`
    (`exists_cocircular_witness`).
-/

public section

namespace Papers.arxiv_2208_09324

/-! ### 1. 2D Planar Projection and Four-Point Lower Bound -/

section Projection2D

variable {U : Type*} [PseudoMetricSpace U]

/-- First (horizontal) coordinate of the 2D planar projection of `x` onto the pivot axis `p₀p₁`
(`main.tex` Section 1.4, L187–209). -/
noncomputable def proj2DX (p₀ p₁ x : U) : ℝ :=
  (dist x p₀ ^ 2 + dist p₀ p₁ ^ 2 - dist x p₁ ^ 2) / (2 * dist p₀ p₁)

/-- Second (vertical, nonnegative) coordinate of the 2D planar projection of `x` onto the upper
half-plane above the pivot axis `p₀p₁` (`main.tex` Section 1.4, L204). -/
noncomputable def proj2DY (p₀ p₁ x : U) : ℝ :=
  Real.sqrt (dist x p₀ ^ 2 - proj2DX p₀ p₁ x ^ 2)

/-- The 2D planar projection of `x : U` with respect to reference pivots `p₀, p₁ : U`, placing
`p₀ ↦ (0, 0)`, `p₁ ↦ (dist p₀ p₁, 0)`, and `x` in the upper half-plane `y ≥ 0` (`main.tex`
Section 1.4, L187–209). -/
noncomputable def proj2D (p₀ p₁ x : U) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![proj2DX p₀ p₁ x, proj2DY p₀ p₁ x]

/-- Horizontal coordinate evaluation of `proj2D`. -/
theorem proj2D_fst (p₀ p₁ x : U) : proj2D p₀ p₁ x 0 = proj2DX p₀ p₁ x := by
  rfl

/-- Vertical coordinate evaluation of `proj2D`. -/
theorem proj2D_snd (p₀ p₁ x : U) : proj2D p₀ p₁ x 1 = proj2DY p₀ p₁ x := by
  rfl

/-- Horizontal projection distance bound `|proj2DX q - proj2DX s| ≤ dist (proj2D q) (proj2D s)`. -/
theorem abs_proj2DX_sub_le_dist_proj2D (p₀ p₁ q s : U) :
    |proj2DX p₀ p₁ q - proj2DX p₀ p₁ s| ≤ dist (proj2D p₀ p₁ q) (proj2D p₀ p₁ s) := by
  have hsq : |proj2DX p₀ p₁ q - proj2DX p₀ p₁ s| ^ 2 ≤
      dist (proj2D p₀ p₁ q) (proj2D p₀ p₁ s) ^ 2 := by
    rw [sq_abs, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, proj2D_fst, proj2D_fst]
    nlinarith [sq_nonneg (proj2D p₀ p₁ q 1 - proj2D p₀ p₁ s 1)]
  exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq

/-- Horizontal coordinate formula `proj2DX p₀ p₁ x - K / 2 = (d(x, p₀)² - d(x, p₁)²) / (2 K)`. -/
theorem proj2DX_sub_half_dist {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) (x : U) :
    proj2DX p₀ p₁ x - dist p₀ p₁ / 2 =
      (dist x p₀ ^ 2 - dist x p₁ ^ 2) / (2 * dist p₀ p₁) := by
  dsimp only [proj2DX]
  field_simp [hK.ne']
  ring

/-- The squared horizontal coordinate of `proj2D p₀ p₁ x` never exceeds `dist x p₀ ^ 2`
(Heron/triangle-inequality nonnegativity of the radicand). -/
theorem proj2DX_sq_le_dist_sq {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) (x : U) :
    proj2DX p₀ p₁ x ^ 2 ≤ dist x p₀ ^ 2 := by
  set K := dist p₀ p₁
  set a := dist x p₀
  set b := dist x p₁
  have h1 : 0 ≤ a + b + K := by positivity
  have h2 : 0 ≤ a + b - K := by
    have h := dist_triangle p₀ x p₁; rw [dist_comm p₀ x] at h; linarith
  have h3 : 0 ≤ a + K - b := by
    have h := dist_triangle x p₀ p₁; linarith
  have h4 : 0 ≤ b + K - a := by
    have h := dist_triangle x p₁ p₀; rw [dist_comm p₁ p₀] at h; linarith
  have hprod : 0 ≤ (a + b + K) * (a + b - K) * (a + K - b) * (b + K - a) :=
    mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
  have hnum : (a ^ 2 + K ^ 2 - b ^ 2) ^ 2 ≤ 4 * K ^ 2 * a ^ 2 := by nlinarith
  dsimp only [proj2DX]
  rw [div_pow, div_le_iff₀ (by positivity : 0 < (2 * K) ^ 2)]
  linarith [hnum]

/-- The vertical coordinate `proj2DY p₀ p₁ x` is always nonnegative. -/
theorem proj2DY_nonneg (p₀ p₁ x : U) : 0 ≤ proj2DY p₀ p₁ x :=
  Real.sqrt_nonneg _

/-- Squared-coordinate sum `proj2DX ^ 2 + proj2DY ^ 2 = dist x p₀ ^ 2` for `0 < dist p₀ p₁`. -/
theorem proj2DX_sq_add_proj2DY_sq {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) (x : U) :
    proj2DX p₀ p₁ x ^ 2 + proj2DY p₀ p₁ x ^ 2 = dist x p₀ ^ 2 := by
  dsimp only [proj2DY]
  rw [Real.sq_sqrt (sub_nonneg.mpr (proj2DX_sq_le_dist_sq hK x))]
  ring

/-- `proj2D p₀ p₁ p₀` is the origin `(0, 0)`. -/
theorem proj2D_left (p₀ p₁ : U) :
    proj2D p₀ p₁ p₀ = WithLp.toLp 2 ![0, 0] := by
  have hx : proj2DX p₀ p₁ p₀ = 0 := by
    dsimp only [proj2DX]
    rw [dist_self, zero_pow two_ne_zero, zero_add, sub_self, zero_div]
  have hy : proj2DY p₀ p₁ p₀ = 0 := by
    dsimp only [proj2DY]
    rw [hx, dist_self, zero_pow two_ne_zero, sub_self, Real.sqrt_zero]
  ext i
  fin_cases i <;> simp [proj2D, hx, hy]

/-- `proj2D p₀ p₁ p₁` is `(dist p₀ p₁, 0)`. -/
theorem proj2D_right {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) :
    proj2D p₀ p₁ p₁ = WithLp.toLp 2 ![dist p₀ p₁, 0] := by
  have hKne : dist p₀ p₁ ≠ 0 := hK.ne'
  have hx : proj2DX p₀ p₁ p₁ = dist p₀ p₁ := by
    dsimp only [proj2DX]
    rw [dist_comm p₁ p₀, dist_self, zero_pow two_ne_zero, sub_zero]
    field_simp [hKne]
    ring
  have hy : proj2DY p₀ p₁ p₁ = 0 := by
    dsimp only [proj2DY]
    rw [hx, dist_comm p₁ p₀, sub_self, Real.sqrt_zero]
  ext i
  fin_cases i <;> simp [proj2D, hx, hy]

/-- Helper expanding squared Euclidean distance on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma dist_sq_fin2 (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- `proj2D` preserves the distance to `p₀` (`main.tex` Section 1.4, L204). -/
theorem dist_proj2D_left {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) (x : U) :
    dist (proj2D p₀ p₁ x) (proj2D p₀ p₁ p₀) = dist x p₀ := by
  have hsq : dist (proj2D p₀ p₁ x) (proj2D p₀ p₁ p₀) ^ 2 = dist x p₀ ^ 2 := by
    rw [proj2D_left, dist_sq_fin2]
    simp only [proj2D, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero]
    exact proj2DX_sq_add_proj2DY_sq hK x
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- `proj2D` preserves the distance to `p₁` (`main.tex` Section 1.4, L204). -/
theorem dist_proj2D_right {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) (x : U) :
    dist (proj2D p₀ p₁ x) (proj2D p₀ p₁ p₁) = dist x p₁ := by
  have hKne : dist p₀ p₁ ≠ 0 := hK.ne'
  have hsq : dist (proj2D p₀ p₁ x) (proj2D p₀ p₁ p₁) ^ 2 = dist x p₁ ^ 2 := by
    rw [proj2D_right hK, dist_sq_fin2]
    simp only [proj2D, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero]
    have hsum := proj2DX_sq_add_proj2DY_sq hK x
    have hx : 2 * dist p₀ p₁ * proj2DX p₀ p₁ x =
        dist x p₀ ^ 2 + dist p₀ p₁ ^ 2 - dist x p₁ ^ 2 := by
      dsimp only [proj2DX]
      field_simp [hKne]
    nlinarith
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- **Uniqueness of the 2D upper half-plane projection** (`main.tex` Section 1.4, L204):
`proj2D p₀ p₁ x` is the unique point `z` with `0 ≤ z 1` preserving distances to
`proj2D p₀ p₁ p₀` and `proj2D p₀ p₁ p₁`. -/
theorem eq_proj2D_of_dist_eq {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) {x : U}
    {z : EuclideanSpace ℝ (Fin 2)} (hz1 : 0 ≤ z 1)
    (h0 : dist z (proj2D p₀ p₁ p₀) = dist x p₀)
    (h1 : dist z (proj2D p₀ p₁ p₁) = dist x p₁) :
    z = proj2D p₀ p₁ x := by
  have h0sq : z 0 ^ 2 + z 1 ^ 2 = dist x p₀ ^ 2 := by
    have h := congrArg (· ^ 2) h0
    rw [proj2D_left, dist_sq_fin2] at h
    simpa only [WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero] using h
  have h1sq : (z 0 - dist p₀ p₁) ^ 2 + z 1 ^ 2 = dist x p₁ ^ 2 := by
    have h := congrArg (· ^ 2) h1
    rw [proj2D_right hK, dist_sq_fin2] at h
    simpa only [WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero] using h
  have hx : z 0 = proj2DX p₀ p₁ x := by
    dsimp only [proj2DX]
    rw [eq_div_iff (by positivity : 2 * dist p₀ p₁ ≠ 0)]
    nlinarith
  have hy : z 1 = proj2DY p₀ p₁ x := by
    have hysq : z 1 ^ 2 = proj2DY p₀ p₁ x ^ 2 := by
      have hsum := proj2DX_sq_add_proj2DY_sq hK x
      rw [hx] at h0sq
      linarith
    exact (sq_eq_sq₀ hz1 (proj2DY_nonneg p₀ p₁ x)).mp hysq
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- **Four-point lower bound property** (`main.tex` Sections 1.3–1.4, L175–176, L193, L204–206):
in any supermetric space, the Euclidean distance between the 2D projections `proj2D p₀ p₁ q` and
`proj2D p₀ p₁ s` lower-bounds the true distance `dist q s`. -/
theorem dist_proj2D_le_dist (hU : IsSupermetric U) {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) (q s : U) :
    dist (proj2D p₀ p₁ q) (proj2D p₀ p₁ s) ≤ dist q s := by
  set K := dist p₀ p₁
  have hKne : K ≠ 0 := hK.ne'
  obtain ⟨v, hv⟩ := (isSupermetric_iff.mp hU) ![p₀, p₁, q, s]
  let u := v 1 - v 0
  let e : EuclideanSpace ℝ (Fin 3) := (1 / K) • u
  let dq := v 2 - v 0
  let ds := v 3 - v 0
  have hu_norm : ‖u‖ = K := by
    have h := hv 1 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [dist_comm p₁ p₀] at h
    simpa [u, dist_eq_norm, K] using h.symm
  have hdq_norm : ‖dq‖ = dist q p₀ := by
    have h := hv 2 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at h
    simpa [dq, dist_eq_norm] using h.symm
  have hds_norm : ‖ds‖ = dist s p₀ := by
    have h := hv 3 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at h
    simpa [ds, dist_eq_norm] using h.symm
  have hdq_u : ‖dq - u‖ = dist q p₁ := by
    have h := hv 2 1
    simp only [Matrix.cons_val_one, Matrix.cons_val] at h
    have heq : dq - u = v 2 - v 1 := by simp [dq, u]
    rw [heq, ← dist_eq_norm]; exact h.symm
  have hds_u : ‖ds - u‖ = dist s p₁ := by
    have h := hv 3 1
    simp only [Matrix.cons_val_one, Matrix.cons_val] at h
    have heq : ds - u = v 3 - v 1 := by simp [ds, u]
    rw [heq, ← dist_eq_norm]; exact h.symm
  have hqs_norm : ‖dq - ds‖ = dist q s := by
    have h := hv 2 3
    simp only [Matrix.cons_val] at h
    have heq : dq - ds = v 2 - v 3 := by simp [dq, ds]
    rw [heq, ← dist_eq_norm]; exact h.symm
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / K), hu_norm,
      one_div_mul_cancel hKne]
  have he_inner : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  set xq := inner ℝ dq e
  set xs := inner ℝ ds e
  have hxq : xq = proj2DX p₀ p₁ q := by
    have hsub := norm_sub_sq_real dq u
    rw [hdq_norm, hu_norm, hdq_u] at hsub
    have hinner : inner ℝ dq u = K * xq := by
      have hu_eq : u = K • e := by
        dsimp only [e]; rw [smul_smul, mul_one_div_cancel hKne, one_smul]
      rw [hu_eq, inner_smul_right]
    dsimp only [proj2DX]
    rw [eq_div_iff (by positivity : 2 * K ≠ 0)]
    linarith
  have hxs : xs = proj2DX p₀ p₁ s := by
    have hsub := norm_sub_sq_real ds u
    rw [hds_norm, hu_norm, hds_u] at hsub
    have hinner : inner ℝ ds u = K * xs := by
      have hu_eq : u = K • e := by
        dsimp only [e]; rw [smul_smul, mul_one_div_cancel hKne, one_smul]
      rw [hu_eq, inner_smul_right]
    dsimp only [proj2DX]
    rw [eq_div_iff (by positivity : 2 * K ≠ 0)]
    linarith
  let qPerp := dq - xq • e
  let sPerp := ds - xs • e
  have hqPerp_orth : inner ℝ qPerp e = 0 := by
    dsimp only [qPerp]; rw [inner_sub_left, inner_smul_left, he_inner]; simp [xq]
  have hsPerp_orth : inner ℝ sPerp e = 0 := by
    dsimp only [sPerp]; rw [inner_sub_left, inner_smul_left, he_inner]; simp [xs]
  have hqPerp_norm : ‖qPerp‖ = proj2DY p₀ p₁ q := by
    have hsq : ‖qPerp‖ ^ 2 = proj2DY p₀ p₁ q ^ 2 := by
      have h1 := norm_sub_sq_real dq (xq • e)
      rw [inner_smul_right, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs,
        hdq_norm] at h1
      have hsum := proj2DX_sq_add_proj2DY_sq hK q
      rw [← hxq] at hsum
      change ‖dq - xq • e‖ ^ 2 = _ at h1 ⊢
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (proj2DY_nonneg p₀ p₁ q)).mp hsq
  have hsPerp_norm : ‖sPerp‖ = proj2DY p₀ p₁ s := by
    have hsq : ‖sPerp‖ ^ 2 = proj2DY p₀ p₁ s ^ 2 := by
      have h1 := norm_sub_sq_real ds (xs • e)
      rw [inner_smul_right, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs,
        hds_norm] at h1
      have hsum := proj2DX_sq_add_proj2DY_sq hK s
      rw [← hxs] at hsum
      change ‖ds - xs • e‖ ^ 2 = _ at h1 ⊢
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (proj2DY_nonneg p₀ p₁ s)).mp hsq
  have hdiff_eq : dq - ds = (xq - xs) • e + (qPerp - sPerp) := by
    dsimp only [qPerp, sPerp]
    rw [sub_smul]
    abel
  have hdiff_orth : inner ℝ ((xq - xs) • e) (qPerp - sPerp) = 0 := by
    rw [inner_smul_left, inner_sub_right, real_inner_comm qPerp e, real_inner_comm sPerp e,
      hqPerp_orth, hsPerp_orth]
    ring
  have hdist_sq : dist q s ^ 2 = (xq - xs) ^ 2 + ‖qPerp - sPerp‖ ^ 2 := by
    rw [← hqs_norm, hdiff_eq, norm_add_sq_real, hdiff_orth, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs]
  have hrev : (‖qPerp‖ - ‖sPerp‖) ^ 2 ≤ ‖qPerp - sPerp‖ ^ 2 := by
    have habs : |‖qPerp‖ - ‖sPerp‖| ≤ ‖qPerp - sPerp‖ := abs_norm_sub_norm_le qPerp sPerp
    have hsq := mul_self_le_mul_self (abs_nonneg _) habs
    simpa only [← sq, sq_abs] using hsq
  have hproj_sq : dist (proj2D p₀ p₁ q) (proj2D p₀ p₁ s) ^ 2 =
      (xq - xs) ^ 2 + (‖qPerp‖ - ‖sPerp‖) ^ 2 := by
    rw [dist_sq_fin2]
    simp only [proj2D, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      hxq, hxs, hqPerp_norm, hsPerp_norm]
  have hle_sq : dist (proj2D p₀ p₁ q) (proj2D p₀ p₁ s) ^ 2 ≤ dist q s ^ 2 := by linarith
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hle_sq

/-- **Planar Ptolemaic lower bound on 2D projections** (`main.tex` Section 1.4, L193, L206):
in any pseudometric space with `0 < dist p₀ p₁`, the 2D projection distance satisfies the
Ptolemaic lower bound. -/
theorem ptolemaic_lower_bound_proj2D {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) (q s : U) :
    |dist q p₀ * dist s p₁ - dist q p₁ * dist s p₀| / dist p₀ p₁ ≤
      dist (proj2D p₀ p₁ q) (proj2D p₀ p₁ s) := by
  have hP := isPtolemaic_of_innerProductSpace (EuclideanSpace ℝ (Fin 2))
  have hK' : 0 < dist (proj2D p₀ p₁ p₀) (proj2D p₀ p₁ p₁) := by
    rw [dist_comm, dist_proj2D_left hK, dist_comm]; exact hK
  have h := hP.ptolemaic_lower_bound hK' (proj2D p₀ p₁ q) (proj2D p₀ p₁ s)
  have hKeq : dist (proj2D p₀ p₁ p₀) (proj2D p₀ p₁ p₁) = dist p₀ p₁ := by
    rw [dist_comm, dist_proj2D_left hK, dist_comm]
  rw [hKeq, dist_proj2D_left hK, dist_proj2D_right hK, dist_proj2D_left hK,
    dist_proj2D_right hK] at h
  exact h

end Projection2D

/-! ### 2. Section 2.1 and Appendix A: Planar Circle–Hyperbola Geometry -/

section PlanarGeometry

/-- Canonical first pivot `p₀ = (0, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPivot0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 0]

/-- Canonical second pivot `p₁ = (K, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPivot1 (K : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![K, 0]

/-- Bisector point `s = (K / 2, K √(τ² - 1 / 4))` with `dist s p₀ = dist s p₁ = τ * K`
(`main.tex` Section 2.1, L296–297). -/
noncomputable def planarBisectorPoint (K τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![K / 2, K * Real.sqrt (τ ^ 2 - 1 / 4)]

/-- Circumcenter of the triangle `(p₀, p₁, s)` (`main.tex` Section 2.1, L298). -/
noncomputable def planarCircumcenter (K τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![K / 2, (τ ^ 2 - 1 / 2) * K / (2 * Real.sqrt (τ ^ 2 - 1 / 4))]

/-- Circumradius of the triangle `(p₀, p₁, s)` (`main.tex` Section 2.1, L298). -/
noncomputable def planarCircumradius (K τ : ℝ) : ℝ :=
  τ ^ 2 * K / (2 * Real.sqrt (τ ^ 2 - 1 / 4))

/-- The hyperbola defining function `f(x) = dist x p₁ - dist x p₀` (`main.tex` Section 2.1,
L318). -/
noncomputable def hyperbolaFn (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist x (planarPivot1 K) - dist x planarPivot0

/-- Explicit tangent direction vector `(q - p₀) / dist q p₀ + (q - p₁) / dist q p₁` to the
hyperbola `hyperbolaFn K x = const` at `q` (`main.tex` L321–324, L649). -/
noncomputable def hyperbolaTangent (K : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / dist q planarPivot0) • (q - planarPivot0) +
    (1 / dist q (planarPivot1 K)) • (q - planarPivot1 K)

/-- Distance between `planarPivot0` and `planarPivot1 K` equals `K` for `0 ≤ K`. -/
theorem dist_planarPivot0_planarPivot1 {K : ℝ} (hK : 0 ≤ K) :
    dist planarPivot0 (planarPivot1 K) = K := by
  have hsq : dist planarPivot0 (planarPivot1 K) ^ 2 = K ^ 2 := by
    rw [dist_sq_fin2]
    simp only [planarPivot0, planarPivot1, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  exact (sq_eq_sq₀ dist_nonneg hK).mp hsq

/-- `planarBisectorPoint K τ` is at distance `τ * K` from `planarPivot0`. -/
theorem dist_planarBisectorPoint_left {K τ : ℝ} (hK : 0 ≤ K) (hτ : 1 / 2 ≤ τ) :
    dist (planarBisectorPoint K τ) planarPivot0 = τ * K := by
  have hrad : 0 ≤ τ ^ 2 - 1 / 4 := by nlinarith
  have hsq : dist (planarBisectorPoint K τ) planarPivot0 ^ 2 = (τ * K) ^ 2 := by
    rw [dist_sq_fin2]
    simp only [planarBisectorPoint, planarPivot0, WithLp.ofLp_toLp, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [mul_pow, Real.sq_sqrt hrad]
    ring
  exact (sq_eq_sq₀ dist_nonneg (by nlinarith)).mp hsq

/-- `planarBisectorPoint K τ` is at distance `τ * K` from `planarPivot1 K`. -/
theorem dist_planarBisectorPoint_right {K τ : ℝ} (hK : 0 ≤ K) (hτ : 1 / 2 ≤ τ) :
    dist (planarBisectorPoint K τ) (planarPivot1 K) = τ * K := by
  have hrad : 0 ≤ τ ^ 2 - 1 / 4 := by nlinarith
  have hsq : dist (planarBisectorPoint K τ) (planarPivot1 K) ^ 2 = (τ * K) ^ 2 := by
    rw [dist_sq_fin2]
    simp only [planarBisectorPoint, planarPivot1, WithLp.ofLp_toLp, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [mul_pow, Real.sq_sqrt hrad]
    ring
  exact (sq_eq_sq₀ dist_nonneg (by nlinarith)).mp hsq

/-- Strict positivity of `planarCircumradius K τ` for `0 < K` and `1 / 2 < τ`. -/
theorem planarCircumradius_pos {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ) :
    0 < planarCircumradius K τ := by
  have hrad : 0 < τ ^ 2 - 1 / 4 := by nlinarith
  dsimp only [planarCircumradius]
  positivity

/-- Helper expanding the circumcircle power `dist q O ^ 2 - R ^ 2` with `r = √(τ² - 1 / 4)`. -/
private lemma circumcircle_power_eq (K : ℝ) {τ : ℝ} (hτ : 1 / 2 < τ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    dist q (planarCircumcenter K τ) ^ 2 - planarCircumradius K τ ^ 2 =
      q 0 ^ 2 - K * q 0 + q 1 ^ 2 -
        (τ ^ 2 - 1 / 2) * K / Real.sqrt (τ ^ 2 - 1 / 4) * q 1 := by
  have hrad : 0 < τ ^ 2 - 1 / 4 := by nlinarith
  rw [dist_sq_fin2]
  simp only [planarCircumcenter, planarCircumradius, WithLp.ofLp_toLp, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize hr_eq : Real.sqrt (τ ^ 2 - 1 / 4) = r
  have hr_pos : 0 < r := hr_eq ▸ Real.sqrt_pos.mpr hrad
  have hr_sq : r ^ 2 = τ ^ 2 - 1 / 4 := hr_eq ▸ Real.sq_sqrt hrad.le
  have hτ2 : τ ^ 2 = r ^ 2 + 1 / 4 := by linarith
  have hτ4 : τ ^ 4 = (r ^ 2 + 1 / 4) ^ 2 := by rw [← hτ2]; ring
  field_simp [hr_pos.ne']
  rw [hτ4, hτ2]
  ring

/-- Coordinate equation of the circumcircle `dist q O = R`. -/
private lemma cocircular_coord_eq {K τ : ℝ} (hτ : 1 / 2 < τ) {q : EuclideanSpace ℝ (Fin 2)}
    (hc : dist q (planarCircumcenter K τ) = planarCircumradius K τ) :
    (q 0 ^ 2 - K * q 0 + q 1 ^ 2) * Real.sqrt (τ ^ 2 - 1 / 4) =
      (τ ^ 2 - 1 / 2) * K * q 1 := by
  have hrad : 0 < τ ^ 2 - 1 / 4 := by nlinarith
  have hr_pos : 0 < Real.sqrt (τ ^ 2 - 1 / 4) := Real.sqrt_pos.mpr hrad
  have hpow := circumcircle_power_eq K hτ q
  rw [hc, sub_self] at hpow
  have h1 : q 0 ^ 2 - K * q 0 + q 1 ^ 2 =
      (τ ^ 2 - 1 / 2) * K / Real.sqrt (τ ^ 2 - 1 / 4) * q 1 := by linarith
  have h2 := congrArg (· * Real.sqrt (τ ^ 2 - 1 / 4)) h1
  generalize Real.sqrt (τ ^ 2 - 1 / 4) = r at hr_pos h2 ⊢
  field_simp [hr_pos.ne'] at h2
  linarith

/-- `planarPivot0` lies on the circumcircle centered at `planarCircumcenter K τ`. -/
theorem dist_planarPivot0_circumcenter {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ) :
    dist planarPivot0 (planarCircumcenter K τ) = planarCircumradius K τ := by
  have hpow := circumcircle_power_eq K hτ planarPivot0
  have h0 : (planarPivot0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  have h1 : (planarPivot0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  rw [h0, h1] at hpow
  have hsq : dist planarPivot0 (planarCircumcenter K τ) ^ 2 = planarCircumradius K τ ^ 2 := by
    linarith
  exact (sq_eq_sq₀ dist_nonneg (planarCircumradius_pos hK hτ).le).mp hsq

/-- `planarPivot1 K` lies on the circumcircle centered at `planarCircumcenter K τ`. -/
theorem dist_planarPivot1_circumcenter {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ) :
    dist (planarPivot1 K) (planarCircumcenter K τ) = planarCircumradius K τ := by
  have hpow := circumcircle_power_eq K hτ (planarPivot1 K)
  have h0 : (planarPivot1 K : EuclideanSpace ℝ (Fin 2)) 0 = K := rfl
  have h1 : (planarPivot1 K : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  rw [h0, h1] at hpow
  have hsq : dist (planarPivot1 K) (planarCircumcenter K τ) ^ 2 = planarCircumradius K τ ^ 2 := by
    linarith
  exact (sq_eq_sq₀ dist_nonneg (planarCircumradius_pos hK hτ).le).mp hsq

/-- `planarBisectorPoint K τ` lies on the circumcircle centered at `planarCircumcenter K τ`. -/
theorem dist_planarBisectorPoint_circumcenter {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ) :
    dist (planarBisectorPoint K τ) (planarCircumcenter K τ) = planarCircumradius K τ := by
  have hrad : 0 < τ ^ 2 - 1 / 4 := by nlinarith
  have hpow := circumcircle_power_eq K hτ (planarBisectorPoint K τ)
  have h0 : (planarBisectorPoint K τ : EuclideanSpace ℝ (Fin 2)) 0 = K / 2 := rfl
  have h1 : (planarBisectorPoint K τ : EuclideanSpace ℝ (Fin 2)) 1 =
      K * Real.sqrt (τ ^ 2 - 1 / 4) := rfl
  rw [h0, h1] at hpow
  have hrhs : (K / 2) ^ 2 - K * (K / 2) + (K * Real.sqrt (τ ^ 2 - 1 / 4)) ^ 2 -
      (τ ^ 2 - 1 / 2) * K / Real.sqrt (τ ^ 2 - 1 / 4) * (K * Real.sqrt (τ ^ 2 - 1 / 4)) = 0 := by
    generalize hr_eq : Real.sqrt (τ ^ 2 - 1 / 4) = r
    have hr_pos : 0 < r := hr_eq ▸ Real.sqrt_pos.mpr hrad
    have hr_sq : r ^ 2 = τ ^ 2 - 1 / 4 := hr_eq ▸ Real.sq_sqrt hrad.le
    field_simp [hr_pos.ne']
    nlinarith [hr_sq]
  have hsq : dist (planarBisectorPoint K τ) (planarCircumcenter K τ) ^ 2 =
      planarCircumradius K τ ^ 2 := by linarith
  exact (sq_eq_sq₀ dist_nonneg (planarCircumradius_pos hK hτ).le).mp hsq

/-- Helper expanding `dist q planarPivot0 ^ 2 = q 0 ^ 2 + q 1 ^ 2`. -/
private lemma dist_planarPivot0_sq (q : EuclideanSpace ℝ (Fin 2)) :
    dist q planarPivot0 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [dist_sq_fin2]
  simp only [planarPivot0, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero]

/-- Helper expanding `dist q (planarPivot1 K) ^ 2 = (q 0 - K) ^ 2 + q 1 ^ 2`. -/
private lemma dist_planarPivot1_sq (K : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    dist q (planarPivot1 K) ^ 2 = (q 0 - K) ^ 2 + q 1 ^ 2 := by
  rw [dist_sq_fin2]
  simp only [planarPivot1, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero]

/-- Exact polynomial identity connecting the planar Ptolemaic defect at `q` to the circumcircle
power `dist q (planarCircumcenter K τ) ^ 2 - planarCircumradius K τ ^ 2`. -/
theorem ptolemy_circle_defect_identity {K τ : ℝ} (hτ : 1 / 2 < τ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    4 * τ ^ 4 * dist q planarPivot0 ^ 2 * dist q (planarPivot1 K) ^ 2 -
      (τ ^ 2 * (dist q planarPivot0 ^ 2 + dist q (planarPivot1 K) ^ 2) -
        dist q (planarBisectorPoint K τ) ^ 2) ^ 2 =
      (4 * τ ^ 2 - 1) *
        (dist q (planarCircumcenter K τ) ^ 2 - planarCircumradius K τ ^ 2) ^ 2 := by
  have hrad : 0 < τ ^ 2 - 1 / 4 := by nlinarith
  have hU := circumcircle_power_eq K hτ q
  have hA := dist_planarPivot0_sq q
  have hB := dist_planarPivot1_sq K q
  have hX : dist q (planarBisectorPoint K τ) ^ 2 =
      (q 0 - K / 2) ^ 2 + (q 1 - K * Real.sqrt (τ ^ 2 - 1 / 4)) ^ 2 := by
    rw [dist_sq_fin2]
    simp only [planarBisectorPoint, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  rw [hA, hB, hX, hU]
  generalize hr_eq : Real.sqrt (τ ^ 2 - 1 / 4) = r
  have hr_pos : 0 < r := hr_eq ▸ Real.sqrt_pos.mpr hrad
  have hr_sq : r ^ 2 = τ ^ 2 - 1 / 4 := hr_eq ▸ Real.sq_sqrt hrad.le
  have hτ2 : τ ^ 2 = r ^ 2 + 1 / 4 := by linarith
  have hτ4 : τ ^ 4 = (r ^ 2 + 1 / 4) ^ 2 := by rw [← hτ2]; ring
  field_simp [hr_pos.ne']
  rw [hτ4, hτ2]
  ring

/-- Helper: `q 0 < K / 2` implies `dist q planarPivot0 < dist q (planarPivot1 K)`. -/
private lemma dist_pivot0_lt_pivot1_of_x_lt {K : ℝ} (hK : 0 < K)
    {q : EuclideanSpace ℝ (Fin 2)} (hqx : q 0 < K / 2) :
    dist q planarPivot0 < dist q (planarPivot1 K) := by
  have hsq : dist q planarPivot0 ^ 2 < dist q (planarPivot1 K) ^ 2 := by
    rw [dist_sq_fin2, dist_sq_fin2]
    simp only [planarPivot0, planarPivot1, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero]
    nlinarith
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- **Co-circular equality** (`main.tex` Section 2.1, L283, L312, L321):
if `q` lies on the circumcircle of `p₀, p₁, s` in the upper-left quadrant (`0 < q 1` and
`q 0 < K / 2`), then `dist q s = τ * (dist q p₁ - dist q p₀)`. -/
theorem dist_eq_tau_mul_sub_of_cocircular {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hc : dist q (planarCircumcenter K τ) = planarCircumradius K τ)
    (hqy : 0 < q 1) (hqx : q 0 < K / 2) :
    dist q (planarBisectorPoint K τ) = τ * (dist q (planarPivot1 K) - dist q planarPivot0) := by
  have hrad : 0 < τ ^ 2 - 1 / 4 := by nlinarith
  have hid := ptolemy_circle_defect_identity (K := K) hτ q
  rw [hc, sub_self, zero_pow two_ne_zero, mul_zero] at hid
  have hc_eq := cocircular_coord_eq hτ hc
  set A := dist q planarPivot0
  set B := dist q (planarPivot1 K)
  set X := dist q (planarBisectorPoint K τ)
  have hA : A ^ 2 = q 0 ^ 2 + q 1 ^ 2 := dist_planarPivot0_sq q
  have hB : B ^ 2 = (q 0 - K) ^ 2 + q 1 ^ 2 := dist_planarPivot1_sq K q
  have hX : X ^ 2 = (q 0 - K / 2) ^ 2 + (q 1 - K * Real.sqrt (τ ^ 2 - 1 / 4)) ^ 2 := by
    dsimp only [X]; rw [dist_sq_fin2]
    simp only [planarBisectorPoint, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hAB_pos : 0 < τ ^ 2 * (A ^ 2 + B ^ 2) - X ^ 2 := by
    have hmul : (τ ^ 2 * (A ^ 2 + B ^ 2) - X ^ 2) * Real.sqrt (τ ^ 2 - 1 / 4) =
        2 * τ ^ 4 * K * q 1 := by
      rw [hA, hB, hX]
      generalize hr_eq : Real.sqrt (τ ^ 2 - 1 / 4) = r at hc_eq ⊢
      have hr_sq : r ^ 2 = τ ^ 2 - 1 / 4 := hr_eq ▸ Real.sq_sqrt hrad.le
      have hτ2 : τ ^ 2 = r ^ 2 + 1 / 4 := by linarith
      have hτ4 : τ ^ 4 = (r ^ 2 + 1 / 4) ^ 2 := by rw [← hτ2]; ring
      have hlin : (τ ^ 2 * (q 0 ^ 2 + q 1 ^ 2 + ((q 0 - K) ^ 2 + q 1 ^ 2)) -
          ((q 0 - K / 2) ^ 2 + (q 1 - K * r) ^ 2)) * r =
          (2 * τ ^ 2 - 1) * ((q 0 ^ 2 - K * q 0 + q 1 ^ 2) * r) +
            (τ ^ 2 - 1 / 4) * K ^ 2 * r - K ^ 2 * r ^ 3 + 2 * K * r ^ 2 * q 1 := by ring
      rw [hlin, hc_eq, hτ4, hτ2]; ring
    have hpos : 0 < 2 * τ ^ 4 * K * q 1 := by positivity
    have hr_pos : 0 < Real.sqrt (τ ^ 2 - 1 / 4) := Real.sqrt_pos.mpr hrad
    exact pos_of_mul_pos_left (hmul.symm ▸ hpos) hr_pos.le
  have hsq_eq : (τ ^ 2 * (A ^ 2 + B ^ 2) - X ^ 2) ^ 2 = (2 * τ ^ 2 * A * B) ^ 2 := by linarith
  have hmid : τ ^ 2 * (A ^ 2 + B ^ 2) - X ^ 2 = 2 * τ ^ 2 * A * B :=
    (sq_eq_sq₀ hAB_pos.le (by positivity)).mp hsq_eq
  have hXsq : X ^ 2 = (τ * (B - A)) ^ 2 := by nlinarith
  have hlt : A < B := dist_pivot0_lt_pivot1_of_x_lt hK hqx
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hlt.le))).mp hXsq

/-- **Unique closest point on the hyperbola** (`main.tex` Section 2.1, L321):
for `q` on the upper-left circumcircle arc, every point `q'` on or to the left of the hyperbola
satisfies `dist q s ≤ dist q' s`, with equality if and only if `q' = q`. -/
theorem isUniqueMin_hyperbola_of_cocircular {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hc : dist q (planarCircumcenter K τ) = planarCircumradius K τ)
    (hqy : 0 < q 1) (hqx : q 0 < K / 2)
    (q' : EuclideanSpace ℝ (Fin 2))
    (hhyp : hyperbolaFn K q ≤ hyperbolaFn K q') :
    dist q (planarBisectorPoint K τ) ≤ dist q' (planarBisectorPoint K τ) ∧
      (dist q' (planarBisectorPoint K τ) = dist q (planarBisectorPoint K τ) ↔ q' = q) := by
  have hrad : 0 < τ ^ 2 - 1 / 4 := by nlinarith
  have hτ_pos : 0 < τ := by linarith
  have hq_eq := dist_eq_tau_mul_sub_of_cocircular hK hτ hc hqy hqx
  have hP := isPtolemaic_of_innerProductSpace (EuclideanSpace ℝ (Fin 2))
  have hptol : ∀ z : EuclideanSpace ℝ (Fin 2),
      τ * hyperbolaFn K z ≤ dist z (planarBisectorPoint K τ) := by
    intro z
    have hp := hP.ptolemy_ineq z planarPivot0 (planarPivot1 K) (planarBisectorPoint K τ)
    rw [dist_planarPivot0_planarPivot1 hK.le,
      dist_comm planarPivot0 (planarBisectorPoint K τ),
      dist_comm (planarPivot1 K) (planarBisectorPoint K τ),
      dist_planarBisectorPoint_left hK.le hτ.le,
      dist_planarBisectorPoint_right hK.le hτ.le,
      dist_comm (planarBisectorPoint K τ) z] at hp
    have hKmul : K * (τ * hyperbolaFn K z) ≤ K * dist z (planarBisectorPoint K τ) := by
      dsimp only [hyperbolaFn]
      linarith
    exact le_of_mul_le_mul_left hKmul hK
  have hle : dist q (planarBisectorPoint K τ) ≤ dist q' (planarBisectorPoint K τ) := by
    have h1 := hptol q'
    have h2 : τ * hyperbolaFn K q ≤ τ * hyperbolaFn K q' :=
      mul_le_mul_of_nonneg_left hhyp hτ_pos.le
    have hq_hyp : dist q (planarBisectorPoint K τ) = τ * hyperbolaFn K q := hq_eq
    linarith
  refine ⟨hle, ⟨?_, fun h ↦ by rw [h]⟩⟩
  intro heq
  -- Step 1: `hyperbolaFn K q' = hyperbolaFn K q > 0`, hence `q' 0 < K / 2`.
  have hhyp_eq : hyperbolaFn K q' = hyperbolaFn K q := by
    have h1 := hptol q'
    have hq_hyp : dist q (planarBisectorPoint K τ) = τ * hyperbolaFn K q := hq_eq
    have hle2 : τ * hyperbolaFn K q' ≤ τ * hyperbolaFn K q := by linarith
    exact le_antisymm (le_of_mul_le_mul_left hle2 hτ_pos) hhyp
  have hhyp_pos : 0 < hyperbolaFn K q := by
    dsimp only [hyperbolaFn]
    linarith [dist_pivot0_lt_pivot1_of_x_lt hK hqx]
  have hq'x : q' 0 < K / 2 := by
    have hA_lt_B : dist q' planarPivot0 < dist q' (planarPivot1 K) := by
      dsimp only [hyperbolaFn] at hhyp_eq hhyp_pos; linarith
    have hsq := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hA_lt_B
    rw [dist_sq_fin2, dist_sq_fin2] at hsq
    simp only [planarPivot0, planarPivot1, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero] at hsq
    nlinarith
  -- Step 2: Exact polynomial identity forces `q'` onto the circumcircle.
  have hX' : dist q' (planarBisectorPoint K τ) =
      τ * (dist q' (planarPivot1 K) - dist q' planarPivot0) := by
    have h1 : dist q' (planarPivot1 K) - dist q' planarPivot0 =
        dist q (planarPivot1 K) - dist q planarPivot0 := hhyp_eq
    rw [heq, hq_eq, h1]
  have hid := ptolemy_circle_defect_identity (K := K) hτ q'
  have hlhs0 :
      4 * τ ^ 4 * dist q' planarPivot0 ^ 2 * dist q' (planarPivot1 K) ^ 2 -
        (τ ^ 2 * (dist q' planarPivot0 ^ 2 + dist q' (planarPivot1 K) ^ 2) -
          dist q' (planarBisectorPoint K τ) ^ 2) ^ 2 = 0 := by
    rw [hX']; ring
  have h4τ : 0 < 4 * τ ^ 2 - 1 := by nlinarith
  have hcirc' : dist q' (planarCircumcenter K τ) ^ 2 = planarCircumradius K τ ^ 2 := by
    have hsq0 : (dist q' (planarCircumcenter K τ) ^ 2 - planarCircumradius K τ ^ 2) ^ 2 = 0 := by
      nlinarith only [hid, hlhs0, h4τ]
    linarith only [sq_eq_zero_iff.mp hsq0]
  -- Step 3: Subtract circumcircle and bisector-sphere equations to match `y`-coordinates.
  have hy_sub : ∀ z : EuclideanSpace ℝ (Fin 2),
      dist z (planarCircumcenter K τ) ^ 2 = planarCircumradius K τ ^ 2 →
      dist z (planarBisectorPoint K τ) ^ 2 - planarCircumradius K τ ^ 2 =
        (planarBisectorPoint K τ 1 - planarCircumcenter K τ 1) *
          (planarBisectorPoint K τ 1 + planarCircumcenter K τ 1 - 2 * z 1) := by
    intro z hz
    rw [dist_sq_fin2] at hz ⊢
    have hx_eq : planarBisectorPoint K τ 0 = planarCircumcenter K τ 0 := by
      simp [planarBisectorPoint, planarCircumcenter]
    rw [hx_eq]
    nlinarith only [hz]
  have hdiff_pos : 0 < planarBisectorPoint K τ 1 - planarCircumcenter K τ 1 := by
    have hs1 : planarBisectorPoint K τ 1 = K * Real.sqrt (τ ^ 2 - 1 / 4) := rfl
    have ho1 : planarCircumcenter K τ 1 =
        (τ ^ 2 - 1 / 2) * K / (2 * Real.sqrt (τ ^ 2 - 1 / 4)) := rfl
    rw [hs1, ho1]
    generalize hr_eq : Real.sqrt (τ ^ 2 - 1 / 4) = r
    have hr_pos : 0 < r := hr_eq ▸ Real.sqrt_pos.mpr hrad
    have hr_sq : r ^ 2 = τ ^ 2 - 1 / 4 := hr_eq ▸ Real.sq_sqrt hrad.le
    have hval : K * r - (τ ^ 2 - 1 / 2) * K / (2 * r) = τ ^ 2 * K / (2 * r) := by
      field_simp [hr_pos.ne']
      nlinarith only [hr_sq]
    rw [hval]
    positivity
  have hys : q' 1 = q 1 := by
    have hq_f := hy_sub q (by rw [hc])
    have hq'_f := hy_sub q' hcirc'
    have hsq_eq : dist q' (planarBisectorPoint K τ) ^ 2 = dist q (planarBisectorPoint K τ) ^ 2 :=
      congrArg (· ^ 2) heq
    have hmul :
        (planarBisectorPoint K τ 1 - planarCircumcenter K τ 1) * (2 * (q' 1 - q 1)) = 0 := by
      linarith only [hq_f, hq'_f, hsq_eq]
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact False.elim (hdiff_pos.ne' h0)
    · linarith only [h0]
  -- Step 4: Match `x`-coordinates from the circumcircle and `x < K / 2`.
  have hxs : q' 0 = q 0 := by
    have hc_sq : dist q (planarCircumcenter K τ) ^ 2 = planarCircumradius K τ ^ 2 := by rw [hc]
    have ho0 : (planarCircumcenter K τ : EuclideanSpace ℝ (Fin 2)) 0 = K / 2 := rfl
    rw [dist_sq_fin2, ho0] at hc_sq hcirc'
    rw [hys] at hcirc'
    have hxsq : (K / 2 - q' 0) ^ 2 = (K / 2 - q 0) ^ 2 := by
      have h1 : (q' 0 - K / 2) ^ 2 = (q 0 - K / 2) ^ 2 := by linarith only [hc_sq, hcirc']
      have h2 : (K / 2 - q' 0) ^ 2 = (q' 0 - K / 2) ^ 2 := by ring
      have h3 : (K / 2 - q 0) ^ 2 = (q 0 - K / 2) ^ 2 := by ring
      linarith only [h1, h2, h3]
    have hlin := (sq_eq_sq₀ (by linarith only [hq'x] : 0 ≤ K / 2 - q' 0)
      (by linarith only [hqx] : 0 ≤ K / 2 - q 0)).mp hxsq
    linarith only [hlin]
  ext i
  fin_cases i
  · exact hxs
  · exact hys

/-- Fréchet derivative of `hyperbolaFn K` away from the foci `p₀, p₁`. -/
theorem hasFDerivAt_hyperbolaFn {K : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (h0 : q ≠ planarPivot0) (h1 : q ≠ planarPivot1 K) :
    HasFDerivAt (hyperbolaFn K)
      ((dist q (planarPivot1 K))⁻¹ • innerSL ℝ (q - planarPivot1 K) -
        (dist q planarPivot0)⁻¹ • innerSL ℝ (q - planarPivot0)) q := by
  have hsub0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - planarPivot0)
      (ContinuousLinearMap.id ℝ _) q :=
    (hasFDerivAt_id q).sub_const planarPivot0
  have hsub1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - planarPivot1 K)
      (ContinuousLinearMap.id ℝ _) q :=
    (hasFDerivAt_id q).sub_const (planarPivot1 K)
  have hn0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      (‖q - planarPivot0‖⁻¹ • innerSL ℝ (q - planarPivot0)) (q - planarPivot0) :=
    TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr h0)
  have hn1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      (‖q - planarPivot1 K‖⁻¹ • innerSL ℝ (q - planarPivot1 K)) (q - planarPivot1 K) :=
    TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr h1)
  have hd0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x planarPivot0)
      ((dist q planarPivot0)⁻¹ • innerSL ℝ (q - planarPivot0)) q := by
    simpa only [Function.comp_def, dist_eq_norm, ContinuousLinearMap.comp_id] using hn0.comp q hsub0
  have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x (planarPivot1 K))
      ((dist q (planarPivot1 K))⁻¹ • innerSL ℝ (q - planarPivot1 K)) q := by
    simpa only [Function.comp_def, dist_eq_norm, ContinuousLinearMap.comp_id] using hn1.comp q hsub1
  exact hd1.sub hd0

/-- `hyperbolaTangent K q` lies in the kernel of `fderiv ℝ (hyperbolaFn K) q`, i.e., it is tangent
to the hyperbola at `q` (`main.tex` Section 2.1, L321). -/
theorem fderiv_hyperbolaFn_hyperbolaTangent_eq_zero {K : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (h0 : q ≠ planarPivot0) (h1 : q ≠ planarPivot1 K) :
    fderiv ℝ (hyperbolaFn K) q (hyperbolaTangent K q) = 0 := by
  rw [(hasFDerivAt_hyperbolaFn h0 h1).fderiv]
  have hA : dist q planarPivot0 ≠ 0 := dist_ne_zero.mpr h0
  have hB : dist q (planarPivot1 K) ≠ 0 := dist_ne_zero.mpr h1
  have hA_sq : inner ℝ (q - planarPivot0) (q - planarPivot0) = dist q planarPivot0 ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
  have hB_sq :
      inner ℝ (q - planarPivot1 K) (q - planarPivot1 K) = dist q (planarPivot1 K) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, hyperbolaTangent, inner_add_right, inner_smul_right,
    smul_eq_mul, one_div]
  rw [hA_sq, hB_sq, real_inner_comm (q - planarPivot0) (q - planarPivot1 K)]
  field_simp [hA, hB]
  ring

/-- **Strict negativity of the hyperbola tangent gradient** (`main.tex` L324, L649):
for every `q` in the upper-left quadrant (`0 < q 1` and `q 0 < K / 2`), the tangent vector
`hyperbolaTangent K q` satisfies `T 0 < 0` and `0 < T 1`, hence has strictly negative slope. -/
theorem hyperbolaTangent_neg_slope {K : ℝ} (hK : 0 < K) {q : EuclideanSpace ℝ (Fin 2)}
    (hqy : 0 < q 1) (hqx : q 0 < K / 2) :
    hyperbolaTangent K q 0 < 0 ∧ 0 < hyperbolaTangent K q 1 ∧
      hyperbolaTangent K q 1 / hyperbolaTangent K q 0 < 0 := by
  have hA_pos : 0 < dist q planarPivot0 := by
    have hsq : 0 < dist q planarPivot0 ^ 2 := by
      rw [dist_sq_fin2]
      simp only [planarPivot0, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero]
      positivity
    exact lt_of_le_of_ne dist_nonneg (fun h ↦ by rw [← h] at hsq; norm_num at hsq)
  have hB_pos : 0 < dist q (planarPivot1 K) :=
    lt_trans hA_pos (dist_pivot0_lt_pivot1_of_x_lt hK hqx)
  have hT0 : hyperbolaTangent K q 0 =
      (dist q (planarPivot1 K) * q 0 + dist q planarPivot0 * (q 0 - K)) /
        (dist q planarPivot0 * dist q (planarPivot1 K)) := by
    have h0 : (planarPivot0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h1 : (planarPivot1 K : EuclideanSpace ℝ (Fin 2)) 0 = K := rfl
    simp only [hyperbolaTangent, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      h0, h1, sub_zero]
    field_simp [hA_pos.ne', hB_pos.ne']
  have hT1 : hyperbolaTangent K q 1 =
      (dist q (planarPivot1 K) + dist q planarPivot0) * q 1 /
        (dist q planarPivot0 * dist q (planarPivot1 K)) := by
    have h0 : (planarPivot0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    have h1 : (planarPivot1 K : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    simp only [hyperbolaTangent, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      h0, h1, sub_zero]
    field_simp [hA_pos.ne', hB_pos.ne']
  have hnum0 : dist q (planarPivot1 K) * q 0 + dist q planarPivot0 * (q 0 - K) < 0 := by
    by_cases hx0 : q 0 ≤ 0
    · nlinarith
    · push Not at hx0
      have hKmx : 0 < K - q 0 := by linarith
      have hsq : (dist q (planarPivot1 K) * q 0) ^ 2 < (dist q planarPivot0 * (K - q 0)) ^ 2 := by
        have hA2 := dist_planarPivot0_sq q
        have hB2 := dist_planarPivot1_sq K q
        have hexp : (dist q planarPivot0 * (K - q 0)) ^ 2 - (dist q (planarPivot1 K) * q 0) ^ 2 =
            q 1 ^ 2 * K * (K - 2 * q 0) := by
          rw [mul_pow, mul_pow, hA2, hB2]; ring
        have hpos : 0 < q 1 ^ 2 * K * (K - 2 * q 0) :=
          mul_pos (mul_pos (sq_pos_of_pos hqy) hK) (by linarith)
        linarith
      have hlt := (sq_lt_sq₀ (mul_nonneg hB_pos.le hx0.le) (mul_nonneg hA_pos.le hKmx.le)).mp hsq
      linarith
  have hT0_neg : hyperbolaTangent K q 0 < 0 := by
    rw [hT0]; exact div_neg_of_neg_of_pos hnum0 (mul_pos hA_pos hB_pos)
  have hT1_pos : 0 < hyperbolaTangent K q 1 := by
    rw [hT1]; exact div_pos (mul_pos (by linarith) hqy) (mul_pos hA_pos hB_pos)
  exact ⟨hT0_neg, hT1_pos, div_neg_of_pos_of_neg hT1_pos hT0_neg⟩

/-- Helper: any point `q` on the circumcircle with `0 < q 1` and `q 0 < K / 2` lies strictly
above the chord `p₀s`, i.e., `K * √(τ² - 1 / 4) * q 0 < (K / 2) * q 1`. -/
private lemma cocircular_above_chord {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hc : dist q (planarCircumcenter K τ) = planarCircumradius K τ)
    (hqy : 0 < q 1) (hqx : q 0 < K / 2) :
    K * Real.sqrt (τ ^ 2 - 1 / 4) * q 0 < (K / 2) * q 1 := by
  have hrad : 0 < τ ^ 2 - 1 / 4 := by nlinarith
  have hc_eq := cocircular_coord_eq hτ hc
  generalize hr_eq : Real.sqrt (τ ^ 2 - 1 / 4) = r at hc_eq ⊢
  have hr_pos : 0 < r := hr_eq ▸ Real.sqrt_pos.mpr hrad
  have hr_sq : r ^ 2 = τ ^ 2 - 1 / 4 := hr_eq ▸ Real.sq_sqrt hrad.le
  set ys := K * r
  have hys_pos : 0 < ys := mul_pos hK hr_pos
  by_cases hx0 : q 0 ≤ 0
  · nlinarith
  · push Not at hx0
    by_contra hle
    push Not at hle
    have hcirc : q 0 ^ 2 - K * q 0 + q 1 ^ 2 = (τ ^ 2 - 1 / 2) * K / r * q 1 := by
      field_simp [hr_pos.ne']; linarith
    set t := q 0 / (K / 2)
    have ht0 : 0 < t := div_pos hx0 (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr hqx
    have hq0_eq : q 0 = t * (K / 2) := (div_mul_cancel₀ (q 0) (by linarith : K / 2 ≠ 0)).symm
    have hq1_le : q 1 ≤ t * ys := by rw [hq0_eq] at hle; nlinarith
    have hq1_val : q 1 ^ 2 - (τ ^ 2 - 1 / 2) * K / r * q 1 = t * (2 - t) * (K ^ 2 / 4) := by
      have h1 : q 1 ^ 2 - (τ ^ 2 - 1 / 2) * K / r * q 1 = K * q 0 - q 0 ^ 2 := by linarith
      rw [h1, hq0_eq]; ring
    have hconv : q 1 ^ 2 - (τ ^ 2 - 1 / 2) * K / r * q 1 ≤
        (q 1 / (t * ys)) * ((t * ys) ^ 2 - (τ ^ 2 - 1 / 2) * K / r * (t * ys)) := by
      have htys : 0 < t * ys := mul_pos ht0 hys_pos
      have hfac : (q 1 / (t * ys)) * ((t * ys) ^ 2 - (τ ^ 2 - 1 / 2) * K / r * (t * ys)) -
          (q 1 ^ 2 - (τ ^ 2 - 1 / 2) * K / r * q 1) = q 1 * (t * ys - q 1) := by
        field_simp [htys.ne']; ring
      nlinarith [mul_nonneg hqy.le (sub_nonneg.mpr hq1_le)]
    have htop : (t * ys) ^ 2 - (τ ^ 2 - 1 / 2) * K / r * (t * ys) =
        t * (K ^ 2 / 4) - t * (1 - t) * ys ^ 2 := by
      dsimp only [ys]
      field_simp [hr_pos.ne']
      have hτ2 : τ ^ 2 = r ^ 2 + 1 / 4 := by linarith
      rw [hτ2]; ring
    have htop_lt : (t * ys) ^ 2 - (τ ^ 2 - 1 / 2) * K / r * (t * ys) <
        t * (2 - t) * (K ^ 2 / 4) := by
      rw [htop]
      have hpos : 0 < t * (1 - t) * (ys ^ 2 + K ^ 2 / 4) :=
        mul_pos (mul_pos ht0 (by linarith)) (by positivity)
      nlinarith
    have hfrac_le : q 1 / (t * ys) ≤ 1 := (div_le_one (mul_pos ht0 hys_pos)).mpr hq1_le
    have hfrac_pos : 0 < q 1 / (t * ys) := div_pos hqy (mul_pos ht0 hys_pos)
    by_cases htop_sign : 0 ≤ (t * ys) ^ 2 - (τ ^ 2 - 1 / 2) * K / r * (t * ys)
    · have h1 : (q 1 / (t * ys)) * ((t * ys) ^ 2 - (τ ^ 2 - 1 / 2) * K / r * (t * ys)) ≤
          (t * ys) ^ 2 - (τ ^ 2 - 1 / 2) * K / r * (t * ys) := by nlinarith
      linarith
    · have h1 : (q 1 / (t * ys)) * ((t * ys) ^ 2 - (τ ^ 2 - 1 / 2) * K / r * (t * ys)) < 0 :=
        mul_neg_of_pos_of_neg hfrac_pos (lt_of_not_ge htop_sign)
      have h2 : 0 < t * (2 - t) * (K ^ 2 / 4) :=
        mul_pos (mul_pos ht0 (by linarith)) (by positivity)
      linarith

/-- **Perpendicularity of `s - q` to the hyperbola tangent at `q`** (`main.tex` L321, L649):
for `q` on the upper-left circumcircle arc, `inner ℝ (s - q) (hyperbolaTangent K q) = 0`. -/
theorem inner_bisector_sub_hyperbolaTangent_eq_zero {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hc : dist q (planarCircumcenter K τ) = planarCircumradius K τ)
    (hqy : 0 < q 1) (hqx : q 0 < K / 2) :
    inner ℝ (planarBisectorPoint K τ - q) (hyperbolaTangent K q) = 0 := by
  have hrad : 0 < τ ^ 2 - 1 / 4 := by nlinarith
  have hc_eq := cocircular_coord_eq hτ hc
  have habove := cocircular_above_chord hK hτ hc hqy hqx
  have hA_pos : 0 < dist q planarPivot0 := by
    have hsq : 0 < dist q planarPivot0 ^ 2 := by
      rw [dist_sq_fin2]
      simp only [planarPivot0, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero]
      positivity
    exact lt_of_le_of_ne dist_nonneg (fun h ↦ by rw [← h] at hsq; norm_num at hsq)
  have hB_pos : 0 < dist q (planarPivot1 K) :=
    lt_trans hA_pos (dist_pivot0_lt_pivot1_of_x_lt hK hqx)
  set r := Real.sqrt (τ ^ 2 - 1 / 4)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad
  have hr_sq : r ^ 2 = τ ^ 2 - 1 / 4 := Real.sq_sqrt hrad.le
  set ys := K * r
  have hys_pos : 0 < ys := mul_pos hK hr_pos
  have hcirc_ys : ys * (q 0 ^ 2 + q 1 ^ 2 - K * q 0) = (ys ^ 2 - K ^ 2 / 4) * q 1 := by
    have h1 : ys * (q 0 ^ 2 + q 1 ^ 2 - K * q 0) = K * ((q 0 ^ 2 - K * q 0 + q 1 ^ 2) * r) := by
      dsimp only [ys]; ring
    rw [h1, hc_eq]
    have h2 : ys ^ 2 - K ^ 2 / 4 = K ^ 2 * (τ ^ 2 - 1 / 2) := by
      dsimp only [ys]; rw [mul_pow, hr_sq]; ring
    rw [h2]; ring
  set α := (K / 2) * q 1 - ys * q 0
  set β := ys * (K - q 0) - (K / 2) * q 1
  have hα_pos : 0 < α := by dsimp only [α, ys, r]; linarith
  have hq1_le_ys : q 1 ≤ ys := by
    have h := congrArg (· ^ 2) hc
    rw [dist_sq_fin2] at h
    simp only [planarCircumcenter, planarCircumradius, WithLp.ofLp_toLp, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hsq : (q 1 - (τ ^ 2 - 1 / 2) * K / (2 * r)) ^ 2 ≤ (τ ^ 2 * K / (2 * r)) ^ 2 := by
      nlinarith [sq_nonneg (q 0 - K / 2)]
    have hRpos : 0 < τ ^ 2 * K / (2 * r) := by positivity
    have hle : q 1 - (τ ^ 2 - 1 / 2) * K / (2 * r) ≤ τ ^ 2 * K / (2 * r) := by
      nlinarith [hsq, hRpos]
    have hsum : (τ ^ 2 - 1 / 2) * K / (2 * r) + τ ^ 2 * K / (2 * r) = ys := by
      dsimp only [ys]; field_simp [hr_pos.ne']; nlinarith [hr_sq]
    linarith
  have hβ_pos : 0 < β := by dsimp only [β]; nlinarith
  have hI0 : inner ℝ (planarBisectorPoint K τ - q) (q - planarPivot0) = K / (2 * ys) * α := by
    have hp0_0 : (planarPivot0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have hp0_1 : (planarPivot0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    have hs_0 : (planarBisectorPoint K τ : EuclideanSpace ℝ (Fin 2)) 0 = K / 2 := rfl
    have hs_1 : (planarBisectorPoint K τ : EuclideanSpace ℝ (Fin 2)) 1 = ys := rfl
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, hp0_0, hp0_1, hs_0, hs_1, sub_zero, RCLike.inner_apply, conj_trivial]
    have hmul : (q 0 * (K / 2 - q 0) + q 1 * (ys - q 1)) * (2 * ys) = K * α := by
      dsimp only [α]
      have hlin : (q 0 * (K / 2 - q 0) + q 1 * (ys - q 1)) * (2 * ys) =
          K * ((K / 2) * q 1 - ys * q 0) - 2 * (ys * (q 0 ^ 2 + q 1 ^ 2 - K * q 0) -
            (ys ^ 2 - K ^ 2 / 4) * q 1) := by ring
      linarith [hlin, hcirc_ys]
    field_simp [hys_pos.ne']
    linarith
  have hI1 : inner ℝ (planarBisectorPoint K τ - q) (q - planarPivot1 K) = -(K / (2 * ys) * β) := by
    have hp1_0 : (planarPivot1 K : EuclideanSpace ℝ (Fin 2)) 0 = K := rfl
    have hp1_1 : (planarPivot1 K : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    have hs_0 : (planarBisectorPoint K τ : EuclideanSpace ℝ (Fin 2)) 0 = K / 2 := rfl
    have hs_1 : (planarBisectorPoint K τ : EuclideanSpace ℝ (Fin 2)) 1 = ys := rfl
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, hp1_0, hp1_1, hs_0, hs_1, sub_zero, RCLike.inner_apply, conj_trivial]
    have hmul : ((q 0 - K) * (K / 2 - q 0) + q 1 * (ys - q 1)) * (2 * ys) = -(K * β) := by
      dsimp only [β]
      have hlin : ((q 0 - K) * (K / 2 - q 0) + q 1 * (ys - q 1)) * (2 * ys) =
          -(K * (ys * (K - q 0) - (K / 2) * q 1)) -
            2 * (ys * (q 0 ^ 2 + q 1 ^ 2 - K * q 0) - (ys ^ 2 - K ^ 2 / 4) * q 1) := by ring
      linarith [hlin, hcirc_ys]
    field_simp [hys_pos.ne']
    linarith
  have hαB_eq_βA : α * dist q (planarPivot1 K) = β * dist q planarPivot0 := by
    have hA2 := dist_planarPivot0_sq q
    have hB2 := dist_planarPivot1_sq K q
    have hsq : (α * dist q (planarPivot1 K)) ^ 2 = (β * dist q planarPivot0) ^ 2 := by
      rw [mul_pow, mul_pow, hA2, hB2]
      dsimp only [α, β]
      have hid : ((K / 2) * q 1 - ys * q 0) ^ 2 * ((q 0 - K) ^ 2 + q 1 ^ 2) -
          (ys * (K - q 0) - (K / 2) * q 1) ^ 2 * (q 0 ^ 2 + q 1 ^ 2) =
          K * (K / 2 - q 0) * (2 * q 1) *
            (ys * (q 0 ^ 2 + q 1 ^ 2 - K * q 0) - (ys ^ 2 - K ^ 2 / 4) * q 1) := by ring
      rw [hcirc_ys, sub_self, mul_zero] at hid
      linarith
    exact (sq_eq_sq₀ (mul_nonneg hα_pos.le hB_pos.le) (mul_nonneg hβ_pos.le hA_pos.le)).mp hsq
  simp only [hyperbolaTangent, inner_add_right, inner_smul_right, hI0, hI1]
  field_simp [hA_pos.ne', hB_pos.ne', hys_pos.ne']
  rw [hαB_eq_βA]
  ring

/-- **Appendix A radius comparison** (`main.tex` Appendix A, L647(a)):
the radius `dist q s` of circle `C` is strictly smaller than the radius `dist p₀ s` of `C'`. -/
theorem appendixA_radius_lt {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hc : dist q (planarCircumcenter K τ) = planarCircumradius K τ)
    (hqy : 0 < q 1) (hqx : q 0 < K / 2) :
    dist q (planarBisectorPoint K τ) < dist planarPivot0 (planarBisectorPoint K τ) := by
  rw [dist_eq_tau_mul_sub_of_cocircular hK hτ hc hqy hqx,
    dist_comm planarPivot0 (planarBisectorPoint K τ),
    dist_planarBisectorPoint_left hK.le hτ.le]
  have hsub_lt : dist q (planarPivot1 K) - dist q planarPivot0 < K := by
    have hA2 := dist_planarPivot0_sq q
    have hB2 := dist_planarPivot1_sq K q
    have hsq : dist q (planarPivot1 K) ^ 2 < (dist q planarPivot0 + K) ^ 2 := by
      have hK_lt : -q 0 < dist q planarPivot0 := by
        have h1 : (-q 0) ^ 2 < dist q planarPivot0 ^ 2 := by
          rw [hA2]; nlinarith [sq_pos_of_pos hqy]
        by_cases hneg : 0 ≤ -q 0
        · exact (sq_lt_sq₀ hneg dist_nonneg).mp h1
        · linarith [dist_nonneg (x := q) (y := planarPivot0)]
      nlinarith
    have hlt := (sq_lt_sq₀ dist_nonneg (by positivity)).mp hsq
    linarith
  exact mul_lt_mul_of_pos_left hsub_lt (by linarith)

/-- **Appendix A chord-slope comparison** (`main.tex` Appendix A, L647(b)):
the line `p₀s` has a strictly steeper gradient than the line `qs`. -/
theorem appendixA_slope_lt {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hc : dist q (planarCircumcenter K τ) = planarCircumradius K τ)
    (hqy : 0 < q 1) (hqx : q 0 < K / 2) :
    (planarBisectorPoint K τ 1 - q 1) / (planarBisectorPoint K τ 0 - q 0) <
      planarBisectorPoint K τ 1 / planarBisectorPoint K τ 0 := by
  have habove := cocircular_above_chord hK hτ hc hqy hqx
  simp only [planarBisectorPoint, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [div_lt_div_iff₀ (by linarith : 0 < K / 2 - q 0) (by linarith : 0 < K / 2)]
  nlinarith

/-- **Appendix A ball–region separation** (`main.tex` Appendix A, L622–657):
for every `q'` on or to the left of the hyperbola through `q`, and every `s'` in the static
region `{s' | dist s' p₀ ≥ dist s' p₁ ∧ dist s' p₀ ≥ τ * K}`, we have `dist q s ≤ dist q' s'`,
and strictly `dist q s < dist q' s'` whenever `q'` lies strictly to the left of the hyperbola. -/
theorem appendixA_ball_disjoint_static_region {K τ : ℝ} (hK : 0 < K) (hτ : 1 / 2 < τ)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hc : dist q (planarCircumcenter K τ) = planarCircumradius K τ)
    (hqy : 0 < q 1) (hqx : q 0 < K / 2)
    {q' s' : EuclideanSpace ℝ (Fin 2)}
    (hs1 : dist s' (planarPivot1 K) ≤ dist s' planarPivot0)
    (hs2 : τ * K ≤ dist s' planarPivot0) :
    (hyperbolaFn K q ≤ hyperbolaFn K q' → dist q (planarBisectorPoint K τ) ≤ dist q' s') ∧
      (hyperbolaFn K q < hyperbolaFn K q' → dist q (planarBisectorPoint K τ) < dist q' s') := by
  have hq_eq := dist_eq_tau_mul_sub_of_cocircular hK hτ hc hqy hqx
  have hhyp_pos : 0 < hyperbolaFn K q := by
    dsimp only [hyperbolaFn]
    linarith [dist_pivot0_lt_pivot1_of_x_lt hK hqx]
  have hP := isPtolemaic_of_innerProductSpace (EuclideanSpace ℝ (Fin 2))
  have hptol := hP.ptolemy_ineq q' planarPivot0 (planarPivot1 K) s'
  rw [dist_planarPivot0_planarPivot1 hK.le, dist_comm s' q',
    dist_comm planarPivot0 s', dist_comm (planarPivot1 K) s'] at hptol
  have hcore : dist s' planarPivot0 * hyperbolaFn K q' ≤ K * dist q' s' := by
    dsimp only [hyperbolaFn]
    have hAD : dist q' planarPivot0 * dist s' (planarPivot1 K) ≤
        dist q' planarPivot0 * dist s' planarPivot0 :=
      mul_le_mul_of_nonneg_left hs1 dist_nonneg
    linarith
  constructor
  · intro hle
    have hnonneg : 0 ≤ hyperbolaFn K q' := le_trans hhyp_pos.le hle
    have h1 : τ * K * hyperbolaFn K q ≤ dist s' planarPivot0 * hyperbolaFn K q' := by
      have ha : τ * K * hyperbolaFn K q ≤ τ * K * hyperbolaFn K q' :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have hb : τ * K * hyperbolaFn K q' ≤ dist s' planarPivot0 * hyperbolaFn K q' :=
        mul_le_mul_of_nonneg_right hs2 hnonneg
      exact le_trans ha hb
    have hKmul : K * dist q (planarBisectorPoint K τ) ≤ K * dist q' s' := by
      have hq_hyp : dist q (planarBisectorPoint K τ) = τ * hyperbolaFn K q := hq_eq
      rw [hq_hyp]; linarith
    exact le_of_mul_le_mul_left hKmul hK
  · intro hlt
    have hpos' : 0 < hyperbolaFn K q' := lt_trans hhyp_pos hlt
    have h1 : τ * K * hyperbolaFn K q < dist s' planarPivot0 * hyperbolaFn K q' := by
      have ha : τ * K * hyperbolaFn K q < τ * K * hyperbolaFn K q' :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      have hb : τ * K * hyperbolaFn K q' ≤ dist s' planarPivot0 * hyperbolaFn K q' :=
        mul_le_mul_of_nonneg_right hs2 hpos'.le
      exact lt_of_lt_of_le ha hb
    have hKmul : K * dist q (planarBisectorPoint K τ) < K * dist q' s' := by
      have hq_hyp : dist q (planarBisectorPoint K τ) = τ * hyperbolaFn K q := hq_eq
      rw [hq_hyp]; linarith
    exact lt_of_mul_lt_mul_left hKmul hK.le

/-- Concrete rational joint-hypothesis non-vacuity witness for the planar circle–hyperbola
configuration at `K = 10` and `τ = 13 / 10 = 1.3` (matching the parameter `τ = 1.3` of
Figure 4 in `main.tex` L506): `q = (0, 119 / 12)` lies on the upper-left circumcircle arc, with
`dist q s = 65 / 12 = τ * (dist q p₁ - dist q p₀)`. -/
theorem exists_cocircular_witness :
    ∃ (K τ : ℝ) (q : EuclideanSpace ℝ (Fin 2)),
      0 < K ∧ 1 / 2 < τ ∧
      dist q (planarCircumcenter K τ) = planarCircumradius K τ ∧
      0 < q 1 ∧ q 0 < K / 2 ∧
      dist q (planarBisectorPoint K τ) = 65 / 12 := by
  refine ⟨10, 13 / 10, WithLp.toLp 2 ![0, 119 / 12], by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · have hrt : Real.sqrt ((13 / 10 : ℝ) ^ 2 - 1 / 4) = 12 / 10 := by
      rw [show (13 / 10 : ℝ) ^ 2 - 1 / 4 = (12 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq : dist (WithLp.toLp 2 ![0, 119 / 12] : EuclideanSpace ℝ (Fin 2))
        (planarCircumcenter 10 (13 / 10)) ^ 2 = planarCircumradius 10 (13 / 10) ^ 2 := by
      rw [dist_sq_fin2]
      simp only [planarCircumcenter, planarCircumradius, WithLp.ofLp_toLp, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, hrt]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg (planarCircumradius_pos (by norm_num) (by norm_num)).le).mp hsq
  · norm_num
  · norm_num
  · have hrt : Real.sqrt ((13 / 10 : ℝ) ^ 2 - 1 / 4) = 12 / 10 := by
      rw [show (13 / 10 : ℝ) ^ 2 - 1 / 4 = (12 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq : dist (WithLp.toLp 2 ![0, 119 / 12] : EuclideanSpace ℝ (Fin 2))
        (planarBisectorPoint 10 (13 / 10)) ^ 2 = (65 / 12 : ℝ) ^ 2 := by
      rw [dist_sq_fin2]
      simp only [planarBisectorPoint, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, hrt]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq

end PlanarGeometry

end Papers.arxiv_2208_09324
