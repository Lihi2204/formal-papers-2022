module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Dubrovskiy, "Quasi-triangle
   inequality for absolute correlation distance", arXiv:2202.04778 (v1),
   https://arxiv.org/abs/2202.04778. Original paper copyright (c) 2022 Stanislav Dubrovskiy,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.GenericChaining.Defs
public import Papers.arxiv_2202_04778.Defs
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Papers.arxiv_2202_04778.AngleInequality

/-!
# Quasi-Triangle Inequality and Sharpness for Absolute Correlation Distance (`arXiv:2202.04778v1`)

This module proves the main theorem of Stanislav Dubrovskiy, *"Quasi-triangle inequality for
absolute correlation distance"* (`arXiv:2202.04778v1`, `main.tex`),
lifting the scalar trigonometric inequality `CorrelationDistance.corrF_le_corrG` from
`Papers.arxiv_2202_04778.AngleInequality` to real inner product spaces and finite sample vectors:

1. **General real inner product spaces (`InnerProductGeometry`)**:
   Spherical-triangle angle bounds `abs_angle_sub_le_angle` and
   `angle_add_angle_add_angle_le_two_pi`, the $K$-relaxed triangle inequality
   `absCosDist_quasi_triangle` for `K ≥ 2` without any finite-dimensionality hypothesis,
   `IsPseudoQuasiMetric` and projective `IsQuasiMetric` instances
   (`isPseudoQuasiMetric_absCosDist`, `absCosDistProj_quasi_triangle`,
   `isQuasiMetric_absCosDistProj`), the $(\pi / 2, \pi / 4, \pi / 4)$ motivating counterexample to
   `K = 1` (`exists_unit_vectors_absCosDist_triangle_example`), failure for every `K < 2`
   (`exists_unit_vectors_absCosDist_quasi_triangle_fail`), and existence of nonzero orthogonal
   pairs whenever `2 ≤ Module.finrank ℝ E` (`exists_orthogonal_nonzero_of_two_le_finrank`).
2. **Empirical absolute correlation distance (`ProbabilityTheory`)**:
   The forward quasi-triangle inequality `absCorrDist_quasi_triangle_fintype` and
   `absCorrDist_quasi_triangle` for `K ≥ 2` (holding unconditionally across all vectors under the
   totalized convention returning `1` for constant sample vectors, as well as on nonconstant sample
   vectors), the `IsPseudoQuasiMetric` instance `isPseudoQuasiMetric_absCorrDist` on nonconstant
   sample vectors, zero-mean orthogonal pairs in `ℝ^n` for `n ≥ 3`
   (`exists_zeroMeanSubspace_orthogonal_nonzero`), the $(\pi / 2, \pi / 4, \pi / 4)$ example
   (`exists_absCorrDist_triangle_example`), sharpness and `IsLeast` optimality of `K = 2` for every
   `n ≥ 3` both on all vectors and restricted to nonconstant vectors
   (`exists_absCorrDist_quasi_triangle_fail`, `exists_absCorrDist_quasi_triangle_fail_bare`,
   `exists_dim_absCorrDist_quasi_triangle_fail`, `forall_absCorrDist_quasi_triangle_iff`,
   `forall_nonconst_absCorrDist_quasi_triangle_iff`, `isLeast_absCorrDist_quasi_triangle_const`,
   `isLeast_nonconst_absCorrDist_quasi_triangle_const`), and the low-dimensional boundary analysis
   for `n ≤ 2` (`exists_nonconst_zeroMeanSubspace_unit_fin_two`, `absCorrDist_eq_zero_fin_two`,
   `absCorrDist_quasi_triangle_fin_two_of_nonconst`,
   `not_exists_nonconst_absCorrDist_quasi_triangle_fail_fin_two`,
   `absCorrDist_quasi_triangle_fin_two`, `absCorrDist_quasi_triangle_of_le_one`,
   `not_exists_absCorrDist_quasi_triangle_fail_of_le_two`).

## Main declarations

* `InnerProductGeometry.abs_angle_sub_le_angle`,
  `InnerProductGeometry.angle_add_angle_add_angle_le_two_pi`,
  `InnerProductGeometry.absCosDist_quasi_triangle`,
  `InnerProductGeometry.isPseudoQuasiMetric_absCosDist`,
  `InnerProductGeometry.absCosDistProj_quasi_triangle`,
  `InnerProductGeometry.isQuasiMetric_absCosDistProj`,
  `InnerProductGeometry.exists_unit_vectors_absCosDist_triangle_example`,
  `InnerProductGeometry.exists_unit_vectors_absCosDist_quasi_triangle_fail`,
  `InnerProductGeometry.exists_orthogonal_nonzero_of_two_le_finrank`.
* `ProbabilityTheory.absCorrDist_quasi_triangle_fintype`,
  `ProbabilityTheory.absCorrDist_quasi_triangle`,
  `ProbabilityTheory.isPseudoQuasiMetric_absCorrDist`,
  `ProbabilityTheory.exists_zeroMeanSubspace_orthogonal_nonzero`,
  `ProbabilityTheory.exists_absCorrDist_triangle_example`,
  `ProbabilityTheory.exists_absCorrDist_quasi_triangle_fail`,
  `ProbabilityTheory.exists_absCorrDist_quasi_triangle_fail_bare`,
  `ProbabilityTheory.exists_dim_absCorrDist_quasi_triangle_fail`,
  `ProbabilityTheory.forall_absCorrDist_quasi_triangle_iff`,
  `ProbabilityTheory.forall_nonconst_absCorrDist_quasi_triangle_iff`,
  `ProbabilityTheory.isLeast_absCorrDist_quasi_triangle_const`,
  `ProbabilityTheory.isLeast_nonconst_absCorrDist_quasi_triangle_const`.
* `ProbabilityTheory.exists_nonconst_zeroMeanSubspace_unit_fin_two`,
  `ProbabilityTheory.absCorrDist_eq_zero_fin_two`,
  `ProbabilityTheory.absCorrDist_quasi_triangle_fin_two_of_nonconst`,
  `ProbabilityTheory.not_exists_nonconst_absCorrDist_quasi_triangle_fail_fin_two`,
  `ProbabilityTheory.absCorrDist_quasi_triangle_fin_two`,
  `ProbabilityTheory.not_exists_absCorrDist_quasi_triangle_fail_fin_two_three_halves`,
  `ProbabilityTheory.absCorrDist_quasi_triangle_of_le_one`,
  `ProbabilityTheory.not_exists_absCorrDist_quasi_triangle_fail_of_le_two`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2202.04778v1`):

* Lines 47–59 (`exmpl`, `qT`):
  `InnerProductGeometry.exists_unit_vectors_absCosDist_triangle_example`,
  `ProbabilityTheory.exists_absCorrDist_triangle_example`.
* Theorem `qTLemma` / `qTL` (lines 61–71, 73–84):
  `InnerProductGeometry.absCosDist_quasi_triangle`, `ProbabilityTheory.absCorrDist_quasi_triangle`,
  `ProbabilityTheory.absCorrDist_quasi_triangle_fintype`,
  `ProbabilityTheory.isPseudoQuasiMetric_absCorrDist`.
* Sharpness for `K < 2` (lines 70, 170–171):
  `InnerProductGeometry.exists_unit_vectors_absCosDist_quasi_triangle_fail`,
  `ProbabilityTheory.exists_absCorrDist_quasi_triangle_fail`,
  `ProbabilityTheory.exists_absCorrDist_quasi_triangle_fail_bare`,
  `ProbabilityTheory.exists_dim_absCorrDist_quasi_triangle_fail`,
  `ProbabilityTheory.forall_absCorrDist_quasi_triangle_iff`,
  `ProbabilityTheory.forall_nonconst_absCorrDist_quasi_triangle_iff`,
  `ProbabilityTheory.isLeast_absCorrDist_quasi_triangle_const`,
  `ProbabilityTheory.isLeast_nonconst_absCorrDist_quasi_triangle_const`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_04778

namespace InnerProductGeometry

open _root_.InnerProductGeometry
open scoped Real RealInnerProductSpace LinearAlgebra.Projectivization

section GeneralInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reverse triangle inequality for unoriented angles between vectors in a real inner product
space: `|angle u v - angle v w| ≤ angle u w`. -/
theorem abs_angle_sub_le_angle (u v w : E) :
    |angle u v - angle v w| ≤ angle u w := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 := angle_le_angle_add_angle u w v
    rw [angle_comm w v] at h1
    linarith
  · have h2 := angle_le_angle_add_angle v u w
    rw [angle_comm v u] at h2
    linarith

/-- Sum of the three pairwise unoriented angles among three vectors in a real inner product space
is at most `2 * π`. -/
theorem angle_add_angle_add_angle_le_two_pi (u v w : E) :
    angle u v + angle v w + angle u w ≤ 2 * π := by
  have h := angle_le_angle_add_angle u (-v) w
  rw [angle_neg_right, angle_neg_left] at h
  linarith

/-- Quasi-triangle inequality for `InnerProductGeometry.absCosDist` with constant `K ≥ 2` in an
arbitrary real inner product space. -/
theorem absCosDist_quasi_triangle {K : ℝ} (hK : 2 ≤ K) (u v w : E) :
    absCosDist u w ≤ K * (absCosDist u v + absCosDist v w) := by
  rw [absCosDist_eq_one_sub_abs_cos_angle, absCosDist_eq_one_sub_abs_cos_angle,
    absCosDist_eq_one_sub_abs_cos_angle, ← CorrelationDistance.corrF_apply,
    ← CorrelationDistance.corrG_apply]
  exact CorrelationDistance.corrF_le_corrG
    (angle_nonneg u v) (angle_le_pi u v)
    (angle_nonneg v w) (angle_le_pi v w)
    (angle_nonneg u w) (angle_le_pi u w)
    (abs_angle_sub_le_angle u v w)
    (angle_le_angle_add_angle u v w)
    (angle_add_angle_add_angle_le_two_pi u v w)
    hK

/-- `InnerProductGeometry.absCosDist` induces a `ProbabilityTheory.IsPseudoQuasiMetric` of
constant `K` on nonzero vectors for every `K ≥ 2`. -/
theorem isPseudoQuasiMetric_absCosDist {K : ℝ} (hK : 2 ≤ K) :
    _root_.ProbabilityTheory.IsPseudoQuasiMetric
      (fun u v : {x : E // x ≠ 0} ↦ absCosDist u.1 v.1) K where
  one_le := by linarith
  nonneg u v := absCosDist_nonneg u.1 v.1
  self u := absCosDist_self u.2
  symm u v := absCosDist_comm u.1 v.1
  triangle u v w := absCosDist_quasi_triangle hK u.1 v.1 w.1

/-- Projective quasi-triangle inequality for `InnerProductGeometry.absCosDistProj` on `ℙ ℝ E`
for every `K ≥ 2`. -/
theorem absCosDistProj_quasi_triangle {K : ℝ} (hK : 2 ≤ K) (p q r : ℙ ℝ E) :
    absCosDistProj p r ≤ K * (absCosDistProj p q + absCosDistProj q r) := by
  induction p with | h u hu =>
  induction q with | h v hv =>
  induction r with | h w hw =>
  simp only [absCosDistProj_mk]
  exact absCosDist_quasi_triangle hK u v w

/-- `InnerProductGeometry.absCosDistProj` is a point-separating
`MeasureTheory.QuasiMetric.IsQuasiMetric` of constant `K` on `ℙ ℝ E` for every `K ≥ 2`. -/
theorem isQuasiMetric_absCosDistProj {K : ℝ} (hK : 2 ≤ K) :
    MeasureTheory.QuasiMetric.IsQuasiMetric (absCosDistProj : ℙ ℝ E → ℙ ℝ E → ℝ) K :=
  MeasureTheory.QuasiMetric.isQuasiMetric_iff.mpr
    ⟨by linarith, absCosDistProj_nonneg, absCosDistProj_eq_zero_iff,
      absCosDistProj_comm, absCosDistProj_quasi_triangle hK⟩

private lemma norm_cos_smul_add_sin_smul {u₁ u₂ : E}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (horth : ⟪u₁, u₂⟫ = 0) (θ : ℝ) :
    ‖Real.cos θ • u₁ + Real.sin θ • u₂‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_add_pow_two_real, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu₁, hu₂, mul_one, mul_one,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]
  linarith [Real.cos_sq_add_sin_sq θ]

private lemma inner_cos_smul_add_sin_smul {u₁ u₂ : E}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (horth : ⟪u₁, u₂⟫ = 0) (θ₁ θ₂ : ℝ) :
    ⟪Real.cos θ₁ • u₁ + Real.sin θ₁ • u₂, Real.cos θ₂ • u₁ + Real.sin θ₂ • u₂⟫ =
      Real.cos (θ₁ - θ₂) := by
  have horth' : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm, horth]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hu₁, inner_self_eq_one_of_norm_eq_one hu₂,
    horth, horth', Real.cos_sub]
  ring

private lemma angle_cos_smul_add_sin_smul {u₁ u₂ : E}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (horth : ⟪u₁, u₂⟫ = 0)
    {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₂ - θ₁) (hπ : θ₂ - θ₁ ≤ π) :
    angle (Real.cos θ₁ • u₁ + Real.sin θ₁ • u₂) (Real.cos θ₂ • u₁ + Real.sin θ₂ • u₂) =
      θ₂ - θ₁ := by
  have h1 := norm_cos_smul_add_sin_smul hu₁ hu₂ horth θ₁
  have h2 := norm_cos_smul_add_sin_smul hu₁ hu₂ horth θ₂
  refine Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨h0, hπ⟩ ?_
  rw [cos_angle, h1, h2, mul_one, div_one,
    inner_cos_smul_add_sin_smul hu₁ hu₂ horth, ← Real.cos_neg (θ₁ - θ₂), neg_sub]

private lemma orthonormal_pair_of_orthogonal_nonzero {e₁ e₂ : E}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (horth : ⟪e₁, e₂⟫ = 0) :
    ‖‖e₁‖⁻¹ • e₁‖ = 1 ∧ ‖‖e₂‖⁻¹ • e₂‖ = 1 ∧ ⟪‖e₁‖⁻¹ • e₁, ‖e₂‖⁻¹ • e₂⟫ = 0 := by
  refine ⟨norm_smul_inv_norm he₁, norm_smul_inv_norm he₂, ?_⟩
  simp only [real_inner_smul_left, real_inner_smul_right, horth, mul_zero]

/-- Given two nonzero orthogonal vectors `e₁, e₂ : E`, constructs unit vectors forming pairwise
angles `π / 4`, `π / 4`, and `π / 2` that violate the unrelaxed triangle inequality for
`InnerProductGeometry.absCosDist` and force `1 / (2 - √2) ≤ K`. -/
theorem exists_unit_vectors_absCosDist_triangle_example {e₁ e₂ : E}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (horth : ⟪e₁, e₂⟫ = 0) :
    ∃ u v w : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      angle u v = π / 4 ∧ angle v w = π / 4 ∧ angle u w = π / 2 ∧
      absCosDist u v + absCosDist v w < absCosDist u w ∧
      ∀ K : ℝ, (absCosDist u w ≤ K * (absCosDist u v + absCosDist v w) ↔ 1 / (2 - √2) ≤ K) := by
  obtain ⟨hu₁, hu₂, hu_orth⟩ := orthonormal_pair_of_orthogonal_nonzero he₁ he₂ horth
  let u₁ := ‖e₁‖⁻¹ • e₁
  let u₂ := ‖e₂‖⁻¹ • e₂
  let u := Real.cos 0 • u₁ + Real.sin 0 • u₂
  let v := Real.cos (π / 4) • u₁ + Real.sin (π / 4) • u₂
  let w := Real.cos (π / 2) • u₁ + Real.sin (π / 2) • u₂
  have huv : angle u v = π / 4 := by
    simpa [u, v] using angle_cos_smul_add_sin_smul hu₁ hu₂ hu_orth (θ₁ := 0) (θ₂ := π / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hvw : angle v w = π / 4 := by
    simpa [v, w, show π / 2 - π / 4 = π / 4 by ring] using
      angle_cos_smul_add_sin_smul hu₁ hu₂ hu_orth (θ₁ := π / 4) (θ₂ := π / 2)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have huw : angle u w = π / 2 := by
    simpa [u, w] using angle_cos_smul_add_sin_smul hu₁ hu₂ hu_orth (θ₁ := 0) (θ₂ := π / 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hduv : absCosDist u v = CorrelationDistance.corrF (π / 4) := by
    rw [absCosDist_eq_one_sub_abs_cos_angle, huv, CorrelationDistance.corrF_apply]
  have hdvw : absCosDist v w = CorrelationDistance.corrF (π / 4) := by
    rw [absCosDist_eq_one_sub_abs_cos_angle, hvw, CorrelationDistance.corrF_apply]
  have hduw : absCosDist u w = CorrelationDistance.corrF (π / 2) := by
    rw [absCosDist_eq_one_sub_abs_cos_angle, huw, CorrelationDistance.corrF_apply]
  refine ⟨u, v, w, norm_cos_smul_add_sin_smul hu₁ hu₂ hu_orth 0,
    norm_cos_smul_add_sin_smul hu₁ hu₂ hu_orth (π / 4),
    norm_cos_smul_add_sin_smul hu₁ hu₂ hu_orth (π / 2), huv, hvw, huw, ?_, ?_⟩
  · rw [hduv, hdvw, hduw]
    simpa [CorrelationDistance.corrF_apply, CorrelationDistance.corrG_apply] using
      CorrelationDistance.corrG_one_pi_div_four_lt_corrF_pi_div_two
  · intro K
    rw [hduv, hdvw, hduw]
    simpa [CorrelationDistance.corrF_apply, CorrelationDistance.corrG_apply] using
      CorrelationDistance.corrF_pi_div_two_le_corrG_pi_div_four_iff K

/-- Sharpness of `K = 2` for `InnerProductGeometry.absCosDist`: given nonzero orthogonal
vectors `e₁, e₂ : E` and any `K < 2`, there exist unit vectors `u, v, w : E` violating the
`K`-relaxed triangle inequality. -/
theorem exists_unit_vectors_absCosDist_quasi_triangle_fail {e₁ e₂ : E}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (horth : ⟪e₁, e₂⟫ = 0) {K : ℝ} (hK : K < 2) :
    ∃ u v w : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      K * (absCosDist u v + absCosDist v w) < absCosDist u w := by
  obtain ⟨α, hα, hlt⟩ := CorrelationDistance.exists_small_angle_corrG_lt_corrF_two_mul hK
  obtain ⟨hu₁, hu₂, hu_orth⟩ := orthonormal_pair_of_orthogonal_nonzero he₁ he₂ horth
  let u₁ := ‖e₁‖⁻¹ • e₁
  let u₂ := ‖e₂‖⁻¹ • e₂
  let u := Real.cos 0 • u₁ + Real.sin 0 • u₂
  let v := Real.cos α • u₁ + Real.sin α • u₂
  let w := Real.cos (2 * α) • u₁ + Real.sin (2 * α) • u₂
  have huv : angle u v = α := by
    simpa [u, v] using angle_cos_smul_add_sin_smul hu₁ hu₂ hu_orth (θ₁ := 0) (θ₂ := α)
      (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
  have hvw : angle v w = α := by
    simpa [v, w, show 2 * α - α = α by ring] using
      angle_cos_smul_add_sin_smul hu₁ hu₂ hu_orth (θ₁ := α) (θ₂ := 2 * α)
        (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
  have huw : angle u w = 2 * α := by
    simpa [u, w] using angle_cos_smul_add_sin_smul hu₁ hu₂ hu_orth (θ₁ := 0) (θ₂ := 2 * α)
      (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
  refine ⟨u, v, w, norm_cos_smul_add_sin_smul hu₁ hu₂ hu_orth 0,
    norm_cos_smul_add_sin_smul hu₁ hu₂ hu_orth α,
    norm_cos_smul_add_sin_smul hu₁ hu₂ hu_orth (2 * α), ?_⟩
  rw [absCosDist_eq_one_sub_abs_cos_angle, absCosDist_eq_one_sub_abs_cos_angle,
    absCosDist_eq_one_sub_abs_cos_angle, huv, hvw, huw]
  simpa [CorrelationDistance.corrF_apply, CorrelationDistance.corrG_apply] using hlt

/-- Any real inner product space of `Module.finrank ℝ E ≥ 2` contains a pair of nonzero orthogonal
vectors, without assuming `FiniteDimensional ℝ E` or `CompleteSpace E`. -/
theorem exists_orthogonal_nonzero_of_two_le_finrank (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ e₁ e₂ : E, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ ⟪e₁, e₂⟫ = 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hd
  let e₁ : E := f 0
  let y : E := f 1
  have he₁ : e₁ ≠ 0 := hf.ne_zero 0
  let c : ℝ := ⟪e₁, y⟫ / ⟪e₁, e₁⟫
  let e₂ : E := y - c • e₁
  have he₂ : e₂ ≠ 0 := by
    intro h0
    let g : Fin 2 → ℝ := fun i ↦ if i = 0 then -c else 1
    have hsum : ∑ i : Fin 2, g i • f i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [g, ↓reduceIte, Fin.isValue, one_ne_zero, one_smul, neg_smul]
      rw [← sub_eq_neg_add]
      exact h0
    have h1 := Fintype.linearIndependent_iff.mp hf g hsum 1
    simp [g] at h1
  have horth : ⟪e₁, e₂⟫ = 0 := by
    have hinner : ⟪e₁, e₁⟫ ≠ 0 := inner_self_ne_zero.mpr he₁
    dsimp only [e₂, c]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hinner, sub_self]
  exact ⟨e₁, e₂, he₁, he₂, horth⟩

end GeneralInnerProduct

end InnerProductGeometry

namespace ProbabilityTheory

open _root_.ProbabilityTheory
open scoped Real RealInnerProductSpace

section QuasiTriangle

/-- Quasi-triangle inequality for `ProbabilityTheory.absCorrDist` on `EuclideanSpace ℝ ι`
for every finite index type `ι` and every `K ≥ 2`. -/
theorem absCorrDist_quasi_triangle_fintype {ι : Type*} [Fintype ι] {K : ℝ} (hK : 2 ≤ K)
    (X Y Z : EuclideanSpace ℝ ι) :
    absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z) := by
  rw [absCorrDist_eq_absCosDist, absCorrDist_eq_absCosDist, absCorrDist_eq_absCosDist]
  exact InnerProductGeometry.absCosDist_quasi_triangle hK (centerLp X) (centerLp Y) (centerLp Z)

/-- Quasi-triangle inequality for `ProbabilityTheory.absCorrDist` on `EuclideanSpace ℝ (Fin n)`
for every `n : ℕ` and every `K ≥ 2`. -/
theorem absCorrDist_quasi_triangle {n : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (X Y Z : EuclideanSpace ℝ (Fin n)) :
    absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z) :=
  absCorrDist_quasi_triangle_fintype hK X Y Z

/-- `ProbabilityTheory.absCorrDist` induces an `IsPseudoQuasiMetric` of constant `K` on the
subtype of nonconstant vectors in `EuclideanSpace ℝ ι` for every `K ≥ 2`. -/
theorem isPseudoQuasiMetric_absCorrDist {ι : Type*} [Fintype ι] {K : ℝ} (hK : 2 ≤ K) :
    IsPseudoQuasiMetric
      (fun X Y : {V : EuclideanSpace ℝ ι // ∃ i j, V i ≠ V j} ↦ absCorrDist X.1 Y.1) K where
  one_le := by linarith
  nonneg X Y := absCorrDist_nonneg X.1 Y.1
  self X := absCorrDist_self_of_exists_ne X.2
  symm X Y := absCorrDist_comm X.1 Y.1
  triangle X Y Z := absCorrDist_quasi_triangle_fintype hK X.1 Y.1 Z.1

end QuasiTriangle

section Sharpness

/-- For every `n ≥ 3`, `ProbabilityTheory.zeroMeanSubspace (Fin n)` contains a pair of nonzero
orthogonal vectors. -/
theorem exists_zeroMeanSubspace_orthogonal_nonzero {n : ℕ} (hn : 3 ≤ n) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin n),
      e₁ ∈ zeroMeanSubspace (Fin n) ∧ e₂ ∈ zeroMeanSubspace (Fin n) ∧
        e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ ⟪e₁, e₂⟫ = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let e₁ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single i₀ 1 - EuclideanSpace.single i₁ 1
  let e₂ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single i₀ 1 + EuclideanSpace.single i₁ 1 -
      (2 : ℝ) • EuclideanSpace.single i₂ 1
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hi02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have hi12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have he₁_mem : e₁ ∈ zeroMeanSubspace (Fin n) := by
    rw [mem_zeroMeanSubspace_iff_inner_onesVec]
    simp [e₁, inner_sub_right, EuclideanSpace.inner_single_right, onesVec_apply]
  have he₂_mem : e₂ ∈ zeroMeanSubspace (Fin n) := by
    rw [mem_zeroMeanSubspace_iff_inner_onesVec]
    simp only [e₂, inner_sub_right, inner_add_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, onesVec_apply, map_one, mul_one]
    norm_num
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h0
    simp [e₁, hi01] at hval
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h0
    simp [e₂, hi01, hi02] at hval
  have horth : ⟪e₁, e₂⟫ = 0 := by
    simp only [e₁, e₂, inner_sub_right, inner_add_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, PiLp.sub_apply, PiLp.single_apply,
      hi01, hi01.symm, hi02.symm, hi12.symm, ↓reduceIte]
    norm_num
  exact ⟨e₁, e₂, he₁_mem, he₂_mem, he₁_ne, he₂_ne, horth⟩

private lemma exists_ne_of_mem_zeroMeanSubspace_of_norm_eq_one {ι : Type*} [Fintype ι]
    {X : EuclideanSpace ℝ ι} (hX : X ∈ zeroMeanSubspace ι) (hXn : ‖X‖ = 1) :
    ∃ i j, X i ≠ X j := by
  rw [← centerLp_ne_zero_iff_exists_ne, (centerLp_eq_self_iff_mem_zeroMeanSubspace X).mpr hX]
  intro h0
  rw [h0, norm_zero] at hXn
  exact zero_ne_one hXn

/-- For every `n ≥ 3`, there exist nonconstant unit zero-mean vectors `X, Y, Z ∈ ℝ^n` forming
pairwise angles `π / 4`, `π / 4`, and `π / 2` that violate the unrelaxed triangle inequality for
`ProbabilityTheory.absCorrDist` and force `1 / (2 - √2) ≤ K`. -/
theorem exists_absCorrDist_triangle_example {n : ℕ} (hn : 3 ≤ n) :
    ∃ X Y Z : EuclideanSpace ℝ (Fin n),
      X ∈ zeroMeanSubspace (Fin n) ∧ Y ∈ zeroMeanSubspace (Fin n) ∧
        Z ∈ zeroMeanSubspace (Fin n) ∧ ‖X‖ = 1 ∧ ‖Y‖ = 1 ∧ ‖Z‖ = 1 ∧
        (∃ i j, X i ≠ X j) ∧ (∃ i j, Y i ≠ Y j) ∧ (∃ i j, Z i ≠ Z j) ∧
        _root_.InnerProductGeometry.angle X Y = π / 4 ∧
        _root_.InnerProductGeometry.angle Y Z = π / 4 ∧
        _root_.InnerProductGeometry.angle X Z = π / 2 ∧
        absCorrDist X Y + absCorrDist Y Z < absCorrDist X Z ∧
        ∀ K : ℝ,
          (absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z) ↔
            1 / (2 - √2) ≤ K) := by
  obtain ⟨e₁, e₂, he₁_mem, he₂_mem, he₁_ne, he₂_ne, horth⟩ :=
    exists_zeroMeanSubspace_orthogonal_nonzero hn
  let e₁' : zeroMeanSubspace (Fin n) := ⟨e₁, he₁_mem⟩
  let e₂' : zeroMeanSubspace (Fin n) := ⟨e₂, he₂_mem⟩
  have he₁' : e₁' ≠ 0 := fun h ↦ he₁_ne (congrArg Subtype.val h)
  have he₂' : e₂' ≠ 0 := fun h ↦ he₂_ne (congrArg Subtype.val h)
  have horth' : ⟪e₁', e₂'⟫ = 0 := horth
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw, huw, hlt, hiff⟩ :=
    InnerProductGeometry.exists_unit_vectors_absCosDist_triangle_example he₁' he₂' horth'
  have hu' : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := hu
  have hv' : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := hv
  have hw' : ‖(w : EuclideanSpace ℝ (Fin n))‖ = 1 := hw
  refine ⟨u, v, w, u.2, v.2, w.2, hu', hv', hw',
    exists_ne_of_mem_zeroMeanSubspace_of_norm_eq_one u.2 hu',
    exists_ne_of_mem_zeroMeanSubspace_of_norm_eq_one v.2 hv',
    exists_ne_of_mem_zeroMeanSubspace_of_norm_eq_one w.2 hw',
    by rw [Submodule.angle_coe, huv], by rw [Submodule.angle_coe, hvw],
    by rw [Submodule.angle_coe, huw], ?_, ?_⟩
  · simpa [absCorrDist_of_mem_zeroMeanSubspace u.2 v.2,
      absCorrDist_of_mem_zeroMeanSubspace v.2 w.2,
      absCorrDist_of_mem_zeroMeanSubspace u.2 w.2] using hlt
  · simpa [absCorrDist_of_mem_zeroMeanSubspace u.2 v.2,
      absCorrDist_of_mem_zeroMeanSubspace v.2 w.2,
      absCorrDist_of_mem_zeroMeanSubspace u.2 w.2] using hiff

/-- For every `n ≥ 3` and every `K < 2`, there exist nonconstant unit zero-mean vectors
`X, Y, Z ∈ ℝ^n` violating the `K`-relaxed triangle inequality for
`ProbabilityTheory.absCorrDist`. -/
theorem exists_absCorrDist_quasi_triangle_fail {n : ℕ} (hn : 3 ≤ n) {K : ℝ} (hK : K < 2) :
    ∃ X Y Z : EuclideanSpace ℝ (Fin n),
      X ∈ zeroMeanSubspace (Fin n) ∧ Y ∈ zeroMeanSubspace (Fin n) ∧
        Z ∈ zeroMeanSubspace (Fin n) ∧ ‖X‖ = 1 ∧ ‖Y‖ = 1 ∧ ‖Z‖ = 1 ∧
        (∃ i j, X i ≠ X j) ∧ (∃ i j, Y i ≠ Y j) ∧ (∃ i j, Z i ≠ Z j) ∧
        K * (absCorrDist X Y + absCorrDist Y Z) < absCorrDist X Z := by
  obtain ⟨e₁, e₂, he₁_mem, he₂_mem, he₁_ne, he₂_ne, horth⟩ :=
    exists_zeroMeanSubspace_orthogonal_nonzero hn
  let e₁' : zeroMeanSubspace (Fin n) := ⟨e₁, he₁_mem⟩
  let e₂' : zeroMeanSubspace (Fin n) := ⟨e₂, he₂_mem⟩
  have he₁' : e₁' ≠ 0 := fun h ↦ he₁_ne (congrArg Subtype.val h)
  have he₂' : e₂' ≠ 0 := fun h ↦ he₂_ne (congrArg Subtype.val h)
  have horth' : ⟪e₁', e₂'⟫ = 0 := horth
  obtain ⟨u, v, w, hu, hv, hw, hlt⟩ :=
    InnerProductGeometry.exists_unit_vectors_absCosDist_quasi_triangle_fail he₁' he₂' horth' hK
  have hu' : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := hu
  have hv' : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := hv
  have hw' : ‖(w : EuclideanSpace ℝ (Fin n))‖ = 1 := hw
  refine ⟨u, v, w, u.2, v.2, w.2, hu', hv', hw',
    exists_ne_of_mem_zeroMeanSubspace_of_norm_eq_one u.2 hu',
    exists_ne_of_mem_zeroMeanSubspace_of_norm_eq_one v.2 hv',
    exists_ne_of_mem_zeroMeanSubspace_of_norm_eq_one w.2 hw', ?_⟩
  simpa [absCorrDist_of_mem_zeroMeanSubspace u.2 v.2,
    absCorrDist_of_mem_zeroMeanSubspace v.2 w.2,
    absCorrDist_of_mem_zeroMeanSubspace u.2 w.2] using hlt

/-- Bare counterexample in dimension `n ≥ 3` for any `K < 2` without zero-mean or normalization
annotations. -/
theorem exists_absCorrDist_quasi_triangle_fail_bare {n : ℕ} (hn : 3 ≤ n) {K : ℝ} (hK : K < 2) :
    ∃ X Y Z : EuclideanSpace ℝ (Fin n),
      K * (absCorrDist X Y + absCorrDist Y Z) < absCorrDist X Z := by
  obtain ⟨X, Y, Z, -, -, -, -, -, -, -, -, -, hlt⟩ :=
    exists_absCorrDist_quasi_triangle_fail hn hK
  exact ⟨X, Y, Z, hlt⟩

/-- For every `K < 2`, there exists a dimension `n` and sample vectors `X, Y, Z ∈ ℝ^n` violating
the `K`-relaxed triangle inequality for `ProbabilityTheory.absCorrDist`. -/
theorem exists_dim_absCorrDist_quasi_triangle_fail {K : ℝ} (hK : K < 2) :
    ∃ (n : ℕ) (X Y Z : EuclideanSpace ℝ (Fin n)),
      K * (absCorrDist X Y + absCorrDist Y Z) < absCorrDist X Z :=
  ⟨3, exists_absCorrDist_quasi_triangle_fail_bare (n := 3) le_rfl hK⟩

/-- Characterization of the optimal quasi-triangle constant for `ProbabilityTheory.absCorrDist`
in any fixed dimension `n ≥ 3`: the inequality holds for all `X, Y, Z ∈ ℝ^n` if and only if
`2 ≤ K`. -/
theorem forall_absCorrDist_quasi_triangle_iff {n : ℕ} (hn : 3 ≤ n) (K : ℝ) :
    (∀ X Y Z : EuclideanSpace ℝ (Fin n),
      absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z)) ↔ 2 ≤ K := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨X, Y, Z, hfail⟩ := exists_absCorrDist_quasi_triangle_fail_bare hn hlt
    exact not_lt_of_ge (h X Y Z) hfail
  · intro hK X Y Z
    exact absCorrDist_quasi_triangle hK X Y Z

/-- Characterization of the optimal quasi-triangle constant restricted to nonconstant sample vectors
in `ℝ^n` (`n ≥ 3`): the inequality holds for all nonconstant `X, Y, Z ∈ ℝ^n` if and only if
`2 ≤ K`. -/
theorem forall_nonconst_absCorrDist_quasi_triangle_iff {n : ℕ} (hn : 3 ≤ n) (K : ℝ) :
    (∀ X Y Z : EuclideanSpace ℝ (Fin n),
      (∃ i j, X i ≠ X j) → (∃ i j, Y i ≠ Y j) → (∃ i j, Z i ≠ Z j) →
        absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z)) ↔ 2 ≤ K := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨X, Y, Z, -, -, -, -, -, -, hX, hY, hZ, hfail⟩ :=
      exists_absCorrDist_quasi_triangle_fail hn hlt
    exact not_lt_of_ge (h X Y Z hX hY hZ) hfail
  · intro hK X Y Z _ _ _
    exact absCorrDist_quasi_triangle hK X Y Z

/-- In any fixed dimension `n ≥ 3`, `2` is the least constant `K` for which
`ProbabilityTheory.absCorrDist` satisfies the `K`-relaxed triangle inequality on `ℝ^n`. -/
theorem isLeast_absCorrDist_quasi_triangle_const {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {K : ℝ | ∀ X Y Z : EuclideanSpace ℝ (Fin n),
      absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z)} 2 :=
  ⟨fun X Y Z ↦ absCorrDist_quasi_triangle le_rfl X Y Z,
    fun K hK ↦ (forall_absCorrDist_quasi_triangle_iff hn K).mp hK⟩

/-- In any fixed dimension `n ≥ 3`, `2` is the least constant `K` for which
`ProbabilityTheory.absCorrDist` satisfies the `K`-relaxed triangle inequality across all nonconstant
sample vectors in `ℝ^n`. -/
theorem isLeast_nonconst_absCorrDist_quasi_triangle_const {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {K : ℝ | ∀ X Y Z : EuclideanSpace ℝ (Fin n),
      (∃ i j, X i ≠ X j) → (∃ i j, Y i ≠ Y j) → (∃ i j, Z i ≠ Z j) →
        absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z)} 2 :=
  ⟨fun X Y Z _ _ _ ↦ absCorrDist_quasi_triangle le_rfl X Y Z,
    fun K hK ↦ (forall_nonconst_absCorrDist_quasi_triangle_iff hn K).mp hK⟩

end Sharpness

section LowDimBoundary

/-- `EuclideanSpace ℝ (Fin 2)` contains a nonconstant unit-norm vector in
`ProbabilityTheory.zeroMeanSubspace (Fin 2)`. -/
theorem exists_nonconst_zeroMeanSubspace_unit_fin_two :
    ∃ X : EuclideanSpace ℝ (Fin 2),
      X ∈ zeroMeanSubspace (Fin 2) ∧ ‖X‖ = 1 ∧ ∃ i j, X i ≠ X j := by
  let v : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
  have hv_mem : v ∈ zeroMeanSubspace (Fin 2) := by
    rw [mem_zeroMeanSubspace_iff_inner_onesVec]
    simp [v, inner_sub_right, EuclideanSpace.inner_single_right, onesVec_apply]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [v] at hval
  let X : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hX_mem : X ∈ zeroMeanSubspace (Fin 2) := (zeroMeanSubspace (Fin 2)).smul_mem ‖v‖⁻¹ hv_mem
  have hX_norm : ‖X‖ = 1 := norm_smul_inv_norm hv_ne
  exact ⟨X, hX_mem, hX_norm, exists_ne_of_mem_zeroMeanSubspace_of_norm_eq_one hX_mem hX_norm⟩

/-- In dimension `2`, any two nonconstant vectors have `ProbabilityTheory.absCorrDist` equal to
`0` (since the zero-mean hyperplane is 1-dimensional). -/
theorem absCorrDist_eq_zero_fin_two {X Y : EuclideanSpace ℝ (Fin 2)}
    (hX : ∃ i j, X i ≠ X j) (hY : ∃ i j, Y i ≠ Y j) :
    absCorrDist X Y = 0 := by
  let V := centerLp X
  let W := centerLp Y
  have hV0 : V ≠ 0 := (centerLp_ne_zero_iff_exists_ne X).mpr hX
  have hW0 : W ≠ 0 := (centerLp_ne_zero_iff_exists_ne Y).mpr hY
  have hVsum : V 0 + V 1 = 0 := by
    have h := (mem_zeroMeanSubspace_iff_sum V).mp (centerLp_mem_zeroMeanSubspace X)
    rwa [Fin.sum_univ_two] at h
  have hWsum : W 0 + W 1 = 0 := by
    have h := (mem_zeroMeanSubspace_iff_sum W).mp (centerLp_mem_zeroMeanSubspace Y)
    rwa [Fin.sum_univ_two] at h
  have hV1 : V 1 = -V 0 := by linarith
  have hW1 : W 1 = -W 0 := by linarith
  have hV0_ne : V 0 ≠ 0 := by
    intro hz
    apply hV0
    ext i
    fin_cases i
    · change V 0 = 0
      exact hz
    · change V 1 = 0
      rw [hV1, hz, neg_zero]
  have hW0_ne : W 0 ≠ 0 := by
    intro hz
    apply hW0
    ext i
    fin_cases i
    · change W 0 = 0
      exact hz
    · change W 1 = 0
      rw [hW1, hz, neg_zero]
  rw [absCorrDist_eq_absCosDist, InnerProductGeometry.absCosDist_eq_zero_iff]
  refine ⟨hV0, hW0, W 0 / V 0, div_ne_zero hW0_ne hV0_ne, ?_⟩
  ext i
  fin_cases i
  · change W 0 = (W 0 / V 0) * V 0
    exact (div_mul_cancel₀ (W 0) hV0_ne).symm
  · change W 1 = (W 0 / V 0) * V 1
    rw [hV1, hW1, mul_neg, div_mul_cancel₀ _ hV0_ne]

/-- On nonconstant vectors in `ℝ^2`, the `K`-relaxed triangle inequality holds for every
`K : ℝ`, since all pairwise absolute correlation distances vanish. -/
theorem absCorrDist_quasi_triangle_fin_two_of_nonconst {X Y Z : EuclideanSpace ℝ (Fin 2)}
    (hX : ∃ i j, X i ≠ X j) (hY : ∃ i j, Y i ≠ Y j) (hZ : ∃ i j, Z i ≠ Z j) (K : ℝ) :
    absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z) := by
  rw [absCorrDist_eq_zero_fin_two hX hZ, absCorrDist_eq_zero_fin_two hX hY,
    absCorrDist_eq_zero_fin_two hY hZ, add_zero, mul_zero]

/-- In dimension `2`, for every `K : ℝ`, no triple of nonconstant sample vectors violates the
`K`-relaxed triangle inequality for `ProbabilityTheory.absCorrDist`. -/
theorem not_exists_nonconst_absCorrDist_quasi_triangle_fail_fin_two (K : ℝ) :
    ¬ ∃ X Y Z : EuclideanSpace ℝ (Fin 2),
      (∃ i j, X i ≠ X j) ∧ (∃ i j, Y i ≠ Y j) ∧ (∃ i j, Z i ≠ Z j) ∧
        K * (absCorrDist X Y + absCorrDist Y Z) < absCorrDist X Z := by
  rintro ⟨X, Y, Z, hX, hY, hZ, hlt⟩
  exact not_lt_of_ge (absCorrDist_quasi_triangle_fin_two_of_nonconst hX hY hZ K) hlt

/-- In dimension `2`, the `K`-relaxed triangle inequality for `ProbabilityTheory.absCorrDist`
holds unconditionally for every `K ≥ 1`. -/
theorem absCorrDist_quasi_triangle_fin_two {K : ℝ} (hK : 1 ≤ K)
    (X Y Z : EuclideanSpace ℝ (Fin 2)) :
    absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z) := by
  by_cases hX : ∃ i j, X i ≠ X j
  · by_cases hZ : ∃ i j, Z i ≠ Z j
    · rw [absCorrDist_eq_zero_fin_two hX hZ]
      exact mul_nonneg (by linarith) (add_nonneg (absCorrDist_nonneg _ _) (absCorrDist_nonneg _ _))
    · push Not at hZ
      have hcZ : centerLp Z = 0 := (centerLp_eq_zero_iff Z).mpr hZ
      have hXZ : absCorrDist X Z = 1 := by
        rw [absCorrDist_eq_absCosDist, hcZ, InnerProductGeometry.absCosDist_zero_right]
      have hYZ : absCorrDist Y Z = 1 := by
        rw [absCorrDist_eq_absCosDist, hcZ, InnerProductGeometry.absCosDist_zero_right]
      rw [hXZ, hYZ]
      nlinarith [absCorrDist_nonneg X Y]
  · push Not at hX
    have hcX : centerLp X = 0 := (centerLp_eq_zero_iff X).mpr hX
    have hXZ : absCorrDist X Z = 1 := by
      rw [absCorrDist_eq_absCosDist, hcX, InnerProductGeometry.absCosDist_zero_left]
    have hXY : absCorrDist X Y = 1 := by
      rw [absCorrDist_eq_absCosDist, hcX, InnerProductGeometry.absCosDist_zero_left]
    rw [hXZ, hXY]
    nlinarith [absCorrDist_nonneg Y Z]

/-- In dimension `2`, the `3 / 2`-relaxed triangle inequality cannot fail for any `X, Y, Z`. -/
theorem not_exists_absCorrDist_quasi_triangle_fail_fin_two_three_halves :
    ¬ ∃ X Y Z : EuclideanSpace ℝ (Fin 2),
      (3 / 2 : ℝ) * (absCorrDist X Y + absCorrDist Y Z) < absCorrDist X Z := by
  rintro ⟨X, Y, Z, hlt⟩
  exact not_lt_of_ge (absCorrDist_quasi_triangle_fin_two (by norm_num) X Y Z) hlt

/-- For `n ≤ 1`, every vector in `EuclideanSpace ℝ (Fin n)` is constant, so all pairwise
`ProbabilityTheory.absCorrDist` values equal `1` and the `K`-relaxed triangle inequality holds
for every `K ≥ 1 / 2`. -/
theorem absCorrDist_quasi_triangle_of_le_one {n : ℕ} (hn : n ≤ 1) {K : ℝ} (hK : 1 / 2 ≤ K)
    (X Y Z : EuclideanSpace ℝ (Fin n)) :
    absCorrDist X Z ≤ K * (absCorrDist X Y + absCorrDist Y Z) := by
  have hsub : ∀ V : EuclideanSpace ℝ (Fin n), centerLp V = 0 := fun V ↦
    (centerLp_eq_zero_iff V).mpr fun i j ↦ by
      have hij : i = j := Fin.ext (by omega)
      rw [hij]
  rw [absCorrDist_eq_absCosDist, absCorrDist_eq_absCosDist, absCorrDist_eq_absCosDist,
    hsub X, hsub Y, hsub Z, InnerProductGeometry.absCosDist_zero_left]
  linarith

/-- For every dimension `n ≤ 2` and every `K ≥ 1`, no triple `X, Y, Z ∈ ℝ^n` violates the
`K`-relaxed triangle inequality for `ProbabilityTheory.absCorrDist`. -/
theorem not_exists_absCorrDist_quasi_triangle_fail_of_le_two {n : ℕ} (hn : n ≤ 2)
    {K : ℝ} (hK : 1 ≤ K) :
    ¬ ∃ X Y Z : EuclideanSpace ℝ (Fin n),
      K * (absCorrDist X Y + absCorrDist Y Z) < absCorrDist X Z := by
  rintro ⟨X, Y, Z, hlt⟩
  rcases Nat.lt_or_eq_of_le hn with hlt2 | rfl
  · exact not_lt_of_ge
      (absCorrDist_quasi_triangle_of_le_one (Nat.lt_succ_iff.mp hlt2) (by linarith) X Y Z) hlt
  · exact not_lt_of_ge (absCorrDist_quasi_triangle_fin_two hK X Y Z) hlt

end LowDimBoundary

end ProbabilityTheory

end Papers.arxiv_2202_04778
