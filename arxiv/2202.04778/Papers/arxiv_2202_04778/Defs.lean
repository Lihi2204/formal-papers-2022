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

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Absolute Cosine Distance and Absolute Correlation Distance (`arXiv:2202.04778v1`)

This module develops the geometric and empirical-statistical foundations for the absolute
correlation distance $d_{|\mathrm{corr}|}$ on finite real sample vectors:

1. **Absolute Cosine Distance in Real Inner Product Spaces (`InnerProductGeometry`)**:
   The projective angular semimetric `InnerProductGeometry.absCosDist u v = 1 - |⟪u, v⟫ / (‖u‖ *
   ‖v‖)|` (with totalized division returning `1` when either vector vanishes), its equivalence with
   `1 - |Real.cos (InnerProductGeometry.angle u v)|`, symmetry, `[0, 1]` bounds, scaling and sign
   invariance, exact `0`- and `1`-characterizations, linear-isometry and submodule invariance, and
   descent to a point-separating semimetric `InnerProductGeometry.absCosDistProj` on real
   projective space `ℙ ℝ E`.
2. **Zero-Mean Hyperplane, Uniform Empirical Measure, and Absolute Correlation Distance
   (`ProbabilityTheory`)**:
   The all-ones vector `ProbabilityTheory.onesVec`, constant vectors `ProbabilityTheory.constLp`,
   the zero-mean hyperplane `ProbabilityTheory.zeroMeanSubspace` of dimension `|ι| - 1`, sample
   mean and centering projections `ProbabilityTheory.meanLp` and `ProbabilityTheory.centerLp`,
   the uniform empirical measure `ProbabilityTheory.uniformFinMeasure` bridging empirical vectors to
   `ProbabilityTheory.pearsonCorr`, and `ProbabilityTheory.absCorrDist` together with its full
   affine-invariance and characterization API.

## Main declarations

* `InnerProductGeometry.absCosDist`, `InnerProductGeometry.absCosDist_eq_one_sub_abs_cos_angle`,
  `InnerProductGeometry.absCosDist_eq_zero_iff`, `InnerProductGeometry.absCosDist_eq_one_iff`,
  `InnerProductGeometry.absCosDistProj`, `InnerProductGeometry.absCosDistProj_eq_zero_iff`.
* `ProbabilityTheory.onesVec`, `ProbabilityTheory.constLp`, `ProbabilityTheory.zeroMeanSubspace`,
  `ProbabilityTheory.finrank_zeroMeanSubspace`.
* `ProbabilityTheory.meanLp`, `ProbabilityTheory.centerLp`,
  `ProbabilityTheory.centerLp_eq_starProjection`,
  `ProbabilityTheory.norm_centerLp_eq_centeredL2Norm`.
* `ProbabilityTheory.uniformFinMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_uniformFinMeasure`,
  `ProbabilityTheory.integral_uniformFinMeasure`, `ProbabilityTheory.covariance_uniformFinMeasure`,
  `ProbabilityTheory.variance_uniformFinMeasure`, `ProbabilityTheory.pearsonCorr_uniformFinMeasure`.
* `ProbabilityTheory.absCorrDist`, `ProbabilityTheory.absCorrDist_def`,
  `ProbabilityTheory.absCorrDist_eq_one_sub_abs_pearsonCorr`,
  `ProbabilityTheory.absCorrDist_affine_left`, `ProbabilityTheory.absCorrDist_affine_right`,
  `ProbabilityTheory.absCorrDist_eq_zero_iff`, `ProbabilityTheory.absCorrDist_eq_one_iff`,
  `ProbabilityTheory.absCorrDist_of_mem_zeroMeanSubspace_of_norm_eq_one`.

## Source correspondence

Corresponds to the introductory definitions and setup in `main.tex`
(`arXiv:2202.04778v1`, lines 40–85):

* Equation (1) (lines 43–46): `ProbabilityTheory.absCorrDist`, `ProbabilityTheory.absCorrDist_def`,
  `ProbabilityTheory.absCorrDist_eq_one_sub_abs_pearsonCorr`.
* Theorem `qTLemma` / `qTL` setup and proof reduction (lines 61–84):
  `InnerProductGeometry.absCosDist`, `InnerProductGeometry.absCosDist_eq_one_sub_abs_cos_angle`,
  `ProbabilityTheory.zeroMeanSubspace`, `ProbabilityTheory.centerLp_eq_starProjection`,
  `ProbabilityTheory.absCorrDist_of_mem_zeroMeanSubspace_of_norm_eq_one`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_04778

namespace InnerProductGeometry

open Real _root_.InnerProductGeometry
open scoped RealInnerProductSpace

section AbsCosDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Absolute cosine distance $1 - |\langle u, v \rangle / (\|u\| \cdot \|v\|)|$ between two
vectors in a real inner product space, returning $1$ when either vector is $0$ via totalized
division. -/
def absCosDist (u v : E) : ℝ :=
  1 - |⟪u, v⟫ / (‖u‖ * ‖v‖)|

/-- Definitional unfolding of `InnerProductGeometry.absCosDist`. -/
theorem absCosDist_def (u v : E) :
    absCosDist u v = 1 - |⟪u, v⟫ / (‖u‖ * ‖v‖)| := rfl

/-- Expression of `InnerProductGeometry.absCosDist` as $1 - |\cos(\widehat{uv})|$. -/
theorem absCosDist_eq_one_sub_abs_cos_angle (u v : E) :
    absCosDist u v = 1 - |Real.cos (angle u v)| := by
  rw [absCosDist_def, cos_angle]

/-- Symmetry of `InnerProductGeometry.absCosDist`. -/
theorem absCosDist_comm (u v : E) :
    absCosDist u v = absCosDist v u := by
  rw [absCosDist_def, absCosDist_def, real_inner_comm, mul_comm]

/-- `InnerProductGeometry.absCosDist` is nonnegative. -/
theorem absCosDist_nonneg (u v : E) :
    0 ≤ absCosDist u v := by
  rw [absCosDist_eq_one_sub_abs_cos_angle]
  exact sub_nonneg.mpr (Real.abs_cos_le_one _)

/-- `InnerProductGeometry.absCosDist` is bounded above by $1$. -/
theorem absCosDist_le_one (u v : E) :
    absCosDist u v ≤ 1 := by
  rw [absCosDist_def]
  exact sub_le_self 1 (abs_nonneg _)

/-- `InnerProductGeometry.absCosDist` lies in `[0, 1]`. -/
theorem absCosDist_mem_Icc (u v : E) :
    absCosDist u v ∈ Set.Icc 0 1 :=
  ⟨absCosDist_nonneg u v, absCosDist_le_one u v⟩

/-- The absolute cosine distance from `0` is `1`. -/
@[simp, grind =]
theorem absCosDist_zero_left (v : E) :
    absCosDist 0 v = 1 := by
  simp [absCosDist_def]

/-- The absolute cosine distance to `0` is `1`. -/
@[simp, grind =]
theorem absCosDist_zero_right (u : E) :
    absCosDist u 0 = 1 := by
  simp [absCosDist_def]

/-- Every nonzero vector has absolute cosine distance `0` from itself. -/
@[simp, grind =]
theorem absCosDist_self {u : E} (hu : u ≠ 0) :
    absCosDist u u = 0 := by
  rw [absCosDist_eq_one_sub_abs_cos_angle, angle_self hu, Real.cos_zero, abs_one, sub_self]

/-- Negating the left vector preserves `InnerProductGeometry.absCosDist`. -/
@[simp, grind =]
theorem absCosDist_neg_left (u v : E) :
    absCosDist (-u) v = absCosDist u v := by
  rw [absCosDist_def, absCosDist_def, inner_neg_left, norm_neg, neg_div, abs_neg]

/-- Negating the right vector preserves `InnerProductGeometry.absCosDist`. -/
@[simp, grind =]
theorem absCosDist_neg_right (u v : E) :
    absCosDist u (-v) = absCosDist u v := by
  rw [absCosDist_comm, absCosDist_neg_left, absCosDist_comm]

/-- Rescaling the left vector by a nonzero scalar preserves `InnerProductGeometry.absCosDist`. -/
theorem absCosDist_smul_left {c : ℝ} (hc : c ≠ 0) (u v : E) :
    absCosDist (c • u) v = absCosDist u v := by
  rw [absCosDist_def, absCosDist_def, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_assoc |c|, abs_div, abs_mul, abs_mul, abs_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), ← abs_div]

/-- Rescaling the right vector by a nonzero scalar preserves `InnerProductGeometry.absCosDist`. -/
theorem absCosDist_smul_right {c : ℝ} (hc : c ≠ 0) (u v : E) :
    absCosDist u (c • v) = absCosDist u v := by
  rw [absCosDist_comm, absCosDist_smul_left hc, absCosDist_comm]

/-- `InnerProductGeometry.absCosDist u v = 0` holds if and only if `u` and `v` are nonzero and
collinear. -/
theorem absCosDist_eq_zero_iff {u v : E} :
    absCosDist u v = 0 ↔ u ≠ 0 ∧ v ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  constructor
  · intro h0
    rw [absCosDist_eq_one_sub_abs_cos_angle, sub_eq_zero, eq_comm, abs_eq zero_le_one] at h0
    rcases h0 with hpos | hneg
    · rw [cos_eq_one_iff_angle_eq_zero, angle_eq_zero_iff] at hpos
      rcases hpos with ⟨hu, r, hr, rfl⟩
      exact ⟨hu, smul_ne_zero hr.ne' hu, r, hr.ne', rfl⟩
    · rw [cos_eq_neg_one_iff_angle_eq_pi, angle_eq_pi_iff] at hneg
      rcases hneg with ⟨hu, r, hr, rfl⟩
      exact ⟨hu, smul_ne_zero hr.ne hu, r, hr.ne, rfl⟩
  · rintro ⟨hu, -, c, hc, rfl⟩
    rw [absCosDist_smul_right hc, absCosDist_self hu]

/-- `InnerProductGeometry.absCosDist u v = 1` holds if and only if `u` and `v` are orthogonal. -/
theorem absCosDist_eq_one_iff {u v : E} :
    absCosDist u v = 1 ↔ ⟪u, v⟫ = 0 := by
  rw [absCosDist_eq_one_sub_abs_cos_angle, sub_eq_self, abs_eq_zero,
    cos_eq_zero_iff_angle_eq_pi_div_two, inner_eq_zero_iff_angle_eq_pi_div_two]

/-- On unit vectors, `InnerProductGeometry.absCosDist u v` simplifies to `1 - |⟪u, v⟫|`. -/
theorem absCosDist_of_norm_eq_one {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    absCosDist u v = 1 - |⟪u, v⟫| := by
  rw [absCosDist_def, hu, hv, mul_one, div_one]

/-- Linear isometries preserve `InnerProductGeometry.absCosDist`. -/
@[simp]
theorem LinearIsometry.absCosDist_map {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : E →ₗᵢ[ℝ] F) (u v : E) :
    absCosDist (f u) (f v) = absCosDist u v := by
  rw [absCosDist_def, absCosDist_def, f.inner_map_map, f.norm_map, f.norm_map]

/-- Coercing vectors from a submodule preserves `InnerProductGeometry.absCosDist`. -/
@[simp, norm_cast]
theorem Submodule.absCosDist_coe {s : Submodule ℝ E} (u v : s) :
    absCosDist (u : E) (v : E) = absCosDist u v :=
  LinearIsometry.absCosDist_map s.subtypeₗᵢ u v

end AbsCosDist

section Projective

open scoped LinearAlgebra.Projectivization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projective descent of `InnerProductGeometry.absCosDist` to `ℙ ℝ E`, measuring `1 - |cos θ|`
between two lines through the origin. -/
def absCosDistProj (p q : ℙ ℝ E) : ℝ :=
  Quotient.lift₂ (s₁ := projectivizationSetoid ℝ E) (s₂ := projectivizationSetoid ℝ E)
    (fun u v ↦ absCosDist u.1 v.1)
    (by
      rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      dsimp only at hc₁ hc₂ ⊢
      rw [← hc₁, ← hc₂, Units.smul_def, Units.smul_def,
        absCosDist_smul_left c₁.ne_zero, absCosDist_smul_right c₂.ne_zero])
    p q

/-- Evaluation of `InnerProductGeometry.absCosDistProj` on representatives `Projectivization.mk`. -/
@[simp]
theorem absCosDistProj_mk {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    absCosDistProj (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) =
      absCosDist u v :=
  rfl

/-- Symmetry of `InnerProductGeometry.absCosDistProj`. -/
theorem absCosDistProj_comm (p q : ℙ ℝ E) :
    absCosDistProj p q = absCosDistProj q p := by
  induction p with | h u hu =>
  induction q with | h v hv =>
  exact absCosDist_comm u v

/-- `InnerProductGeometry.absCosDistProj` is nonnegative. -/
theorem absCosDistProj_nonneg (p q : ℙ ℝ E) :
    0 ≤ absCosDistProj p q := by
  induction p with | h u hu =>
  induction q with | h v hv =>
  exact absCosDist_nonneg u v

/-- `InnerProductGeometry.absCosDistProj` is bounded above by `1`. -/
theorem absCosDistProj_le_one (p q : ℙ ℝ E) :
    absCosDistProj p q ≤ 1 := by
  induction p with | h u hu =>
  induction q with | h v hv =>
  exact absCosDist_le_one u v

/-- Self-distance under `InnerProductGeometry.absCosDistProj` vanishes. -/
@[simp]
theorem absCosDistProj_self (p : ℙ ℝ E) :
    absCosDistProj p p = 0 := by
  induction p with | h u hu =>
  exact absCosDist_self hu

/-- Point separation for `InnerProductGeometry.absCosDistProj`: two lines have distance `0` if
and only if they coincide in `ℙ ℝ E`. -/
theorem absCosDistProj_eq_zero_iff (p q : ℙ ℝ E) :
    absCosDistProj p q = 0 ↔ p = q := by
  induction p with | h u hu =>
  induction q with | h v hv =>
  rw [absCosDistProj_mk, absCosDist_eq_zero_iff, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨-, -, c, hc, rfl⟩
    refine ⟨c⁻¹, ?_⟩
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at ha
      exact hu ha.symm
    refine ⟨hu, hv, a⁻¹, inv_ne_zero ha0, ?_⟩
    rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]

end Projective

end InnerProductGeometry

namespace ProbabilityTheory

open MeasureTheory _root_.ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

section ConstantAndZeroMean

/-- The all-ones vector `(1, ..., 1)` in `EuclideanSpace ℝ ι`. -/
def onesVec (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

section
variable {ι : Type*}

/-- Definitional unfolding of `ProbabilityTheory.onesVec`. -/
theorem onesVec_def :
    onesVec ι = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.onesVec`. -/
@[simp, grind =]
theorem onesVec_apply (i : ι) :
    onesVec ι i = 1 := rfl

/-- The squared Euclidean norm of `ProbabilityTheory.onesVec ι` equals `Fintype.card ι`. -/
theorem norm_sq_onesVec [Fintype ι] :
    ‖onesVec ι‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [onesVec_apply]

/-- Over a nonempty index type, `ProbabilityTheory.onesVec ι` is nonzero. -/
theorem onesVec_ne_zero [Nonempty ι] :
    onesVec ι ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h
  simp [onesVec_apply] at hi

end

/-- Constant vector `i ↦ c` in `EuclideanSpace ℝ ι`. -/
def constLp (ι : Type*) (c : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ ↦ c)

section
variable {ι : Type*}

/-- Definitional unfolding of `ProbabilityTheory.constLp`. -/
theorem constLp_def (c : ℝ) :
    constLp ι c = WithLp.toLp 2 (fun _ ↦ c) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.constLp`. -/
@[simp, grind =]
theorem constLp_apply (c : ℝ) (i : ι) :
    constLp ι c i = c := rfl

/-- `ProbabilityTheory.constLp ι 0` is the zero vector. -/
theorem constLp_zero :
    constLp ι 0 = 0 := by
  ext i
  simp [constLp_apply]

/-- Additivity of `ProbabilityTheory.constLp`. -/
theorem constLp_add (c₁ c₂ : ℝ) :
    constLp ι (c₁ + c₂) = constLp ι c₁ + constLp ι c₂ := by
  ext i
  simp [constLp_apply]

/-- Scalar homogeneity of `ProbabilityTheory.constLp`. -/
theorem constLp_smul (a c : ℝ) :
    constLp ι (a * c) = a • constLp ι c := by
  ext i
  simp [constLp_apply]

/-- `ProbabilityTheory.constLp ι c` equals `c • ProbabilityTheory.onesVec ι`. -/
theorem constLp_eq_smul_onesVec (c : ℝ) :
    constLp ι c = c • onesVec ι := by
  ext i
  simp [constLp_apply, onesVec_apply]

end

/-- Hyperplane of zero-mean vectors `(ℝ ∙ onesVec ι)ᗮ` in `EuclideanSpace ℝ ι`. -/
def zeroMeanSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (ℝ ∙ onesVec ι)ᗮ

section
variable {ι : Type*} [Fintype ι]

/-- Definitional unfolding of `ProbabilityTheory.zeroMeanSubspace`. -/
theorem zeroMeanSubspace_def :
    zeroMeanSubspace ι = (ℝ ∙ onesVec ι)ᗮ := rfl

/-- Membership in `ProbabilityTheory.zeroMeanSubspace` via orthogonality to
`ProbabilityTheory.onesVec`. -/
theorem mem_zeroMeanSubspace_iff_inner_onesVec (X : EuclideanSpace ℝ ι) :
    X ∈ zeroMeanSubspace ι ↔ ⟪onesVec ι, X⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

/-- Membership in `ProbabilityTheory.zeroMeanSubspace` via vanishing coordinate sum. -/
theorem mem_zeroMeanSubspace_iff_sum (X : EuclideanSpace ℝ ι) :
    X ∈ zeroMeanSubspace ι ↔ ∑ i, X i = 0 := by
  rw [mem_zeroMeanSubspace_iff_inner_onesVec, PiLp.inner_apply]
  simp [onesVec_apply]

/-- Membership in `ProbabilityTheory.zeroMeanSubspace` via vanishing empirical mean. -/
theorem mem_zeroMeanSubspace_iff_sampleMean (X : EuclideanSpace ℝ ι) :
    X ∈ zeroMeanSubspace ι ↔ sampleMean (WithLp.ofLp X) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [mem_zeroMeanSubspace_iff_sum]
  · rw [mem_zeroMeanSubspace_iff_sum, sampleMean_apply, div_eq_zero_iff,
      or_iff_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Over a nonempty finite index type, `ProbabilityTheory.zeroMeanSubspace ι` has dimension
`Fintype.card ι - 1`. -/
theorem finrank_zeroMeanSubspace [Nonempty ι] :
    Module.finrank ℝ (zeroMeanSubspace ι) = Fintype.card ι - 1 := by
  have hsum := (ℝ ∙ onesVec ι).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (onesVec_ne_zero (ι := ι)), finrank_euclideanSpace,
    ← zeroMeanSubspace_def] at hsum
  omega

/-- Constant empirical-mean vector `constLp ι (sampleMean (WithLp.ofLp X))` in
`EuclideanSpace ℝ ι`. -/
def meanLp (X : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  constLp ι (sampleMean (WithLp.ofLp X))

/-- Definitional unfolding of `ProbabilityTheory.meanLp`. -/
theorem meanLp_def (X : EuclideanSpace ℝ ι) :
    meanLp X = constLp ι (sampleMean (WithLp.ofLp X)) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.meanLp`. -/
@[simp, grind =]
theorem meanLp_apply (X : EuclideanSpace ℝ ι) (i : ι) :
    meanLp X i = sampleMean (WithLp.ofLp X) := rfl

/-- Centered vector `WithLp.toLp 2 (centerVec (WithLp.ofLp X))` in `EuclideanSpace ℝ ι`. -/
def centerLp (X : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (centerVec (WithLp.ofLp X))

/-- Definitional unfolding of `ProbabilityTheory.centerLp`. -/
theorem centerLp_def (X : EuclideanSpace ℝ ι) :
    centerLp X = WithLp.toLp 2 (centerVec (WithLp.ofLp X)) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.centerLp`. -/
@[simp, grind =]
theorem centerLp_apply (X : EuclideanSpace ℝ ι) (i : ι) :
    centerLp X i = X i - sampleMean (WithLp.ofLp X) := rfl

/-- `ProbabilityTheory.centerLp X` equals `X - ProbabilityTheory.meanLp X`. -/
theorem centerLp_eq_sub_meanLp (X : EuclideanSpace ℝ ι) :
    centerLp X = X - meanLp X := by
  ext i
  simp [centerLp_apply, meanLp_apply]

/-- `ProbabilityTheory.centerLp X` lies in `ProbabilityTheory.zeroMeanSubspace ι`. -/
theorem centerLp_mem_zeroMeanSubspace (X : EuclideanSpace ℝ ι) :
    centerLp X ∈ zeroMeanSubspace ι := by
  rw [mem_zeroMeanSubspace_iff_sum]
  simpa [centerLp_def] using sum_centerVec (WithLp.ofLp X)

/-- `ProbabilityTheory.centerLp X` is the orthogonal projection of `X` onto
`ProbabilityTheory.zeroMeanSubspace ι`. -/
theorem centerLp_eq_starProjection (X : EuclideanSpace ℝ ι) :
    centerLp X = (zeroMeanSubspace ι).starProjection X := by
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal (centerLp_mem_zeroMeanSubspace X) ?_
  rw [centerLp_eq_sub_meanLp, sub_sub_cancel, meanLp_def, constLp_eq_smul_onesVec,
    zeroMeanSubspace_def]
  exact (ℝ ∙ onesVec ι).le_orthogonal_orthogonal
    (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

/-- The Euclidean norm of `ProbabilityTheory.centerLp X` equals `centeredL2Norm (WithLp.ofLp X)`. -/
theorem norm_centerLp_eq_centeredL2Norm (X : EuclideanSpace ℝ ι) :
    ‖centerLp X‖ = centeredL2Norm (WithLp.ofLp X) := by
  rw [centerLp_def, EuclideanSpace.norm_eq, centeredL2Norm_apply]
  simp [Real.norm_eq_abs]

/-- `ProbabilityTheory.centerLp X = 0` holds if and only if all coordinates of `X` are equal. -/
theorem centerLp_eq_zero_iff (X : EuclideanSpace ℝ ι) :
    centerLp X = 0 ↔ ∀ i j, X i = X j := by
  rw [← norm_eq_zero, norm_centerLp_eq_centeredL2Norm, centeredL2Norm_eq_zero_iff_const]

/-- `ProbabilityTheory.centerLp X ≠ 0` holds if and only if `X` takes at least two distinct
coordinate values. -/
theorem centerLp_ne_zero_iff_exists_ne (X : EuclideanSpace ℝ ι) :
    centerLp X ≠ 0 ↔ ∃ i j, X i ≠ X j := by
  have h := not_congr (centerLp_eq_zero_iff X)
  push Not at h
  exact h

/-- `ProbabilityTheory.centerLp` annihilates constant vectors. -/
theorem centerLp_const (c : ℝ) :
    centerLp (constLp ι c) = 0 := by
  ext i
  have h : centerVec (fun _ : ι ↦ c) = 0 := centerVec_const c
  simpa [centerLp_def, constLp_def] using congrFun h i

/-- `ProbabilityTheory.centerLp` is invariant under adding a constant vector. -/
theorem centerLp_add_const (X : EuclideanSpace ℝ ι) (c : ℝ) :
    centerLp (X + constLp ι c) = centerLp X := by
  ext i
  have h := congrFun (centerVec_add_const (WithLp.ofLp X) c) i
  simpa [centerLp_def, constLp_def] using h

/-- `ProbabilityTheory.centerLp` commutes with scalar multiplication. -/
theorem centerLp_const_smul (c : ℝ) (X : EuclideanSpace ℝ ι) :
    centerLp (c • X) = c • centerLp X := by
  ext i
  have h := congrFun (centerVec_const_mul c (WithLp.ofLp X)) i
  simpa [centerLp_def] using h

/-- `ProbabilityTheory.centerLp` commutes with negation. -/
theorem centerLp_neg (X : EuclideanSpace ℝ ι) :
    centerLp (-X) = -centerLp X := by
  simpa using centerLp_const_smul (-1) X

/-- `ProbabilityTheory.centerLp X = X` holds if and only if `X` belongs to
`ProbabilityTheory.zeroMeanSubspace ι`. -/
theorem centerLp_eq_self_iff_mem_zeroMeanSubspace (X : EuclideanSpace ℝ ι) :
    centerLp X = X ↔ X ∈ zeroMeanSubspace ι := by
  rw [centerLp_eq_sub_meanLp, sub_eq_self, mem_zeroMeanSubspace_iff_sampleMean, meanLp_def]
  constructor
  · intro h
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact sampleMean_of_isEmpty _
    · simpa [constLp_apply] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h
  · intro h
    rw [h, constLp_zero]

/-- Inner product of two centered vectors `centerLp X` and `centerLp Y` expressed as a finite sum.
-/
theorem inner_centerLp (X Y : EuclideanSpace ℝ ι) :
    ⟪centerLp X, centerLp Y⟫ =
      ∑ i, centerVec (WithLp.ofLp X) i * centerVec (WithLp.ofLp Y) i := by
  simp [PiLp.inner_apply, centerLp_def, mul_comm]

end

end ConstantAndZeroMean

section UniformMeasure

/-- Uniform empirical measure `(Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i : ι, Measure.dirac i` on a finite
measurable space. -/
def uniformFinMeasure (ι : Type*) [Fintype ι] [MeasurableSpace ι] : Measure ι :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i : ι, Measure.dirac i

section
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]

/-- Definitional unfolding of `ProbabilityTheory.uniformFinMeasure`. -/
theorem uniformFinMeasure_def :
    uniformFinMeasure ι = (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i : ι, Measure.dirac i := rfl

/-- On any nonempty finite measurable space, `ProbabilityTheory.uniformFinMeasure ι` is a
probability measure. -/
theorem isProbabilityMeasure_uniformFinMeasure [Nonempty ι] :
    IsProbabilityMeasure (uniformFinMeasure ι) where
  measure_univ := by
    rw [uniformFinMeasure_def, smul_apply, sum_apply, smul_eq_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Measure.dirac_apply_of_mem (Set.mem_univ _)]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

variable [DiscreteMeasurableSpace ι]

/-- Integration against `ProbabilityTheory.uniformFinMeasure ι` equals the empirical sample mean.
-/
theorem integral_uniformFinMeasure (f : ι → ℝ) :
    ∫ i, f i ∂uniformFinMeasure ι = sampleMean f := by
  rw [uniformFinMeasure_def, integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, sampleMean_apply, div_eq_inv_mul]
  congr 1
  simp [integral_dirac]

/-- Covariance under `ProbabilityTheory.uniformFinMeasure ι` equals the empirical average product
of centered coordinates. -/
theorem covariance_uniformFinMeasure (X Y : ι → ℝ) :
    cov[X, Y; uniformFinMeasure ι] =
      (∑ i, centerVec X i * centerVec Y i) / (Fintype.card ι : ℝ) := by
  rw [covariance]
  simp_rw [integral_uniformFinMeasure, ← centerVec_apply]
  rw [sampleMean_apply]

/-- Variance under `ProbabilityTheory.uniformFinMeasure ι` equals `centeredL2Norm X ^ 2 / |ι|`. -/
theorem variance_uniformFinMeasure (X : ι → ℝ) :
    Var[X; uniformFinMeasure ι] = centeredL2Norm X ^ 2 / (Fintype.card ι : ℝ) := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable]
  simp_rw [integral_uniformFinMeasure, ← centerVec_apply]
  rw [sampleMean_apply, sum_sq_centerVec]

/-- Pearson correlation under `ProbabilityTheory.uniformFinMeasure ι` equals the empirical cosine
similarity of the centered vectors. -/
theorem pearsonCorr_uniformFinMeasure (X Y : ι → ℝ) :
    pearsonCorr X Y (uniformFinMeasure ι) =
      (∑ i, centerVec X i * centerVec Y i) / (centeredL2Norm X * centeredL2Norm Y) := by
  rw [pearsonCorr_def, covariance_uniformFinMeasure, variance_uniformFinMeasure,
    variance_uniformFinMeasure]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (centeredL2Norm_nonneg X), Real.sqrt_sq (centeredL2Norm_nonneg Y),
      div_mul_div_comm, Real.mul_self_sqrt hcard_pos.le]
    exact div_div_div_cancel_right₀ hcard _ _

end

end UniformMeasure

section AbsCorrDist

variable {ι : Type*} [Fintype ι]

/-- Absolute correlation distance $d_{|\mathrm{corr}|}(X, Y) = 1 - |\langle X - \bar{X},
Y - \bar{Y} \rangle / (\|X - \bar{X}\| \cdot \|Y - \bar{Y}\|)|$ between two finite sample vectors
in `EuclideanSpace ℝ ι`, returning $1$ when either vector is constant. -/
def absCorrDist (X Y : EuclideanSpace ℝ ι) : ℝ :=
  InnerProductGeometry.absCosDist (centerLp X) (centerLp Y)

/-- Definitional formula for `ProbabilityTheory.absCorrDist` matching the centered inner-product
expression. -/
theorem absCorrDist_def (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X Y = 1 - |⟪X - meanLp X, Y - meanLp Y⟫ / (‖X - meanLp X‖ * ‖Y - meanLp Y‖)| := by
  rw [absCorrDist, InnerProductGeometry.absCosDist_def,
    centerLp_eq_sub_meanLp, centerLp_eq_sub_meanLp]

/-- Bridge expressing `ProbabilityTheory.absCorrDist` as `InnerProductGeometry.absCosDist` of the
centered vectors. -/
theorem absCorrDist_eq_absCosDist (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X Y = InnerProductGeometry.absCosDist (centerLp X) (centerLp Y) := rfl

/-- Expression of `ProbabilityTheory.absCorrDist` in terms of the unoriented angle between centered
vectors. -/
theorem absCorrDist_eq_one_sub_abs_cos_angle (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X Y =
      1 - |Real.cos (_root_.InnerProductGeometry.angle (centerLp X) (centerLp Y))| := by
  rw [absCorrDist_eq_absCosDist, InnerProductGeometry.absCosDist_eq_one_sub_abs_cos_angle]

/-- Bridge identifying `ProbabilityTheory.absCorrDist` with `1 - |pearsonCorr|` under the uniform
empirical measure `ProbabilityTheory.uniformFinMeasure ι`. -/
theorem absCorrDist_eq_one_sub_abs_pearsonCorr [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X Y =
      1 - |pearsonCorr (WithLp.ofLp X) (WithLp.ofLp Y) (uniformFinMeasure ι)| := by
  rw [absCorrDist_eq_absCosDist, InnerProductGeometry.absCosDist_def,
    pearsonCorr_uniformFinMeasure, inner_centerLp,
    norm_centerLp_eq_centeredL2Norm, norm_centerLp_eq_centeredL2Norm]

/-- Symmetry of `ProbabilityTheory.absCorrDist`. -/
theorem absCorrDist_comm (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X Y = absCorrDist Y X :=
  InnerProductGeometry.absCosDist_comm _ _

/-- `ProbabilityTheory.absCorrDist` is nonnegative. -/
theorem absCorrDist_nonneg (X Y : EuclideanSpace ℝ ι) :
    0 ≤ absCorrDist X Y :=
  InnerProductGeometry.absCosDist_nonneg _ _

/-- `ProbabilityTheory.absCorrDist` is bounded above by `1`. -/
theorem absCorrDist_le_one (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X Y ≤ 1 :=
  InnerProductGeometry.absCosDist_le_one _ _

/-- `ProbabilityTheory.absCorrDist` lies in `[0, 1]`. -/
theorem absCorrDist_mem_Icc (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X Y ∈ Set.Icc 0 1 :=
  InnerProductGeometry.absCosDist_mem_Icc _ _

/-- Any nonconstant vector has zero absolute correlation distance from itself. -/
theorem absCorrDist_self_of_exists_ne {X : EuclideanSpace ℝ ι} (hX : ∃ i j, X i ≠ X j) :
    absCorrDist X X = 0 := by
  rw [absCorrDist_eq_absCosDist]
  exact InnerProductGeometry.absCosDist_self ((centerLp_ne_zero_iff_exists_ne X).mpr hX)

/-- Any constant vector on the left has absolute correlation distance `1`. -/
@[simp, grind =]
theorem absCorrDist_const_left (c : ℝ) (Y : EuclideanSpace ℝ ι) :
    absCorrDist (constLp ι c) Y = 1 := by
  rw [absCorrDist_eq_absCosDist, centerLp_const, InnerProductGeometry.absCosDist_zero_left]

/-- Any constant vector on the right has absolute correlation distance `1`. -/
@[simp, grind =]
theorem absCorrDist_const_right (X : EuclideanSpace ℝ ι) (c : ℝ) :
    absCorrDist X (constLp ι c) = 1 := by
  rw [absCorrDist_eq_absCosDist, centerLp_const, InnerProductGeometry.absCosDist_zero_right]

/-- The zero vector on the left has absolute correlation distance `1`. -/
@[simp, grind =]
theorem absCorrDist_zero_left (Y : EuclideanSpace ℝ ι) :
    absCorrDist 0 Y = 1 := by
  rw [← constLp_zero, absCorrDist_const_left]

/-- The zero vector on the right has absolute correlation distance `1`. -/
@[simp, grind =]
theorem absCorrDist_zero_right (X : EuclideanSpace ℝ ι) :
    absCorrDist X 0 = 1 := by
  rw [← constLp_zero, absCorrDist_const_right]

/-- Negating the left vector preserves `ProbabilityTheory.absCorrDist`. -/
@[simp, grind =]
theorem absCorrDist_neg_left (X Y : EuclideanSpace ℝ ι) :
    absCorrDist (-X) Y = absCorrDist X Y := by
  rw [absCorrDist_eq_absCosDist, centerLp_neg, InnerProductGeometry.absCosDist_neg_left,
    absCorrDist_eq_absCosDist]

/-- Negating the right vector preserves `ProbabilityTheory.absCorrDist`. -/
@[simp, grind =]
theorem absCorrDist_neg_right (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X (-Y) = absCorrDist X Y := by
  rw [absCorrDist_eq_absCosDist, centerLp_neg, InnerProductGeometry.absCosDist_neg_right,
    absCorrDist_eq_absCosDist]

/-- Adding a constant vector on the left preserves `ProbabilityTheory.absCorrDist`. -/
@[simp, grind =]
theorem absCorrDist_add_const_left (X : EuclideanSpace ℝ ι) (c : ℝ) (Y : EuclideanSpace ℝ ι) :
    absCorrDist (X + constLp ι c) Y = absCorrDist X Y := by
  rw [absCorrDist_eq_absCosDist, centerLp_add_const, absCorrDist_eq_absCosDist]

/-- Adding a constant vector on the right preserves `ProbabilityTheory.absCorrDist`. -/
@[simp, grind =]
theorem absCorrDist_add_const_right (X Y : EuclideanSpace ℝ ι) (c : ℝ) :
    absCorrDist X (Y + constLp ι c) = absCorrDist X Y := by
  rw [absCorrDist_eq_absCosDist, centerLp_add_const, absCorrDist_eq_absCosDist]

/-- Rescaling the left vector by a nonzero scalar preserves `ProbabilityTheory.absCorrDist`. -/
theorem absCorrDist_const_smul_left {a : ℝ} (ha : a ≠ 0) (X Y : EuclideanSpace ℝ ι) :
    absCorrDist (a • X) Y = absCorrDist X Y := by
  rw [absCorrDist_eq_absCosDist, centerLp_const_smul,
    InnerProductGeometry.absCosDist_smul_left ha, absCorrDist_eq_absCosDist]

/-- Rescaling the right vector by a nonzero scalar preserves `ProbabilityTheory.absCorrDist`. -/
theorem absCorrDist_const_smul_right {b : ℝ} (hb : b ≠ 0) (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X (b • Y) = absCorrDist X Y := by
  rw [absCorrDist_eq_absCosDist, centerLp_const_smul,
    InnerProductGeometry.absCosDist_smul_right hb, absCorrDist_eq_absCosDist]

/-- Nonzero affine invariance of `ProbabilityTheory.absCorrDist` in the left argument. -/
theorem absCorrDist_affine_left {a : ℝ} (ha : a ≠ 0) (c : ℝ) (X Y : EuclideanSpace ℝ ι) :
    absCorrDist (a • X + constLp ι c) Y = absCorrDist X Y := by
  rw [absCorrDist_add_const_left, absCorrDist_const_smul_left ha]

/-- Nonzero affine invariance of `ProbabilityTheory.absCorrDist` in the right argument. -/
theorem absCorrDist_affine_right {b : ℝ} (hb : b ≠ 0) (d : ℝ) (X Y : EuclideanSpace ℝ ι) :
    absCorrDist X (b • Y + constLp ι d) = absCorrDist X Y := by
  rw [absCorrDist_add_const_right, absCorrDist_const_smul_right hb]

/-- `ProbabilityTheory.absCorrDist X Y = 0` holds if and only if `X` is nonconstant and `Y` is a
nondegenerate affine transformation of `X`. -/
theorem absCorrDist_eq_zero_iff {X Y : EuclideanSpace ℝ ι} :
    absCorrDist X Y = 0 ↔
      (∃ i j, X i ≠ X j) ∧ ∃ a b : ℝ, a ≠ 0 ∧ Y = a • X + constLp ι b := by
  constructor
  · intro h0
    rw [absCorrDist_eq_absCosDist, InnerProductGeometry.absCosDist_eq_zero_iff] at h0
    rcases h0 with ⟨hX0, -, a, ha, hY_eq⟩
    refine ⟨(centerLp_ne_zero_iff_exists_ne X).mp hX0,
      a, sampleMean (WithLp.ofLp Y) - a * sampleMean (WithLp.ofLp X), ha, ?_⟩
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hY_eq
    simp only [centerLp_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, constLp_apply] at hi ⊢
    linarith
  · rintro ⟨hXne, a, b, ha, rfl⟩
    rw [absCorrDist_affine_right ha b, absCorrDist_self_of_exists_ne hXne]

/-- `ProbabilityTheory.absCorrDist X Y = 1` holds if and only if the centered vectors `centerLp X`
and `centerLp Y` are orthogonal. -/
theorem absCorrDist_eq_one_iff {X Y : EuclideanSpace ℝ ι} :
    absCorrDist X Y = 1 ↔ ⟪centerLp X, centerLp Y⟫ = 0 := by
  rw [absCorrDist_eq_absCosDist, InnerProductGeometry.absCosDist_eq_one_iff]

/-- On zero-mean vectors, `ProbabilityTheory.absCorrDist` coincides with
`InnerProductGeometry.absCosDist`. -/
theorem absCorrDist_of_mem_zeroMeanSubspace {X Y : EuclideanSpace ℝ ι}
    (hX : X ∈ zeroMeanSubspace ι) (hY : Y ∈ zeroMeanSubspace ι) :
    absCorrDist X Y = InnerProductGeometry.absCosDist X Y := by
  rw [absCorrDist_eq_absCosDist,
    (centerLp_eq_self_iff_mem_zeroMeanSubspace X).mpr hX,
    (centerLp_eq_self_iff_mem_zeroMeanSubspace Y).mpr hY]

/-- On unit vectors in `ProbabilityTheory.zeroMeanSubspace ι`, `ProbabilityTheory.absCorrDist X Y`
simplifies to `1 - |⟪X, Y⟫|`. -/
theorem absCorrDist_of_mem_zeroMeanSubspace_of_norm_eq_one {X Y : EuclideanSpace ℝ ι}
    (hX : X ∈ zeroMeanSubspace ι) (hY : Y ∈ zeroMeanSubspace ι) (hXn : ‖X‖ = 1) (hYn : ‖Y‖ = 1) :
    absCorrDist X Y = 1 - |⟪X, Y⟫| := by
  rw [absCorrDist_of_mem_zeroMeanSubspace hX hY,
    InnerProductGeometry.absCosDist_of_norm_eq_one hXn hYn]

end AbsCorrDist

end ProbabilityTheory

end Papers.arxiv_2202_04778
