module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Christian, "Initial Orbit
   Determination from Only Heading Measurements", arXiv:2210.10120,
   https://arxiv.org/abs/2210.10120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10120.KeplerHodograph

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Orbital Plane and Circular-Orbit Initial Guess (`arXiv:2210.10120`, Sections 3.1–3.2.1)

Formalizes Section 3.1 (*"Finding the Orbital Plane"*, Equations 22–26) and Section 3.2.1
(*"Selecting an Initial Guess"*, Equations 27–32) of John A. Christian, *"Initial Orbit
Determination from Only Heading Measurements"* (`arXiv:2210.10120v1`):

1. **Orbital plane null-space equation and two-heading plane determination (Section 3.1,
   Equation 22)**:
   - `headingObservationMatrix`, `fourHeadingMatrix`: stacked $m \times 3$ (and $4 \times 3$)
     observation matrix whose rows are the transpose heading vectors $\mathbf{s}_i^T$.
   - `headingObservationMatrix_mulVec_eq_zero_iff`, `fourHeadingMatrix_mulVec_orbitNormal`,
     `sum_sq_inner_heading_orbitNormal`: the null-space equation
     $[\mathbf{s}_1, \mathbf{s}_2, \mathbf{s}_3, \mathbf{s}_4]^T \hat{\mathbf{w}} = \mathbf{0}$
     (Equation 22) and exact vanishing of the least-squares objective on the true orbit normal
     $\hat{\mathbf{w}}$.
   - `cross3_inPlane_eq_smul_normal`, `norm_inv_smul_cross3_headings_eq_normal_or_neg`: any two
     non-collinear heading vectors in the orbital plane span the plane and determine the unit orbit
     normal $\pm\hat{\mathbf{w}}$ via their normalized cross product.

2. **Intermediate orthonormal frame $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}\}$ and
   rotation matrix $\mathbf{T} \in \mathrm{SO}(3)$ (Section 3.1, Equations 23–26)**:
   - `intermediateBasisB`, `intermediateBasisA`: Equation (23):
     $$\hat{\mathbf{b}} = \frac{\mathbf{s}_i \times \hat{\mathbf{w}}}{\|\mathbf{s}_i \times
       \hat{\mathbf{w}}\|}, \qquad
       \hat{\mathbf{a}} = \hat{\mathbf{b}} \times \hat{\mathbf{w}}.$$
   - `norm_cross3_eq_norm_of_inner_eq_zero`, `intermediateBasis_isRightHandedFrame3`:
     well-definedness ($\|\mathbf{s}_i \times \hat{\mathbf{w}}\| = \|\mathbf{s}_i\| \neq 0$) and
     proof that $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}\}$ is a right-handed
     orthonormal frame.
   - `frameRotationMatrix`, `toIntermediateFrame`, `fromIntermediateFrame`,
     `frameRotationMatrix_mem_SO3`: the rotation matrix
     $\mathbf{T} = [\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}]^T \in \mathrm{SO}(3)$
     (Equation 24), in-plane coordinate projection
     $\mathbf{s}'_i = \mathbf{T}\mathbf{s}_i = [s'_{i_1}, s'_{i_2}, 0]^T$ and
     $\mathbf{c}' = \mathbf{T}\mathbf{c} = [c'_1, c'_2, 0]^T$ (Equation 25), and inverse center
     recovery $\mathbf{c} = \mathbf{T}^T\mathbf{c}' = c'_1\hat{\mathbf{a}} + c'_2\hat{\mathbf{b}}$
     (Equation 26, ).
   - `inner_toIntermediateFrame`, `norm_toIntermediateFrame`,
     `inner_intermediateNormal_cross3_toIntermediateFrame`: $\mathrm{SO}(3)$ invariance of inner
     products, norms, and scalar triple products under $\mathbf{T}$.

3. **Circular-orbit initial guess (Section 3.2.1, Equations 27–32)**:
   - `circularAnomalies_eq`: for a circular orbit ($e = 0$), $\beta_i = \theta_i = E_i = M_i$ for
     all $\theta_i \in (-\pi, \pi]$.
   - `circularOrbitalPeriod`, `circularTimeToAngleRatio_chain`, `circularRadius_cubed`,
     `circularSemiMajorAxis_eq`, `initialGuessRadius`, `initialGuessRadius_cubed_eq`: Equations
     (27)–(29) deriving $R_0 = [\mu(\beta_j - \beta_i)/(t_j - t_i)]^{1/3}$ from Kepler's second and
     third laws.
   - `headingAngleDiff`, `headingAngleDiffPos`, `headingAngleDiff_toIntermediateFrame`,
     `headingAngleDiff_headingDirection`: Equation (30) computing $\beta_j - \beta_i =
     \mathrm{atan2}(\hat{\mathbf{w}}^T(\mathbf{s}'_i \times \mathbf{s}'_j), \mathbf{s}'^T_i
     \mathbf{s}'_j)$.
   - `hodographParamVec`, `initialGuessParamVec`: parameter vector
     $\mathbf{x} = [R, c'_1, c'_2]^T$ (Equation 31, ) and initial guess
     $\mathbf{x}^{(0)} = [R_0, 0, 0]^T$ (Equation 32, ).
-/

public section

namespace Papers.arxiv_2210_10120

open InnerProductGeometry Matrix Real Set
open scoped InnerProductSpace Matrix Real

/-! ### Section 3.1: Finding the Orbital Plane (Equations 22–26) -/

/-- Stacked $m \times 3$ heading observation matrix whose $i$-th row is $\mathbf{s}_i^T$
(`main.tex:274–282`, Equation 22). -/
def headingObservationMatrix {m : ℕ} (s : Fin m → Vec3) : Matrix (Fin m) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (s i) j

/-- Unfolding lemma for entries of `headingObservationMatrix`. -/
@[simp, grind =]
theorem headingObservationMatrix_apply {m : ℕ} (s : Fin m → Vec3) (i : Fin m) (j : Fin 3) :
    headingObservationMatrix s i j = (s i) j := by
  rfl

/-- Four-observation $4 \times 3$ heading matrix
$\begin{bmatrix} \mathbf{s}_1^T \\ \mathbf{s}_2^T \\ \mathbf{s}_3^T \\ \mathbf{s}_4^T \end{bmatrix}$
of Equation (22) (`main.tex:275–282`). -/
abbrev fourHeadingMatrix (s : Fin 4 → Vec3) : Matrix (Fin 4) (Fin 3) ℝ :=
  headingObservationMatrix s

/-- The $i$-th entry of $(\text{headingObservationMatrix } s)\,\mathbf{w}$ equals the Euclidean
inner product $\mathbf{s}_i^T \mathbf{w} = \langle \mathbf{s}_i, \mathbf{w} \rangle_{\mathbb{R}}$
(`main.tex:274–282`, Equation 22). -/
theorem headingObservationMatrix_mulVec_apply {m : ℕ} (s : Fin m → Vec3) (w : Vec3) (i : Fin m) :
    (headingObservationMatrix s *ᵥ w) i = ⟪s i, w⟫_ℝ := by
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

/-- Null-space characterization of Equation (22) (`main.tex:274–283`):
$[\mathbf{s}_1, \dots, \mathbf{s}_m]^T \mathbf{w} = \mathbf{0}$ if and only if
$\mathbf{s}_i^T \mathbf{w} = 0$ for every heading observation $i$. -/
theorem headingObservationMatrix_mulVec_eq_zero_iff {m : ℕ} (s : Fin m → Vec3) (w : Vec3) :
    headingObservationMatrix s *ᵥ w = 0 ↔ ∀ i : Fin m, ⟪s i, w⟫_ℝ = 0 := by
  rw [funext_iff]
  simp [headingObservationMatrix_mulVec_apply]

/-- Every heading vector $\mathbf{s}_i \propto \mathbf{v}(\theta_i)$ of a Keplerian orbit in the
perifocal frame $\{\hat{\mathbf{p}}, \hat{\mathbf{q}}, \hat{\mathbf{w}}\}$ is orthogonal to the
orbit normal $\hat{\mathbf{w}}$ (`main.tex:273–274`). -/
theorem inner_heading_orbitNormal_eq_zero {μ h e : ℝ} {p q w s : Vec3}
    (hf : IsRightHandedFrame3 p q w) (θ : ℝ)
    (hs : IsScaleProportional s (perifocalVelocity μ h e p q θ)) :
    ⟪s, w⟫_ℝ = 0 := by
  rcases isScaleProportional_iff.mp hs with ⟨α, _, rfl⟩
  rw [real_inner_comm, inner_smul_right, (inner_w_hodographCenter_and_velocity hf θ).2, mul_zero]

/-- **Equation (22)** (`main.tex:275–282`): for any $m$ heading observations
$\{\mathbf{s}_i\}_{i=1}^m$ along a Keplerian orbit with unit orbit normal $\hat{\mathbf{w}}$,
$\hat{\mathbf{w}}$ lies in the exact null space of `headingObservationMatrix s`:
$$\begin{bmatrix} \mathbf{s}_1^T \\ \vdots \\ \mathbf{s}_m^T \end{bmatrix} \hat{\mathbf{w}}
  = \mathbf{0}_{m \times 1}.$$ -/
theorem headingObservationMatrix_mulVec_orbitNormal {m : ℕ} {μ h e : ℝ} {p q w : Vec3}
    (hf : IsRightHandedFrame3 p q w) (θ : Fin m → ℝ) (s : Fin m → Vec3)
    (hs : ∀ i, IsScaleProportional (s i) (perifocalVelocity μ h e p q (θ i))) :
    headingObservationMatrix s *ᵥ w = 0 := by
  rw [headingObservationMatrix_mulVec_eq_zero_iff]
  intro i
  exact inner_heading_orbitNormal_eq_zero hf (θ i) (hs i)

/-- Specialization of Equation (22) to four heading measurements $\{\mathbf{s}_i\}_{i=1}^4$
(`main.tex:275–282`). -/
theorem fourHeadingMatrix_mulVec_orbitNormal {μ h e : ℝ} {p q w : Vec3}
    (hf : IsRightHandedFrame3 p q w) (θ : Fin 4 → ℝ) (s : Fin 4 → Vec3)
    (hs : ∀ i, IsScaleProportional (s i) (perifocalVelocity μ h e p q (θ i))) :
    fourHeadingMatrix s *ᵥ w = 0 :=
  headingObservationMatrix_mulVec_orbitNormal hf θ s hs

/-- The true orbit normal $\hat{\mathbf{w}}$ achieves the global minimum $0$ of the least-squares
objective $\sum_{i=1}^m (\mathbf{s}_i^T \mathbf{u})^2 \ge 0$ (`main.tex:274–283`). -/
theorem sum_sq_inner_heading_orbitNormal {m : ℕ} {μ h e : ℝ} {p q w : Vec3}
    (hf : IsRightHandedFrame3 p q w) (θ : Fin m → ℝ) (s : Fin m → Vec3)
    (hs : ∀ i, IsScaleProportional (s i) (perifocalVelocity μ h e p q (θ i))) :
    (∑ i : Fin m, ⟪s i, w⟫_ℝ ^ 2) = 0 ∧
      ∀ u : Vec3, (∑ i : Fin m, ⟪s i, w⟫_ℝ ^ 2) ≤ ∑ i : Fin m, ⟪s i, u⟫_ℝ ^ 2 := by
  have hzero : (∑ i : Fin m, ⟪s i, w⟫_ℝ ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [inner_heading_orbitNormal_eq_zero hf (θ i) (hs i), sq_eq_zero_iff]
  refine ⟨hzero, fun u ↦ ?_⟩
  rw [hzero]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Any two vectors $\mathbf{s}_1, \mathbf{s}_2$ lying in the orbital plane orthogonal to a unit
normal $\hat{\mathbf{w}}$ have cross product $\mathbf{s}_1 \times \mathbf{s}_2 =
\langle \hat{\mathbf{w}}, \mathbf{s}_1 \times \mathbf{s}_2 \rangle \hat{\mathbf{w}}$ collinear with
$\hat{\mathbf{w}}$ (`main.tex:273–274`). -/
theorem cross3_inPlane_eq_smul_normal {p q w s₁ s₂ : Vec3}
    (hf : IsRightHandedFrame3 p q w) (hs₁ : ⟪w, s₁⟫_ℝ = 0) (hs₂ : ⟪w, s₂⟫_ℝ = 0) :
    cross3 s₁ s₂ = ⟪w, cross3 s₁ s₂⟫_ℝ • w := by
  have hdecomp₁ := hf.eq_inner_smul_add s₁
  have hdecomp₂ := hf.eq_inner_smul_add s₂
  rw [hs₁, zero_smul, add_zero] at hdecomp₁
  rw [hs₂, zero_smul, add_zero] at hdecomp₂
  have hcross : cross3 s₁ s₂ = (⟪p, s₁⟫_ℝ * ⟪q, s₂⟫_ℝ - ⟪q, s₁⟫_ℝ * ⟪p, s₂⟫_ℝ) • w := by
    conv_lhs => rw [hdecomp₁, hdecomp₂]
    simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
      cross3_self, hf.cross3_t_n, hf.cross3_n_t, smul_zero, add_zero, zero_add, smul_neg,
      smul_smul, ← neg_smul, ← add_smul]
    congr 1
    ring
  rw [hcross, inner_smul_right, hf.inner_b_b, mul_one]

/-- **Two Non-Collinear Headings Determine the Orbital Plane** (`main.tex:273–274`: *"Since all of
the heading vectors lie within the orbital plane, two non-collinear headings span the plane of the
orbit"*): if $\mathbf{s}_1, \mathbf{s}_2$ lie in the orbital plane and are non-collinear
($\mathbf{s}_1 \times \mathbf{s}_2 \neq 0$), then normalizing $\mathbf{s}_1 \times \mathbf{s}_2$
recovers $\hat{\mathbf{w}}$ up to sign. -/
theorem norm_inv_smul_cross3_headings_eq_normal_or_neg {p q w s₁ s₂ : Vec3}
    (hf : IsRightHandedFrame3 p q w) (hs₁ : ⟪w, s₁⟫_ℝ = 0) (hs₂ : ⟪w, s₂⟫_ℝ = 0)
    (hnc : cross3 s₁ s₂ ≠ 0) :
    ‖cross3 s₁ s₂‖⁻¹ • cross3 s₁ s₂ = w ∨ ‖cross3 s₁ s₂‖⁻¹ • cross3 s₁ s₂ = -w := by
  have hcol := cross3_inPlane_eq_smul_normal hf hs₁ hs₂
  set c := ⟪w, cross3 s₁ s₂⟫_ℝ
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hnc
    rw [hcol, hc0, zero_smul]
  have hnorm : ‖cross3 s₁ s₂‖ = |c| := by
    rw [hcol, norm_smul, hf.norm_b, mul_one, Real.norm_eq_abs]
  rw [hnorm, hcol, smul_smul]
  rcases lt_or_gt_of_ne hc_ne with hlt | hgt
  · right
    rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hc_ne, neg_one_smul]
  · left
    rw [abs_of_pos hgt, inv_mul_cancel₀ hc_ne, one_smul]

/-- **Uniqueness of the Orbital-Plane Null Space (Equation 22)** (`main.tex:273–283`): if all
heading observations $\{\mathbf{s}_k\}_{k=1}^m$ lie in the orbital plane orthogonal to
$\hat{\mathbf{w}}$ and at least two headings are non-collinear
($\mathbf{s}_i \times \mathbf{s}_j \neq 0$), then the null space of `headingObservationMatrix s`
is precisely the one-dimensional line spanned by $\hat{\mathbf{w}}$. -/
theorem headingObservationMatrix_mulVec_eq_zero_iff_collinear_normal {m : ℕ}
    {p q w : Vec3} (hf : IsRightHandedFrame3 p q w) {s : Fin m → Vec3}
    (hs_plane : ∀ k : Fin m, ⟪w, s k⟫_ℝ = 0)
    (hnc : ∃ i j : Fin m, cross3 (s i) (s j) ≠ 0) (u : Vec3) :
    headingObservationMatrix s *ᵥ u = 0 ↔ ∃ α : ℝ, u = α • w := by
  rw [headingObservationMatrix_mulVec_eq_zero_iff]
  constructor
  · intro hu
    rcases hnc with ⟨i, j, hij⟩
    have hdet_ne : ⟪p, s i⟫_ℝ * ⟪q, s j⟫_ℝ - ⟪q, s i⟫_ℝ * ⟪p, s j⟫_ℝ ≠ 0 := by
      intro h0
      apply hij
      have hsi := hf.eq_inner_smul_add (s i)
      have hsj := hf.eq_inner_smul_add (s j)
      rw [hs_plane i, zero_smul, add_zero] at hsi
      rw [hs_plane j, zero_smul, add_zero] at hsj
      conv_lhs => rw [hsi, hsj]
      simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
        cross3_self, hf.cross3_t_n, hf.cross3_n_t, smul_zero, add_zero, zero_add, smul_neg,
        smul_smul, ← neg_smul, ← add_smul]
      have hcoef :
          ⟪p, s j⟫_ℝ * -⟪q, s i⟫_ℝ + ⟪q, s j⟫_ℝ * ⟪p, s i⟫_ℝ = 0 := by linarith
      rw [hcoef, zero_smul]
    have heq_inner : ∀ k : Fin m,
        ⟪p, s k⟫_ℝ * ⟪p, u⟫_ℝ + ⟪q, s k⟫_ℝ * ⟪q, u⟫_ℝ = 0 := by
      intro k
      have hsk := hf.eq_inner_smul_add (s k)
      rw [hs_plane k, zero_smul, add_zero] at hsk
      have h0 := hu k
      conv_lhs at h0 => rw [hsk]
      simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial] at h0
      exact h0
    have h1 := heq_inner i
    have h2 := heq_inner j
    have hpu : ⟪p, u⟫_ℝ = 0 := by
      apply mul_left_cancel₀ hdet_ne
      linear_combination ⟪q, s j⟫_ℝ * h1 - ⟪q, s i⟫_ℝ * h2
    have hqu : ⟪q, u⟫_ℝ = 0 := by
      apply mul_left_cancel₀ hdet_ne
      linear_combination -⟪p, s j⟫_ℝ * h1 + ⟪p, s i⟫_ℝ * h2
    refine ⟨⟪w, u⟫_ℝ, ?_⟩
    have hdecomp := hf.eq_inner_smul_add u
    simp only [hpu, hqu, zero_smul, add_zero, zero_add] at hdecomp
    exact hdecomp
  · rintro ⟨α, rfl⟩ k
    rw [inner_smul_right, real_inner_comm, hs_plane k, mul_zero]

/-- **Unit Null-Space Vector Recovers Orbit Normal Up to Sign (Equation 22)** (`main.tex:273–283`):
under two non-collinear in-plane headings, a unit vector $\mathbf{u}$ ($\|\mathbf{u}\| = 1$)
satisfies `headingObservationMatrix s *ᵥ u = 0` if and only if $\mathbf{u} = \pm\hat{\mathbf{w}}$.
-/
theorem unit_mem_nullSpace_headingObservationMatrix_iff {m : ℕ} {p q w : Vec3}
    (hf : IsRightHandedFrame3 p q w) {s : Fin m → Vec3}
    (hs_plane : ∀ k : Fin m, ⟪w, s k⟫_ℝ = 0)
    (hnc : ∃ i j : Fin m, cross3 (s i) (s j) ≠ 0) {u : Vec3} (hu : ‖u‖ = 1) :
    headingObservationMatrix s *ᵥ u = 0 ↔ u = w ∨ u = -w := by
  rw [headingObservationMatrix_mulVec_eq_zero_iff_collinear_normal hf hs_plane hnc]
  constructor
  · rintro ⟨α, rfl⟩
    have hnorm : |α| = 1 := by
      rw [norm_smul, hf.norm_b, mul_one, Real.norm_eq_abs] at hu
      exact hu
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

/-- Intermediate basis vector $\hat{\mathbf{b}} = \frac{\mathbf{s}_i \times
\hat{\mathbf{w}}}{\|\mathbf{s}_i \times \hat{\mathbf{w}}\|}$ in the orbital plane
(`main.tex:285–288`, Equation 23 first definition). -/
noncomputable def intermediateBasisB (s w : Vec3) : Vec3 :=
  ‖cross3 s w‖⁻¹ • cross3 s w

/-- Unfolding lemma for `intermediateBasisB`. -/
theorem intermediateBasisB_def (s w : Vec3) :
    intermediateBasisB s w = ‖cross3 s w‖⁻¹ • cross3 s w := by
  rfl

/-- Intermediate basis vector $\hat{\mathbf{a}} = \hat{\mathbf{b}} \times \hat{\mathbf{w}}$
completing the right-handed orthonormal basis $\{\hat{\mathbf{a}}, \hat{\mathbf{b}},
\hat{\mathbf{w}}\}$ (`main.tex:285–288`, Equation 23 second definition). -/
noncomputable def intermediateBasisA (s w : Vec3) : Vec3 :=
  cross3 (intermediateBasisB s w) w

/-- Unfolding lemma for `intermediateBasisA`. -/
theorem intermediateBasisA_def (s w : Vec3) :
    intermediateBasisA s w = cross3 (intermediateBasisB s w) w := by
  rfl

/-- Lagrange identity for orthogonal vectors: when $\|\hat{\mathbf{w}}\| = 1$ and
$\langle \mathbf{s}, \hat{\mathbf{w}} \rangle = 0$, $\|\mathbf{s} \times \hat{\mathbf{w}}\| =
\|\mathbf{s}\|$, so $\mathbf{s} \times \hat{\mathbf{w}} \neq 0$ for every non-zero heading vector
$\mathbf{s} \neq 0$ (`main.tex:287–288`: *"which will always be well-defined"*). -/
theorem norm_cross3_eq_norm_of_inner_eq_zero {s w : Vec3} (hw : ‖w‖ = 1) (hsw : ⟪s, w⟫_ℝ = 0) :
    ‖cross3 s w‖ = ‖s‖ := by
  rw [norm_cross3_of_inner_eq_zero hsw, hw, mul_one]

/-- Vector double cross product $(s \times w) \times w = -s$ for any vector $\mathbf{s}$ orthogonal
to a unit normal $\hat{\mathbf{w}}$. -/
theorem cross3_cross3_right_of_inner_eq_zero {s w : Vec3} (hw : ‖w‖ = 1) (hsw : ⟪s, w⟫_ℝ = 0) :
    cross3 (cross3 s w) w = -s := by
  have hww : ⟪w, w⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hw, one_pow]
  rw [cross3_cross3_left, hsw, hww, zero_smul, one_smul, zero_sub]

/-- Explicit formula $\hat{\mathbf{a}} = -\|\mathbf{s}_i\|^{-1}\mathbf{s}_i$ when
$\|\hat{\mathbf{w}}\| = 1$, $\langle \mathbf{s}_i, \hat{\mathbf{w}} \rangle = 0$, and
$\mathbf{s}_i \neq 0$ (`main.tex:287–288, 523`). -/
theorem intermediateBasisA_eq_neg_inv_norm_smul {s w : Vec3} (hw : ‖w‖ = 1) (hsw : ⟪s, w⟫_ℝ = 0) :
    intermediateBasisA s w = -(‖s‖⁻¹ • s) := by
  rw [intermediateBasisA_def, intermediateBasisB_def, norm_cross3_eq_norm_of_inner_eq_zero hw hsw,
    cross3_smul_left, cross3_cross3_right_of_inner_eq_zero hw hsw, smul_neg]

/-- **Well-Definedness and Right-Handed Orthonormality of the Intermediate Basis**
(`main.tex:285–289`, Equation 23): for any unit orbit normal $\hat{\mathbf{w}}$ and any non-zero
heading vector $\mathbf{s}_i$ in the orbital plane ($\langle \mathbf{s}_i, \hat{\mathbf{w}} \rangle
= 0$), $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}\}$ defined by Equation (23) is a
right-handed orthonormal basis of $\mathbb{R}^3$. -/
theorem intermediateBasis_isRightHandedFrame3 {s w : Vec3} (hw : ‖w‖ = 1) (hsw : ⟪s, w⟫_ℝ = 0)
    (hs : s ≠ 0) :
    IsRightHandedFrame3 (intermediateBasisA s w) (intermediateBasisB s w) w := by
  have hnorm_s : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hnorm_cross : ‖cross3 s w‖ = ‖s‖ := norm_cross3_eq_norm_of_inner_eq_zero hw hsw
  have hnorm_b : ‖intermediateBasisB s w‖ = 1 := by
    rw [intermediateBasisB_def, norm_smul, hnorm_cross, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hs)), inv_mul_cancel₀ hnorm_s]
  have hnorm_a : ‖intermediateBasisA s w‖ = 1 := by
    rw [intermediateBasisA_eq_neg_inv_norm_smul hw hsw, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hs)), inv_mul_cancel₀ hnorm_s]
  have hab : ⟪intermediateBasisA s w, intermediateBasisB s w⟫_ℝ = 0 := by
    rw [intermediateBasisA_eq_neg_inv_norm_smul hw hsw, intermediateBasisB_def, inner_neg_left,
      inner_smul_left, inner_smul_right, inner_self_cross3]
    simp
  have hcross_ab : w = cross3 (intermediateBasisA s w) (intermediateBasisB s w) := by
    rw [intermediateBasisA_eq_neg_inv_norm_smul hw hsw, intermediateBasisB_def, hnorm_cross,
      cross3_neg_left, cross3_smul_left, cross3_smul_right, smul_smul, ← neg_smul]
    have hss : cross3 s (cross3 s w) = -(‖s‖ ^ 2 • w) := by
      rw [cross3_cross3_right, hsw, real_inner_self_eq_norm_sq, zero_smul, zero_sub]
    rw [hss, smul_neg, neg_smul, neg_neg, smul_smul]
    have hcancel : (‖s‖⁻¹ * ‖s‖⁻¹) * ‖s‖ ^ 2 = 1 := by
      field_simp [hnorm_s]
    rw [hcancel, one_smul]
  rw [isRightHandedFrame3_iff]
  exact ⟨hnorm_a, hnorm_b, hab, hcross_ab⟩

/-- The $3 \times 3$ rotation matrix $\mathbf{T} = \begin{bmatrix} \hat{\mathbf{a}}^T \\
\hat{\mathbf{b}}^T \\ \hat{\mathbf{w}}^T \end{bmatrix}$ from the inertial frame to the intermediate
frame $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}\}$ (`main.tex:290–294`,
Equation 24). -/
def frameRotationMatrix (a b w : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![a.ofLp, b.ofLp, w.ofLp]

/-- Unfolding lemma for `frameRotationMatrix`. -/
theorem frameRotationMatrix_def (a b w : Vec3) :
    frameRotationMatrix a b w = Matrix.of ![a.ofLp, b.ofLp, w.ofLp] := by
  rfl

/-- Coordinate transformation $\mathbf{x}' = \mathbf{T}\mathbf{x} =
[\hat{\mathbf{a}}^T\mathbf{x}, \hat{\mathbf{b}}^T\mathbf{x}, \hat{\mathbf{w}}^T\mathbf{x}]^T$ from
the inertial frame to the intermediate frame $\{\hat{\mathbf{a}}, \hat{\mathbf{b}},
\hat{\mathbf{w}}\}$ (`main.tex:290–306`, Equations 24–25). -/
noncomputable def toIntermediateFrame (a b w x : Vec3) : Vec3 :=
  !₂[⟪a, x⟫_ℝ, ⟪b, x⟫_ℝ, ⟪w, x⟫_ℝ]

/-- Unfolding lemma for `toIntermediateFrame`. -/
theorem toIntermediateFrame_def (a b w x : Vec3) :
    toIntermediateFrame a b w x = !₂[⟪a, x⟫_ℝ, ⟪b, x⟫_ℝ, ⟪w, x⟫_ℝ] := by
  rfl

/-- Inverse coordinate transformation $\mathbf{x} = \mathbf{T}^T\mathbf{x}' =
x'_1\hat{\mathbf{a}} + x'_2\hat{\mathbf{b}} + x'_3\hat{\mathbf{w}}$ from the intermediate frame back
to the inertial frame (`main.tex:307–311`, Equation 26). -/
noncomputable def fromIntermediateFrame (a b w x' : Vec3) : Vec3 :=
  x' 0 • a + x' 1 • b + x' 2 • w

/-- Unfolding lemma for `fromIntermediateFrame`. -/
theorem fromIntermediateFrame_def (a b w x' : Vec3) :
    fromIntermediateFrame a b w x' = x' 0 • a + x' 1 • b + x' 2 • w := by
  rfl

/-- Matrix-vector multiplication by `frameRotationMatrix a b w` agrees with `toIntermediateFrame`
(`main.tex:290–306`, Equations 24–25). -/
theorem frameRotationMatrix_mulVec (a b w x : Vec3) :
    WithLp.toLp 2 (frameRotationMatrix a b w *ᵥ x.ofLp) = toIntermediateFrame a b w x := by
  ext i
  fin_cases i <;>
    simp [frameRotationMatrix_def, toIntermediateFrame_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

/-- Matrix-vector multiplication by `(frameRotationMatrix a b w)ᵀ` agrees with
`fromIntermediateFrame` (`main.tex:307–311`, Equation 26). -/
theorem frameRotationMatrix_transpose_mulVec (a b w x' : Vec3) :
    WithLp.toLp 2 ((frameRotationMatrix a b w)ᵀ *ᵥ x'.ofLp) = fromIntermediateFrame a b w x' := by
  ext i
  fin_cases i <;>
    · simp only [frameRotationMatrix_def, fromIntermediateFrame_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

/-- Component evaluations of `toIntermediateFrame a b w x` (`main.tex:296–306`, Equation 25). -/
@[simp, grind =]
theorem toIntermediateFrame_apply_zero (a b w x : Vec3) :
    toIntermediateFrame a b w x 0 = ⟪a, x⟫_ℝ := by
  rfl

@[simp, grind =]
theorem toIntermediateFrame_apply_one (a b w x : Vec3) :
    toIntermediateFrame a b w x 1 = ⟪b, x⟫_ℝ := by
  rfl

@[simp, grind =]
theorem toIntermediateFrame_apply_two (a b w x : Vec3) :
    toIntermediateFrame a b w x 2 = ⟪w, x⟫_ℝ := by
  rfl

/-- **Equation (25)** (`main.tex:296–306`): for any vector $\mathbf{v}$ in the orbital plane
($\langle \hat{\mathbf{w}}, \mathbf{v} \rangle = 0$ — in particular for every heading vector
$\mathbf{s}_i$ and for the hodograph center $\mathbf{c}$), its intermediate-frame representation
$\mathbf{v}' = \mathbf{T}\mathbf{v}$ has vanishing third component:
$$\mathbf{v}' = \mathbf{T}\mathbf{v} = \begin{bmatrix} v'_1 \\ v'_2 \\ 0 \end{bmatrix}.$$ -/
theorem toIntermediateFrame_eq_inPlane {a b w v : Vec3} (hv : ⟪w, v⟫_ℝ = 0) :
    toIntermediateFrame a b w v = !₂[⟪a, v⟫_ℝ, ⟪b, v⟫_ℝ, 0] := by
  rw [toIntermediateFrame_def, hv]

/-- Left inverse property $\mathbf{T}^T(\mathbf{T}\mathbf{x}) = \mathbf{x}$ for any right-handed
orthonormal frame $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}\}$. -/
theorem fromIntermediateFrame_toIntermediateFrame {a b w : Vec3}
    (hf : IsRightHandedFrame3 a b w) (x : Vec3) :
    fromIntermediateFrame a b w (toIntermediateFrame a b w x) = x := by
  rw [fromIntermediateFrame_def, toIntermediateFrame_apply_zero, toIntermediateFrame_apply_one,
    toIntermediateFrame_apply_two]
  exact (hf.eq_inner_smul_add x).symm

/-- Right inverse property $\mathbf{T}(\mathbf{T}^T\mathbf{x}') = \mathbf{x}'$ for any right-handed
orthonormal frame $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}\}$. -/
theorem toIntermediateFrame_fromIntermediateFrame {a b w : Vec3}
    (hf : IsRightHandedFrame3 a b w) (x' : Vec3) :
    toIntermediateFrame a b w (fromIntermediateFrame a b w x') = x' := by
  ext i
  fin_cases i
  · simp [toIntermediateFrame_def, fromIntermediateFrame_def, inner_add_right, inner_smul_right,
      hf.inner_t_n, hf.inner_t_b, hf.norm_t]
  · simp [toIntermediateFrame_def, fromIntermediateFrame_def, inner_add_right, inner_smul_right,
      hf.inner_n_t, hf.inner_n_b, hf.norm_n]
  · simp [toIntermediateFrame_def, fromIntermediateFrame_def, inner_add_right, inner_smul_right,
      hf.inner_b_t, hf.inner_b_n, hf.norm_b]

/-- When $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}\}$ is a right-handed orthonormal
frame, `frameRotationMatrix a b w` is a special orthogonal rotation matrix in $\mathrm{SO}(3)$
($\mathbf{T}\mathbf{T}^T = \mathbf{I}$, $\mathbf{T}^T\mathbf{T} = \mathbf{I}$, $\det\mathbf{T} = 1$)
(`main.tex:289–294`, Equation 24). -/
theorem frameRotationMatrix_mem_SO3 {a b w : Vec3} (hf : IsRightHandedFrame3 a b w) :
    frameRotationMatrix a b w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  have hentry : ∀ u v : Vec3,
      u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 = ⟪u, v⟫_ℝ := by
    intro u v
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]
  have hmul_right : frameRotationMatrix a b w * (frameRotationMatrix a b w)ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frameRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, hentry,
        hf.norm_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t, hf.norm_n, hf.inner_n_b,
        hf.inner_b_t, hf.inner_b_n, hf.norm_b]
  have hmul_left : (frameRotationMatrix a b w)ᵀ * frameRotationMatrix a b w = 1 :=
    mul_eq_one_comm.mp hmul_right
  refine ⟨⟨hmul_left, hmul_right⟩, ?_⟩
  have hdet : (frameRotationMatrix a b w).det = tripleProduct3 a b w := by
    rw [frameRotationMatrix_def, Matrix.det_fin_three, tripleProduct3_def,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, star_trivial]
    ring
  rw [hdet, hf.tripleProduct3_eq_one]

/-- **Equation (26)** (, `main.tex:307–311`): for any hodograph
center $\mathbf{c}$ in the orbital plane ($\langle \hat{\mathbf{w}}, \mathbf{c} \rangle = 0$) with
intermediate-frame coordinates $\mathbf{c}' = \mathbf{T}\mathbf{c} = [c'_1, c'_2, 0]^T$, the reverse
mapping satisfies
$$\mathbf{c} = \mathbf{T}^T\mathbf{c}' = c'_1\hat{\mathbf{a}} + c'_2\hat{\mathbf{b}}.$$ -/
theorem centerInverseMapping {a b w c : Vec3} (hf : IsRightHandedFrame3 a b w)
    (hc : ⟪w, c⟫_ℝ = 0) :
    let c' := toIntermediateFrame a b w c
    c = fromIntermediateFrame a b w c' ∧
      fromIntermediateFrame a b w c' = c' 0 • a + c' 1 • b := by
  dsimp
  refine ⟨(fromIntermediateFrame_toIntermediateFrame hf c).symm, ?_⟩
  rw [fromIntermediateFrame_def, toIntermediateFrame_apply_two, hc, zero_smul, add_zero]

/-- Unit normal vector $\hat{\mathbf{w}}' = \mathbf{T}\hat{\mathbf{w}} = [0, 0, 1]^T$ in the
intermediate frame $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}\}$. -/
noncomputable def intermediateNormal : Vec3 :=
  !₂[0, 0, 1]

/-- Unfolding lemma for `intermediateNormal`. -/
theorem intermediateNormal_def : intermediateNormal = !₂[0, 0, 1] := by
  rfl

/-- In the intermediate frame $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}, \hat{\mathbf{w}}\}$, the orbit
normal $\hat{\mathbf{w}}$ has coordinates $\mathbf{T}\hat{\mathbf{w}} = [0, 0, 1]^T =
\text{intermediateNormal}$. -/
theorem toIntermediateFrame_normal {a b w : Vec3} (hf : IsRightHandedFrame3 a b w) :
    toIntermediateFrame a b w w = intermediateNormal := by
  rw [toIntermediateFrame_def, intermediateNormal, hf.inner_t_b, hf.inner_n_b, hf.inner_b_b]

/-- `toIntermediateFrame a b w` preserves the Euclidean inner product (`main.tex:290–306`). -/
theorem inner_toIntermediateFrame {a b w : Vec3} (hf : IsRightHandedFrame3 a b w) (u v : Vec3) :
    ⟪toIntermediateFrame a b w u, toIntermediateFrame a b w v⟫_ℝ = ⟪u, v⟫_ℝ := by
  conv_lhs =>
    rw [EuclideanSpace.inner_eq_star_dotProduct, toIntermediateFrame_def, toIntermediateFrame_def]
  conv_rhs =>
    rw [hf.eq_inner_smul_add v, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_smul_right, real_inner_comm a u, real_inner_comm b u,
      real_inner_comm w u]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_trivial, Pi.star_apply]

/-- `toIntermediateFrame a b w` preserves the Euclidean norm (`main.tex:290–306`). -/
theorem norm_toIntermediateFrame {a b w : Vec3} (hf : IsRightHandedFrame3 a b w) (u : Vec3) :
    ‖toIntermediateFrame a b w u‖ = ‖u‖ := by
  have hsq : ‖toIntermediateFrame a b w u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toIntermediateFrame hf]
  nlinarith [norm_nonneg (toIntermediateFrame a b w u), norm_nonneg u]

/-- `toIntermediateFrame a b w` preserves the cross product:
$\mathbf{T}(\mathbf{u} \times \mathbf{v}) = (\mathbf{T}\mathbf{u}) \times (\mathbf{T}\mathbf{v})$
for any right-handed orthonormal frame $\{\hat{\mathbf{a}}, \hat{\mathbf{b}},
\hat{\mathbf{w}}\}$. -/
theorem cross3_toIntermediateFrame {a b w : Vec3} (hf : IsRightHandedFrame3 a b w) (u v : Vec3) :
    cross3 (toIntermediateFrame a b w u) (toIntermediateFrame a b w v) =
      toIntermediateFrame a b w (cross3 u v) := by
  have hu := hf.eq_inner_smul_add u
  have hv := hf.eq_inner_smul_add v
  have hcross :
      cross3 u v =
        (⟪b, u⟫_ℝ * ⟪w, v⟫_ℝ - ⟪w, u⟫_ℝ * ⟪b, v⟫_ℝ) • a +
          (⟪w, u⟫_ℝ * ⟪a, v⟫_ℝ - ⟪a, u⟫_ℝ * ⟪w, v⟫_ℝ) • b +
          (⟪a, u⟫_ℝ * ⟪b, v⟫_ℝ - ⟪b, u⟫_ℝ * ⟪a, v⟫_ℝ) • w := by
    conv_lhs => rw [hu, hv]
    simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
      cross3_self, hf.cross3_t_n, hf.cross3_n_t, hf.cross3_n_b, hf.cross3_b_n, hf.cross3_b_t,
      hf.cross3_t_b, smul_zero, add_zero, zero_add, smul_neg, ← neg_smul]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hcross]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero, toIntermediateFrame_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, inner_add_right, inner_smul_right, hf.inner_t_t, hf.inner_t_n,
      hf.inner_t_b]
    ring
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_one, toIntermediateFrame_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, inner_add_right, inner_smul_right, hf.inner_n_t, hf.inner_n_n,
      hf.inner_n_b]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two, toIntermediateFrame_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, inner_add_right, inner_smul_right, hf.inner_b_t, hf.inner_b_n,
      hf.inner_b_b]
    ring

/-- Scalar triple product invariance between the intermediate frame and the inertial frame
(`main.tex:333, 361`):
$$\langle \hat{\mathbf{w}}', \mathbf{u}' \times \mathbf{v}' \rangle =
  u'_1 v'_2 - u'_2 v'_1 =
  \langle \hat{\mathbf{w}}, \mathbf{u} \times \mathbf{v} \rangle.$$ -/
theorem inner_intermediateNormal_cross3_toIntermediateFrame {a b w : Vec3}
    (hf : IsRightHandedFrame3 a b w) (u v : Vec3) :
    ⟪intermediateNormal, cross3 (toIntermediateFrame a b w u) (toIntermediateFrame a b w v)⟫_ℝ =
      ⟪w, cross3 u v⟫_ℝ := by
  rw [← toIntermediateFrame_normal hf, cross3_toIntermediateFrame hf, inner_toIntermediateFrame hf]

/-! ### Section 3.2.1: Selecting an Initial Guess (Equations 27–32) -/

/-- For a circular orbit ($e = 0$), the hodograph center vanishes ($\mathbf{c} = \mathbf{0}$, so
$c'_1 = c'_2 = 0$) (`main.tex:317–318`). -/
theorem hodographCenter_circular (μ h : ℝ) (q : Vec3) :
    hodographCenter μ h 0 q = 0 ∧
      ∀ a b w : Vec3, toIntermediateFrame a b w (hodographCenter μ h 0 q) = 0 := by
  have hc : hodographCenter μ h 0 q = 0 := by
    simp [hodographCenter_def]
  refine ⟨hc, fun a b w ↦ ?_⟩
  rw [hc, toIntermediateFrame_def]
  ext i
  fin_cases i <;> simp

/-- For a circular orbit ($e = 0$) and any true anomaly $\theta_i \in (-\pi, \pi]$, the heading
angle $\beta_i$, true anomaly $\theta_i$, eccentric anomaly $E_i$, and mean anomaly $M_i$ all
coincide: $\beta_i = \theta_i = E_i = M_i$ (`main.tex:319`). -/
theorem circularAnomalies_eq {θ : ℝ} (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi) :
    headingAngle 0 θ = θ ∧
      eccAnomalyFromTrue 0 θ = θ ∧
      keplerMeanAnomaly 0 (eccAnomalyFromTrue 0 θ) = θ ∧
      printedMeanAnomaly 0 (eccAnomalyFromTrue 0 θ) = θ := by
  have hatan : Real.arctan2 (Real.sin θ) (Real.cos θ) = θ :=
    Real.arctan2_sin_cos ⟨hθ₁, hθ₂⟩
  have hβ : headingAngle 0 θ = θ := by
    simpa [headingAngle_def] using hatan
  have hE : eccAnomalyFromTrue 0 θ = θ := by
    simpa [eccAnomalyFromTrue_def] using hatan
  refine ⟨hβ, hE, ?_, ?_⟩
  · simp [keplerMeanAnomaly_apply, hE]
  · simp [printedMeanAnomaly_apply, hE]

/-- Orbital period $P = 2\pi\sqrt{r_0^3 / \mu}$ of a circular orbit of radius $r_0$
(`main.tex:320–323`, Equation 27). -/
noncomputable def circularOrbitalPeriod (μ r₀ : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (r₀ ^ 3 / μ)

/-- Unfolding lemma for `circularOrbitalPeriod`. -/
theorem circularOrbitalPeriod_def (μ r₀ : ℝ) :
    circularOrbitalPeriod μ r₀ = 2 * Real.pi * Real.sqrt (r₀ ^ 3 / μ) := by
  rfl

/-- **Equation (27)** (`main.tex:320–322`): for a circular orbit of radius $r_0$ moving at constant
angular rate $\dot{\theta} = \sqrt{\mu / r_0^3}$ with $\beta_i = \theta_i$,
$$\frac{t_j - t_i}{\beta_j - \beta_i}
  = \frac{t_j - t_i}{\theta_j - \theta_i}
  = \frac{P}{2\pi}
  = \sqrt{\frac{r_0^3}{\mu}}.$$ -/
theorem circularTimeToAngleRatio_chain {μ r₀ tᵢ tⱼ θᵢ θⱼ βᵢ βⱼ : ℝ}
    (hβᵢ : βᵢ = θᵢ) (hβⱼ : βⱼ = θⱼ) (hΔθ : θⱼ - θᵢ ≠ 0)
    (hmotion : tⱼ - tᵢ = Real.sqrt (r₀ ^ 3 / μ) * (θⱼ - θᵢ)) :
    (tⱼ - tᵢ) / (βⱼ - βᵢ) = (tⱼ - tᵢ) / (θⱼ - θᵢ) ∧
      (tⱼ - tᵢ) / (θⱼ - θᵢ) = circularOrbitalPeriod μ r₀ / (2 * Real.pi) ∧
      circularOrbitalPeriod μ r₀ / (2 * Real.pi) = Real.sqrt (r₀ ^ 3 / μ) := by
  refine ⟨by rw [hβᵢ, hβⱼ], ?_, ?_⟩
  · rw [hmotion, mul_div_cancel_right₀ _ hΔθ, circularOrbitalPeriod_def,
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  · rw [circularOrbitalPeriod_def,
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- **Equation (28)** (`main.tex:324–326`): rearranging Equation (27) yields
$$r_0^3 = \mu\left(\frac{t_j - t_i}{\beta_j - \beta_i}\right)^2.$$ -/
theorem circularRadius_cubed {μ r₀ Δt Δβ : ℝ} (hμ : 0 < μ) (hr₀ : 0 ≤ r₀)
    (hratio : Δt / Δβ = Real.sqrt (r₀ ^ 3 / μ)) :
    r₀ ^ 3 = μ * (Δt / Δβ) ^ 2 := by
  have hnonneg : 0 ≤ r₀ ^ 3 / μ := div_nonneg (pow_nonneg hr₀ 3) (le_of_lt hμ)
  rw [hratio, Real.sq_sqrt hnonneg, mul_div_cancel₀ _ (ne_of_gt hμ)]

/-- For a circular orbit ($\mathbf{c} = \mathbf{0}$), Equation (12) gives
$r_0 = a_0 = \mu / R_0^2$ (`main.tex:327`). -/
theorem circularSemiMajorAxis_eq (μ R₀ : ℝ) :
    semiMajorAxisFromHodograph μ R₀ 0 = μ / R₀ ^ 2 := by
  simp [semiMajorAxisFromHodograph_def]

/-- Initial guess for the hodograph radius from a heading pair $(i, j)$ with $t_j > t_i$:
$$R_0 = \left[\mu\left(\frac{\beta_j - \beta_i}{t_j - t_i}\right)\right]^{1/3}$$
(`main.tex:328–330`, Equation 29). -/
noncomputable def initialGuessRadius (μ Δβ Δt : ℝ) : ℝ :=
  (μ * (Δβ / Δt)) ^ ((1 : ℝ) / 3)

/-- Unfolding lemma for `initialGuessRadius`. -/
theorem initialGuessRadius_def (μ Δβ Δt : ℝ) :
    initialGuessRadius μ Δβ Δt = (μ * (Δβ / Δt)) ^ ((1 : ℝ) / 3) := by
  rfl

/-- **Equation (29) Derivation** (`main.tex:327–330`): substituting $r_0 = \mu / R_0^2$ into
Equation (28) $r_0^3 = \mu(\Delta t / \Delta\beta)^2$ gives
$R_0^3 = \mu(\Delta\beta / \Delta t)$ and $R_0 = [\mu(\Delta\beta / \Delta t)]^{1/3}$. -/
theorem initialGuessRadius_cubed_eq {μ r₀ R₀ Δβ Δt : ℝ} (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hΔβ : 0 < Δβ) (hΔt : 0 < Δt) (hr₀ : r₀ = μ / R₀ ^ 2)
    (heq28 : r₀ ^ 3 = μ * (Δt / Δβ) ^ 2) :
    R₀ ^ 3 = μ * (Δβ / Δt) ∧ R₀ = initialGuessRadius μ Δβ Δt := by
  have hR₀_ne : R₀ ≠ 0 := ne_of_gt hR₀
  have hΔβ_ne : Δβ ≠ 0 := ne_of_gt hΔβ
  have hΔt_ne : Δt ≠ 0 := ne_of_gt hΔt
  have hR6 : (R₀ ^ 3) ^ 2 = (μ * (Δβ / Δt)) ^ 2 := by
    have h1 : (μ / R₀ ^ 2) ^ 3 = μ * (Δt / Δβ) ^ 2 := by
      rw [← hr₀, heq28]
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ
    field_simp [hR₀_ne, hΔβ_ne, hμ_ne] at h1
    field_simp [hΔt_ne]
    linear_combination -h1
  have hpos_rhs : 0 < μ * (Δβ / Δt) := mul_pos hμ (div_pos hΔβ hΔt)
  have hpos_lhs : 0 < R₀ ^ 3 := pow_pos hR₀ 3
  have hcubed : R₀ ^ 3 = μ * (Δβ / Δt) := by
    nlinarith
  refine ⟨hcubed, ?_⟩
  rw [initialGuessRadius_def, ← hcubed, ← Real.rpow_natCast R₀ 3,
    ← Real.rpow_mul (le_of_lt hR₀)]
  norm_num

/-- **Exact Circular-Orbit Initial Guess Recovery (Equations 27–29)** (`main.tex:319–330`):
for a circular orbit ($e = 0$, $\mathbf{c} = \mathbf{0}$, $r_0 = \mu / R^2$) satisfying Kepler's
constant-rate law $n\,\Delta t = \Delta\beta$ with $n = \sqrt{\mu / r_0^3}$, Equation (29)
recovers the exact hodograph radius $R$ from $(\Delta\beta, \Delta t)$. -/
theorem initialGuessRadius_eq_of_circularOrbit {μ R Δβ Δt : ℝ} (hμ : 0 < μ) (hR : 0 < R)
    (hΔt : 0 < Δt)
    (hkepler : meanMotionFromSemiMajorAxis μ (semiMajorAxisFromHodograph μ R 0) * Δt = Δβ) :
    initialGuessRadius μ Δβ Δt = R := by
  have hn : meanMotionFromSemiMajorAxis μ (semiMajorAxisFromHodograph μ R 0) = R ^ 3 / μ := by
    rw [meanMotion_eq_hodograph hμ (by rw [inner_zero_left, sub_zero]; exact sq_nonneg R),
      meanMotionFromHodograph_def]
    simp only [inner_zero_left, sub_zero]
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul (le_of_lt hR)]
    norm_num
  rw [hn] at hkepler
  have hcubed : μ * (Δβ / Δt) = R ^ 3 := by
    rw [← hkepler]
    field_simp [ne_of_gt hμ, ne_of_gt hΔt]
  rw [initialGuessRadius_def, hcubed, ← Real.rpow_natCast R 3,
    ← Real.rpow_mul (le_of_lt hR)]
  norm_num

/-- Heading angle difference $\beta_j - \beta_i \in (-\pi, \pi]$ computed directly from two heading
vectors $\mathbf{s}'_i, \mathbf{s}'_j$ and the orbit normal $\hat{\mathbf{w}}$ (`main.tex:331–334`,
Equation 30):
$$\beta_j - \beta_i = \mathrm{atan2}\left(\hat{\mathbf{w}}^T(\mathbf{s}'_i \times \mathbf{s}'_j), \,
  \mathbf{s}'^T_i\mathbf{s}'_j\right).$$ -/
noncomputable def headingAngleDiff (w sᵢ sⱼ : Vec3) : ℝ :=
  Real.arctan2 ⟪w, cross3 sᵢ sⱼ⟫_ℝ ⟪sᵢ, sⱼ⟫_ℝ

/-- Unfolding lemma for `headingAngleDiff`. -/
theorem headingAngleDiff_def (w sᵢ sⱼ : Vec3) :
    headingAngleDiff w sᵢ sⱼ = Real.arctan2 ⟪w, cross3 sᵢ sⱼ⟫_ℝ ⟪sᵢ, sⱼ⟫_ℝ := by
  rfl

/-- Wrapped heading angle difference in $[0, 2\pi]$ (`main.tex:335`:
*"with $0 \le \beta_j - \beta_i \le 2\pi$"*). -/
noncomputable def headingAngleDiffPos (w sᵢ sⱼ : Vec3) : ℝ :=
  if 0 ≤ headingAngleDiff w sᵢ sⱼ then
    headingAngleDiff w sᵢ sⱼ
  else
    headingAngleDiff w sᵢ sⱼ + 2 * Real.pi

/-- `headingAngleDiffPos w sᵢ sⱼ` always lies in $[0, 2\pi]$ (`main.tex:335`). -/
theorem headingAngleDiffPos_mem_Icc (w sᵢ sⱼ : Vec3) :
    headingAngleDiffPos w sᵢ sⱼ ∈ Icc 0 (2 * Real.pi) := by
  rw [headingAngleDiffPos]
  have hgt := Real.neg_pi_lt_arctan2 ⟪w, cross3 sᵢ sⱼ⟫_ℝ ⟪sᵢ, sⱼ⟫_ℝ
  have hle := Real.arctan2_le_pi ⟪w, cross3 sᵢ sⱼ⟫_ℝ ⟪sᵢ, sⱼ⟫_ℝ
  rw [← headingAngleDiff_def] at hgt hle
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith, by linarith⟩

/-- Invariance of Equation (30) between the intermediate frame $(\hat{\mathbf{w}}', \mathbf{s}'_i,
\mathbf{s}'_j)$ and the inertial frame $(\hat{\mathbf{w}}, \mathbf{s}_i, \mathbf{s}_j)$
(`main.tex:300, 333`). -/
theorem headingAngleDiff_toIntermediateFrame {a b w : Vec3}
    (hf : IsRightHandedFrame3 a b w) (sᵢ sⱼ : Vec3) :
    headingAngleDiff intermediateNormal
        (toIntermediateFrame a b w sᵢ) (toIntermediateFrame a b w sⱼ) =
      headingAngleDiff w sᵢ sⱼ := by
  rw [headingAngleDiff_def, headingAngleDiff_def,
    inner_intermediateNormal_cross3_toIntermediateFrame hf, inner_toIntermediateFrame hf]

/-- Invariance of the $[0, 2\pi]$-wrapped heading difference `headingAngleDiffPos` under the
intermediate-frame rotation $\mathbf{T}$ (`main.tex:300, 333–335`). -/
theorem headingAngleDiffPos_toIntermediateFrame {a b w : Vec3}
    (hf : IsRightHandedFrame3 a b w) (sᵢ sⱼ : Vec3) :
    headingAngleDiffPos intermediateNormal
        (toIntermediateFrame a b w sᵢ) (toIntermediateFrame a b w sⱼ) =
      headingAngleDiffPos w sᵢ sⱼ := by
  simp only [headingAngleDiffPos, headingAngleDiff_toIntermediateFrame hf]

/-- **Equation (30) Verification** (`main.tex:331–335`): for any two positive-scale heading vectors
$\mathbf{s}_i = \alpha_i\,\hat{\mathbf{s}}(\beta_i)$ and
$\mathbf{s}_j = \alpha_j\,\hat{\mathbf{s}}(\beta_j)$ ($\alpha_i, \alpha_j > 0$) with
$\beta_j - \beta_i \in (-\pi, \pi]$, Equation (30) recovers $\beta_j - \beta_i$ exactly. -/
theorem headingAngleDiff_headingDirection {p q w : Vec3} (hf : IsRightHandedFrame3 p q w)
    {αᵢ αⱼ βᵢ βⱼ : ℝ} (hαᵢ : 0 < αᵢ) (hαⱼ : 0 < αⱼ)
    (hΔ₁ : -Real.pi < βⱼ - βᵢ) (hΔ₂ : βⱼ - βᵢ ≤ Real.pi) :
    headingAngleDiff w (αᵢ • headingDirection p q βᵢ) (αⱼ • headingDirection p q βⱼ) =
      βⱼ - βᵢ := by
  have hcross :
      ⟪w, cross3 (αᵢ • headingDirection p q βᵢ) (αⱼ • headingDirection p q βⱼ)⟫_ℝ =
        (αᵢ * αⱼ) * Real.sin (βⱼ - βᵢ) := by
    rw [headingDirection_def, headingDirection_def, Real.sin_sub]
    simp only [cross3_smul_left, cross3_smul_right, cross3_add_left, cross3_add_right,
      cross3_self, hf.cross3_t_n, hf.cross3_n_t, smul_zero, add_zero, zero_add, smul_neg,
      inner_smul_right, inner_add_right, inner_neg_right, hf.inner_b_b]
    ring
  have hdot :
      ⟪αᵢ • headingDirection p q βᵢ, αⱼ • headingDirection p q βⱼ⟫_ℝ =
        (αᵢ * αⱼ) * Real.cos (βⱼ - βᵢ) := by
    rw [headingDirection_def, headingDirection_def, Real.cos_sub]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      starRingEnd_apply, star_trivial, hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n]
    ring
  rw [headingAngleDiff_def, hcross, hdot]
  exact Real.arctan2_mul_sin_cos (mul_pos hαᵢ hαⱼ) ⟨hΔ₁, hΔ₂⟩

/-- **Equation (30) Wrapped $[0, 2\pi)$ Verification** (`main.tex:331–335`): for any two
positive-scale heading vectors with $0 \le \beta_j - \beta_i < 2\pi$, `headingAngleDiffPos`
recovers $\beta_j - \beta_i$ exactly across the entire orbit. -/
theorem headingAngleDiffPos_headingDirection {p q w : Vec3} (hf : IsRightHandedFrame3 p q w)
    {αᵢ αⱼ βᵢ βⱼ : ℝ} (hαᵢ : 0 < αᵢ) (hαⱼ : 0 < αⱼ)
    (hΔ₀ : 0 ≤ βⱼ - βᵢ) (hΔ₂ : βⱼ - βᵢ < 2 * Real.pi) :
    headingAngleDiffPos w (αᵢ • headingDirection p q βᵢ) (αⱼ • headingDirection p q βⱼ) =
      βⱼ - βᵢ := by
  by_cases hle : βⱼ - βᵢ ≤ Real.pi
  · have hdiff := headingAngleDiff_headingDirection hf hαᵢ hαⱼ (by linarith [Real.pi_pos]) hle
    rw [headingAngleDiffPos, hdiff]
    simp [hΔ₀]
  · push Not at hle
    have hdir : headingDirection p q (βⱼ - 2 * Real.pi) = headingDirection p q βⱼ := by
      simp [headingDirection_def, Real.sin_sub_two_pi, Real.cos_sub_two_pi]
    have hdiff :
        headingAngleDiff w (αᵢ • headingDirection p q βᵢ) (αⱼ • headingDirection p q βⱼ) =
          (βⱼ - 2 * Real.pi) - βᵢ := by
      rw [← hdir]
      exact headingAngleDiff_headingDirection hf hαᵢ hαⱼ (by linarith) (by linarith)
    have hneg : ¬ (0 ≤ (βⱼ - 2 * Real.pi) - βᵢ) := by linarith
    rw [headingAngleDiffPos, hdiff, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg)]
    ring

/-- Vector of in-plane hodograph parameters to estimate (`main.tex:338–342`, Equation 31,
):
$$\mathbf{x} = \begin{bmatrix} x_1 \\ x_2 \\ x_3 \end{bmatrix}
  = \begin{bmatrix} R \\ c'_1 \\ c'_2 \end{bmatrix}.$$ -/
noncomputable def hodographParamVec (R c'₁ c'₂ : ℝ) : Vec3 :=
  !₂[R, c'₁, c'₂]

/-- Unfolding lemma for `hodographParamVec`. -/
theorem hodographParamVec_def (R c'₁ c'₂ : ℝ) :
    hodographParamVec R c'₁ c'₂ = !₂[R, c'₁, c'₂] := by
  rfl

/-- Component projections of `hodographParamVec`. -/
@[simp, grind =]
theorem hodographParamVec_zero (R c'₁ c'₂ : ℝ) : hodographParamVec R c'₁ c'₂ 0 = R := by
  rfl

@[simp, grind =]
theorem hodographParamVec_one (R c'₁ c'₂ : ℝ) : hodographParamVec R c'₁ c'₂ 1 = c'₁ := by
  rfl

@[simp, grind =]
theorem hodographParamVec_two (R c'₁ c'₂ : ℝ) : hodographParamVec R c'₁ c'₂ 2 = c'₂ := by
  rfl

/-- Circular-orbit initial guess parameter vector (`main.tex:343–347`, Equation 32,
):
$$\mathbf{x}^{(0)} = \begin{bmatrix} R_0 \\ 0 \\ 0 \end{bmatrix}.$$ -/
noncomputable def initialGuessParamVec (R₀ : ℝ) : Vec3 :=
  hodographParamVec R₀ 0 0

/-- Unfolding lemma for `initialGuessParamVec`. -/
theorem initialGuessParamVec_def (R₀ : ℝ) :
    initialGuessParamVec R₀ = !₂[R₀, 0, 0] := by
  rfl

end Papers.arxiv_2210_10120
