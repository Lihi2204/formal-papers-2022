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

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Orbital Hodograph and Classical Orbital Elements (`arXiv:2210.10120`, Sections 1–2.1)

Formalizes Sections 1, 2, and 2.1 of John A. Christian, *"Initial Orbit Determination from Only
Heading Measurements"* (`arXiv:2210.10120v2`):

1. **Projective line-of-sight and heading measurements (Section 1, Equations 1–2)**:
   - `lineOfSightProjective`: projective direction $\boldsymbol{\ell}_i \propto \mathbf{r}_i -
     \mathbf{p}_i \in \mathbb{P}(\mathbb{R}^3)$.
   - `headingProjective`, `headingProjective_unit_eq`: projective velocity direction
     $\mathbf{s}_i \propto \mathbf{v}_i \propto \mathbf{v}_i / \|\mathbf{v}_i\| \in
     \mathbb{P}(\mathbb{R}^3)$ and equality of the projective point of $\mathbf{v}_i$ with its unit
     normalization.
   - `IsScaleProportional`, `IsHeadingVector`: non-zero and positive scalar proportionality between
     a measured heading vector $\mathbf{s}_i \in \mathbb{R}^3$ and inertial velocity
     $\mathbf{v}_i \in \mathbb{R}^3$.

2. **Two-body orbital kinematics and the perifocal hodograph circle (Section 2, Equations 3–9)**:
   - `IsTwoBodySolution3D`: 3D Keplerian equation of motion
     $\ddot{\mathbf{r}} = -(\mu / \|\mathbf{r}\|^3)\mathbf{r}$ (Equation 3).
   - `conicRadius`, `perifocalPosition`, `perifocalVelocity`: polar conic radius
     $r_i = (h^2/\mu)/(1 + e\cos\theta_i)$ (Equation 4), 3D perifocal position
     $\mathbf{r}_i = r_i\cos\theta_i\,\hat{\mathbf{p}} + r_i\sin\theta_i\,\hat{\mathbf{q}}$
     (Equation 5), and perifocal velocity
     $\mathbf{v}_i = (\mu/h)[(-\sin\theta_i)\hat{\mathbf{p}} + (e + \cos\theta_i)\hat{\mathbf{q}}]$
     (Equation 6, ).
   - `hasDerivAt_perifocalPosition`, `hasDerivAt_perifocalVelocity`,
     `isTwoBodySolution3D_perifocal`, `cross3_perifocalPosition_perifocalVelocity`: time
     differentiation of the perifocal position under angular momentum conservation
     $r_i^2 \dot{\theta}_i = h$ yields Equation (6), its second derivative satisfies the two-body
     equation of motion Equation (3), and $\mathbf{r}_i \times \mathbf{v}_i = h\hat{\mathbf{w}}$.
   - `hodographRadius`, `hodographCenter`, `hodographVelocity`,
     `perifocalVelocity_eq_hodographVelocity`, `norm_perifocalVelocity_sub_hodographCenter`:
     Hamilton's circular hodograph parameters $R = \mu/h$ (Equation 7a) and
     $\mathbf{c} = (\mu e/h)\hat{\mathbf{q}} = R e\hat{\mathbf{q}}$ (Equation 7b), the velocity
     representation $\mathbf{v}_i = R[(-\sin\theta_i)\hat{\mathbf{p}} +
     \cos\theta_i\,\hat{\mathbf{q}}] + \mathbf{c}$ (Equation 8), and proof that $\mathbf{v}_i$
     traces a circle of radius $R$ centered at $\mathbf{c}$ in the orbital plane for every conic.
   - `headingDirection`, `headingTan`, `headingAngle`, `tan_headingAngle_eq_ratio`,
     `neg_inner_p_div_inner_q_of_isScaleProportional`,
     `neg_inner_p_div_inner_q_perifocalVelocity`, `headingAngle_chain`: Figure 1 and Equation
     (9) relating the heading angle $\beta_i$, heading vector
     $\mathbf{s}_i$, velocity vector $\mathbf{v}_i$, and true anomaly $\theta_i$:
     $$\tan\beta_i = \frac{-\hat{\mathbf{p}}^T\mathbf{s}_i}{\hat{\mathbf{q}}^T\mathbf{s}_i}
       = \frac{-\hat{\mathbf{p}}^T\mathbf{v}_i}{\hat{\mathbf{q}}^T\mathbf{v}_i}
       = \frac{\sin\theta_i}{e + \cos\theta_i}.$$

3. **Classical orbital elements from hodograph parameters (Section 2.1, Equations 10–12)**:
   - `angMomFromHodograph`, `eccFromHodograph`, `semiMajorAxisFromElements`,
     `semiMajorAxisFromHodograph`: inverse recovery $h = \mu/R$ (Equation 10),
     $e = \|\mathbf{c}\|/R$ (Equation 11), and
     $a = (h^2/\mu)/(1 - e^2) = (\mu/R^2)/(1 - \mathbf{c}^T\mathbf{c}/R^2) =
     \mu/(R^2 - \mathbf{c}^T\mathbf{c})$ (Equation 12).
   - `semiMajorAxis_chain`, `hodographToElements_left_inv`, `hodographToElements_right_inv`,
     `inPlaneElementsEquivHodograph`: the chain of identities of Equation (12) and the one-to-one
     correspondence between in-plane orbital elements $(h, e)$ and hodograph parameters
     $(R, \mathbf{c})$.
-/

public section

namespace Papers.arxiv_2210_10120

open InnerProductGeometry Real Set
open scoped InnerProductSpace Real

/-- Alias for 3D Euclidean space
$\mathbb{R}^3 = \text{EuclideanSpace }\mathbb{R}\text{ (Fin 3)}$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Projective Line-of-Sight and Heading Measurements (Equations 1–2) -/

/-- Projective line-of-sight direction $\boldsymbol{\ell}_i \in \mathbb{P}(\mathbb{R}^3)$ from an
observer at position $\mathbf{p}_i$ to an orbiting body at position $\mathbf{r}_i \neq \mathbf{p}_i$
(`main.tex:102–105`, Equation 1). -/
noncomputable def lineOfSightProjective (r p : Vec3) (hrp : r ≠ p) :
    Projectivization ℝ Vec3 :=
  Projectivization.mk ℝ (r - p) (sub_ne_zero.mpr hrp)

/-- Two non-zero line-of-sight vectors define the same projective direction in
$\mathbb{P}(\mathbb{R}^3)$ if and only if one is a non-zero scalar multiple of $\mathbf{r} -
\mathbf{p}$ (`main.tex:103`). -/
theorem lineOfSightProjective_eq_iff {r p l : Vec3} (hrp : r ≠ p) (hl : l ≠ 0) :
    Projectivization.mk ℝ l hl = lineOfSightProjective r p hrp ↔
      ∃ α : ℝ, α ≠ 0 ∧ l = α • (r - p) := by
  rw [lineOfSightProjective, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(u : ℝ), u.ne_zero, hu.symm⟩
  · rintro ⟨α, hα, h⟩
    exact ⟨Units.mk0 α hα, h.symm⟩

/-- Projective heading direction $\mathbf{s}_i \in \mathbb{P}(\mathbb{R}^3)$ associated with a
non-zero inertial velocity vector $\mathbf{v}_i \neq 0$ (`main.tex:115–118`, Equation 2). -/
noncomputable def headingProjective (v : Vec3) (hv : v ≠ 0) :
    Projectivization ℝ Vec3 :=
  Projectivization.mk ℝ v hv

/-- Non-zero scalar proportionality $\mathbf{s} \propto \mathbf{v}$ (`main.tex:116`, Equation 2):
$\mathbf{s} = \alpha\mathbf{v}$ for some non-zero scale factor $\alpha \neq 0$. -/
def IsScaleProportional (s v : Vec3) : Prop :=
  ∃ α : ℝ, α ≠ 0 ∧ s = α • v

/-- Unfolding lemma for `IsScaleProportional`. -/
theorem isScaleProportional_def (s v : Vec3) :
    IsScaleProportional s v = (∃ α : ℝ, α ≠ 0 ∧ s = α • v) := by
  rfl

/-- Simp characterization of `IsScaleProportional`. -/
@[simp, grind =]
theorem isScaleProportional_iff {s v : Vec3} :
    IsScaleProportional s v ↔ ∃ α : ℝ, α ≠ 0 ∧ s = α • v := by
  rfl

/-- Oriented heading observation $\mathbf{s} \propto \mathbf{v}$ with positive scale factor
$\alpha > 0$ (`main.tex:116–118`, Equation 2), preserving the forward velocity orientation along
the orbit. -/
def IsHeadingVector (s v : Vec3) : Prop :=
  ∃ α : ℝ, 0 < α ∧ s = α • v

/-- Unfolding lemma for `IsHeadingVector`. -/
theorem isHeadingVector_def (s v : Vec3) :
    IsHeadingVector s v = (∃ α : ℝ, 0 < α ∧ s = α • v) := by
  rfl

/-- Simp characterization of `IsHeadingVector`. -/
@[simp, grind =]
theorem isHeadingVector_iff {s v : Vec3} :
    IsHeadingVector s v ↔ ∃ α : ℝ, 0 < α ∧ s = α • v := by
  rfl

/-- Every positive-scale heading observation is non-zero scale-proportional to velocity. -/
theorem IsHeadingVector.isScaleProportional {s v : Vec3} (h : IsHeadingVector s v) :
    IsScaleProportional s v := by
  rcases h with ⟨α, hα, rfl⟩
  exact ⟨α, ne_of_gt hα, rfl⟩

/-- The unit velocity vector $\mathbf{v} / \|\mathbf{v}\|$ is an oriented heading vector for any
non-zero velocity $\mathbf{v} \neq 0$ (`main.tex:116–118`, Equation 2). -/
theorem isHeadingVector_unit (v : Vec3) (hv : v ≠ 0) :
    IsHeadingVector (‖v‖⁻¹ • v) v :=
  ⟨‖v‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hv), rfl⟩

/-- The unit velocity vector $\mathbf{v} / \|\mathbf{v}\|$ defines the same projective heading in
$\mathbb{P}(\mathbb{R}^3)$ as $\mathbf{v}$ (`main.tex:116`, Equation 2:
$\mathbf{s}_i \propto \mathbf{v}_i \propto \mathbf{v}_i / \|\mathbf{v}_i\|$). -/
theorem headingProjective_unit_eq (v : Vec3) (hv : v ≠ 0) :
    headingProjective (‖v‖⁻¹ • v)
        (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hv) =
      headingProjective v hv := by
  simp only [headingProjective, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 ‖v‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.mpr hv)), rfl⟩

/-! ### Section 2: Two-Body Kinematics and the Orbital Hodograph (Equations 3–9) -/

/-- Classical 3D two-body differential equation of motion $\dot{\mathbf{r}} = \mathbf{v}$ and
$\dot{\mathbf{v}} = -(\mu / \|\mathbf{r}\|^3)\mathbf{r}$ on a time domain $I \subseteq \mathbb{R}$
(`main.tex:132–134`, Equation 3). -/
def IsTwoBodySolution3D (μ : ℝ) (r v : ℝ → Vec3) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t) t

/-- Unfolding lemma for `IsTwoBodySolution3D`. -/
theorem isTwoBodySolution3D_def (μ : ℝ) (r v : ℝ → Vec3) (I : Set ℝ) :
    IsTwoBodySolution3D μ r v I =
      (∀ t ∈ I, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t) t) := by
  rfl

/-- Simp characterization of `IsTwoBodySolution3D`. -/
@[simp, grind =]
theorem isTwoBodySolution3D_iff {μ : ℝ} {r v : ℝ → Vec3} {I : Set ℝ} :
    IsTwoBodySolution3D μ r v I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t) t := by
  rfl

/-- Polar conic orbital radius $r_i = \frac{h^2 / \mu}{1 + e\cos\theta_i}$ in terms of gravitational
parameter $\mu$, specific angular momentum $h$, eccentricity $e$, and true anomaly $\theta_i$
(`main.tex:136–139`, Equation 4). -/
noncomputable def conicRadius (μ h e θ : ℝ) : ℝ :=
  (h ^ 2 / μ) / (1 + e * Real.cos θ)

/-- Unfolding lemma for `conicRadius`. -/
theorem conicRadius_def (μ h e θ : ℝ) :
    conicRadius μ h e θ = (h ^ 2 / μ) / (1 + e * Real.cos θ) := by
  rfl

/-- Simp evaluation of `conicRadius`. -/
@[simp, grind =]
theorem conicRadius_apply (μ h e θ : ℝ) :
    conicRadius μ h e θ = (h ^ 2 / μ) / (1 + e * Real.cos θ) := by
  rfl

/-- For an elliptic or circular orbit ($|e| < 1$), $1 + e\cos\theta > 0$ for all $\theta \in
\mathbb{R}$. -/
theorem one_add_ecc_mul_cos_pos {e : ℝ} (he : |e| < 1) (θ : ℝ) :
    0 < 1 + e * Real.cos θ := by
  have h1 : |e * Real.cos θ| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e) (abs_cos_le_one θ)
  have h2 : -|e| ≤ e * Real.cos θ := (abs_le.mp h1).1
  linarith [(abs_lt.mp he).2]

/-- Positivity of the polar conic radius $r(\theta) > 0$ when $\mu > 0$, $h \neq 0$, and
$1 + e\cos\theta > 0$ (`main.tex:137`, Equation 4). -/
theorem conicRadius_pos {μ h e θ : ℝ} (hμ : 0 < μ) (hh : h ≠ 0)
    (hdenom : 0 < 1 + e * Real.cos θ) :
    0 < conicRadius μ h e θ := by
  rw [conicRadius_apply]
  exact div_pos (div_pos (sq_pos_of_ne_zero hh) hμ) hdenom

/-- Three-dimensional position vector in the perifocal basis $\{\hat{\mathbf{p}}, \hat{\mathbf{q}},
\hat{\mathbf{w}}\}$:
$$\mathbf{r}_i = r_i\cos\theta_i\,\hat{\mathbf{p}} + r_i\sin\theta_i\,\hat{\mathbf{q}}$$
(`main.tex:141–144`, Equation 5). -/
noncomputable def perifocalPosition (μ h e : ℝ) (p q : Vec3) (θ : ℝ) : Vec3 :=
  (conicRadius μ h e θ * Real.cos θ) • p + (conicRadius μ h e θ * Real.sin θ) • q

/-- Unfolding lemma for `perifocalPosition`. -/
theorem perifocalPosition_def (μ h e : ℝ) (p q : Vec3) (θ : ℝ) :
    perifocalPosition μ h e p q θ =
      (conicRadius μ h e θ * Real.cos θ) • p + (conicRadius μ h e θ * Real.sin θ) • q := by
  rfl

/-- In a right-handed orthonormal perifocal frame $\{\hat{\mathbf{p}}, \hat{\mathbf{q}},
\hat{\mathbf{w}}\}$, the norm of $\mathbf{r}(\theta)$ equals $r(\theta)$ whenever $r(\theta) \ge 0$
(`main.tex:135, 143`). -/
theorem norm_perifocalPosition {μ h e : ℝ} {p q w : Vec3}
    (hf : IsRightHandedFrame3 p q w) {θ : ℝ} (hr : 0 ≤ conicRadius μ h e θ) :
    ‖perifocalPosition μ h e p q θ‖ = conicRadius μ h e θ := by
  have hsq : ‖perifocalPosition μ h e p q θ‖ ^ 2 = conicRadius μ h e θ ^ 2 := by
    rw [perifocalPosition_def, @norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hf.norm_t, hf.norm_n, mul_one, inner_smul_left,
      inner_smul_right, hf.inner_t_n, mul_zero, sq_abs]
    calc
      (conicRadius μ h e θ * Real.cos θ) ^ 2 + 0 + (conicRadius μ h e θ * Real.sin θ) ^ 2
        = conicRadius μ h e θ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = conicRadius μ h e θ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (perifocalPosition μ h e p q θ)]

/-- Three-dimensional velocity vector in the perifocal basis $\{\hat{\mathbf{p}}, \hat{\mathbf{q}},
\hat{\mathbf{w}}\}$:
$$\mathbf{v}_i = \frac{\mu}{h}\left[(-\sin\theta_i)\hat{\mathbf{p}} +
  (e + \cos\theta_i)\hat{\mathbf{q}}\right]$$
(`main.tex:146–149`, Equation 6, ). -/
noncomputable def perifocalVelocity (μ h e : ℝ) (p q : Vec3) (θ : ℝ) : Vec3 :=
  (μ / h) • ((-Real.sin θ) • p + (e + Real.cos θ) • q)

/-- Unfolding lemma for `perifocalVelocity`. -/
theorem perifocalVelocity_def (μ h e : ℝ) (p q : Vec3) (θ : ℝ) :
    perifocalVelocity μ h e p q θ =
      (μ / h) • ((-Real.sin θ) • p + (e + Real.cos θ) • q) := by
  rfl

/-- Derivative of the polar conic radius $r(\theta)$ with respect to true anomaly $\theta$:
$$\frac{dr}{d\theta} = \frac{(h^2/\mu)e\sin\theta}{(1 + e\cos\theta)^2}.$$ -/
private lemma hasDerivAt_conicRadius {μ h e θ : ℝ} (hdenom : 1 + e * Real.cos θ ≠ 0) :
    HasDerivAt (conicRadius μ h e)
      ((h ^ 2 / μ) * (e * Real.sin θ) / (1 + e * Real.cos θ) ^ 2) θ := by
  unfold conicRadius
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + e * Real.cos x) (-(e * Real.sin θ)) θ := by
    simpa [mul_comm] using ((Real.hasDerivAt_cos θ).const_mul e).const_add 1
  have h2 := (hasDerivAt_const θ (h ^ 2 / μ)).div h1 hdenom
  convert h2 using 1
  ring

/-- Time derivative of the 3D perifocal position vector $\mathbf{r}(\theta(t))$ under the angular
momentum law $\dot{\theta}(t) = h / r(\theta(t))^2$ yields Equation (6)
(, `main.tex:145–149`):
$$\dot{\mathbf{r}}_i = \frac{\mu}{h}\left[(-\sin\theta_i)\hat{\mathbf{p}} +
  (e + \cos\theta_i)\hat{\mathbf{q}}\right].$$ -/
theorem hasDerivAt_perifocalPosition {μ h e : ℝ} (hμ : μ ≠ 0) (hh : h ≠ 0)
    (p q : Vec3) {θ : ℝ → ℝ} {t : ℝ} (hdenom : 1 + e * Real.cos (θ t) ≠ 0)
    (hθ : HasDerivAt θ (h / conicRadius μ h e (θ t) ^ 2) t) :
    HasDerivAt (fun s ↦ perifocalPosition μ h e p q (θ s))
      (perifocalVelocity μ h e p q (θ t)) t := by
  have hr : HasDerivAt (fun s ↦ conicRadius μ h e (θ s))
      (((h ^ 2 / μ) * (e * Real.sin (θ t)) / (1 + e * Real.cos (θ t)) ^ 2) *
        (h / conicRadius μ h e (θ t) ^ 2)) t :=
    (hasDerivAt_conicRadius (μ := μ) (h := h) hdenom).comp t hθ
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s))
      (-Real.sin (θ t) * (h / conicRadius μ h e (θ t) ^ 2)) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hsin : HasDerivAt (fun s ↦ Real.sin (θ s))
      (Real.cos (θ t) * (h / conicRadius μ h e (θ t) ^ 2)) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  have hrcos := (hr.mul hcos).smul_const p
  have hrsin := (hr.mul hsin).smul_const q
  have hsum := hrcos.add hrsin
  refine hsum.congr_deriv ?_
  rw [perifocalVelocity_def, conicRadius_apply, smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1
    field_simp [hμ, hh, hdenom]
    ring
  · congr 1
    field_simp [hμ, hh, hdenom]
    linear_combination e * Real.sin_sq_add_cos_sq (θ t)

/-- Time derivative of the 3D perifocal velocity vector $\mathbf{v}(\theta(t))$ under the angular
momentum law $\dot{\theta}(t) = h / r(\theta(t))^2$ yields the inverse-square gravitational
acceleration $-(\mu / r(\theta(t))^3)\mathbf{r}(\theta(t))$ (`main.tex:132–134, 146–149`,
Equations 3 and 6). -/
theorem hasDerivAt_perifocalVelocity {μ h e : ℝ} (hh : h ≠ 0)
    (p q : Vec3) {θ : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (h / conicRadius μ h e (θ t) ^ 2) t) :
    HasDerivAt (fun s ↦ perifocalVelocity μ h e p q (θ s))
      (-(μ / conicRadius μ h e (θ t) ^ 3) • perifocalPosition μ h e p q (θ t)) t := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s))
      (-Real.sin (θ t) * (h / conicRadius μ h e (θ t) ^ 2)) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hsin : HasDerivAt (fun s ↦ -Real.sin (θ s))
      (-(Real.cos (θ t) * (h / conicRadius μ h e (θ t) ^ 2))) t :=
    ((Real.hasDerivAt_sin (θ t)).comp t hθ).neg
  have h1 := hsin.smul_const p
  have h2 := (hcos.const_add e).smul_const q
  have h3 := (h1.add h2).const_smul (μ / h)
  refine h3.congr_deriv ?_
  rw [perifocalPosition_def, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  rcases em (conicRadius μ h e (θ t) = 0) with hr0 | hr_ne
  · rw [hr0]
    simp
  · congr 1 <;> congr 1 <;> field_simp [hh, hr_ne]

/-- The perifocal trajectory $\mathbf{r}(t) = \mathbf{r}(\theta(t))$ and
$\mathbf{v}(t) = \mathbf{v}(\theta(t))$ with $\dot{\theta}(t) = h / r(\theta(t))^2$ is an exact
solution of the 3D two-body equations of motion $\ddot{\mathbf{r}} = -(\mu / r^3)\mathbf{r}$
(`main.tex:132–149`, Equations 3–6). -/
theorem isTwoBodySolution3D_perifocal {μ h e : ℝ} (hμ : 0 < μ) (hh : h ≠ 0)
    {p q w : Vec3} (hf : IsRightHandedFrame3 p q w) {θ : ℝ → ℝ} {I : Set ℝ}
    (hdenom : ∀ t ∈ I, 0 < 1 + e * Real.cos (θ t))
    (hθ : ∀ t ∈ I, HasDerivAt θ (h / conicRadius μ h e (θ t) ^ 2) t) :
    IsTwoBodySolution3D μ (fun t ↦ perifocalPosition μ h e p q (θ t))
      (fun t ↦ perifocalVelocity μ h e p q (θ t)) I := by
  intro t ht
  have hr_pos : 0 < conicRadius μ h e (θ t) := conicRadius_pos hμ hh (hdenom t ht)
  have hnorm : ‖perifocalPosition μ h e p q (θ t)‖ = conicRadius μ h e (θ t) :=
    norm_perifocalPosition hf (le_of_lt hr_pos)
  refine ⟨?_, ?_, ?_⟩
  · rw [← norm_ne_zero_iff, hnorm]
    exact ne_of_gt hr_pos
  · exact hasDerivAt_perifocalPosition (ne_of_gt hμ) hh p q (ne_of_gt (hdenom t ht)) (hθ t ht)
  · rw [hnorm]
    exact hasDerivAt_perifocalVelocity hh p q (hθ t ht)

/-- The specific angular momentum vector $\mathbf{r}_i \times \mathbf{v}_i$ of the perifocal orbit
equals $h\hat{\mathbf{w}}$ (`main.tex:139–149`). -/
theorem cross3_perifocalPosition_perifocalVelocity {μ h e : ℝ} (hμ : μ ≠ 0) (hh : h ≠ 0)
    {p q w : Vec3} (hf : IsRightHandedFrame3 p q w) {θ : ℝ}
    (hdenom : 1 + e * Real.cos θ ≠ 0) :
    cross3 (perifocalPosition μ h e p q θ) (perifocalVelocity μ h e p q θ) = h • w := by
  rw [perifocalPosition_def, perifocalVelocity_def]
  simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
    cross3_self, hf.cross3_t_n, hf.cross3_n_t, smul_zero, add_zero, zero_add, smul_neg,
    smul_add, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    μ / h * -Real.sin θ * -(conicRadius μ h e θ * Real.sin θ) +
        μ / h * (e + Real.cos θ) * (conicRadius μ h e θ * Real.cos θ)
      = ((h ^ 2 / μ) / (1 + e * Real.cos θ)) * (μ / h) *
          (e * Real.cos θ + (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by
        rw [conicRadius_apply]; ring
    _ = ((h ^ 2 / μ) / (1 + e * Real.cos θ)) * (μ / h) * (1 + e * Real.cos θ) := by
        rw [htrig]; ring
    _ = h := by
        field_simp [hμ, hh, hdenom]

/-- Hodograph circle radius $R = \mu / h$ (`main.tex:156–158`, Equation 7a,
). -/
noncomputable def hodographRadius (μ h : ℝ) : ℝ :=
  μ / h

/-- Unfolding lemma for `hodographRadius`. -/
theorem hodographRadius_def (μ h : ℝ) : hodographRadius μ h = μ / h := by
  rfl

/-- Simp evaluation of `hodographRadius`. -/
@[simp, grind =]
theorem hodographRadius_apply (μ h : ℝ) : hodographRadius μ h = μ / h := by
  rfl

/-- Hodograph circle center $\mathbf{c} = (\mu e / h)\hat{\mathbf{q}} = R e\hat{\mathbf{q}}$
(`main.tex:160–162`, Equation 7b, ). -/
noncomputable def hodographCenter (μ h e : ℝ) (q : Vec3) : Vec3 :=
  (μ * e / h) • q

/-- Unfolding lemma for `hodographCenter`. -/
theorem hodographCenter_def (μ h e : ℝ) (q : Vec3) :
    hodographCenter μ h e q = (μ * e / h) • q := by
  rfl

/-- Equivalent expression $\mathbf{c} = (R e)\hat{\mathbf{q}}$ of the hodograph center in terms of
$R = \mu / h$ (`main.tex:161`, Equation 7b). -/
theorem hodographCenter_eq_radius_mul_ecc_smul (μ h e : ℝ) (q : Vec3) :
    hodographCenter μ h e q = (hodographRadius μ h * e) • q := by
  simp only [hodographCenter_def, hodographRadius_apply, div_mul_eq_mul_div]

/-- Norm of the hodograph center: $\|\mathbf{c}\| = R e$ whenever $R \ge 0$, $e \ge 0$, and
$\|\hat{\mathbf{q}}\| = 1$ (`main.tex:161, 191`). -/
theorem norm_hodographCenter {μ h e : ℝ} {q : Vec3} (hq : ‖q‖ = 1)
    (hR : 0 ≤ hodographRadius μ h) (he : 0 ≤ e) :
    ‖hodographCenter μ h e q‖ = hodographRadius μ h * e := by
  rw [hodographCenter_eq_radius_mul_ecc_smul, norm_smul, hq, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hR he)]

/-- Velocity vector parameterized by hodograph radius $R$ and center $\mathbf{c}$:
$$\mathbf{v}_i = R\left[(-\sin\theta_i)\hat{\mathbf{p}} + \cos\theta_i\,\hat{\mathbf{q}}\right]
  + \mathbf{c}$$
(`main.tex:166–168`, Equation 8, ). -/
noncomputable def hodographVelocity (R : ℝ) (c p q : Vec3) (θ : ℝ) : Vec3 :=
  R • ((-Real.sin θ) • p + Real.cos θ • q) + c

/-- Unfolding lemma for `hodographVelocity`. -/
theorem hodographVelocity_def (R : ℝ) (c p q : Vec3) (θ : ℝ) :
    hodographVelocity R c p q θ = R • ((-Real.sin θ) • p + Real.cos θ • q) + c := by
  rfl

/-- Equivalence of the perifocal velocity Equation (6) and the hodograph velocity representation
Equation (8) (`main.tex:148, 167`, , ). -/
theorem perifocalVelocity_eq_hodographVelocity (μ h e : ℝ) (p q : Vec3) (θ : ℝ) :
    perifocalVelocity μ h e p q θ =
      hodographVelocity (hodographRadius μ h) (hodographCenter μ h e q) p q θ := by
  rw [perifocalVelocity_def, hodographVelocity_def, hodographRadius_apply, hodographCenter_def]
  simp only [smul_add, smul_smul]
  rw [add_assoc]
  congr 1
  rw [← add_smul, add_comm (e : ℝ) (Real.cos θ)]
  congr 1
  ring

/-- **Hamilton's Circular Hodograph Theorem** (`main.tex:129–130, 150, 165–168`): for every true
anomaly $\theta$ and every conic eccentricity $e \in \mathbb{R}$ (circle, ellipse, parabola, or
hyperbola), the velocity vector $\mathbf{v}(\theta)$ lies in the orbital plane orthogonal to
$\hat{\mathbf{w}}$ at constant Euclidean distance $R = \mu / h$ from the hodograph center
$\mathbf{c} = (\mu e / h)\hat{\mathbf{q}}$. -/
theorem norm_perifocalVelocity_sub_hodographCenter {μ h e : ℝ} {p q w : Vec3}
    (hf : IsRightHandedFrame3 p q w) (hR : 0 ≤ hodographRadius μ h) (θ : ℝ) :
    ‖perifocalVelocity μ h e p q θ - hodographCenter μ h e q‖ = hodographRadius μ h := by
  rw [perifocalVelocity_eq_hodographVelocity, hodographVelocity_def, add_sub_cancel_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
  have hunit : ‖(-Real.sin θ) • p + Real.cos θ • q‖ = 1 := by
    have hsq : ‖(-Real.sin θ) • p + Real.cos θ • q‖ ^ 2 = 1 := by
      rw [@norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, hf.norm_t, hf.norm_n, mul_one, inner_smul_left,
        inner_smul_right, hf.inner_t_n, mul_zero, sq_abs]
      calc
        (-Real.sin θ) ^ 2 + 0 + Real.cos θ ^ 2 = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
        _ = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith [norm_nonneg ((-Real.sin θ) • p + Real.cos θ • q)]
  rw [hunit, mul_one]

/-- Both the hodograph center $\mathbf{c}$ and the velocity vector $\mathbf{v}(\theta)$ lie in the
orbital plane orthogonal to $\hat{\mathbf{w}}$ (`main.tex:148, 161, 237`). -/
theorem inner_w_hodographCenter_and_velocity {μ h e : ℝ} {p q w : Vec3}
    (hf : IsRightHandedFrame3 p q w) (θ : ℝ) :
    ⟪w, hodographCenter μ h e q⟫_ℝ = 0 ∧ ⟪w, perifocalVelocity μ h e p q θ⟫_ℝ = 0 := by
  constructor
  · simp [hodographCenter_def, inner_smul_right, hf.inner_b_n]
  · simp [perifocalVelocity_def, inner_add_right, inner_smul_right, hf.inner_b_t, hf.inner_b_n]

/-- Unit direction vector in the perifocal plane associated with heading angle $\beta$ measured from
$\hat{\mathbf{q}}$ in the direction of orbital motion towards $-\hat{\mathbf{p}}$
(`main.tex:169–173`, Figure 1):
$$\hat{\mathbf{s}}(\beta) = (-\sin\beta)\hat{\mathbf{p}} + \cos\beta\,\hat{\mathbf{q}}.$$ -/
noncomputable def headingDirection (p q : Vec3) (β : ℝ) : Vec3 :=
  (-Real.sin β) • p + Real.cos β • q

/-- Unfolding lemma for `headingDirection`. -/
theorem headingDirection_def (p q : Vec3) (β : ℝ) :
    headingDirection p q β = (-Real.sin β) • p + Real.cos β • q := by
  rfl

/-- `headingDirection p q β` is a unit vector orthogonal to $\hat{\mathbf{w}}$ in any right-handed
orthonormal perifocal frame $\{\hat{\mathbf{p}}, \hat{\mathbf{q}}, \hat{\mathbf{w}}\}$. -/
theorem norm_headingDirection_and_inner_w {p q w : Vec3} (hf : IsRightHandedFrame3 p q w) (β : ℝ) :
    ‖headingDirection p q β‖ = 1 ∧ ⟪w, headingDirection p q β⟫_ℝ = 0 := by
  constructor
  · have hsq : ‖headingDirection p q β‖ ^ 2 = 1 := by
      rw [headingDirection_def, @norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, hf.norm_t, hf.norm_n, mul_one, inner_smul_left,
        inner_smul_right, hf.inner_t_n, mul_zero, sq_abs]
      calc
        (-Real.sin β) ^ 2 + 0 + Real.cos β ^ 2 = Real.sin β ^ 2 + Real.cos β ^ 2 := by ring
        _ = 1 := Real.sin_sq_add_cos_sq β
    nlinarith [norm_nonneg (headingDirection p q β)]
  · simp [headingDirection_def, inner_add_right, inner_smul_right, hf.inner_b_t, hf.inner_b_n]

/-- Projections of a heading vector $\mathbf{s} = \|\mathbf{s}\|\,\hat{\mathbf{s}}(\beta)$ onto
$\hat{\mathbf{p}}$ and $\hat{\mathbf{q}}$ (`main.tex:169–173`, Figure 1):
$$-\hat{\mathbf{p}}^T\mathbf{s} = \|\mathbf{s}\|\sin\beta, \qquad
  \hat{\mathbf{q}}^T\mathbf{s} = \|\mathbf{s}\|\cos\beta.$$ -/
theorem inner_p_q_smul_headingDirection {p q w : Vec3} (hf : IsRightHandedFrame3 p q w)
    (α β : ℝ) :
    -⟪p, α • headingDirection p q β⟫_ℝ = α * Real.sin β ∧
      ⟪q, α • headingDirection p q β⟫_ℝ = α * Real.cos β := by
  rw [headingDirection_def]
  constructor
  · simp [inner_smul_right, inner_add_right, hf.norm_t, hf.inner_t_n]
  · simp [inner_smul_right, inner_add_right, hf.inner_n_t, hf.norm_n]

/-- For any vector $\mathbf{s} = \alpha\,\hat{\mathbf{s}}(\beta)$ ($\alpha \neq 0$) having heading
angle $\beta$, $\tan\beta = (-\hat{\mathbf{p}}^T\mathbf{s}) / (\hat{\mathbf{q}}^T\mathbf{s})$
(`main.tex:171–173`, Equation 9 first equality). -/
theorem tan_eq_neg_inner_p_div_inner_q {p q w : Vec3} (hf : IsRightHandedFrame3 p q w)
    {α β : ℝ} (hα : α ≠ 0) :
    Real.tan β =
      -⟪p, α • headingDirection p q β⟫_ℝ / ⟪q, α • headingDirection p q β⟫_ℝ := by
  obtain ⟨hp, hq⟩ := inner_p_q_smul_headingDirection hf α β
  rw [hp, hq, Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ hα]

/-- Heading tangent $\tan\beta_i = \frac{\sin\theta_i}{e + \cos\theta_i}$ as a function of
eccentricity $e$ and true anomaly $\theta_i$ (`main.tex:171–173`, Equation 9,
). -/
noncomputable def headingTan (e θ : ℝ) : ℝ :=
  Real.sin θ / (e + Real.cos θ)

/-- Unfolding lemma for `headingTan`. -/
theorem headingTan_def (e θ : ℝ) : headingTan e θ = Real.sin θ / (e + Real.cos θ) := by
  rfl

/-- Simp evaluation of `headingTan`. -/
@[simp, grind =]
theorem headingTan_apply (e θ : ℝ) : headingTan e θ = Real.sin θ / (e + Real.cos θ) := by
  rfl

/-- Quadrant-discriminating heading angle $\beta_i = \mathrm{atan2}(\sin\theta_i, e +
\cos\theta_i) \in (-\pi, \pi]$ (`main.tex:169–173`, Figure 1 and Equation 9). -/
noncomputable def headingAngle (e θ : ℝ) : ℝ :=
  Real.arctan2 (Real.sin θ) (e + Real.cos θ)

/-- Unfolding lemma for `headingAngle`. -/
theorem headingAngle_def (e θ : ℝ) :
    headingAngle e θ = Real.arctan2 (Real.sin θ) (e + Real.cos θ) := by
  rfl

/-- The tangent of `headingAngle e θ` equals `headingTan e θ = sin θ / (e + cos θ)`
(`main.tex:171–173`, Equation 9). -/
theorem tan_headingAngle_eq_ratio (e θ : ℝ) :
    Real.tan (headingAngle e θ) = Real.sin θ / (e + Real.cos θ) := by
  rw [headingAngle_def, Real.arctan2_def, Complex.tan_arg]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Scale invariance of the heading ratio: for any $\mathbf{s}_i \propto \mathbf{v}_i$
(`IsScaleProportional s v`),
$$\frac{-\hat{\mathbf{p}}^T\mathbf{s}_i}{\hat{\mathbf{q}}^T\mathbf{s}_i} =
  \frac{-\hat{\mathbf{p}}^T\mathbf{v}_i}{\hat{\mathbf{q}}^T\mathbf{v}_i}$$
(`main.tex:172`, Equation 9 second equality). -/
theorem neg_inner_p_div_inner_q_of_isScaleProportional {p s v : Vec3} (q : Vec3)
    (hsv : IsScaleProportional s v) :
    -⟪p, s⟫_ℝ / ⟪q, s⟫_ℝ = -⟪p, v⟫_ℝ / ⟪q, v⟫_ℝ := by
  rcases hsv with ⟨α, hα, rfl⟩
  simp only [inner_smul_right]
  rw [← mul_neg, mul_div_mul_left (-⟪p, v⟫_ℝ) ⟪q, v⟫_ℝ hα]

/-- Evaluating $(-\hat{\mathbf{p}}^T\mathbf{v}_i)/(\hat{\mathbf{q}}^T\mathbf{v}_i)$ on the perifocal
velocity Equation (6) yields $\frac{\sin\theta_i}{e + \cos\theta_i}$ (`main.tex:172`, Equation 9
third equality). -/
theorem neg_inner_p_div_inner_q_perifocalVelocity {μ h e : ℝ} (hμ : μ ≠ 0) (hh : h ≠ 0)
    {p q w : Vec3} (hf : IsRightHandedFrame3 p q w) (θ : ℝ) :
    -⟪p, perifocalVelocity μ h e p q θ⟫_ℝ / ⟪q, perifocalVelocity μ h e p q θ⟫_ℝ =
      Real.sin θ / (e + Real.cos θ) := by
  have hμh : μ / h ≠ 0 := div_ne_zero hμ hh
  rw [perifocalVelocity_def]
  simp only [inner_smul_right, inner_add_right, hf.inner_t_t, hf.inner_t_n, hf.inner_n_t,
    hf.inner_n_n, mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_neg]
  exact mul_div_mul_left (Real.sin θ) (e + Real.cos θ) hμh

/-- Complete chain of equalities of Equation (9) (,
`main.tex:171–173`):
$$\tan\beta_i = \frac{-\hat{\mathbf{p}}^T\mathbf{s}_i}{\hat{\mathbf{q}}^T\mathbf{s}_i}
  = \frac{-\hat{\mathbf{p}}^T\mathbf{v}_i}{\hat{\mathbf{q}}^T\mathbf{v}_i}
  = \frac{\sin\theta_i}{e + \cos\theta_i}.$$ -/
theorem headingAngle_chain {μ h e : ℝ} (hμ : μ ≠ 0) (hh : h ≠ 0)
    {p q w s : Vec3} (hf : IsRightHandedFrame3 p q w) (θ : ℝ)
    (hs : IsScaleProportional s (perifocalVelocity μ h e p q θ)) :
    Real.tan (headingAngle e θ) = -⟪p, s⟫_ℝ / ⟪q, s⟫_ℝ ∧
      -⟪p, s⟫_ℝ / ⟪q, s⟫_ℝ =
        -⟪p, perifocalVelocity μ h e p q θ⟫_ℝ / ⟪q, perifocalVelocity μ h e p q θ⟫_ℝ ∧
      -⟪p, perifocalVelocity μ h e p q θ⟫_ℝ / ⟪q, perifocalVelocity μ h e p q θ⟫_ℝ =
        Real.sin θ / (e + Real.cos θ) := by
  have h1 := neg_inner_p_div_inner_q_of_isScaleProportional (p := p) q hs
  have h2 := neg_inner_p_div_inner_q_perifocalVelocity (e := e) hμ hh hf θ
  have h3 := tan_headingAngle_eq_ratio e θ
  exact ⟨by rw [h3, h1, h2], h1, h2⟩

/-- The perifocal velocity vector aligns with `headingDirection p q (headingAngle e θ)` scaled by
its Euclidean norm $\|\mathbf{v}_i\|$ (`main.tex:169–173`, Figure 1). -/
theorem perifocalVelocity_eq_norm_smul_headingDirection {μ h e : ℝ} (hμ : 0 < μ) (hh : 0 < h)
    {p q w : Vec3} (hf : IsRightHandedFrame3 p q w) (θ : ℝ) :
    perifocalVelocity μ h e p q θ =
      ‖perifocalVelocity μ h e p q θ‖ • headingDirection p q (headingAngle e θ) := by
  have hμh : 0 < μ / h := div_pos hμ hh
  set r := Real.sqrt ((e + Real.cos θ) ^ 2 + Real.sin θ ^ 2)
  have hnorm : ‖perifocalVelocity μ h e p q θ‖ = (μ / h) * r := by
    rw [perifocalVelocity_def, norm_smul, Real.norm_eq_abs, abs_of_pos hμh]
    congr 1
    have hsq : ‖(-Real.sin θ) • p + (e + Real.cos θ) • q‖ ^ 2 = r ^ 2 := by
      rw [@norm_add_sq_real, Real.sq_sqrt (by positivity)]
      simp only [norm_smul, Real.norm_eq_abs, hf.norm_t, hf.norm_n, mul_one, inner_smul_left,
        inner_smul_right, hf.inner_t_n, mul_zero, sq_abs]
      ring
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [norm_nonneg ((-Real.sin θ) • p + (e + Real.cos θ) • q)]
  rw [hnorm, perifocalVelocity_def, headingDirection_def, headingAngle_def]
  have hsin : r * Real.sin (Real.arctan2 (Real.sin θ) (e + Real.cos θ)) = Real.sin θ :=
    Real.norm_mul_sin_arctan2 (Real.sin θ) (e + Real.cos θ)
  have hcos : r * Real.cos (Real.arctan2 (Real.sin θ) (e + Real.cos θ)) = e + Real.cos θ :=
    Real.norm_mul_cos_arctan2 (Real.sin θ) (e + Real.cos θ)
  rw [mul_smul]
  congr 1
  rw [smul_add, smul_smul, smul_smul, mul_neg, hsin, hcos]

/-! ### Section 2.1: Classical Orbital Elements from Hodograph Parameters (Equations 10–12) -/

/-- Specific angular momentum recovered from hodograph radius: $h = \mu / R$
(`main.tex:186–188`, Equation 10). -/
noncomputable def angMomFromHodograph (μ R : ℝ) : ℝ :=
  μ / R

/-- Unfolding lemma for `angMomFromHodograph`. -/
theorem angMomFromHodograph_def (μ R : ℝ) : angMomFromHodograph μ R = μ / R := by
  rfl

/-- Simp evaluation of `angMomFromHodograph`. -/
@[simp, grind =]
theorem angMomFromHodograph_apply (μ R : ℝ) : angMomFromHodograph μ R = μ / R := by
  rfl

/-- Orbit eccentricity recovered from hodograph parameters: $e = \|\mathbf{c}\| / R$
(`main.tex:189–192`, Equation 11, ). -/
noncomputable def eccFromHodograph (R : ℝ) (c : Vec3) : ℝ :=
  ‖c‖ / R

/-- Unfolding lemma for `eccFromHodograph`. -/
theorem eccFromHodograph_def (R : ℝ) (c : Vec3) : eccFromHodograph R c = ‖c‖ / R := by
  rfl

/-- Simp evaluation of `eccFromHodograph`. -/
@[simp, grind =]
theorem eccFromHodograph_apply (R : ℝ) (c : Vec3) : eccFromHodograph R c = ‖c‖ / R := by
  rfl

/-- Classical semi-major axis in terms of $(h, e)$: $a = \frac{h^2 / \mu}{1 - e^2}$
(`main.tex:194–197`, Equation 12 first expression). -/
noncomputable def semiMajorAxisFromElements (μ h e : ℝ) : ℝ :=
  (h ^ 2 / μ) / (1 - e ^ 2)

/-- Unfolding lemma for `semiMajorAxisFromElements`. -/
theorem semiMajorAxisFromElements_def (μ h e : ℝ) :
    semiMajorAxisFromElements μ h e = (h ^ 2 / μ) / (1 - e ^ 2) := by
  rfl

/-- Semi-major axis in terms of hodograph parameters $(R, \mathbf{c})$:
$$a = \frac{\mu}{R^2 - \mathbf{c}^T\mathbf{c}}$$
(`main.tex:194–197`, Equation 12, ). -/
noncomputable def semiMajorAxisFromHodograph (μ R : ℝ) (c : Vec3) : ℝ :=
  μ / (R ^ 2 - ⟪c, c⟫_ℝ)

/-- Unfolding lemma for `semiMajorAxisFromHodograph`. -/
theorem semiMajorAxisFromHodograph_def (μ R : ℝ) (c : Vec3) :
    semiMajorAxisFromHodograph μ R c = μ / (R ^ 2 - ⟪c, c⟫_ℝ) := by
  rfl

/-- Complete chain of equalities of Equation (12) (,
`main.tex:194–197`):
$$a = \frac{h^2 / \mu}{1 - e^2}
    = \frac{\mu / R^2}{1 - \mathbf{c}^T\mathbf{c} / R^2}
    = \frac{\mu}{R^2 - \mathbf{c}^T\mathbf{c}}.$$ -/
theorem semiMajorAxis_chain {μ R : ℝ} (hμ : μ ≠ 0) (hR : R ≠ 0) (c : Vec3) :
    semiMajorAxisFromElements μ (angMomFromHodograph μ R) (eccFromHodograph R c) =
        (μ / R ^ 2) / (1 - ⟪c, c⟫_ℝ / R ^ 2) ∧
      (μ / R ^ 2) / (1 - ⟪c, c⟫_ℝ / R ^ 2) = semiMajorAxisFromHodograph μ R c := by
  rw [semiMajorAxisFromElements_def, angMomFromHodograph_apply, eccFromHodograph_apply,
    semiMajorAxisFromHodograph_def, real_inner_self_eq_norm_sq]
  constructor
  · congr 1
    · field_simp [hμ, hR]
    · rw [div_pow]
  · have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
    rw [← div_div_div_cancel_right₀ hR2 (a := μ) (b := R ^ 2 - ‖c‖ ^ 2), sub_div, div_self hR2]

/-- Left inverse property of the mapping between in-plane orbital elements $(h, e)$ and hodograph
parameters $(R, \mathbf{c})$ (`main.tex:185–192`, Equations 7a–7b and 10–11). -/
theorem hodographToElements_left_inv {μ h e : ℝ} (hμ : 0 < μ) (hh : 0 < h) (he : 0 ≤ e)
    {q : Vec3} (hq : ‖q‖ = 1) :
    angMomFromHodograph μ (hodographRadius μ h) = h ∧
      eccFromHodograph (hodographRadius μ h) (hodographCenter μ h e q) = e := by
  have hR_pos : 0 < hodographRadius μ h := div_pos hμ hh
  constructor
  · rw [angMomFromHodograph_apply, hodographRadius_apply, div_div_cancel₀ (ne_of_gt hμ)]
  · rw [eccFromHodograph_apply, norm_hodographCenter hq (le_of_lt hR_pos) he,
      mul_div_cancel_left₀ e (ne_of_gt hR_pos)]

/-- Right inverse property of the mapping between hodograph parameters $(R, \mathbf{c})$ (with
$\mathbf{c} = c_q\hat{\mathbf{q}}$, $c_q \ge 0$) and in-plane orbital elements $(h, e)$
(`main.tex:185–192`, Equations 7a–7b and 10–11). -/
theorem hodographToElements_right_inv {μ R cq : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hcq : 0 ≤ cq)
    {q : Vec3} (hq : ‖q‖ = 1) :
    hodographRadius μ (angMomFromHodograph μ R) = R ∧
      hodographCenter μ (angMomFromHodograph μ R) (eccFromHodograph R (cq • q)) q = cq • q := by
  have hnorm : ‖cq • q‖ = cq := by
    rw [norm_smul, hq, mul_one, Real.norm_eq_abs, abs_of_nonneg hcq]
  constructor
  · rw [hodographRadius_apply, angMomFromHodograph_apply, div_div_cancel₀ (ne_of_gt hμ)]
  · rw [hodographCenter_eq_radius_mul_ecc_smul, hodographRadius_apply, angMomFromHodograph_apply,
      div_div_cancel₀ (ne_of_gt hμ), eccFromHodograph_apply, hnorm,
      mul_div_cancel₀ cq (ne_of_gt hR)]

/-- Explicit one-to-one correspondence (`Equiv`) between valid in-plane orbital elements
$\{(h, e) \mid h > 0 \wedge e \ge 0\}$ and valid hodograph parameters
$\{(R, c_q) \mid R > 0 \wedge c_q \ge 0\}$ along $\hat{\mathbf{q}}$ (`main.tex:129–130, 185–198`,
Section 2.1: *"There is a one-to-one mapping between the hodograph parameters and the in-plane
orbital elements"*), valid for every conic (circle, ellipse, parabola, or hyperbola). -/
noncomputable def inPlaneElementsEquivHodograph (μ : ℝ) (hμ : 0 < μ) :
    { p : ℝ × ℝ // 0 < p.1 ∧ 0 ≤ p.2 } ≃
      { p : ℝ × ℝ // 0 < p.1 ∧ 0 ≤ p.2 } where
  toFun p :=
    ⟨(μ / p.1.1, (μ / p.1.1) * p.1.2), by
      rcases p with ⟨⟨h, e⟩, hh, he0⟩
      have hR : 0 < μ / h := div_pos hμ hh
      exact ⟨hR, mul_nonneg (le_of_lt hR) he0⟩⟩
  invFun p :=
    ⟨(μ / p.1.1, p.1.2 / p.1.1), by
      rcases p with ⟨⟨R, cq⟩, hR, hcq0⟩
      exact ⟨div_pos hμ hR, div_nonneg hcq0 (le_of_lt hR)⟩⟩
  left_inv p := by
    rcases p with ⟨⟨h, e⟩, hh, he0⟩
    have hR_ne : μ / h ≠ 0 := ne_of_gt (div_pos hμ hh)
    ext <;> dsimp
    · exact div_div_cancel₀ (ne_of_gt hμ)
    · exact mul_div_cancel_left₀ e hR_ne
  right_inv p := by
    rcases p with ⟨⟨R, cq⟩, hR, hcq0⟩
    ext <;> dsimp
    · exact div_div_cancel₀ (ne_of_gt hμ)
    · rw [div_div_cancel₀ (ne_of_gt hμ), mul_div_cancel₀ cq (ne_of_gt hR)]

/-- Under `inPlaneElementsEquivHodograph`, the conic regime of $(h, e)$ corresponds identically to
the hodograph circle regime of $(R, c_q)$: circular ($e = 0 \iff c_q = 0$), elliptic
($e < 1 \iff c_q < R$), parabolic ($e = 1 \iff c_q = R$), and hyperbolic ($1 < e \iff R < c_q$)
(`main.tex:129–130, 185–198`). -/
theorem inPlaneElementsEquivHodograph_conic_iff (μ : ℝ) (hμ : 0 < μ)
    (p : { p : ℝ × ℝ // 0 < p.1 ∧ 0 ≤ p.2 }) :
    let q := inPlaneElementsEquivHodograph μ hμ p
    (p.1.2 = 0 ↔ q.1.2 = 0) ∧
      (p.1.2 < 1 ↔ q.1.2 < q.1.1) ∧
      (p.1.2 = 1 ↔ q.1.2 = q.1.1) ∧
      (1 < p.1.2 ↔ q.1.1 < q.1.2) := by
  rcases p with ⟨⟨h, e⟩, hh, he0⟩
  have hR : 0 < μ / h := div_pos hμ hh
  dsimp [inPlaneElementsEquivHodograph]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> intro h0
    · simp [h0]
    · exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hR)
  · simpa using (mul_lt_mul_iff_of_pos_left hR (b := e) (c := 1)).symm
  · constructor <;> intro h1
    · simp [h1]
    · exact mul_left_cancel₀ (ne_of_gt hR) (by simpa using h1)
  · simpa using (mul_lt_mul_iff_of_pos_left hR (b := 1) (c := e)).symm

end Papers.arxiv_2210_10120
