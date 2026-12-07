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

public import Papers.arxiv_2210_10120.Hodograph

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kepler's Equation and the Orbital Hodograph (`arXiv:2210.10120`, Section 2.2)

Formalizes Figure 1's flight-path angle geometry and Section 2.2 (*"Kepler's Equation and the
Hodograph"*, Equations 13–21) of John A. Christian, *"Initial Orbit Determination from Only Heading
Measurements"* (`arXiv:2210.10120v2`):

1. **Flight-path angle and local horizontal decomposition (Figure 1, `main.tex:169–174`)**:
   - `radialUnitDir`, `localHorizontalDir`, `flightPathAngle`: radial unit vector
     $\hat{\mathbf{r}}(\theta_i)$, local horizontal unit vector $\hat{\mathbf{h}}(\theta_i)$, and
     flight-path angle $\gamma_i = \mathrm{atan2}(e\sin\theta_i, 1 + e\cos\theta_i)$.
   - `perifocalVelocity_eq_radial_add_localHorizontal`, `tan_flightPathAngle_eq_ratio`: velocity
     decomposition into radial and local-horizontal components and
     $\tan\gamma_i = (e\sin\theta_i)/(1 + e\cos\theta_i)$.

2. **Mean motion from hodograph parameters (Equation 14, )**:
   - `meanMotionFromSemiMajorAxis`, `meanMotionFromHodograph`, `meanMotion_eq_hodograph`:
     $$n = \sqrt{\frac{\mu}{a^3}} = \frac{(R^2 - \mathbf{c}^T\mathbf{c})^{3/2}}{\mu}.$$

3. **Eccentric anomaly, true anomaly, and heading angle (Equations 15a–17)**:
   - `eccAnomalyCos`, `eccAnomalySin`, `eccAnomalyFromTrue`:
     $$\cos E_i = \frac{e + \cos\theta_i}{1 + e\cos\theta_i}, \qquad
       \sin E_i = \frac{\sqrt{1 - e^2}\sin\theta_i}{1 + e\cos\theta_i},$$
     with $\cos^2 E_i + \sin^2 E_i = 1$ (`eccAnomalyCos_sq_add_eccAnomalySin_sq`), exact
     trigonometric recovery (`cos_eccAnomalyFromTrue`, `sin_eccAnomalyFromTrue`), and Equation (16)
     (`tan_eccAnomalyFromTrue_chain`).
   - `tan_eccAnomalyFromTrue_eq_sqrt_mul_tan_headingAngle`: Equation (17):
     $$\tan E_i = \sqrt{1 - e^2}\,\tan\beta_i.$$

4. **Hodograph cross/dot product identities, projective invariance, and `atan2` eccentric anomaly
   (Equations 18a–21)**:
   - `inner_w_cross3_center_heading`, `inner_center_heading`: Equations (18a)–(18b):
     $$\|\mathbf{c}\|\,\|\mathbf{s}_i\|\sin\beta_i = \hat{\mathbf{w}}^T(\mathbf{c} \times
       \mathbf{s}_i), \qquad
       \|\mathbf{c}\|\,\|\mathbf{s}_i\|\cos\beta_i = \mathbf{c}^T\mathbf{s}_i.$$
   - `eccAnomalyTanVec`, `tan_eccAnomaly_eq_eccAnomalyTanVec`, `eccAnomalyTanVec_smul`,
     `eccAnomalyTanProjective`: Equation (19) and non-zero scalar invariance descending to
     $\mathbb{P}(\mathbb{R}^3)$.
   - `eccAnomalyTanHodograph`, `eccAnomalyTanVec_eq_eccAnomalyTanHodograph`: Equation (20)
     expressing $\tan E_i$ solely in terms of $(R, \mathbf{c}, \hat{\mathbf{w}}, \mathbf{s}_i)$.
   - `eccAnomalyHodograph`, `eccAnomalyHodograph_smul_pos`, `tan_eccAnomalyHodograph`,
     `eccAnomalyHodograph_eq_eccAnomalyFromTrue`: quadrant-discriminating formula Equation (21)
     and exact recovery of $E_i$ from any positive-scale
     heading observation $\mathbf{s}_i \propto \mathbf{v}_i$.

5. **Kepler's equation and sign discrepancy analysis (Equation 13, )**:
   - `keplerMeanAnomaly`, `printedMeanAnomaly`: classical Kepler mean anomaly
     $M_i = E_i - e\sin E_i$ (used to generate Table 3) and the paper's printed formula
     $E_i + e\sin E_i$ in Equations (13) and (35).
   - `conicRadius_eq_semiMajorAxis_mul_one_sub_ecc_cos`, `hasDerivAt_keplerMeanAnomaly`,
     `printedMeanAnomaly_ne_keplerMeanAnomaly`, `table3_keplerSign_counterexample`: derivation of
     $\frac{d}{dt}(E - e\sin E) = n$ from $r = a(1 - e\cos E)$ and angular momentum conservation,
     together with a compiling counterexample documenting the sign discrepancy in Equation (13).
-/

public section

namespace Papers.arxiv_2210_10120

open InnerProductGeometry Real Set
open scoped InnerProductSpace Real

/-! ### Figure 1: Radial/Local-Horizontal Frame and Flight-Path Angle -/

/-- Outward radial unit vector $\hat{\mathbf{r}}(\theta) = \cos\theta\,\hat{\mathbf{p}} +
\sin\theta\,\hat{\mathbf{q}}$ in the perifocal plane (`main.tex:143, 169`, Figure 1). -/
noncomputable def radialUnitDir (p q : Vec3) (θ : ℝ) : Vec3 :=
  Real.cos θ • p + Real.sin θ • q

/-- Unfolding lemma for `radialUnitDir`. -/
theorem radialUnitDir_def (p q : Vec3) (θ : ℝ) :
    radialUnitDir p q θ = Real.cos θ • p + Real.sin θ • q := by
  rfl

/-- Local horizontal unit vector $\hat{\mathbf{h}}(\theta) = (-\sin\theta)\hat{\mathbf{p}} +
\cos\theta\,\hat{\mathbf{q}}$ perpendicular to $\hat{\mathbf{r}}(\theta)$ in the direction of
orbital motion (`main.tex:167–169`, Figure 1). -/
noncomputable def localHorizontalDir (p q : Vec3) (θ : ℝ) : Vec3 :=
  (-Real.sin θ) • p + Real.cos θ • q

/-- Unfolding lemma for `localHorizontalDir`. -/
theorem localHorizontalDir_def (p q : Vec3) (θ : ℝ) :
    localHorizontalDir p q θ = (-Real.sin θ) • p + Real.cos θ • q := by
  rfl

/-- Flight-path angle $\gamma_i = \mathrm{atan2}(e\sin\theta_i, 1 + e\cos\theta_i) \in (-\pi, \pi]$,
defined as the angle between the velocity vector $\mathbf{v}_i$ and the local horizontal
$\hat{\mathbf{h}}(\theta_i)$ (`main.tex:169–170`, Figure 1). -/
noncomputable def flightPathAngle (e θ : ℝ) : ℝ :=
  Real.arctan2 (e * Real.sin θ) (1 + e * Real.cos θ)

/-- Unfolding lemma for `flightPathAngle`. -/
theorem flightPathAngle_def (e θ : ℝ) :
    flightPathAngle e θ = Real.arctan2 (e * Real.sin θ) (1 + e * Real.cos θ) := by
  rfl

/-- Decomposition of the perifocal velocity $\mathbf{v}_i$ into radial and local-horizontal
components (`main.tex:148, 167–170`, Figure 1):
$$\mathbf{v}_i = \frac{\mu}{h}(e\sin\theta_i)\hat{\mathbf{r}}(\theta_i) +
  \frac{\mu}{h}(1 + e\cos\theta_i)\hat{\mathbf{h}}(\theta_i).$$ -/
theorem perifocalVelocity_eq_radial_add_localHorizontal (μ h e : ℝ) (p q : Vec3) (θ : ℝ) :
    perifocalVelocity μ h e p q θ =
      ((μ / h) * (e * Real.sin θ)) • radialUnitDir p q θ +
        ((μ / h) * (1 + e * Real.cos θ)) • localHorizontalDir p q θ := by
  rw [perifocalVelocity_def, radialUnitDir_def, localHorizontalDir_def]
  simp only [smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  congr 1
  · congr 1
    ring
  · congr 1
    linear_combination -(μ / h * e) * htrig

/-- Tangent of the flight-path angle $\gamma_i$:
$$\tan\gamma_i = \frac{e\sin\theta_i}{1 + e\cos\theta_i}$$
(`main.tex:169–170`, Figure 1). -/
theorem tan_flightPathAngle_eq_ratio (e θ : ℝ) :
    Real.tan (flightPathAngle e θ) = (e * Real.sin θ) / (1 + e * Real.cos θ) := by
  rw [flightPathAngle_def, Real.arctan2_def, Complex.tan_arg]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Trigonometric addition identity for Figure 1 (`hodograph.png`, `main.tex:169–174`): for any
elliptic orbit ($|e| < 1$) and true anomaly $\theta$, the sum of the heading angle $\beta_i$ and
flight-path angle $\gamma_i$ has the same cosine and sine as $\theta_i$. -/
theorem cos_sin_headingAngle_add_flightPathAngle {e : ℝ} (he : |e| < 1) (θ : ℝ) :
    Real.cos (headingAngle e θ + flightPathAngle e θ) = Real.cos θ ∧
      Real.sin (headingAngle e θ + flightPathAngle e θ) = Real.sin θ := by
  set rsq : ℝ := 1 + 2 * e * Real.cos θ + e ^ 2
  have hrsq_eq₁ : (e + Real.cos θ) ^ 2 + Real.sin θ ^ 2 = rsq := by
    linear_combination Real.sin_sq_add_cos_sq θ
  have hrsq_eq₂ : (1 + e * Real.cos θ) ^ 2 + (e * Real.sin θ) ^ 2 = rsq := by
    linear_combination e ^ 2 * Real.sin_sq_add_cos_sq θ
  have hrsq_pos : 0 < rsq := by
    have hdenom := one_add_ecc_mul_cos_pos he θ
    rw [← hrsq_eq₂]
    positivity
  set r := Real.sqrt rsq
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrsq_pos
  have hr_sq : r ^ 2 = rsq := Real.sq_sqrt (le_of_lt hrsq_pos)
  have hcosβ : r * Real.cos (headingAngle e θ) = e + Real.cos θ := by
    rw [headingAngle_def, show r = Real.sqrt ((e + Real.cos θ) ^ 2 + Real.sin θ ^ 2) by
      rw [hrsq_eq₁]]
    exact Real.norm_mul_cos_arctan2 (Real.sin θ) (e + Real.cos θ)
  have hsinβ : r * Real.sin (headingAngle e θ) = Real.sin θ := by
    rw [headingAngle_def, show r = Real.sqrt ((e + Real.cos θ) ^ 2 + Real.sin θ ^ 2) by
      rw [hrsq_eq₁]]
    exact Real.norm_mul_sin_arctan2 (Real.sin θ) (e + Real.cos θ)
  have hcosγ : r * Real.cos (flightPathAngle e θ) = 1 + e * Real.cos θ := by
    rw [flightPathAngle_def,
      show r = Real.sqrt ((1 + e * Real.cos θ) ^ 2 + (e * Real.sin θ) ^ 2) by rw [hrsq_eq₂]]
    exact Real.norm_mul_cos_arctan2 (e * Real.sin θ) (1 + e * Real.cos θ)
  have hsinγ : r * Real.sin (flightPathAngle e θ) = e * Real.sin θ := by
    rw [flightPathAngle_def,
      show r = Real.sqrt ((1 + e * Real.cos θ) ^ 2 + (e * Real.sin θ) ^ 2) by rw [hrsq_eq₂]]
    exact Real.norm_mul_sin_arctan2 (e * Real.sin θ) (1 + e * Real.cos θ)
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hr_pos))
    calc
      r ^ 2 * Real.cos (headingAngle e θ + flightPathAngle e θ)
        = (r * Real.cos (headingAngle e θ)) * (r * Real.cos (flightPathAngle e θ)) -
            (r * Real.sin (headingAngle e θ)) * (r * Real.sin (flightPathAngle e θ)) := by
          rw [Real.cos_add]; ring
      _ = (e + Real.cos θ) * (1 + e * Real.cos θ) - Real.sin θ * (e * Real.sin θ) := by
          rw [hcosβ, hcosγ, hsinβ, hsinγ]
      _ = rsq * Real.cos θ := by
          linear_combination -e * htrig
      _ = r ^ 2 * Real.cos θ := by rw [hr_sq]
  · apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hr_pos))
    calc
      r ^ 2 * Real.sin (headingAngle e θ + flightPathAngle e θ)
        = (r * Real.sin (headingAngle e θ)) * (r * Real.cos (flightPathAngle e θ)) +
            (r * Real.cos (headingAngle e θ)) * (r * Real.sin (flightPathAngle e θ)) := by
          rw [Real.sin_add]; ring
      _ = Real.sin θ * (1 + e * Real.cos θ) + (e + Real.cos θ) * (e * Real.sin θ) := by
          rw [hsinβ, hcosγ, hcosβ, hsinγ]
      _ = rsq * Real.sin θ := by ring
      _ = r ^ 2 * Real.sin θ := by rw [hr_sq]

/-- Exterior-angle triangle identity of Figure 1 (`hodograph.png`, `main.tex:169–174`): for any
elliptic orbit ($0 \le e < 1$) and true anomaly $\theta \in (-\pi, \pi]$, the heading angle
$\beta_i$ and flight-path angle $\gamma_i$ sum identically to the true anomaly:
$\beta_i + \gamma_i = \theta_i$. -/
theorem headingAngle_add_flightPathAngle {e θ : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    headingAngle e θ + flightPathAngle e θ = θ := by
  have habs : |e| < 1 := abs_lt.mpr ⟨by linarith, he1⟩
  have hdenom : 0 < 1 + e * Real.cos θ := one_add_ecc_mul_cos_pos habs θ
  have hγ_eq : flightPathAngle e θ = Real.arctan ((e * Real.sin θ) / (1 + e * Real.cos θ)) := by
    rw [flightPathAngle_def, Real.arctan2_of_pos hdenom]
  obtain ⟨hcos, hsin⟩ := cos_sin_headingAngle_add_flightPathAngle habs θ
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · have hsin_neg : Real.sin θ < 0 := by
      have hpos : 0 < Real.sin (-θ) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [hθ.1]⟩
      rw [Real.sin_neg] at hpos
      linarith
    have hβ_neg : headingAngle e θ < 0 := by
      rw [headingAngle_def, ← not_le, Real.arctan2_nonneg_iff]
      linarith
    have hβ_gt : -Real.pi < headingAngle e θ := by
      rw [headingAngle_def]
      exact Real.neg_pi_lt_arctan2 _ _
    have hγ_le : flightPathAngle e θ ≤ 0 := by
      rw [hγ_eq, ← Real.arctan_zero]
      exact Real.arctan_mono (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos he0 (le_of_lt hsin_neg)) (le_of_lt hdenom))
    have hγ_gt : -(Real.pi / 2) < flightPathAngle e θ := by
      rw [hγ_eq]
      exact Real.neg_pi_div_two_lt_arctan _
    have hsum_gt : -Real.pi < headingAngle e θ + flightPathAngle e θ := by
      by_contra hle
      push Not at hle
      have hsin_nonneg : 0 ≤ Real.sin (headingAngle e θ + flightPathAngle e θ) := by
        have hmem : headingAngle e θ + flightPathAngle e θ + 2 * Real.pi ∈ Icc 0 Real.pi :=
          ⟨by linarith, by linarith⟩
        have h0 := Real.sin_nonneg_of_mem_Icc hmem
        rwa [Real.sin_add_two_pi] at h0
      linarith
    have hneg_eq : -(headingAngle e θ + flightPathAngle e θ) = -θ := by
      apply Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [hθ.1]⟩
      rw [Real.cos_neg, Real.cos_neg, hcos]
    linarith
  · have hβ0 : headingAngle e 0 = 0 := by
      rw [headingAngle_def, Real.sin_zero, Real.cos_zero, Real.arctan2_eq_zero_iff]
      exact ⟨by linarith, rfl⟩
    have hγ0 : flightPathAngle e 0 = 0 := by
      rw [hγ_eq, Real.sin_zero, mul_zero, zero_div, Real.arctan_zero]
    linarith
  · rcases eq_or_lt_of_le hθ.2 with rfl | hlt_pi
    · have hβpi : headingAngle e Real.pi = Real.pi := by
        rw [headingAngle_def, Real.sin_pi, Real.cos_pi, Real.arctan2_eq_pi_iff]
        exact ⟨by linarith, rfl⟩
      have hγ0 : flightPathAngle e Real.pi = 0 := by
        rw [hγ_eq, Real.sin_pi, mul_zero, zero_div, Real.arctan_zero]
      linarith
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hgt, hlt_pi⟩
      have hβ_pos : 0 < headingAngle e θ := by
        have hnonneg : 0 ≤ headingAngle e θ := by
          rw [headingAngle_def, Real.arctan2_nonneg_iff]
          exact le_of_lt hsin_pos
        have hne : headingAngle e θ ≠ 0 := by
          rw [headingAngle_def, ne_eq, Real.arctan2_eq_zero_iff]
          intro h0
          linarith [h0.2]
        exact lt_of_le_of_ne hnonneg hne.symm
      have hβ_le : headingAngle e θ ≤ Real.pi := by
        rw [headingAngle_def]
        exact Real.arctan2_le_pi _ _
      have hγ_nonneg : 0 ≤ flightPathAngle e θ := by
        rw [hγ_eq, ← Real.arctan_zero]
        exact Real.arctan_mono (div_nonneg (mul_nonneg he0 (le_of_lt hsin_pos))
          (le_of_lt hdenom))
      have hγ_lt : flightPathAngle e θ < Real.pi / 2 := by
        rw [hγ_eq]
        exact Real.arctan_lt_pi_div_two _
      have hsum_lt : headingAngle e θ + flightPathAngle e θ < Real.pi := by
        by_contra hge
        push Not at hge
        have hsin_nonpos : Real.sin (headingAngle e θ + flightPathAngle e θ) ≤ 0 := by
          have hmem : headingAngle e θ + flightPathAngle e θ - Real.pi ∈ Icc 0 Real.pi :=
            ⟨by linarith, by linarith⟩
          have h0 := Real.sin_nonneg_of_mem_Icc hmem
          rw [Real.sin_sub_pi] at h0
          linarith
        linarith
      exact Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos

/-! ### Section 2.2: Mean Motion from Hodograph Parameters (Equation 14) -/

/-- Classical mean motion $n = \sqrt{\mu / a^3}$ in terms of gravitational parameter $\mu$ and
semi-major axis $a$ (`main.tex:211–214`, Equation 14 first expression). -/
noncomputable def meanMotionFromSemiMajorAxis (μ a : ℝ) : ℝ :=
  Real.sqrt (μ / a ^ 3)

/-- Unfolding lemma for `meanMotionFromSemiMajorAxis`. -/
theorem meanMotionFromSemiMajorAxis_def (μ a : ℝ) :
    meanMotionFromSemiMajorAxis μ a = Real.sqrt (μ / a ^ 3) := by
  rfl

/-- Mean motion expressed directly in terms of the hodograph parameters $(R, \mathbf{c})$:
$$n = \frac{(R^2 - \mathbf{c}^T\mathbf{c})^{3/2}}{\mu}$$
(`main.tex:211–215`, Equation 14, ). -/
noncomputable def meanMotionFromHodograph (μ R : ℝ) (c : Vec3) : ℝ :=
  (R ^ 2 - ⟪c, c⟫_ℝ) ^ ((3 : ℝ) / 2) / μ

/-- Unfolding lemma for `meanMotionFromHodograph`. -/
theorem meanMotionFromHodograph_def (μ R : ℝ) (c : Vec3) :
    meanMotionFromHodograph μ R c = (R ^ 2 - ⟪c, c⟫_ℝ) ^ ((3 : ℝ) / 2) / μ := by
  rfl

/-- Equation (14) (, `main.tex:211–215`): substituting the hodograph
semi-major axis $a = \mu / (R^2 - \mathbf{c}^T\mathbf{c})$ (Equation 12) into
$n = \sqrt{\mu / a^3}$ yields
$$n = \sqrt{\frac{\mu}{a^3}} = \frac{(R^2 - \mathbf{c}^T\mathbf{c})^{3/2}}{\mu}.$$ -/
theorem meanMotion_eq_hodograph {μ R : ℝ} (hμ : 0 < μ) {c : Vec3}
    (hRc : 0 ≤ R ^ 2 - ⟪c, c⟫_ℝ) :
    meanMotionFromSemiMajorAxis μ (semiMajorAxisFromHodograph μ R c) =
      meanMotionFromHodograph μ R c := by
  rw [meanMotionFromSemiMajorAxis_def, semiMajorAxisFromHodograph_def, meanMotionFromHodograph_def]
  set d := R ^ 2 - ⟪c, c⟫_ℝ
  have h1 : μ / (μ / d) ^ 3 = (d ^ 3) / (μ ^ 2) := by
    rcases eq_or_lt_of_le hRc with hd0 | hd_pos
    · simp [← hd0]
    · field_simp [ne_of_gt hμ, ne_of_gt hd_pos]
  rw [h1, Real.sqrt_div (pow_nonneg hRc 3), Real.sqrt_sq (le_of_lt hμ)]
  congr 1
  rw [← Real.rpow_natCast d 3, Real.sqrt_eq_rpow, ← Real.rpow_mul hRc]
  norm_num

/-- Strict positivity of the hodograph mean motion $n > 0$ for an elliptic orbit with $\mu > 0$ and
$\|\mathbf{c}\|^2 < R^2$ (`main.tex:213`, Equation 14). -/
theorem meanMotionFromHodograph_pos {μ R : ℝ} (hμ : 0 < μ) {c : Vec3}
    (hRc : ⟪c, c⟫_ℝ < R ^ 2) :
    0 < meanMotionFromHodograph μ R c := by
  rw [meanMotionFromHodograph_def]
  exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hRc) _) hμ

/-! ### Eccentric Anomaly, True Anomaly, and Heading Angle (Equations 15a–17) -/

/-- Cosine of the eccentric anomaly $E_i$ in terms of eccentricity $e$ and true anomaly $\theta_i$:
$$\cos E_i = \frac{e + \cos\theta_i}{1 + e\cos\theta_i}$$
(`main.tex:219–221`, Equation 15a). -/
noncomputable def eccAnomalyCos (e θ : ℝ) : ℝ :=
  (e + Real.cos θ) / (1 + e * Real.cos θ)

/-- Unfolding lemma for `eccAnomalyCos`. -/
theorem eccAnomalyCos_def (e θ : ℝ) :
    eccAnomalyCos e θ = (e + Real.cos θ) / (1 + e * Real.cos θ) := by
  rfl

/-- Simp evaluation of `eccAnomalyCos`. -/
@[simp, grind =]
theorem eccAnomalyCos_apply (e θ : ℝ) :
    eccAnomalyCos e θ = (e + Real.cos θ) / (1 + e * Real.cos θ) := by
  rfl

/-- Sine of the eccentric anomaly $E_i$ in terms of eccentricity $e$ and true anomaly $\theta_i$:
$$\sin E_i = \frac{\sqrt{1 - e^2}\sin\theta_i}{1 + e\cos\theta_i}$$
(`main.tex:222–224`, Equation 15b). -/
noncomputable def eccAnomalySin (e θ : ℝ) : ℝ :=
  (Real.sqrt (1 - e ^ 2) * Real.sin θ) / (1 + e * Real.cos θ)

/-- Unfolding lemma for `eccAnomalySin`. -/
theorem eccAnomalySin_def (e θ : ℝ) :
    eccAnomalySin e θ = (Real.sqrt (1 - e ^ 2) * Real.sin θ) / (1 + e * Real.cos θ) := by
  rfl

/-- Simp evaluation of `eccAnomalySin`. -/
@[simp, grind =]
theorem eccAnomalySin_apply (e θ : ℝ) :
    eccAnomalySin e θ = (Real.sqrt (1 - e ^ 2) * Real.sin θ) / (1 + e * Real.cos θ) := by
  rfl

/-- Pythagorean identity for `(eccAnomalyCos e θ, eccAnomalySin e θ)` when $|e| < 1$
(`main.tex:218–225`, Equations 15a–15b). -/
theorem eccAnomalyCos_sq_add_eccAnomalySin_sq {e : ℝ} (he : |e| < 1) (θ : ℝ) :
    eccAnomalyCos e θ ^ 2 + eccAnomalySin e θ ^ 2 = 1 := by
  have hdenom : 0 < 1 + e * Real.cos θ := one_add_ecc_mul_cos_pos he θ
  have h1e : 0 ≤ 1 - e ^ 2 := by
    rw [sub_nonneg, sq_le_one_iff_abs_le_one]
    exact le_of_lt he
  rw [eccAnomalyCos_apply, eccAnomalySin_apply, div_pow, div_pow, ← add_div, mul_pow,
    Real.sq_sqrt h1e]
  rw [div_eq_one_iff_eq (pow_ne_zero 2 (ne_of_gt hdenom))]
  linear_combination (1 - e ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Quadrant-discriminating eccentric anomaly $E_i \in (-\pi, \pi]$ as a function of eccentricity
$e$ and true anomaly $\theta_i$ (`main.tex:218–229`, Equations 15a–16):
$$E_i = \mathrm{atan2}\left(\sqrt{1 - e^2}\sin\theta_i, \, e + \cos\theta_i\right).$$ -/
noncomputable def eccAnomalyFromTrue (e θ : ℝ) : ℝ :=
  Real.arctan2 (Real.sqrt (1 - e ^ 2) * Real.sin θ) (e + Real.cos θ)

/-- Unfolding lemma for `eccAnomalyFromTrue`. -/
theorem eccAnomalyFromTrue_def (e θ : ℝ) :
    eccAnomalyFromTrue e θ =
      Real.arctan2 (Real.sqrt (1 - e ^ 2) * Real.sin θ) (e + Real.cos θ) := by
  rfl

/-- Euclidean norm identity
$\sqrt{(e + \cos\theta)^2 + (\sqrt{1 - e^2}\sin\theta)^2} = 1 + e\cos\theta$ for $|e| < 1$. -/
private lemma sqrt_eccAnomaly_num_sq {e : ℝ} (he : |e| < 1) (θ : ℝ) :
    Real.sqrt ((e + Real.cos θ) ^ 2 + (Real.sqrt (1 - e ^ 2) * Real.sin θ) ^ 2) =
      1 + e * Real.cos θ := by
  have hdenom : 0 < 1 + e * Real.cos θ := one_add_ecc_mul_cos_pos he θ
  have h1e : 0 ≤ 1 - e ^ 2 := by
    rw [sub_nonneg, sq_le_one_iff_abs_le_one]
    exact le_of_lt he
  have hsq : (e + Real.cos θ) ^ 2 + (Real.sqrt (1 - e ^ 2) * Real.sin θ) ^ 2 =
      (1 + e * Real.cos θ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1e]
    linear_combination (1 - e ^ 2) * Real.sin_sq_add_cos_sq θ
  rw [hsq, Real.sqrt_sq (le_of_lt hdenom)]

/-- Equation (15a) (`main.tex:220`): $\cos E_i = \frac{e + \cos\theta_i}{1 + e\cos\theta_i}$ for
$E_i = \text{eccAnomalyFromTrue }e\ \theta_i$ and $|e| < 1$. -/
theorem cos_eccAnomalyFromTrue {e : ℝ} (he : |e| < 1) (θ : ℝ) :
    Real.cos (eccAnomalyFromTrue e θ) = eccAnomalyCos e θ := by
  have hdenom : 0 < 1 + e * Real.cos θ := one_add_ecc_mul_cos_pos he θ
  have hcos := Real.norm_mul_cos_arctan2 (Real.sqrt (1 - e ^ 2) * Real.sin θ) (e + Real.cos θ)
  rw [sqrt_eccAnomaly_num_sq he θ] at hcos
  rw [eccAnomalyFromTrue_def, eccAnomalyCos_apply, eq_div_iff (ne_of_gt hdenom), mul_comm]
  exact hcos

/-- Equation (15b) (`main.tex:223`):
$\sin E_i = \frac{\sqrt{1 - e^2}\sin\theta_i}{1 + e\cos\theta_i}$ for
$E_i = \text{eccAnomalyFromTrue }e\ \theta_i$ and $|e| < 1$. -/
theorem sin_eccAnomalyFromTrue {e : ℝ} (he : |e| < 1) (θ : ℝ) :
    Real.sin (eccAnomalyFromTrue e θ) = eccAnomalySin e θ := by
  have hdenom : 0 < 1 + e * Real.cos θ := one_add_ecc_mul_cos_pos he θ
  have hsin := Real.norm_mul_sin_arctan2 (Real.sqrt (1 - e ^ 2) * Real.sin θ) (e + Real.cos θ)
  rw [sqrt_eccAnomaly_num_sq he θ] at hsin
  rw [eccAnomalyFromTrue_def, eccAnomalySin_apply, eq_div_iff (ne_of_gt hdenom), mul_comm]
  exact hsin

/-- Equation (16) (`main.tex:227–229`):
$$\tan E_i = \frac{\sin E_i}{\cos E_i} = \frac{\sqrt{1 - e^2}\sin\theta_i}{e + \cos\theta_i}.$$ -/
theorem tan_eccAnomalyFromTrue_chain {e : ℝ} (he : |e| < 1) (θ : ℝ) :
    Real.tan (eccAnomalyFromTrue e θ) =
        Real.sin (eccAnomalyFromTrue e θ) / Real.cos (eccAnomalyFromTrue e θ) ∧
      Real.sin (eccAnomalyFromTrue e θ) / Real.cos (eccAnomalyFromTrue e θ) =
        (Real.sqrt (1 - e ^ 2) * Real.sin θ) / (e + Real.cos θ) := by
  have hdenom : 1 + e * Real.cos θ ≠ 0 := ne_of_gt (one_add_ecc_mul_cos_pos he θ)
  refine ⟨Real.tan_eq_sin_div_cos (eccAnomalyFromTrue e θ), ?_⟩
  rw [sin_eccAnomalyFromTrue he θ, cos_eccAnomalyFromTrue he θ, eccAnomalySin_apply,
    eccAnomalyCos_apply]
  exact div_div_div_cancel_right₀ hdenom _ _

/-- Equation (17) (, `main.tex:231–235`):
$$\tan E_i = \sqrt{1 - e^2}\,\tan\beta_i.$$ -/
theorem tan_eccAnomalyFromTrue_eq_sqrt_mul_tan_headingAngle {e : ℝ} (he : |e| < 1) (θ : ℝ) :
    Real.tan (eccAnomalyFromTrue e θ) =
      Real.sqrt (1 - e ^ 2) * Real.tan (headingAngle e θ) := by
  obtain ⟨h1, h2⟩ := tan_eccAnomalyFromTrue_chain he θ
  rw [h1, h2, tan_headingAngle_eq_ratio, mul_div_assoc]

/-! ### Hodograph Cross/Dot Product Identities and `atan2` Eccentric Anomaly (Equations 18a–21) -/

/-- Equation (18a) (, `main.tex:240–242`): for
$\mathbf{c} = \|\mathbf{c}\|\hat{\mathbf{q}}$ and
$\mathbf{s}_i = \|\mathbf{s}_i\|\,\hat{\mathbf{s}}(\beta_i)$ in the orbital plane with normal
$\hat{\mathbf{w}}$,
$$\|\mathbf{c}\|\,\|\mathbf{s}_i\|\sin\beta_i = \hat{\mathbf{w}}^T(\mathbf{c} \times
  \mathbf{s}_i).$$ -/
theorem inner_w_cross3_center_heading {p q w : Vec3} (hf : IsRightHandedFrame3 p q w)
    (cNorm sNorm β : ℝ) :
    cNorm * sNorm * Real.sin β =
      ⟪w, cross3 (cNorm • q) (sNorm • headingDirection p q β)⟫_ℝ := by
  rw [headingDirection_def]
  simp only [cross3_smul_left, cross3_smul_right, cross3_add_right, hf.cross3_n_t, cross3_self,
    smul_zero, add_zero, smul_neg, inner_smul_right, inner_neg_right, hf.inner_b_b]
  ring

/-- Equation (18b) (, `main.tex:243–245`): for
$\mathbf{c} = \|\mathbf{c}\|\hat{\mathbf{q}}$ and
$\mathbf{s}_i = \|\mathbf{s}_i\|\,\hat{\mathbf{s}}(\beta_i)$ in the orbital plane,
$$\|\mathbf{c}\|\,\|\mathbf{s}_i\|\cos\beta_i = \mathbf{c}^T\mathbf{s}_i.$$ -/
theorem inner_center_heading {p q w : Vec3} (hf : IsRightHandedFrame3 p q w)
    (cNorm sNorm β : ℝ) :
    cNorm * sNorm * Real.cos β =
      ⟪cNorm • q, sNorm • headingDirection p q β⟫_ℝ := by
  rw [headingDirection_def]
  simp only [inner_smul_left, inner_smul_right, inner_add_right, starRingEnd_apply,
    star_trivial, hf.inner_n_t, hf.inner_n_n]
  ring

/-- Norm-explicit form of Equations (18a) and (18b) (,
`main.tex:238–246`) for $\mathbf{c} = c_q\hat{\mathbf{q}}$ ($c_q \ge 0$) and
$\mathbf{s}_i = \alpha_i\,\hat{\mathbf{s}}(\beta_i)$ ($\alpha_i \ge 0$). -/
theorem norm_mul_norm_sin_cos_heading {p q w : Vec3} (hf : IsRightHandedFrame3 p q w)
    {cq α : ℝ} (hcq : 0 ≤ cq) (hα : 0 ≤ α) (β : ℝ) :
    let c := cq • q
    let s := α • headingDirection p q β
    ‖c‖ * ‖s‖ * Real.sin β = ⟪w, cross3 c s⟫_ℝ ∧
      ‖c‖ * ‖s‖ * Real.cos β = ⟪c, s⟫_ℝ := by
  dsimp
  have hnorm_c : ‖cq • q‖ = cq := by
    rw [norm_smul, hf.norm_n, mul_one, Real.norm_eq_abs, abs_of_nonneg hcq]
  have hnorm_s : ‖α • headingDirection p q β‖ = α := by
    rw [norm_smul, (norm_headingDirection_and_inner_w hf β).1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hα]
  rw [hnorm_c, hnorm_s]
  exact ⟨inner_w_cross3_center_heading hf cq α β, inner_center_heading hf cq α β⟩

/-- Vector expression for $\tan E_i$ in terms of eccentricity $e$, hodograph center $\mathbf{c}$,
orbit normal $\hat{\mathbf{w}}$, and heading vector $\mathbf{s}_i$ (`main.tex:248–250`,
Equation 19):
$$\tan E_i = \sqrt{1 - e^2}\,\frac{\hat{\mathbf{w}}^T(\mathbf{c} \times
  \mathbf{s}_i)}{\mathbf{c}^T\mathbf{s}_i}.$$ -/
noncomputable def eccAnomalyTanVec (e : ℝ) (c w s : Vec3) : ℝ :=
  Real.sqrt (1 - e ^ 2) * (⟪w, cross3 c s⟫_ℝ / ⟪c, s⟫_ℝ)

/-- Unfolding lemma for `eccAnomalyTanVec`. -/
theorem eccAnomalyTanVec_def (e : ℝ) (c w s : Vec3) :
    eccAnomalyTanVec e c w s = Real.sqrt (1 - e ^ 2) * (⟪w, cross3 c s⟫_ℝ / ⟪c, s⟫_ℝ) := by
  rfl

/-- Equation (19) (`main.tex:248–250`): substituting Equations (18a)–(18b) into Equation (17) yields
$$\tan E_i = \sqrt{1 - e^2}\,\frac{\hat{\mathbf{w}}^T(\mathbf{c} \times
  \mathbf{s}_i)}{\mathbf{c}^T\mathbf{s}_i}.$$ -/
theorem tan_eccAnomaly_eq_eccAnomalyTanVec {e : ℝ} (he : |e| < 1)
    {p q w : Vec3} (hf : IsRightHandedFrame3 p q w) {cq α : ℝ}
    (hcq : cq ≠ 0) (hα : α ≠ 0) (θ : ℝ) :
    Real.tan (eccAnomalyFromTrue e θ) =
      eccAnomalyTanVec e (cq • q) w (α • headingDirection p q (headingAngle e θ)) := by
  rw [tan_eccAnomalyFromTrue_eq_sqrt_mul_tan_headingAngle he θ, eccAnomalyTanVec_def]
  congr 1
  rw [← inner_w_cross3_center_heading hf cq α (headingAngle e θ),
    ← inner_center_heading hf cq α (headingAngle e θ), Real.tan_eq_sin_div_cos]
  have hprod : cq * α ≠ 0 := mul_ne_zero hcq hα
  exact (mul_div_mul_left (Real.sin (headingAngle e θ)) (Real.cos (headingAngle e θ)) hprod).symm

/-- Non-zero scaling invariance of Equation (19) (`main.tex:251–252`: *"any non-zero scaling of the
heading vector $\mathbf{s}_i$ provides the same estimate of eccentric anomaly (i.e., both
$\mathbf{s}_i$ and $\alpha_i\mathbf{s}_i$ produce the same value)"*). -/
theorem eccAnomalyTanVec_smul (e : ℝ) (c w s : Vec3) {α : ℝ} (hα : α ≠ 0) :
    eccAnomalyTanVec e c w (α • s) = eccAnomalyTanVec e c w s := by
  rw [eccAnomalyTanVec_def, eccAnomalyTanVec_def, cross3_smul_right, inner_smul_right,
    inner_smul_right, mul_div_mul_left _ _ hα]

/-- Projective lift of `eccAnomalyTanVec` to the projective plane
$\mathbb{P}(\mathbb{R}^3) = \text{Projectivization }\mathbb{R}\text{ Vec3}$ (`main.tex:115, 251`):
because `eccAnomalyTanVec` is invariant under every non-zero scaling $\mathbf{s}_i \mapsto
\alpha_i\mathbf{s}_i$, it induces a well-defined function on $\mathbb{P}^2$. -/
noncomputable def eccAnomalyTanProjective (e : ℝ) (c w : Vec3)
    (s : Projectivization ℝ Vec3) : ℝ :=
  eccAnomalyTanVec e c w s.rep

/-- Evaluating `eccAnomalyTanProjective` on `Projectivization.mk ℝ s hs` agrees with
`eccAnomalyTanVec e c w s` (`main.tex:251–252`). -/
@[simp, grind =]
theorem eccAnomalyTanProjective_mk (e : ℝ) (c w s : Vec3) (hs : s ≠ 0) :
    eccAnomalyTanProjective e c w (Projectivization.mk ℝ s hs) =
      eccAnomalyTanVec e c w s := by
  rw [eccAnomalyTanProjective]
  have hmk := Projectivization.mk_rep (Projectivization.mk ℝ s hs)
  rw [Projectivization.mk_eq_mk_iff] at hmk
  rcases hmk with ⟨u, hu⟩
  rw [← hu]
  exact eccAnomalyTanVec_smul e c w s u.ne_zero

/-- Expression for $\tan E_i$ written purely in terms of the hodograph parameters $(R, \mathbf{c})$,
the orbit normal $\hat{\mathbf{w}}$, and a heading vector $\mathbf{s}_i$ (`main.tex:253–255`,
Equation 20):
$$\tan E_i = \frac{\sqrt{R^2 - \mathbf{c}^T\mathbf{c}}\,[\hat{\mathbf{w}}^T(\mathbf{c} \times
  \mathbf{s}_i)]}{R\,\mathbf{c}^T\mathbf{s}_i}.$$ -/
noncomputable def eccAnomalyTanHodograph (R : ℝ) (c w s : Vec3) : ℝ :=
  (Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) * ⟪w, cross3 c s⟫_ℝ) / (R * ⟪c, s⟫_ℝ)

/-- Unfolding lemma for `eccAnomalyTanHodograph`. -/
theorem eccAnomalyTanHodograph_def (R : ℝ) (c w s : Vec3) :
    eccAnomalyTanHodograph R c w s =
      (Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) * ⟪w, cross3 c s⟫_ℝ) / (R * ⟪c, s⟫_ℝ) := by
  rfl

/-- Equation (20) (`main.tex:252–255`): substituting $e = \|\mathbf{c}\| / R$ (Equation 11) into
Equation (19) yields
$$\sqrt{1 - e^2}\,\frac{\hat{\mathbf{w}}^T(\mathbf{c} \times
  \mathbf{s}_i)}{\mathbf{c}^T\mathbf{s}_i} =
  \frac{\sqrt{R^2 - \mathbf{c}^T\mathbf{c}}\,[\hat{\mathbf{w}}^T(\mathbf{c} \times
    \mathbf{s}_i)]}{R\,\mathbf{c}^T\mathbf{s}_i}.$$ -/
theorem eccAnomalyTanVec_eq_eccAnomalyTanHodograph {R : ℝ} (hR : 0 < R) (c w s : Vec3) :
    eccAnomalyTanVec (eccFromHodograph R c) c w s = eccAnomalyTanHodograph R c w s := by
  rw [eccAnomalyTanVec_def, eccFromHodograph_apply, eccAnomalyTanHodograph_def]
  have hsub : 1 - (‖c‖ / R) ^ 2 = (R ^ 2 - ⟪c, c⟫_ℝ) / R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, div_pow, sub_div, div_self (pow_ne_zero 2 (ne_of_gt hR))]
  have hsqrt : Real.sqrt (1 - (‖c‖ / R) ^ 2) = Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) / R := by
    rw [hsub, Real.sqrt_div' _ (sq_nonneg R), Real.sqrt_sq (le_of_lt hR)]
  rw [hsqrt, div_mul_div_comm]

/-- Non-zero scalar invariance of Equation (20) (`main.tex:251–255`). -/
theorem eccAnomalyTanHodograph_smul (R : ℝ) (c w s : Vec3) {α : ℝ} (hα : α ≠ 0) :
    eccAnomalyTanHodograph R c w (α • s) = eccAnomalyTanHodograph R c w s := by
  rw [eccAnomalyTanHodograph_def, eccAnomalyTanHodograph_def, cross3_smul_right, inner_smul_right,
    inner_smul_right]
  calc
    Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) * (α * ⟪w, cross3 c s⟫_ℝ) / (R * (α * ⟪c, s⟫_ℝ))
      = (α * (Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) * ⟪w, cross3 c s⟫_ℝ)) /
          (α * (R * ⟪c, s⟫_ℝ)) := by ring_nf
    _ = Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) * ⟪w, cross3 c s⟫_ℝ / (R * ⟪c, s⟫_ℝ) :=
        mul_div_mul_left _ _ hα

/-- Quadrant-discriminating hodograph estimate of eccentric anomaly $E_i$ (`main.tex:256–261`,
Equation 21, ):
$$E_i = \mathrm{atan2}\left(\sqrt{R^2 - \mathbf{c}^T\mathbf{c}}\,[\hat{\mathbf{w}}^T(\mathbf{c}
  \times \mathbf{s}_i)], \, R\,\mathbf{c}^T\mathbf{s}_i\right).$$ -/
noncomputable def eccAnomalyHodograph (R : ℝ) (c w s : Vec3) : ℝ :=
  Real.arctan2 (Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) * ⟪w, cross3 c s⟫_ℝ) (R * ⟪c, s⟫_ℝ)

/-- Unfolding lemma for `eccAnomalyHodograph`. -/
theorem eccAnomalyHodograph_def (R : ℝ) (c w s : Vec3) :
    eccAnomalyHodograph R c w s =
      Real.arctan2 (Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) * ⟪w, cross3 c s⟫_ℝ) (R * ⟪c, s⟫_ℝ) := by
  rfl

/-- Positive scaling invariance of Equation (21) (,
`main.tex:251–261`): for any positive scale factor $\alpha > 0$, replacing $\mathbf{s}_i$ by
$\alpha\mathbf{s}_i$ produces the exact same quadrant-discriminating eccentric anomaly $E_i$. -/
theorem eccAnomalyHodograph_smul_pos (R : ℝ) (c w s : Vec3) {α : ℝ} (hα : 0 < α) :
    eccAnomalyHodograph R c w (α • s) = eccAnomalyHodograph R c w s := by
  rw [eccAnomalyHodograph_def, eccAnomalyHodograph_def, cross3_smul_right, inner_smul_right,
    inner_smul_right, Real.arctan2_def, Real.arctan2_def]
  have hz :
      (((R * (α * ⟪c, s⟫_ℝ) : ℝ) : ℂ) +
          ((Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) * (α * ⟪w, cross3 c s⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
        (α : ℂ) * (((R * ⟪c, s⟫_ℝ : ℝ) : ℂ) +
          ((Real.sqrt (R ^ 2 - ⟪c, c⟫_ℝ) * ⟪w, cross3 c s⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hz, Complex.arg_real_mul _ hα]

/-- Taking the tangent of Equation (21) recovers Equation (20) (`main.tex:254–260`). -/
theorem tan_eccAnomalyHodograph (R : ℝ) (c w s : Vec3) :
    Real.tan (eccAnomalyHodograph R c w s) = eccAnomalyTanHodograph R c w s := by
  rw [eccAnomalyHodograph_def, eccAnomalyTanHodograph_def, Real.arctan2_def, Complex.tan_arg]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]

/-- **Main Hodograph Eccentric Anomaly Theorem** (`main.tex:256–261`, Equation 21,
): for any non-circular orbit ($\mu > 0, h > 0, e > 0$) with
hodograph parameters $R = \mu / h$ and $\mathbf{c} = (\mu e / h)\hat{\mathbf{q}}$, and for any
positive-scale heading observation $\mathbf{s}_i$ of $\mathbf{v}(\theta_i)$, Equation (21) recovers
the exact eccentric anomaly $E_i = \text{eccAnomalyFromTrue }e\ \theta_i$. -/
theorem eccAnomalyHodograph_eq_eccAnomalyFromTrue {μ h e : ℝ} (hμ : 0 < μ) (hh : 0 < h)
    (he0 : 0 < e) {p q w s : Vec3} (hf : IsRightHandedFrame3 p q w) (θ : ℝ)
    (hs : IsHeadingVector s (perifocalVelocity μ h e p q θ)) :
    eccAnomalyHodograph (hodographRadius μ h) (hodographCenter μ h e q) w s =
      eccAnomalyFromTrue e θ := by
  rcases isHeadingVector_iff.mp hs with ⟨α, hα, rfl⟩
  rw [eccAnomalyHodograph_smul_pos _ _ _ _ hα]
  have hR_pos : 0 < hodographRadius μ h := by
    rw [hodographRadius_apply]
    exact div_pos hμ hh
  set R := hodographRadius μ h
  have hc : hodographCenter μ h e q = (R * e) • q :=
    hodographCenter_eq_radius_mul_ecc_smul μ h e q
  have hv : perifocalVelocity μ h e p q θ = R • ((-Real.sin θ) • p + (e + Real.cos θ) • q) := by
    rw [perifocalVelocity_def, ← hodographRadius_apply]
  have hcross : ⟪w, cross3 (hodographCenter μ h e q) (perifocalVelocity μ h e p q θ)⟫_ℝ =
      R ^ 2 * e * Real.sin θ := by
    rw [hc, hv]
    simp only [cross3_smul_left, cross3_smul_right, cross3_add_right, hf.cross3_n_t, cross3_self,
      smul_zero, add_zero, smul_neg, inner_smul_right, inner_neg_right, hf.inner_b_b]
    ring
  have hdot : ⟪hodographCenter μ h e q, perifocalVelocity μ h e p q θ⟫_ℝ =
      R ^ 2 * e * (e + Real.cos θ) := by
    rw [hc, hv]
    simp only [inner_smul_left, inner_smul_right, inner_add_right, starRingEnd_apply,
      star_trivial, hf.inner_n_t, hf.inner_n_n]
    ring
  have hRc : Real.sqrt (R ^ 2 - ⟪hodographCenter μ h e q, hodographCenter μ h e q⟫_ℝ) =
      R * Real.sqrt (1 - e ^ 2) := by
    rw [hc, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hf.inner_n_n]
    have hsub : R ^ 2 - R * e * (R * e * 1) = R ^ 2 * (1 - e ^ 2) := by ring
    rw [hsub, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (le_of_lt hR_pos)]
  rw [eccAnomalyHodograph_def, hcross, hdot, hRc, eccAnomalyFromTrue_def, Real.arctan2_def,
    Real.arctan2_def]
  have hscale : 0 < R ^ 3 * e := mul_pos (pow_pos hR_pos 3) he0
  have hz :
      (((R * (R ^ 2 * e * (e + Real.cos θ)) : ℝ) : ℂ) +
          ((R * Real.sqrt (1 - e ^ 2) * (R ^ 2 * e * Real.sin θ) : ℝ) : ℂ) * Complex.I) =
        ((R ^ 3 * e : ℝ) : ℂ) * (((e + Real.cos θ : ℝ) : ℂ) +
          ((Real.sqrt (1 - e ^ 2) * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hz, Complex.arg_real_mul _ hscale]

/-! ### Kepler's Equation and Sign Erratum Analysis (Equation 13) -/

/-- Classical Kepler mean anomaly $M_i = E_i - e\sin E_i$ measured from periapsis passage $t_0$
(`main.tex:205–208, 488–491`, Table 3; see `README.md#formalization-notes` regarding the printed
sign in
Equation 13). -/
noncomputable def keplerMeanAnomaly (e E : ℝ) : ℝ :=
  E - e * Real.sin E

/-- Unfolding lemma for `keplerMeanAnomaly`. -/
theorem keplerMeanAnomaly_def (e E : ℝ) :
    keplerMeanAnomaly e E = E - e * Real.sin E := by
  rfl

/-- Simp evaluation of `keplerMeanAnomaly`. -/
@[simp, grind =]
theorem keplerMeanAnomaly_apply (e E : ℝ) :
    keplerMeanAnomaly e E = E - e * Real.sin E := by
  rfl

/-- Printed display formula $M_i^{\mathrm{printed}} = E_i + e\sin E_i$ appearing in Equation (13)
(, `main.tex:207`) and Equation (35) (`main.tex:371`). -/
noncomputable def printedMeanAnomaly (e E : ℝ) : ℝ :=
  E + e * Real.sin E

/-- Unfolding lemma for `printedMeanAnomaly`. -/
theorem printedMeanAnomaly_def (e E : ℝ) :
    printedMeanAnomaly e E = E + e * Real.sin E := by
  rfl

/-- Simp evaluation of `printedMeanAnomaly`. -/
@[simp, grind =]
theorem printedMeanAnomaly_apply (e E : ℝ) :
    printedMeanAnomaly e E = E + e * Real.sin E := by
  rfl

/-- Radial distance identity $r(\theta) = a(1 - e\cos E)$ linking the polar conic radius Equation
(4), the semi-major axis Equation (12), and the eccentric anomaly cosine Equation (15a)
(`main.tex:137, 196, 220`). -/
theorem conicRadius_eq_semiMajorAxis_mul_one_sub_ecc_cos {μ h e : ℝ} (he : |e| < 1) (θ : ℝ) :
    conicRadius μ h e θ =
      semiMajorAxisFromElements μ h e * (1 - e * Real.cos (eccAnomalyFromTrue e θ)) := by
  have hdenom : 1 + e * Real.cos θ ≠ 0 := ne_of_gt (one_add_ecc_mul_cos_pos he θ)
  have h1e : 1 - e ^ 2 ≠ 0 := by
    have hbounds := abs_lt.mp he
    nlinarith
  rw [cos_eccAnomalyFromTrue he θ, conicRadius_apply, semiMajorAxisFromElements_def,
    eccAnomalyCos_apply]
  field_simp [hdenom, h1e]
  ring

/-- Time derivative of the classical Kepler mean anomaly $M(t) = E(t) - e\sin E(t)$ along an
eccentric-anomaly trajectory satisfying $(1 - e\cos E(t))\dot{E}(t) = n$ equals the constant mean
motion $n$ (`main.tex:205–208`). -/
theorem hasDerivAt_keplerMeanAnomaly {e n : ℝ} {E : ℝ → ℝ} {t E' : ℝ}
    (hE : HasDerivAt E E' t) (hrate : (1 - e * Real.cos (E t)) * E' = n) :
    HasDerivAt (fun s ↦ keplerMeanAnomaly e (E s)) n t := by
  have hsin : HasDerivAt (fun s ↦ e * Real.sin (E s)) (e * (Real.cos (E t) * E')) t :=
    ((Real.hasDerivAt_sin (E t)).comp t hE).const_mul e
  refine (hE.sub hsin).congr_deriv ?_
  calc
    E' - e * (Real.cos (E t) * E') = (1 - e * Real.cos (E t)) * E' := by ring
    _ = n := hrate

/-- Classical Kepler mean anomaly $M(E) = E - e\sin E$ is strictly increasing on $\mathbb{R}$
for every elliptic orbit $|e| < 1$, because $dM/dE = 1 - e\cos E > 0$ (`main.tex:205–208`). -/
theorem keplerMeanAnomaly_strictMono {e : ℝ} (he : |e| < 1) :
    StrictMono (keplerMeanAnomaly e) := by
  apply strictMono_of_deriv_pos
  intro E
  have hderiv : HasDerivAt (keplerMeanAnomaly e) (1 - e * Real.cos E) E := by
    have hfun : keplerMeanAnomaly e = fun x ↦ x - e * Real.sin x := rfl
    have hsin : HasDerivAt (fun x ↦ e * Real.sin x) (e * Real.cos E) E :=
      (Real.hasDerivAt_sin E).const_mul e
    rw [hfun]
    exact (hasDerivAt_id E).sub hsin
  rw [hderiv.deriv]
  have h1 : |e * Real.cos E| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e) (abs_cos_le_one E)
  linarith [(abs_le.mp h1).2, (abs_lt.mp he).2]

/-- For every elliptic orbit $|e| < 1$, the classical Kepler mean anomaly preserves the principal
branch $(-\pi, \pi]$: whenever $E \in (-\pi, \pi]$, $E - e\sin E \in (-\pi, \pi]$
(`main.tex:205–208, 377–384`). -/
theorem keplerMeanAnomaly_mem_Ioc {e E : ℝ} (he : |e| < 1) (hE : E ∈ Ioc (-Real.pi) Real.pi) :
    keplerMeanAnomaly e E ∈ Ioc (-Real.pi) Real.pi := by
  have hmono := keplerMeanAnomaly_strictMono he
  have hneg : keplerMeanAnomaly e (-Real.pi) = -Real.pi := by
    simp [keplerMeanAnomaly_apply]
  have hpos : keplerMeanAnomaly e Real.pi = Real.pi := by
    simp [keplerMeanAnomaly_apply]
  exact ⟨by rw [← hneg]; exact hmono hE.1, by rw [← hpos]; exact hmono.monotone hE.2⟩

/-- Half-angle formula relating eccentric anomaly $E$ and true anomaly $\theta \in (-\pi, \pi)$ for
any elliptic orbit $|e| < 1$:
$$E(\theta) = 2\arctan\left(\sqrt{\frac{1 - e}{1 + e}}\tan\frac{\theta}{2}\right).$$ -/
theorem eccAnomalyFromTrue_eq_two_mul_arctan_tan_half {e θ : ℝ} (he : |e| < 1)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    eccAnomalyFromTrue e θ =
      2 * Real.arctan (Real.sqrt ((1 - e) / (1 + e)) * Real.tan (θ / 2)) := by
  have hbounds := abs_lt.mp he
  have h1pe : 0 < 1 + e := by linarith
  have h1me : 0 < 1 - e := by linarith
  have hcos_half_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos_half_ne : Real.cos (θ / 2) ≠ 0 := ne_of_gt hcos_half_pos
  set k := Real.sqrt ((1 - e) / (1 + e))
  set u := k * Real.tan (θ / 2)
  set α := 2 * Real.arctan u
  have hk_sq : k ^ 2 = (1 - e) / (1 + e) :=
    Real.sq_sqrt (div_nonneg (le_of_lt h1me) (le_of_lt h1pe))
  have hk_mul : k * (1 + e) = Real.sqrt (1 - e ^ 2) := by
    have hk_nonneg : 0 ≤ k := Real.sqrt_nonneg _
    have hsq : (k * (1 + e)) ^ 2 = 1 - e ^ 2 := by
      rw [mul_pow, hk_sq]
      field_simp [ne_of_gt h1pe]
      ring
    rw [← Real.sqrt_sq (mul_nonneg hk_nonneg (le_of_lt h1pe)), hsq]
  have hα_mem : α ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan u],
     by linarith [Real.arctan_lt_pi_div_two u]⟩
  have hdenom : 0 < 1 + e * Real.cos θ := one_add_ecc_mul_cos_pos he θ
  have h1u_pos : 0 < 1 + u ^ 2 := by positivity
  have hcos_α : Real.cos α = (1 - u ^ 2) / (1 + u ^ 2) := by
    have h1 : Real.cos α = 2 * Real.cos (Real.arctan u) ^ 2 - 1 := Real.cos_two_mul (Real.arctan u)
    rw [h1, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (le_of_lt h1u_pos)]
    field_simp [ne_of_gt h1u_pos]
    ring
  have hsin_α : Real.sin α = 2 * u / (1 + u ^ 2) := by
    have h1 : Real.sin α = 2 * Real.sin (Real.arctan u) * Real.cos (Real.arctan u) :=
      Real.sin_two_mul (Real.arctan u)
    rw [h1, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) = 1 + u ^ 2 :=
      Real.mul_self_sqrt (le_of_lt h1u_pos)
    calc
      2 * (u / Real.sqrt (1 + u ^ 2)) * (1 / Real.sqrt (1 + u ^ 2))
        = 2 * u / (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) := by ring
      _ = 2 * u / (1 + u ^ 2) := by rw [hsq]
  have hcos_θ : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (θ / 2)
  have hsin_θ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  have htrig : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hu_def : u = k * (Real.sin (θ / 2) / Real.cos (θ / 2)) := by
    dsimp only [u]
    rw [Real.tan_eq_sin_div_cos]
  have h1u_eq : (1 + u ^ 2) * ((1 + e) * Real.cos (θ / 2) ^ 2) = 1 + e * Real.cos θ := by
    rw [hu_def, mul_pow, hk_sq, div_pow]
    field_simp [ne_of_gt h1pe, hcos_half_ne]
    rw [hcos_θ]
    linear_combination (1 - e) * htrig
  have hcos_eq : (1 + e * Real.cos θ) * Real.cos α = e + Real.cos θ := by
    rw [hcos_α, ← h1u_eq]
    have hnum : (1 - u ^ 2) * ((1 + e) * Real.cos (θ / 2) ^ 2) = e + Real.cos θ := by
      rw [hu_def, mul_pow, hk_sq, div_pow]
      field_simp [ne_of_gt h1pe, hcos_half_ne]
      rw [hcos_θ]
      linear_combination -(1 - e) * htrig
    calc
      (1 + u ^ 2) * ((1 + e) * Real.cos (θ / 2) ^ 2) * ((1 - u ^ 2) / (1 + u ^ 2))
        = (1 - u ^ 2) * ((1 + e) * Real.cos (θ / 2) ^ 2) := by field_simp [ne_of_gt h1u_pos]
      _ = e + Real.cos θ := hnum
  have hsin_eq : (1 + e * Real.cos θ) * Real.sin α = Real.sqrt (1 - e ^ 2) * Real.sin θ := by
    rw [hsin_α, ← h1u_eq]
    have hnum : 2 * u * ((1 + e) * Real.cos (θ / 2) ^ 2) = Real.sqrt (1 - e ^ 2) * Real.sin θ := by
      rw [hu_def, hsin_θ, ← hk_mul]
      field_simp [hcos_half_ne]
    calc
      (1 + u ^ 2) * ((1 + e) * Real.cos (θ / 2) ^ 2) * (2 * u / (1 + u ^ 2))
        = 2 * u * ((1 + e) * Real.cos (θ / 2) ^ 2) := by field_simp [ne_of_gt h1u_pos]
      _ = Real.sqrt (1 - e ^ 2) * Real.sin θ := hnum
  rw [eccAnomalyFromTrue_def, ← hsin_eq, ← hcos_eq]
  exact Real.arctan2_mul_sin_cos hdenom hα_mem

/-- Derivative of the eccentric anomaly $E(\theta)$ with respect to true anomaly $\theta$ on
$(-\pi, \pi)$ for any elliptic orbit $|e| < 1$:
$$\frac{dE}{d\theta} = \frac{\sqrt{1 - e^2}}{1 + e\cos\theta}.$$ -/
theorem hasDerivAt_eccAnomalyFromTrue {e θ : ℝ} (he : |e| < 1)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt (eccAnomalyFromTrue e) (Real.sqrt (1 - e ^ 2) / (1 + e * Real.cos θ)) θ := by
  have hbounds := abs_lt.mp he
  have h1pe : 0 < 1 + e := by linarith
  have h1me : 0 < 1 - e := by linarith
  set k := Real.sqrt ((1 - e) / (1 + e))
  have hk_sq : k ^ 2 = (1 - e) / (1 + e) :=
    Real.sq_sqrt (div_nonneg (le_of_lt h1me) (le_of_lt h1pe))
  have hk_mul : k * (1 + e) = Real.sqrt (1 - e ^ 2) := by
    have hk_nonneg : 0 ≤ k := Real.sqrt_nonneg _
    have hsq : (k * (1 + e)) ^ 2 = 1 - e ^ 2 := by
      rw [mul_pow, hk_sq]
      field_simp [ne_of_gt h1pe]
      ring
    rw [← Real.sqrt_sq (mul_nonneg hk_nonneg (le_of_lt h1pe)), hsq]
  have hcos_half_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos_half_ne : Real.cos (θ / 2) ≠ 0 := ne_of_gt hcos_half_pos
  have heq : eccAnomalyFromTrue e =ᶠ[nhds θ]
      fun x ↦ 2 * Real.arctan (k * Real.tan (x / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx
    exact eccAnomalyFromTrue_eq_two_mul_arctan_tan_half he hx
  rw [Filter.EventuallyEq.hasDerivAt_iff heq]
  have hhalf : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  have htan : HasDerivAt (fun x : ℝ ↦ Real.tan (x / 2))
      ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tan hcos_half_ne).comp θ hhalf
  have hu : HasDerivAt (fun x : ℝ ↦ k * Real.tan (x / 2))
      (k * ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2))) θ :=
    htan.const_mul k
  have harc := ((Real.hasDerivAt_arctan (k * Real.tan (θ / 2))).comp θ hu).const_mul 2
  refine harc.congr_deriv ?_
  have hdenom_pos : 0 < 1 + e * Real.cos θ := one_add_ecc_mul_cos_pos he θ
  have hcos_θ : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (θ / 2)
  have htrig : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have h1u_eq : (1 + (k * Real.tan (θ / 2)) ^ 2) * ((1 + e) * Real.cos (θ / 2) ^ 2) =
      1 + e * Real.cos θ := by
    rw [Real.tan_eq_sin_div_cos, mul_pow, hk_sq, div_pow]
    field_simp [ne_of_gt h1pe, hcos_half_ne]
    rw [hcos_θ]
    linear_combination (1 - e) * htrig
  have h1u_pos : 0 < 1 + (k * Real.tan (θ / 2)) ^ 2 := by positivity
  rw [← hk_mul, ← h1u_eq]
  field_simp [ne_of_gt h1u_pos, ne_of_gt h1pe, hcos_half_ne]

/-- For every elliptic orbit $|e| < 1$, `eccAnomalyFromTrue e` is strictly increasing on
$(-\pi, \pi)$ (`main.tex:218–229`). -/
theorem eccAnomalyFromTrue_strictMonoOn_Ioo {e : ℝ} (he : |e| < 1) :
    StrictMonoOn (eccAnomalyFromTrue e) (Ioo (-Real.pi) Real.pi) := by
  have h1e : 0 < 1 - e ^ 2 := by
    have hbounds := abs_lt.mp he
    nlinarith
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-Real.pi) Real.pi)
  · exact fun x hx ↦ (hasDerivAt_eccAnomalyFromTrue he hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_eccAnomalyFromTrue he hx).deriv]
    exact div_pos (Real.sqrt_pos.mpr h1e) (one_add_ecc_mul_cos_pos he x)

/-- **Two-Body Dynamical Derivation of Kepler's Equation** (`main.tex:132–139, 196, 205–214`,
Equations 3–4, 12, 13–15b): along any elliptic two-body trajectory ($\mu > 0$, $h > 0$, $|e| < 1$)
with true anomaly $\theta(t) \in (-\pi, \pi)$ satisfying angular momentum conservation
$\dot{\theta}(t) = h / r(\theta(t))^2$, the time derivative of the classical Kepler mean anomaly
$M(t) = E(\theta(t)) - e\sin E(\theta(t))$ equals the constant mean motion
$n = \sqrt{\mu / a^3}$ identically. -/
theorem hasDerivAt_keplerMeanAnomaly_of_twoBody {μ h e : ℝ} (hμ : 0 < μ) (hh : 0 < h)
    (he : |e| < 1) {θ : ℝ → ℝ} {t : ℝ} (hθ_mem : θ t ∈ Ioo (-Real.pi) Real.pi)
    (hθ : HasDerivAt θ (h / conicRadius μ h e (θ t) ^ 2) t) :
    HasDerivAt (fun s ↦ keplerMeanAnomaly e (eccAnomalyFromTrue e (θ s)))
      (meanMotionFromSemiMajorAxis μ (semiMajorAxisFromElements μ h e)) t := by
  have h1e : 0 < 1 - e ^ 2 := by
    have hbounds := abs_lt.mp he
    nlinarith
  have hdenom : 0 < 1 + e * Real.cos (θ t) := one_add_ecc_mul_cos_pos he (θ t)
  have hE : HasDerivAt (fun s ↦ eccAnomalyFromTrue e (θ s))
      ((Real.sqrt (1 - e ^ 2) / (1 + e * Real.cos (θ t))) *
        (h / conicRadius μ h e (θ t) ^ 2)) t :=
    (hasDerivAt_eccAnomalyFromTrue he hθ_mem).comp t hθ
  apply hasDerivAt_keplerMeanAnomaly hE
  rw [cos_eccAnomalyFromTrue he (θ t), eccAnomalyCos_apply, conicRadius_apply,
    meanMotionFromSemiMajorAxis_def, semiMajorAxisFromElements_def]
  have h1me_cos : 1 - e * ((e + Real.cos (θ t)) / (1 + e * Real.cos (θ t))) =
      (1 - e ^ 2) / (1 + e * Real.cos (θ t)) := by
    field_simp [ne_of_gt hdenom]
    ring
  rw [h1me_cos]
  have hpos_lhs : 0 ≤ (1 - e ^ 2) * Real.sqrt (1 - e ^ 2) * μ ^ 2 / h ^ 3 := by positivity
  have hlhs : (1 - e ^ 2) / (1 + e * Real.cos (θ t)) *
      (Real.sqrt (1 - e ^ 2) / (1 + e * Real.cos (θ t)) *
        (h / ((h ^ 2 / μ) / (1 + e * Real.cos (θ t))) ^ 2)) =
      (1 - e ^ 2) * Real.sqrt (1 - e ^ 2) * μ ^ 2 / h ^ 3 := by
    field_simp [ne_of_gt hμ, ne_of_gt hh, ne_of_gt hdenom]
  rw [hlhs]
  have hrad : μ / ((h ^ 2 / μ) / (1 - e ^ 2)) ^ 3 =
      ((1 - e ^ 2) * Real.sqrt (1 - e ^ 2) * μ ^ 2 / h ^ 3) ^ 2 := by
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1e)]
    field_simp [ne_of_gt hμ, ne_of_gt hh, ne_of_gt h1e]
  rw [hrad, Real.sqrt_sq hpos_lhs]

/-- **Two-Body Dynamical Derivative of the Printed Formula `E + e sin E`** (`main.tex:207, 371`;
see `README.md#formalization-notes`): along an elliptic two-body trajectory satisfying
$\dot{\theta} = h / r^2$, the
time derivative of `printedMeanAnomaly e (eccAnomalyFromTrue e (θ s))` is
$n \cdot \frac{1 + e\cos E}{1 - e\cos E}$, which differs from the constant mean motion $n$ whenever
$e \neq 0$ and $\cos E \neq 0$. -/
theorem hasDerivAt_printedMeanAnomaly_of_twoBody {μ h e : ℝ} (hμ : 0 < μ) (hh : 0 < h)
    (he : |e| < 1) {θ : ℝ → ℝ} {t : ℝ} (hθ_mem : θ t ∈ Ioo (-Real.pi) Real.pi)
    (hθ : HasDerivAt θ (h / conicRadius μ h e (θ t) ^ 2) t) :
    let E := eccAnomalyFromTrue e (θ t)
    let n := meanMotionFromSemiMajorAxis μ (semiMajorAxisFromElements μ h e)
    HasDerivAt (fun s ↦ printedMeanAnomaly e (eccAnomalyFromTrue e (θ s)))
      (n * ((1 + e * Real.cos E) / (1 - e * Real.cos E))) t := by
  dsimp
  have h1e : 0 < 1 - e ^ 2 := by
    have hbounds := abs_lt.mp he
    nlinarith
  have hdenom : 0 < 1 + e * Real.cos (θ t) := one_add_ecc_mul_cos_pos he (θ t)
  have hE : HasDerivAt (fun s ↦ eccAnomalyFromTrue e (θ s))
      ((Real.sqrt (1 - e ^ 2) / (1 + e * Real.cos (θ t))) *
        (h / conicRadius μ h e (θ t) ^ 2)) t :=
    (hasDerivAt_eccAnomalyFromTrue he hθ_mem).comp t hθ
  have hsin : HasDerivAt (fun s ↦ e * Real.sin (eccAnomalyFromTrue e (θ s)))
      (e * (Real.cos (eccAnomalyFromTrue e (θ t)) *
        ((Real.sqrt (1 - e ^ 2) / (1 + e * Real.cos (θ t))) *
          (h / conicRadius μ h e (θ t) ^ 2)))) t := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_sin (eccAnomalyFromTrue e (θ t))).comp t hE).const_mul e
  have hM := hasDerivAt_keplerMeanAnomaly_of_twoBody hμ hh he hθ_mem hθ
  have hrate :
      (1 - e * Real.cos (eccAnomalyFromTrue e (θ t))) *
          ((Real.sqrt (1 - e ^ 2) / (1 + e * Real.cos (θ t))) *
            (h / conicRadius μ h e (θ t) ^ 2)) =
        meanMotionFromSemiMajorAxis μ (semiMajorAxisFromElements μ h e) := by
    have hsub := hE.sub hsin
    have huniq := hsub.unique hM
    linarith
  have h1me_pos : 0 < 1 - e * Real.cos (eccAnomalyFromTrue e (θ t)) := by
    have h1 : |e * Real.cos (eccAnomalyFromTrue e (θ t))| ≤ |e| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg e) (abs_cos_le_one _)
    linarith [(abs_le.mp h1).2, (abs_lt.mp he).2]
  refine (hE.add hsin).congr_deriv ?_
  rw [← hrate]
  field_simp [ne_of_gt h1me_pos]

/-- Discrepancy between `printedMeanAnomaly` ($E + e\sin E$) and `keplerMeanAnomaly`
($E - e\sin E$): for any $e \neq 0$ and $\sin E \neq 0$, the two formulas differ by $2e\sin E \neq
0$ (`main.tex:207, 371`; see `README.md#formalization-notes`). -/
theorem printedMeanAnomaly_sub_keplerMeanAnomaly (e E : ℝ) :
    printedMeanAnomaly e E - keplerMeanAnomaly e E = 2 * e * Real.sin E := by
  rw [printedMeanAnomaly_apply, keplerMeanAnomaly_apply]
  ring

/-- For any non-circular elliptic orbit ($0 < e < 1$) and true anomaly $\theta \in (0, \pi)$ (such
as observations $\mathbf{s}_1, \mathbf{s}_2, \mathbf{s}_3$ in Table 3 of `main.tex:488–490`),
$\sin E_i > 0$ and the printed formula $E_i + e\sin E_i$ is strictly greater than the classical
Kepler mean anomaly $E_i - e\sin E_i$ (`main.tex:207, 488–491`; see
`README.md#formalization-notes`). -/
theorem keplerMeanAnomaly_lt_printedMeanAnomaly_of_mem_Ioo {e θ : ℝ}
    (he0 : 0 < e) (he1 : e < 1) (hθ : θ ∈ Ioo 0 Real.pi) :
    keplerMeanAnomaly e (eccAnomalyFromTrue e θ) <
      printedMeanAnomaly e (eccAnomalyFromTrue e θ) := by
  have habs : |e| < 1 := abs_lt.mpr ⟨by linarith, he1⟩
  have hsin_pos : 0 < Real.sin (eccAnomalyFromTrue e θ) := by
    rw [sin_eccAnomalyFromTrue habs θ, eccAnomalySin_apply]
    have h1e : 0 < 1 - e ^ 2 := by nlinarith
    exact div_pos (mul_pos (Real.sqrt_pos.mpr h1e) (Real.sin_pos_of_mem_Ioo hθ))
      (one_add_ecc_mul_cos_pos habs θ)
  rw [ ← sub_pos, printedMeanAnomaly_sub_keplerMeanAnomaly]
  positivity

/-- Concrete intended-domain counterexample on the paper's low lunar orbit ($e = 0.15 = 3/20$,
$\theta = \pi / 2 \in (0, \pi)$) demonstrating that the printed formula $E + e\sin E$ in Equation
(13) does not equal the classical Kepler mean anomaly $E - e\sin E$ (`main.tex:207, 448, 488–491`;
see `README.md#formalization-notes`). -/
theorem table3_keplerSign_counterexample :
    let e : ℝ := 3 / 20
    let θ : ℝ := Real.pi / 2
    0 < e ∧ e < 1 ∧
      printedMeanAnomaly e (eccAnomalyFromTrue e θ) ≠
        keplerMeanAnomaly e (eccAnomalyFromTrue e θ) := by
  dsimp
  have he0 : (0 : ℝ) < 3 / 20 := by norm_num
  have he1 : (3 / 20 : ℝ) < 1 := by norm_num
  have hθ : Real.pi / 2 ∈ Ioo 0 Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  refine ⟨he0, he1, ne_of_gt (keplerMeanAnomaly_lt_printedMeanAnomaly_of_mem_Ioo he0 he1 hθ)⟩

end Papers.arxiv_2210_10120
