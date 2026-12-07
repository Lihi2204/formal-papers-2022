module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v2), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs
import Papers.arxiv_2202_12394.BasicConcepts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4: Geometric Background and Canonical Octagon Procedure

Formalizes Section 4 (*Geometric background of our procedure*, `gauss.tex` lines 192–228,
Fig. 1(B)) of Dmitri Martila and Stefan Groote, *Evaluation of the Gauss integral*
(`arXiv:2202.12394v2`, *Stats* 2022, 5(2), 538–545), under standard Lean axioms:

- Group and inversion laws for `planarRotate`, measurability of `integrationSquare`,
  `rotatedSquare`, and `integrationDisk`, and rotational invariance of the 2D Gaussian integral
  over `rotatedSquare`.
- Inclusion-exclusion identity $\Omega(t) = 2 P^2(t) - \omega(t)$ (`gauss.tex` Eq. (14)) for the
  outer and inner 8-angle figures `outerOctagon t` and `innerOctagon t`.
- Exact half-octant cosine identities `cos_pi_div_eight_sq`, `inv_cos_pi_div_eight_sq`, and
  `cos_pi_div_eight_pos`, non-strict disk-octagon inclusions
  $D(t) \subseteq \mathrm{innerOctagon}(t) \subseteq D(t / \cos(\pi/8)) \subseteq
  \mathrm{outerOctagon}(t) \subseteq D(\sqrt{2}\,t)$, and strict integral inequalities.
- Unconditional properties of the canonical octagon effective widths `innerOctagonWidth t` and
  `outerOctagonWidth t`: $P(t) = P(k_1(t), k_2(t), t)$ and
  $1 < k_1(t) < 1 / \cos(\pi / 8) < k_2(t) < \sqrt{2}$ for all $t > 0$ (`gauss.tex` Eqs. (15)–(17)).
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set
open scoped Real NNReal

/-! ### Planar rotations and rotational invariance of the 2D Gaussian integral -/

/-- Composition law for counterclockwise planar rotations:
$R_{\theta_1 + \theta_2} = R_{\theta_1} \circ R_{\theta_2}$. -/
theorem planarRotate_add (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    planarRotate (θ₁ + θ₂) p = planarRotate θ₁ (planarRotate θ₂ p) := by
  ext <;> simp only [planarRotate_def, Real.cos_add, Real.sin_add] <;> ring

/-- Rotating by $\theta$ and then by $-\theta$ is the identity on $\mathbb{R}^2$. -/
@[simp]
theorem planarRotate_neg_planarRotate (θ : ℝ) (p : ℝ × ℝ) :
    planarRotate (-θ) (planarRotate θ p) = p := by
  rw [← planarRotate_add, neg_add_cancel, planarRotate_zero]

/-- Rotating by $-\theta$ and then by $\theta$ is the identity on $\mathbb{R}^2$. -/
@[simp]
theorem planarRotate_planarRotate_neg (θ : ℝ) (p : ℝ × ℝ) :
    planarRotate θ (planarRotate (-θ) p) = p := by
  rw [← planarRotate_add, add_neg_cancel, planarRotate_zero]

private theorem planarRotate_injective (θ : ℝ) : Function.Injective (planarRotate θ) :=
  fun _ _ hpq ↦ by simpa using congr_arg (planarRotate (-θ)) hpq

/-- The rotated square `rotatedSquare θ t` is the forward image of `integrationSquare t` under
`planarRotate θ`. -/
theorem rotatedSquare_eq_image_planarRotate (θ t : ℝ) :
    rotatedSquare θ t = planarRotate θ '' integrationSquare t := by
  ext p; simp only [rotatedSquare_def, Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun hp ↦ ⟨planarRotate (-θ) p, hp, planarRotate_planarRotate_neg θ p⟩,
    by rintro ⟨q, hq, rfl⟩; rwa [planarRotate_neg_planarRotate]⟩

private noncomputable def planarRotateCLM (θ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]).toContinuousLinearMap

private theorem planarRotateCLM_apply (θ : ℝ) (p : ℝ × ℝ) :
    planarRotateCLM θ p = planarRotate θ p := by
  unfold planarRotateCLM; rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [planarRotate_def, sub_eq_add_neg]

private theorem hasFDerivAt_planarRotate (θ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (planarRotate θ) (planarRotateCLM θ) p := by
  have hfun : planarRotate θ = ⇑(planarRotateCLM θ) := by ext q <;> rw [planarRotateCLM_apply]
  rw [hfun]; exact (planarRotateCLM θ).hasFDerivAt

private theorem det_planarRotateCLM (θ : ℝ) : (planarRotateCLM θ).det = 1 := by
  unfold planarRotateCLM
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- The square $[-t, t]^2$ is Lebesgue measurable in $\mathbb{R}^2$. -/
theorem measurableSet_integrationSquare (t : ℝ) :
    MeasurableSet (integrationSquare t) := by
  rw [integrationSquare_def]; exact measurableSet_Icc.prod measurableSet_Icc

/-- Every rotated square $R_\theta([-t, t]^2)$ is Lebesgue measurable in $\mathbb{R}^2$. -/
theorem measurableSet_rotatedSquare (θ t : ℝ) :
    MeasurableSet (rotatedSquare θ t) := by
  have hcont : Continuous (planarRotate (-θ)) := by
    have hfun : planarRotate (-θ) = ⇑(planarRotateCLM (-θ)) := by
      ext q <;> rw [planarRotateCLM_apply]
    rw [hfun]; exact (planarRotateCLM (-θ)).continuous
  rw [rotatedSquare_def]; exact (measurableSet_integrationSquare t).preimage hcont.measurable

/-- Every closed disk `integrationDisk R` is Lebesgue measurable in $\mathbb{R}^2$. -/
theorem measurableSet_integrationDisk (R : ℝ) : MeasurableSet (integrationDisk R) := by
  rw [integrationDisk_def]
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- The planar standard normal density `gaussDensity2D` is integrable on $\mathbb{R}^2$. -/
theorem integrable_gaussDensity2D : Integrable gaussDensity2D := by
  have hprod :
      Integrable (fun p : ℝ × ℝ ↦ stdNormalDensity p.1 • stdNormalDensity p.2)
        (volume.prod volume) :=
    integrable_stdNormalDensity.smul_prod integrable_stdNormalDensity
  rw [← Measure.volume_eq_prod] at hprod
  exact hprod.congr (Filter.Eventually.of_forall fun p ↦
    (gaussDensity2D_eq_mul_stdNormalDensity p).symm)

/-- The planar Gaussian integral over $[-t, t]^2$ ($t \ge 0$) equals $P^2(t)$. -/
theorem setIntegral_integrationSquare_gaussDensity2D {t : ℝ} (ht : 0 ≤ t) :
    (∫ p in integrationSquare t, gaussDensity2D p) = gaussProb t ^ 2 :=
  (gaussProb_sq_eq_setIntegral_integrationSquare ht).symm

/-- Rotational invariance of the planar Gaussian integral over a rotated square (`gauss.tex`
lines 194–196: turning the square of side length $2t$ by an angle gives $P^2(t)$ again). -/
theorem setIntegral_rotatedSquare_gaussDensity2D (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ p in rotatedSquare θ t, gaussDensity2D p) = gaussProb t ^ 2 := by
  rw [rotatedSquare_eq_image_planarRotate,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (measurableSet_integrationSquare t)
      (fun p _ ↦ (hasFDerivAt_planarRotate θ p).hasFDerivWithinAt)
      (planarRotate_injective θ).injOn]
  simp only [det_planarRotateCLM, abs_one, one_smul, gaussDensity2D_planarRotate]
  exact setIntegral_integrationSquare_gaussDensity2D ht

/-! ### Inclusion-exclusion for the inner and outer 8-angle figures -/

/-- The sum of the Gaussian probability integrals over the outer and inner 8-angle figures equals
twice the squared Gaussian probability $2 P^2(t)$ (`gauss.tex` Eq. (14)). -/
theorem outerOctagonProb_add_innerOctagonProb {t : ℝ} (ht : 0 ≤ t) :
    outerOctagonProb t + innerOctagonProb t = 2 * gaussProb t ^ 2 := by
  rw [outerOctagonProb_def, innerOctagonProb_def, outerOctagon_def, innerOctagon_def]
  set S := integrationSquare t
  set R := rotatedSquare (Real.pi / 4) t
  have hR : MeasurableSet R := measurableSet_rotatedSquare (Real.pi / 4) t
  have hunion : S ∪ R = (S \ R) ∪ R := by ext p; simp
  have h1 :
      (∫ p in S ∪ R, gaussDensity2D p) =
        (∫ p in S \ R, gaussDensity2D p) + ∫ p in R, gaussDensity2D p := by
    rw [hunion]
    exact setIntegral_union disjoint_sdiff_self_left hR
      integrable_gaussDensity2D.integrableOn integrable_gaussDensity2D.integrableOn
  have h2 :
      (∫ p in S ∩ R, gaussDensity2D p) + (∫ p in S \ R, gaussDensity2D p) =
        ∫ p in S, gaussDensity2D p :=
    integral_inter_add_sdiff hR integrable_gaussDensity2D.integrableOn
  have hIntS := setIntegral_integrationSquare_gaussDensity2D ht
  have hIntR := setIntegral_rotatedSquare_gaussDensity2D (Real.pi / 4) ht
  linarith

/-- Inclusion-exclusion relation $\Omega(t) = 2 P^2(t) - \omega(t)$ between the outer 8-angle
probability $\Omega(t)$, the square probability $P^2(t)$, and the inner 8-angle probability
$\omega(t)$ (`gauss.tex` Eq. (14), line 203). -/
theorem outerOctagonProb_eq_two_mul_gaussProb_sq_sub_innerOctagonProb {t : ℝ} (ht : 0 ≤ t) :
    outerOctagonProb t = 2 * gaussProb t ^ 2 - innerOctagonProb t := by
  linarith [outerOctagonProb_add_innerOctagonProb ht]

/-- Corollary: when $\omega(t)$ and $\Omega(t)$ are written in exponential form with parameters
$k_1, k_2$, Eq. (14) yields $P^2(t) = P^2(k_1, k_2, t)$ (`gauss.tex` Eq. (17), line 220). -/
private theorem gaussProb_sq_eq_gaussApprox2_sq_of_octagon {k₁ k₂ t : ℝ} (ht : 0 ≤ t)
    (hω : innerOctagonProb t = 1 - Real.exp (-k₁ ^ 2 * t ^ 2 / 2))
    (hΩ : outerOctagonProb t = 1 - Real.exp (-k₂ ^ 2 * t ^ 2 / 2)) :
    gaussProb t ^ 2 = gaussApprox2 k₁ k₂ t ^ 2 := by
  have hsum := outerOctagonProb_add_innerOctagonProb ht
  have hnonneg :
      0 ≤ 1 - (1 / 2 : ℝ) *
        (Real.exp (-k₁ ^ 2 * t ^ 2 / 2) + Real.exp (-k₂ ^ 2 * t ^ 2 / 2)) := by
    linarith [sq_nonneg (gaussProb t)]
  rw [gaussApprox2_def, Real.sq_sqrt hnonneg]
  linarith

/-! ### Geometric disk inclusions for the 8-angle figures (Fig. 1(B), Eq. (18)) -/

/-- Exact value $\cos^2(\pi / 8) = \frac{2 + \sqrt{2}}{4}$ for the half-octant angle
$\theta = \pi / 8$ (`gauss.tex` lines 213–217). -/
theorem cos_pi_div_eight_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have hangle : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [Real.cos_sq, hangle, Real.cos_pi_div_four]; ring

/-- Exact value $\frac{1}{\cos^2(\pi / 8)} = 4 - 2\sqrt{2} = 1 + (\sqrt{2} - 1)^2$ for the squared
outer radius factor of the inner 8-angle figure (`gauss.tex` Fig. 1(B), Eq. (18)). -/
theorem inv_cos_pi_div_eight_sq : (Real.cos (Real.pi / 8) ^ 2)⁻¹ = 4 - 2 * Real.sqrt 2 := by
  rw [cos_pi_div_eight_sq]
  apply inv_eq_of_mul_eq_one_right
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  linear_combination -(1 / 2 : ℝ) * h2

/-- Positivity of $\cos(\pi / 8)$. -/
theorem cos_pi_div_eight_pos : 0 < Real.cos (Real.pi / 8) := by
  apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]

/-- The inscribed disk of radius $t$ is contained in `innerOctagon t`, corresponding to $1 \le k_1$
in `gauss.tex` Eq. (16). -/
theorem integrationDisk_subset_innerOctagon {t : ℝ} (ht : 0 ≤ t) :
    integrationDisk t ⊆ innerOctagon t := by
  intro p hp
  rw [innerOctagon_def, Set.mem_inter_iff]
  refine ⟨integrationDisk_subset_integrationSquare ht hp, ?_⟩
  rw [rotatedSquare_def, Set.mem_ofPred_eq]
  apply integrationDisk_subset_integrationSquare ht
  rw [mem_integrationDisk_iff, planarRotate_sq_add_sq]
  exact mem_integrationDisk_iff.mp hp

private theorem planarRotate_neg_pi_div_four (p : ℝ × ℝ) :
    planarRotate (-(Real.pi / 4)) p =
      ((Real.sqrt 2 / 2) * (p.1 + p.2), (Real.sqrt 2 / 2) * (p.2 - p.1)) := by
  ext <;> simp only [planarRotate_def, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring

private theorem abs_add_abs_le_sqrt_two_mul_of_mem_rotatedSquare_pi_div_four {t : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ rotatedSquare (Real.pi / 4) t) :
    |p.1| + |p.2| ≤ Real.sqrt 2 * t := by
  rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_four,
    mem_integrationSquare_iff] at hp
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1u := mul_le_mul_of_nonneg_left hp.1.2 hpos
  have h1l := mul_le_mul_of_nonneg_left hp.1.1 hpos
  have h2u := mul_le_mul_of_nonneg_left hp.2.2 hpos
  have h2l := mul_le_mul_of_nonneg_left hp.2.1 hpos
  have hsu : p.1 + p.2 ≤ Real.sqrt 2 * t := by nlinarith
  have hsl : -(Real.sqrt 2 * t) ≤ p.1 + p.2 := by nlinarith
  have hdu : p.2 - p.1 ≤ Real.sqrt 2 * t := by nlinarith
  have hdl : -(Real.sqrt 2 * t) ≤ p.2 - p.1 := by nlinarith
  rcases abs_choice p.1 with h1 | h1 <;> rcases abs_choice p.2 with h2' | h2' <;> linarith

/-- The inner 8-angle figure `innerOctagon t` is contained in the disk of radius
$t / \cos(\pi / 8)$ passing through its vertices, corresponding to $k_1 \le 1 / \cos(\pi / 8)$
in `gauss.tex` Fig. 1(B) and Eq. (16). -/
theorem innerOctagon_subset_integrationDisk {t : ℝ} (ht : 0 ≤ t) :
    innerOctagon t ⊆ integrationDisk (t / Real.cos (Real.pi / 8)) := by
  intro p hp
  rw [innerOctagon_def, Set.mem_inter_iff] at hp
  rw [mem_integrationDisk_iff, div_pow, div_eq_mul_inv, inv_cos_pi_div_eight_sq]
  have hsq := mem_integrationSquare_iff.mp hp.1
  have hu : |p.1| ≤ t := abs_le.mpr hsq.1
  have hv : |p.2| ≤ t := abs_le.mpr hsq.2
  have huv : |p.1| + |p.2| ≤ Real.sqrt 2 * t :=
    abs_add_abs_le_sqrt_two_mul_of_mem_rotatedSquare_pi_div_four hp.2
  set u := |p.1|
  set v := |p.2|
  have hu0 : 0 ≤ u := abs_nonneg p.1
  have hv0 : 0 ≤ v := abs_nonneg p.2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hp_sq : p.1 ^ 2 + p.2 ^ 2 = u ^ 2 + v ^ 2 := by simp [u, v, sq_abs]
  rw [hp_sq]
  by_cases hcase : v ≤ (Real.sqrt 2 - 1) * t
  · have hu_sq : u ^ 2 ≤ t ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hu0, abs_of_nonneg ht]; exact hu)
    have hsqrt2_ge : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    have hrhs_nn : 0 ≤ (Real.sqrt 2 - 1) * t := by nlinarith
    have hv_sq : v ^ 2 ≤ ((Real.sqrt 2 - 1) * t) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hv0, abs_of_nonneg hrhs_nn]; exact hcase)
    have hexpand : t ^ 2 + ((Real.sqrt 2 - 1) * t) ^ 2 = t ^ 2 * (4 - 2 * Real.sqrt 2) := by
      linear_combination t ^ 2 * h2
    linarith
  · push Not at hcase
    have hu_le : u ≤ Real.sqrt 2 * t - v := by linarith
    have hrhs_nn : 0 ≤ Real.sqrt 2 * t - v := by linarith
    have hu_sq : u ^ 2 ≤ (Real.sqrt 2 * t - v) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hu0, abs_of_nonneg hrhs_nn]; exact hu_le)
    have hident :
        t ^ 2 * (4 - 2 * Real.sqrt 2) - ((Real.sqrt 2 * t - v) ^ 2 + v ^ 2) =
          2 * (v - (Real.sqrt 2 - 1) * t) * (t - v) := by
      linear_combination -t ^ 2 * h2
    have hprod_nn : 0 ≤ 2 * (v - (Real.sqrt 2 - 1) * t) * (t - v) := by
      have h1 : 0 ≤ v - (Real.sqrt 2 - 1) * t := by linarith
      have h2' : 0 ≤ t - v := by linarith
      positivity
    linarith

private theorem sq_add_sq_gt_of_gt_of_add_gt {u v t : ℝ} (ht : 0 ≤ t) (hu : t < u)
    (hv0 : 0 ≤ v) (huv : Real.sqrt 2 * t < u + v) :
    t ^ 2 * (4 - 2 * Real.sqrt 2) < u ^ 2 + v ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_ge : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  have hu_sq : t ^ 2 < u ^ 2 := by nlinarith
  by_cases hcase : (Real.sqrt 2 - 1) * t ≤ v
  · have hrhs_nn : 0 ≤ (Real.sqrt 2 - 1) * t := by nlinarith
    have hv_sq : ((Real.sqrt 2 - 1) * t) ^ 2 ≤ v ^ 2 := by nlinarith
    have hexpand : t ^ 2 + ((Real.sqrt 2 - 1) * t) ^ 2 = t ^ 2 * (4 - 2 * Real.sqrt 2) := by
      linear_combination t ^ 2 * h2
    linarith
  · push Not at hcase
    have hsub_pos : 0 < Real.sqrt 2 * t - v := by nlinarith
    have hu_sq' : (Real.sqrt 2 * t - v) ^ 2 < u ^ 2 := by nlinarith
    have hident :
        (Real.sqrt 2 * t - v) ^ 2 + v ^ 2 - t ^ 2 * (4 - 2 * Real.sqrt 2) =
          2 * ((Real.sqrt 2 - 1) * t - v) * (t - v) := by
      linear_combination t ^ 2 * h2
    have htv : 0 < t - v := by nlinarith
    have hprod_pos : 0 < 2 * ((Real.sqrt 2 - 1) * t - v) * (t - v) := by
      have h1 : 0 < (Real.sqrt 2 - 1) * t - v := by linarith
      positivity
    linarith

/-- The disk of radius $t / \cos(\pi / 8)$ is contained in `outerOctagon t`, corresponding to
$1 / \cos(\pi / 8) \le k_2$ in `gauss.tex` Fig. 1(B) and Eq. (16). -/
theorem integrationDisk_subset_outerOctagon {t : ℝ} (ht : 0 ≤ t) :
    integrationDisk (t / Real.cos (Real.pi / 8)) ⊆ outerOctagon t := by
  intro p hp
  rw [mem_integrationDisk_iff, div_pow, div_eq_mul_inv, inv_cos_pi_div_eight_sq] at hp
  by_contra hnot
  rw [outerOctagon_def, Set.mem_union, not_or] at hnot
  have hnot_sq : t < |p.1| ∨ t < |p.2| := by
    by_contra hle; push Not at hle
    exact hnot.1 (mem_integrationSquare_iff.mpr ⟨abs_le.mp hle.1, abs_le.mp hle.2⟩)
  have hnot_rot : Real.sqrt 2 * t < |p.1| + |p.2| := by
    by_contra hle; push Not at hle
    apply hnot.2
    rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_four,
      mem_integrationSquare_iff, ← abs_le, ← abs_le]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
    have habs1 : |p.1 + p.2| ≤ Real.sqrt 2 * t := (abs_add_le p.1 p.2).trans hle
    have habs2 : |p.2 - p.1| ≤ Real.sqrt 2 * t := by linarith [abs_sub p.2 p.1]
    constructor
    · rw [abs_mul, abs_of_nonneg hpos]
      nlinarith [mul_le_mul_of_nonneg_left habs1 hpos]
    · rw [abs_mul, abs_of_nonneg hpos]
      nlinarith [mul_le_mul_of_nonneg_left habs2 hpos]
  have hp_sq : |p.1| ^ 2 + |p.2| ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by simp [sq_abs]
  rcases hnot_sq with h1 | h2
  · linarith [sq_add_sq_gt_of_gt_of_add_gt ht h1 (abs_nonneg p.2) hnot_rot]
  · have hnot_rot' : Real.sqrt 2 * t < |p.2| + |p.1| := by linarith
    linarith [sq_add_sq_gt_of_gt_of_add_gt ht h2 (abs_nonneg p.1) hnot_rot']

/-- The outer 8-angle figure `outerOctagon t` is contained in the circumscribed disk of radius
$\sqrt{2}\,t$, corresponding to $k_2 \le \sqrt{2}$ in `gauss.tex` Fig. 1(B) and Eq. (16). -/
theorem outerOctagon_subset_integrationDisk_sqrt_two (t : ℝ) :
    outerOctagon t ⊆ integrationDisk (Real.sqrt 2 * t) := by
  intro p hp
  rw [outerOctagon_def, Set.mem_union] at hp
  rcases hp with hp | hp
  · exact integrationSquare_subset_integrationDisk_sqrt_two t hp
  · rw [rotatedSquare_def, Set.mem_ofPred_eq] at hp
    have hq := integrationSquare_subset_integrationDisk_sqrt_two t hp
    rw [mem_integrationDisk_iff, planarRotate_sq_add_sq] at hq
    exact mem_integrationDisk_iff.mpr hq

/-- Lower integral bound on $\omega(t)$ by the inscribed disk of radius $t$ (`gauss.tex`
Eqs. (15)–(16), $1 \le k_1$). -/
theorem setIntegral_integrationDisk_le_innerOctagonProb {t : ℝ} (ht : 0 ≤ t) :
    (∫ p in integrationDisk t, gaussDensity2D p) ≤ innerOctagonProb t := by
  rw [innerOctagonProb_def]
  exact setIntegral_mono_set integrable_gaussDensity2D.integrableOn
    (Filter.Eventually.of_forall gaussDensity2D_nonneg)
    (integrationDisk_subset_innerOctagon ht).eventuallySubset

/-- Upper integral bound on $\omega(t)$ by the vertex disk of radius $t / \cos(\pi / 8)$
(`gauss.tex` Eqs. (15)–(16), $k_1 \le 1 / \cos(\pi / 8)$). -/
theorem innerOctagonProb_le_setIntegral_integrationDisk_div_cos {t : ℝ} (ht : 0 ≤ t) :
    innerOctagonProb t ≤
      ∫ p in integrationDisk (t / Real.cos (Real.pi / 8)), gaussDensity2D p := by
  rw [innerOctagonProb_def]
  exact setIntegral_mono_set integrable_gaussDensity2D.integrableOn
    (Filter.Eventually.of_forall gaussDensity2D_nonneg)
    (innerOctagon_subset_integrationDisk ht).eventuallySubset

/-- Lower integral bound on $\Omega(t)$ by the disk of radius $t / \cos(\pi / 8)$ (`gauss.tex`
Eqs. (15)–(16), $1 / \cos(\pi / 8) \le k_2$). -/
theorem setIntegral_integrationDisk_div_cos_le_outerOctagonProb {t : ℝ} (ht : 0 ≤ t) :
    (∫ p in integrationDisk (t / Real.cos (Real.pi / 8)), gaussDensity2D p) ≤
      outerOctagonProb t := by
  rw [outerOctagonProb_def]
  exact setIntegral_mono_set integrable_gaussDensity2D.integrableOn
    (Filter.Eventually.of_forall gaussDensity2D_nonneg)
    (integrationDisk_subset_outerOctagon ht).eventuallySubset

/-- Upper integral bound on $\Omega(t)$ by the circumscribed disk of radius $\sqrt{2}\,t$
(`gauss.tex` Eqs. (15)–(16), $k_2 \le \sqrt{2}$). -/
theorem outerOctagonProb_le_setIntegral_integrationDisk_sqrt_two (t : ℝ) :
    outerOctagonProb t ≤ ∫ p in integrationDisk (Real.sqrt 2 * t), gaussDensity2D p := by
  rw [outerOctagonProb_def]
  exact setIntegral_mono_set integrable_gaussDensity2D.integrableOn
    (Filter.Eventually.of_forall gaussDensity2D_nonneg)
    (outerOctagon_subset_integrationDisk_sqrt_two t).eventuallySubset

/-! ### Strict integral inequalities and unconditional canonical octagon widths -/

private theorem sqrt_two_bounds : (1.414 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.415 := by
  refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

private theorem measurableSet_innerOctagon (t : ℝ) : MeasurableSet (innerOctagon t) := by
  rw [innerOctagon_def]
  exact (measurableSet_integrationSquare t).inter (measurableSet_rotatedSquare (Real.pi / 4) t)

private theorem measurableSet_outerOctagon (t : ℝ) : MeasurableSet (outerOctagon t) := by
  rw [outerOctagon_def]
  exact (measurableSet_integrationSquare t).union (measurableSet_rotatedSquare (Real.pi / 4) t)

private theorem setIntegral_lt_of_openBox_subset_sdiff {A B : Set (ℝ × ℝ)}
    (hAB : A ⊆ B) (hA : MeasurableSet A) (hB : MeasurableSet B)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hBox : Set.Ioo x₁ x₂ ×ˢ Set.Ioo y₁ y₂ ⊆ B \ A) :
    (∫ p in A, gaussDensity2D p) < ∫ p in B, gaussDensity2D p := by
  have hsplit :
      (∫ p in B, gaussDensity2D p) =
        (∫ p in A, gaussDensity2D p) + ∫ p in B \ A, gaussDensity2D p := by
    have hB_eq : A ∪ (B \ A) = B := Set.union_sdiff_cancel hAB
    have h := setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
      integrable_gaussDensity2D.integrableOn integrable_gaussDensity2D.integrableOn
    rwa [hB_eq] at h
  set U : Set (ℝ × ℝ) := Set.Ioo x₁ x₂ ×ˢ Set.Ioo y₁ y₂
  have hU_le : (∫ p in U, gaussDensity2D p) ≤ ∫ p in B \ A, gaussDensity2D p :=
    setIntegral_mono_set integrable_gaussDensity2D.integrableOn
      (Filter.Eventually.of_forall gaussDensity2D_nonneg) hBox.eventuallySubset
  have hU_pos : 0 < ∫ p in U, gaussDensity2D p := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall gaussDensity2D_nonneg) integrable_gaussDensity2D.integrableOn]
    have hsupp : Function.support gaussDensity2D ∩ U = U := by
      ext p; simp [(gaussDensity2D_pos p).ne']
    rw [hsupp, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hy)).ne'
  linarith

/-- Strict inequality $I^2(t) < \omega(t)$ for $t > 0$, corresponding to $1 < k_1$ in
`gauss.tex` Eq. (16). -/
theorem diskIntegralSq_lt_innerOctagonProb {t : ℝ} (ht : 0 < t) :
    diskIntegralSq t < innerOctagonProb t := by
  rw [← setIntegral_integrationDisk_gaussDensity2D ht.le, innerOctagonProb_def]
  refine setIntegral_lt_of_openBox_subset_sdiff (integrationDisk_subset_innerOctagon ht.le)
    (measurableSet_integrationDisk t) (measurableSet_innerOctagon t)
    (by linarith : 0.945 * t < 0.955 * t) (by linarith : 0.445 * t < 0.455 * t) ?_
  intro p hp
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hsqrt2 := sqrt_two_bounds.1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq : p ∈ integrationSquare t := by
    rw [mem_integrationSquare_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hrot : p ∈ rotatedSquare (Real.pi / 4) t := by
    rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_four,
      mem_integrationSquare_iff]
    have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
    have hadd_le : p.1 + p.2 ≤ Real.sqrt 2 * t := by nlinarith
    have hadd_ge : -(Real.sqrt 2 * t) ≤ p.1 + p.2 := by nlinarith
    have hsub_le : p.2 - p.1 ≤ Real.sqrt 2 * t := by nlinarith
    have hsub_ge : -(Real.sqrt 2 * t) ≤ p.2 - p.1 := by nlinarith
    have hrhs1 : (Real.sqrt 2 / 2) * (Real.sqrt 2 * t) = t := by linear_combination (t / 2) * h2
    have hrhs2 : (Real.sqrt 2 / 2) * -(Real.sqrt 2 * t) = -t := by
      linear_combination -(t / 2) * h2
    exact ⟨⟨hrhs2.symm.trans_le (mul_le_mul_of_nonneg_left hadd_ge hpos),
        (mul_le_mul_of_nonneg_left hadd_le hpos).trans_eq hrhs1⟩,
      ⟨hrhs2.symm.trans_le (mul_le_mul_of_nonneg_left hsub_ge hpos),
        (mul_le_mul_of_nonneg_left hsub_le hpos).trans_eq hrhs1⟩⟩
  refine ⟨?_, ?_⟩
  · rw [innerOctagon_def, Set.mem_inter_iff]; exact ⟨hsq, hrot⟩
  · rw [mem_integrationDisk_iff, not_le]
    have hx_sq : (0.945 * t) ^ 2 < p.1 ^ 2 := by nlinarith
    have hy_sq : (0.445 * t) ^ 2 < p.2 ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ht]

/-- Strict inequality $\omega(t) < I^2(t / \cos(\pi / 8))$ for $t > 0$, corresponding to
$k_1 < 1 / \cos(\pi / 8)$ in `gauss.tex` Eq. (16). -/
theorem innerOctagonProb_lt_diskIntegralSq_div_cos {t : ℝ} (ht : 0 < t) :
    innerOctagonProb t < diskIntegralSq (t / Real.cos (Real.pi / 8)) := by
  have hR0 : 0 ≤ t / Real.cos (Real.pi / 8) := div_nonneg ht.le cos_pi_div_eight_pos.le
  rw [innerOctagonProb_def, ← setIntegral_integrationDisk_gaussDensity2D hR0]
  refine setIntegral_lt_of_openBox_subset_sdiff (innerOctagon_subset_integrationDisk ht.le)
    (measurableSet_innerOctagon t) (measurableSet_integrationDisk _)
    (by linarith : 1.04 * t < 1.06 * t) (by linarith : -0.01 * t < 0.01 * t) ?_
  intro p hp
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hsqrt2 := sqrt_two_bounds.2
  refine ⟨?_, ?_⟩
  · rw [mem_integrationDisk_iff, div_pow, div_eq_mul_inv, inv_cos_pi_div_eight_sq]
    have hx_sq : p.1 ^ 2 < (1.06 * t) ^ 2 := by nlinarith
    have hy_sq : p.2 ^ 2 < (0.01 * t) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ht]
  · rw [innerOctagon_def, Set.mem_inter_iff, mem_integrationSquare_iff]
    intro h
    linarith [h.1.1.2]

/-- Strict inequality $I^2(t / \cos(\pi / 8)) < \Omega(t)$ for $t > 0$, corresponding to
$1 / \cos(\pi / 8) < k_2$ in `gauss.tex` Eq. (16). -/
theorem diskIntegralSq_div_cos_lt_outerOctagonProb {t : ℝ} (ht : 0 < t) :
    diskIntegralSq (t / Real.cos (Real.pi / 8)) < outerOctagonProb t := by
  have hR0 : 0 ≤ t / Real.cos (Real.pi / 8) := div_nonneg ht.le cos_pi_div_eight_pos.le
  rw [← setIntegral_integrationDisk_gaussDensity2D hR0, outerOctagonProb_def]
  refine setIntegral_lt_of_openBox_subset_sdiff (integrationDisk_subset_outerOctagon ht.le)
    (measurableSet_integrationDisk _) (measurableSet_outerOctagon t)
    (by linarith : 0.94 * t < 0.96 * t) (by linarith : 0.94 * t < 0.96 * t) ?_
  intro p hp
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hsqrt2 := sqrt_two_bounds.1
  refine ⟨?_, ?_⟩
  · rw [outerOctagon_def, Set.mem_union]
    left
    rw [mem_integrationSquare_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [mem_integrationDisk_iff, div_pow, div_eq_mul_inv, inv_cos_pi_div_eight_sq, not_le]
    have hx_sq : (0.94 * t) ^ 2 < p.1 ^ 2 := by nlinarith
    have hy_sq : (0.94 * t) ^ 2 < p.2 ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ht]

/-- Strict inequality $\Omega(t) < I^2(\sqrt{2}\,t)$ for $t > 0$, corresponding to
$k_2 < \sqrt{2}$ in `gauss.tex` Eq. (16). -/
theorem outerOctagonProb_lt_diskIntegralSq_sqrt_two {t : ℝ} (ht : 0 < t) :
    outerOctagonProb t < diskIntegralSq (Real.sqrt 2 * t) := by
  have hR0 : 0 ≤ Real.sqrt 2 * t := by positivity
  rw [outerOctagonProb_def, ← setIntegral_integrationDisk_gaussDensity2D hR0]
  refine setIntegral_lt_of_openBox_subset_sdiff (outerOctagon_subset_integrationDisk_sqrt_two t)
    (measurableSet_outerOctagon t) (measurableSet_integrationDisk _)
    (by linarith : 1.09 * t < 1.11 * t) (by linarith : 0.49 * t < 0.51 * t) ?_
  intro p hp
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hsqrt2 := sqrt_two_bounds.2
  refine ⟨?_, ?_⟩
  · rw [mem_integrationDisk_iff, mul_pow, Real.sq_sqrt zero_le_two]
    have hx_sq : p.1 ^ 2 < (1.11 * t) ^ 2 := by nlinarith
    have hy_sq : p.2 ^ 2 < (0.51 * t) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ht]
  · rw [outerOctagon_def, Set.mem_union, not_or]
    refine ⟨?_, ?_⟩
    · rw [mem_integrationSquare_iff]; intro h; linarith [h.1.2]
    · intro hrot
      have habs := abs_add_abs_le_sqrt_two_mul_of_mem_rotatedSquare_pi_div_four hrot
      have h1 : p.1 ≤ |p.1| := le_abs_self p.1
      have h2 : p.2 ≤ |p.2| := le_abs_self p.2
      nlinarith

/-- Strict monotonicity inverse for `diskIntegralSq` on $[0, \infty)$: $I^2(a) < I^2(b) \implies
a < b$ for $a, b \ge 0$. -/
theorem lt_of_diskIntegralSq_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : diskIntegralSq a < diskIntegralSq b) : a < b := by
  rw [diskIntegralSq_def, diskIntegralSq_def] at h
  have hexp : Real.exp (-b ^ 2 / 2) < Real.exp (-a ^ 2 / 2) := by linarith
  have hsq : a ^ 2 < b ^ 2 := by linarith [Real.exp_lt_exp.mp hexp]
  have habs := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at habs

/-- Corollary: strict width parameter bounds $1 < k_1 < 1 / \cos(\pi / 8)$ and
$1 / \cos(\pi / 8) < k_2 < \sqrt{2}$ for any exponential parameters representing $\omega(t)$ and
$\Omega(t)$ (`gauss.tex` Eq. (16), line 213). -/
private theorem effective_widths_of_octagon {k₁ k₂ t : ℝ} (ht : 0 < t) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hω : innerOctagonProb t = 1 - Real.exp (-k₁ ^ 2 * t ^ 2 / 2))
    (hΩ : outerOctagonProb t = 1 - Real.exp (-k₂ ^ 2 * t ^ 2 / 2)) :
    (1 < k₁ ∧ k₁ < (Real.cos (Real.pi / 8))⁻¹) ∧
      ((Real.cos (Real.pi / 8))⁻¹ < k₂ ∧ k₂ < Real.sqrt 2) := by
  have hω_eq : innerOctagonProb t = diskIntegralSq (k₁ * t) := by
    rw [hω, diskIntegralSq_def]; congr 2; ring
  have hΩ_eq : outerOctagonProb t = diskIntegralSq (k₂ * t) := by
    rw [hΩ, diskIntegralSq_def]; congr 2; ring
  have hcos_inv : (Real.cos (Real.pi / 8))⁻¹ * t = t / Real.cos (Real.pi / 8) := by ring
  have h1 := diskIntegralSq_lt_innerOctagonProb ht
  have h2 := innerOctagonProb_lt_diskIntegralSq_div_cos ht
  have h3 := diskIntegralSq_div_cos_lt_outerOctagonProb ht
  have h4 := outerOctagonProb_lt_diskIntegralSq_sqrt_two ht
  rw [hω_eq] at h1 h2
  rw [hΩ_eq] at h3 h4
  rw [← hcos_inv] at h2 h3
  have hcos_pos : 0 ≤ (Real.cos (Real.pi / 8))⁻¹ := inv_nonneg.mpr cos_pi_div_eight_pos.le
  have hk1_gt := lt_of_diskIntegralSq_lt ht.le (mul_nonneg hk₁ ht.le) h1
  have hk1_lt := lt_of_diskIntegralSq_lt (mul_nonneg hk₁ ht.le) (mul_nonneg hcos_pos ht.le) h2
  have hk2_gt := lt_of_diskIntegralSq_lt (mul_nonneg hcos_pos ht.le) (mul_nonneg hk₂ ht.le) h3
  have hk2_lt :=
    lt_of_diskIntegralSq_lt (mul_nonneg hk₂ ht.le) (mul_nonneg (Real.sqrt_nonneg 2) ht.le) h4
  exact ⟨⟨lt_of_mul_lt_mul_right (by linarith : 1 * t < k₁ * t) ht.le,
      lt_of_mul_lt_mul_right hk1_lt ht.le⟩,
    ⟨lt_of_mul_lt_mul_right hk2_gt ht.le, lt_of_mul_lt_mul_right hk2_lt ht.le⟩⟩

/-- Nonnegativity of the inner 8-angle probability $\omega(t)$ for all $t \in \mathbb{R}$. -/
theorem innerOctagonProb_nonneg (t : ℝ) : 0 ≤ innerOctagonProb t := by
  rw [innerOctagonProb_def]
  exact setIntegral_nonneg (measurableSet_innerOctagon t) fun p _ ↦ gaussDensity2D_nonneg p

/-- Nonnegativity of the outer 8-angle probability $\Omega(t)$ for all $t \in \mathbb{R}$. -/
theorem outerOctagonProb_nonneg (t : ℝ) : 0 ≤ outerOctagonProb t := by
  rw [outerOctagonProb_def]
  exact setIntegral_nonneg (measurableSet_outerOctagon t) fun p _ ↦ gaussDensity2D_nonneg p

private theorem rotatedSquare_eq_empty_of_neg {t : ℝ} (ht : t < 0) (θ : ℝ) :
    rotatedSquare θ t = ∅ := by
  ext p
  simp only [rotatedSquare_def, Set.mem_ofPred_eq, mem_integrationSquare_iff,
    Set.mem_empty_iff_false, iff_false]
  intro h
  linarith [h.1.1, h.1.2]

/-- Strict upper bound $\Omega(t) < 1$ for all $t \in \mathbb{R}$. -/
theorem outerOctagonProb_lt_one (t : ℝ) : outerOctagonProb t < 1 := by
  rcases lt_or_ge t 0 with ht | ht
  · have hemp : outerOctagon t = ∅ := by
      rw [outerOctagon_def, rotatedSquare_eq_empty_of_neg ht, Set.union_empty]
      ext p; simp only [mem_integrationSquare_iff, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.1, h.1.2]
    rw [outerOctagonProb_def, hemp, setIntegral_empty]
    exact zero_lt_one
  · have hle := outerOctagonProb_le_setIntegral_integrationDisk_sqrt_two t
    have hR0 : 0 ≤ Real.sqrt 2 * t := by positivity
    rw [setIntegral_integrationDisk_gaussDensity2D hR0, diskIntegralSq_def] at hle
    linarith [Real.exp_pos (-(Real.sqrt 2 * t) ^ 2 / 2)]

/-- Strict upper bound $\omega(t) < 1$ for all $t \in \mathbb{R}$. -/
theorem innerOctagonProb_lt_one (t : ℝ) : innerOctagonProb t < 1 := by
  rcases lt_or_ge t 0 with ht | ht
  · have hemp : innerOctagon t = ∅ := by
      rw [innerOctagon_def, rotatedSquare_eq_empty_of_neg ht, Set.inter_empty]
    rw [innerOctagonProb_def, hemp, setIntegral_empty]
    exact zero_lt_one
  · have hsub : innerOctagon t ⊆ outerOctagon t := by
      rw [innerOctagon_def, outerOctagon_def]
      exact Set.inter_subset_left.trans Set.subset_union_left
    have hle : innerOctagonProb t ≤ outerOctagonProb t := by
      rw [innerOctagonProb_def, outerOctagonProb_def]
      exact setIntegral_mono_set integrable_gaussDensity2D.integrableOn
        (Filter.Eventually.of_forall gaussDensity2D_nonneg) hsub.eventuallySubset
    exact hle.trans_lt (outerOctagonProb_lt_one t)

/-- Nonnegativity of `innerOctagonWidth t` for all $t \in \mathbb{R}$. -/
theorem innerOctagonWidth_nonneg (t : ℝ) : 0 ≤ innerOctagonWidth t := by
  rw [innerOctagonWidth_def]; positivity

/-- Nonnegativity of `outerOctagonWidth t` for all $t \in \mathbb{R}$. -/
theorem outerOctagonWidth_nonneg (t : ℝ) : 0 ≤ outerOctagonWidth t := by
  rw [outerOctagonWidth_def]; positivity

/-- Unconditional exponential representation $\omega(t) = 1 - e^{-k_1(t)^2 t^2 / 2}$ for $t > 0$
(`gauss.tex` Eq. (15)). -/
theorem innerOctagonProb_eq_one_sub_exp {t : ℝ} (ht : 0 < t) :
    innerOctagonProb t = 1 - Real.exp (-innerOctagonWidth t ^ 2 * t ^ 2 / 2) := by
  have h1 : 0 < 1 - innerOctagonProb t := sub_pos.mpr (innerOctagonProb_lt_one t)
  have hlog : Real.log (1 - innerOctagonProb t) ≤ 0 :=
    Real.log_nonpos h1.le (by linarith [innerOctagonProb_nonneg t])
  have hsq : innerOctagonWidth t ^ 2 * t ^ 2 / 2 = -Real.log (1 - innerOctagonProb t) := by
    rw [innerOctagonWidth_def, div_pow, Real.sq_sqrt (by linarith), sq_abs,
      div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')]
    ring
  have hkey : -innerOctagonWidth t ^ 2 * t ^ 2 / 2 = Real.log (1 - innerOctagonProb t) := by
    linarith
  rw [hkey, Real.exp_log h1, sub_sub_cancel]

/-- Unconditional exponential representation $\Omega(t) = 1 - e^{-k_2(t)^2 t^2 / 2}$ for $t > 0$
(`gauss.tex` Eq. (15)). -/
theorem outerOctagonProb_eq_one_sub_exp {t : ℝ} (ht : 0 < t) :
    outerOctagonProb t = 1 - Real.exp (-outerOctagonWidth t ^ 2 * t ^ 2 / 2) := by
  have h1 : 0 < 1 - outerOctagonProb t := sub_pos.mpr (outerOctagonProb_lt_one t)
  have hlog : Real.log (1 - outerOctagonProb t) ≤ 0 :=
    Real.log_nonpos h1.le (by linarith [outerOctagonProb_nonneg t])
  have hsq : outerOctagonWidth t ^ 2 * t ^ 2 / 2 = -Real.log (1 - outerOctagonProb t) := by
    rw [outerOctagonWidth_def, div_pow, Real.sq_sqrt (by linarith), sq_abs,
      div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')]
    ring
  have hkey : -outerOctagonWidth t ^ 2 * t ^ 2 / 2 = Real.log (1 - outerOctagonProb t) := by
    linarith
  rw [hkey, Real.exp_log h1, sub_sub_cancel]

/-- Unconditional squared 2-exponential identity $P^2(t) = P^2(k_1(t), k_2(t), t)$ for all
$t \ge 0$ (`gauss.tex` Eq. (17)). -/
theorem gaussProb_sq_eq_gaussApprox2_sq_octagon {t : ℝ} (ht : 0 ≤ t) :
    gaussProb t ^ 2 = gaussApprox2 (innerOctagonWidth t) (outerOctagonWidth t) t ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · norm_num [gaussApprox2_def]
  · exact gaussProb_sq_eq_gaussApprox2_sq_of_octagon ht
      (innerOctagonProb_eq_one_sub_exp ht_pos) (outerOctagonProb_eq_one_sub_exp ht_pos)

/-- Unconditional 2-exponential representation $P(t) = P(k_1(t), k_2(t), t)$ for all $t > 0$
(`gauss.tex` Eq. (17)). -/
theorem gaussProb_eq_gaussApprox2_octagon {t : ℝ} (ht : 0 < t) :
    gaussProb t = gaussApprox2 (innerOctagonWidth t) (outerOctagonWidth t) t := by
  have hsq := gaussProb_sq_eq_gaussApprox2_sq_octagon ht.le
  have h1 : 0 ≤ gaussProb t := gaussProb_nonneg ht.le
  have h2 : 0 ≤ gaussApprox2 (innerOctagonWidth t) (outerOctagonWidth t) t := by
    rw [gaussApprox2_def]; exact Real.sqrt_nonneg _
  nlinarith

/-- Unconditional strict geometric bounds on the canonical octagon effective widths:
$1 < k_1(t) < 1 / \cos(\pi / 8) < k_2(t) < \sqrt{2}$ for all $t > 0$ (`gauss.tex` Eq. (16)). -/
theorem octagonWidths_bounds {t : ℝ} (ht : 0 < t) :
    (1 < innerOctagonWidth t ∧ innerOctagonWidth t < (Real.cos (Real.pi / 8))⁻¹) ∧
      ((Real.cos (Real.pi / 8))⁻¹ < outerOctagonWidth t ∧ outerOctagonWidth t < Real.sqrt 2) :=
  effective_widths_of_octagon ht (innerOctagonWidth_nonneg t) (outerOctagonWidth_nonneg t)
    (innerOctagonProb_eq_one_sub_exp ht) (outerOctagonProb_eq_one_sub_exp ht)

end Papers.arxiv_2202_12394
