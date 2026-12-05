module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. F. Du Plessis, Xerxes D. Arsiwalla, "A
   Cosine Rule-Based Discrete Sectional Curvature for Graphs", arXiv:2212.04406,
   https://arxiv.org/abs/2212.04406v1, DOI: https://doi.org/10.1093/comnet/cnad022. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Oblate Spheroid Curvature and Radius Distribution (Section 7.1 of arXiv:2212.04406)

Formalization of Section 7.1 ("Estimating the Radius of the Earth") of
`main.tex`: parametric surface $\Phi(\beta,\varphi)$ in
`EuclideanSpace ℝ (Fin 3)`, first and second fundamental forms, Gaussian curvature
$K(\beta) = c^2 / (a^2 \sin^2\beta + c^2 \cos^2\beta)^2$, curvature radius
$R(\beta) = 1/\sqrt{K(\beta)}$, latitude area weight, closed-form total area, exact
curvature-radius density pushforward theorem, normalization, Earth-parameter bounds, and the
constant-numerator approximation of Eq. (18) with exact mean $c + (R_{\max} - c)/3$.

## Main declarations

- Oblate spheroid geometry: `Papers.arxiv_2212_04406.oblateParam`,
  `Papers.arxiv_2212_04406.oblateDerivBeta`, `Papers.arxiv_2212_04406.oblateDerivPhi`,
  `Papers.arxiv_2212_04406.oblateFirstFormE`, `Papers.arxiv_2212_04406.oblateFirstFormF`,
  `Papers.arxiv_2212_04406.oblateFirstFormG`,
  `Papers.arxiv_2212_04406.oblateUnitNormal`, `Papers.arxiv_2212_04406.oblateSecondFormL`,
  `Papers.arxiv_2212_04406.oblateSecondFormM`,
  `Papers.arxiv_2212_04406.oblateSecondFormN`,
  `Papers.arxiv_2212_04406.oblateGaussianCurvature`,
  `Papers.arxiv_2212_04406.oblateGaussianCurvature_eq_second_div_first`,
  `Papers.arxiv_2212_04406.oblateCurvatureRadius`,
  `Papers.arxiv_2212_04406.oblateCurvatureRadius_eq`,
  `Papers.arxiv_2212_04406.oblateCurvatureRadius_mem_Icc`,
  `Papers.arxiv_2212_04406.strictMonoOn_oblateCurvatureRadius`.
- Area, density & Earth parameters: `Papers.arxiv_2212_04406.oblateAreaWeight`,
  `Papers.arxiv_2212_04406.oblateTotalArea`,
  `Papers.arxiv_2212_04406.oblateTotalArea_pos`, `Papers.arxiv_2212_04406.oblateTotalArea_eq`,
  `Papers.arxiv_2212_04406.oblateRadiusDensity`,
  `Papers.arxiv_2212_04406.integral_oblateRadiusDensity_eq`,
  `Papers.arxiv_2212_04406.intervalIntegrable_mul_oblateRadiusDensity`,
  `Papers.arxiv_2212_04406.integral_oblateRadiusDensity_eq_one`,
  `Papers.arxiv_2212_04406.earth_max_radius_bounds`,
  `Papers.arxiv_2212_04406.approxRadiusDensity`,
  `Papers.arxiv_2212_04406.integral_approxRadiusDensity_eq_one`,
  `Papers.arxiv_2212_04406.mean_approxRadiusDensity_eq`,
  `Papers.arxiv_2212_04406.earth_approx_mean_bounds`.

## Source correspondence

- `main.tex`, Section 7.1 (`\label{sec:apps}`, lines 438–444,
  Eq. (18)): oblate spheroid curvature, radius density, and Earth parameters.

## Formalization Notes

None.
-/

open Real MeasureTheory Filter Topology WithLp
open scoped RealInnerProductSpace Matrix

@[expose] public section

namespace Papers.arxiv_2212_04406

/-! ### 1. Oblate Spheroid Differential Geometry and Gaussian Curvature -/

/-- Parametric point $\Phi(\beta, \varphi) = (a\cos\beta\cos\varphi, a\cos\beta\sin\varphi,
c\sin\beta)$ on the oblate spheroid of equatorial radius $a$ and polar radius $c$. -/
noncomputable def oblateParam (a c β φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![a * cos β * cos φ, a * cos β * sin φ, c * sin β]

/-- Definitional unfolding of `oblateParam`. -/
theorem oblateParam_def (a c β φ : ℝ) :
    oblateParam a c β φ = toLp 2 ![a * cos β * cos φ, a * cos β * sin φ, c * sin β] := rfl

@[simp, grind =]
theorem oblateParam_apply_zero (a c β φ : ℝ) :
    oblateParam a c β φ 0 = a * cos β * cos φ := rfl

@[simp, grind =]
theorem oblateParam_apply_one (a c β φ : ℝ) :
    oblateParam a c β φ 1 = a * cos β * sin φ := rfl

@[simp, grind =]
theorem oblateParam_apply_two (a c β φ : ℝ) :
    oblateParam a c β φ 2 = c * sin β := rfl

/-- Latitude tangent vector $\partial_\beta \Phi(\beta, \varphi)$ on the oblate spheroid. -/
noncomputable def oblateDerivBeta (a c β φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![-(a * sin β * cos φ), -(a * sin β * sin φ), c * cos β]

/-- Longitude tangent vector $\partial_\varphi \Phi(\beta, \varphi)$ on the oblate spheroid. -/
noncomputable def oblateDerivPhi (a β φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![-(a * cos β * sin φ), a * cos β * cos φ, 0]

/-- Second partial derivative $\partial_{\beta\beta} \Phi(\beta, \varphi)$. -/
noncomputable def oblateDerivBetaBeta (a c β φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![-(a * cos β * cos φ), -(a * cos β * sin φ), -(c * sin β)]

/-- Mixed second partial derivative $\partial_{\beta\varphi} \Phi(\beta, \varphi)$. -/
noncomputable def oblateDerivBetaPhi (a β φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![a * sin β * sin φ, -(a * sin β * cos φ), 0]

/-- Second partial derivative $\partial_{\varphi\varphi} \Phi(\beta, \varphi)$. -/
noncomputable def oblateDerivPhiPhi (a β φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![-(a * cos β * cos φ), -(a * cos β * sin φ), 0]

private lemma hasDerivAt_euclideanSpace_fin3 {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {x : ℝ}
    (h0 : HasDerivAt (fun t ↦ f t 0) (f' 0) x)
    (h1 : HasDerivAt (fun t ↦ f t 1) (f' 1) x)
    (h2 : HasDerivAt (fun t ↦ f t 2) (f' 2) x) :
    HasDerivAt f f' x := by
  have hpi : HasDerivAt (fun t ↦ ofLp (f t)) (ofLp f') x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt x hpi

/-- Exact latitude partial derivative of `oblateParam`. -/
theorem hasDerivAt_oblateParam_beta (a c β φ : ℝ) :
    HasDerivAt (fun t ↦ oblateParam a c t φ) (oblateDerivBeta a c β φ) β := by
  apply hasDerivAt_euclideanSpace_fin3
  · exact (((hasDerivAt_cos β).const_mul a).mul_const (cos φ)).congr_deriv
      (by change _ = -(a * sin β * cos φ); ring)
  · exact (((hasDerivAt_cos β).const_mul a).mul_const (sin φ)).congr_deriv
      (by change _ = -(a * sin β * sin φ); ring)
  · exact (hasDerivAt_sin β).const_mul c

/-- Exact longitude partial derivative of `oblateParam`. -/
theorem hasDerivAt_oblateParam_phi (a c β φ : ℝ) :
    HasDerivAt (fun t ↦ oblateParam a c β t) (oblateDerivPhi a β φ) φ := by
  apply hasDerivAt_euclideanSpace_fin3
  · exact ((hasDerivAt_cos φ).const_mul (a * cos β)).congr_deriv
      (by change _ = -(a * cos β * sin φ); ring)
  · exact (hasDerivAt_sin φ).const_mul (a * cos β)
  · exact hasDerivAt_const φ (c * sin β)

/-- Exact second latitude partial derivative of `oblateParam`. -/
theorem hasDerivAt_oblateDerivBeta_beta (a c β φ : ℝ) :
    HasDerivAt (fun t ↦ oblateDerivBeta a c t φ) (oblateDerivBetaBeta a c β φ) β := by
  apply hasDerivAt_euclideanSpace_fin3
  · exact (((hasDerivAt_sin β).const_mul a).mul_const (cos φ)).neg
  · exact (((hasDerivAt_sin β).const_mul a).mul_const (sin φ)).neg
  · exact ((hasDerivAt_cos β).const_mul c).congr_deriv (by change _ = -(c * sin β); ring)

/-- Exact mixed partial derivative $\partial_\beta \partial_\varphi \Phi$. -/
theorem hasDerivAt_oblateDerivPhi_beta (a β φ : ℝ) :
    HasDerivAt (fun t ↦ oblateDerivPhi a t φ) (oblateDerivBetaPhi a β φ) β := by
  apply hasDerivAt_euclideanSpace_fin3
  · exact ((((hasDerivAt_cos β).const_mul a).mul_const (sin φ)).neg).congr_deriv
      (by change _ = a * sin β * sin φ; ring)
  · exact (((hasDerivAt_cos β).const_mul a).mul_const (cos φ)).congr_deriv
      (by change _ = -(a * sin β * cos φ); ring)
  · exact hasDerivAt_const β (0 : ℝ)

/-- Exact second longitude partial derivative $\partial_{\varphi\varphi} \Phi$. -/
theorem hasDerivAt_oblateDerivPhi_phi (a β φ : ℝ) :
    HasDerivAt (fun t ↦ oblateDerivPhi a β t) (oblateDerivPhiPhi a β φ) φ := by
  apply hasDerivAt_euclideanSpace_fin3
  · exact ((hasDerivAt_sin φ).const_mul (a * cos β)).neg
  · exact ((hasDerivAt_cos φ).const_mul (a * cos β)).congr_deriv
      (by change _ = -(a * cos β * sin φ); ring)
  · exact hasDerivAt_const φ (0 : ℝ)

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- First fundamental form coefficient $E(\beta) = \|\partial_\beta \Phi\|^2$. -/
noncomputable def oblateFirstFormE (a c β : ℝ) : ℝ :=
  a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2

/-- Definitional unfolding of `oblateFirstFormE`. -/
theorem oblateFirstFormE_def (a c β : ℝ) :
    oblateFirstFormE a c β = a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2 := rfl

/-- First fundamental form coefficient $F = \langle \partial_\beta \Phi, \partial_\varphi \Phi
\rangle = 0$. -/
def oblateFirstFormF : ℝ := 0

/-- First fundamental form coefficient $G(\beta) = \|\partial_\varphi \Phi\|^2 = a^2\cos^2\beta$. -/
noncomputable def oblateFirstFormG (a β : ℝ) : ℝ :=
  a ^ 2 * cos β ^ 2

/-- Definitional unfolding of `oblateFirstFormG`. -/
theorem oblateFirstFormG_def (a β : ℝ) :
    oblateFirstFormG a β = a ^ 2 * cos β ^ 2 := rfl

/-- Positivity of $E(\beta) = a^2\sin^2\beta + c^2\cos^2\beta$ when $0 < a$ and $0 < c$. -/
theorem oblateFirstFormE_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (β : ℝ) :
    0 < oblateFirstFormE a c β := by
  rw [oblateFirstFormE_def]
  have h1 : 0 ≤ a ^ 2 * sin β ^ 2 := by positivity
  have h2 : 0 ≤ c ^ 2 * cos β ^ 2 := by positivity
  have hsum : sin β ^ 2 + cos β ^ 2 = 1 := sin_sq_add_cos_sq β
  rcases lt_or_eq_of_le (sq_nonneg (sin β)) with hs | hs
  · linarith [mul_pos (sq_pos_of_pos ha) hs]
  · have hc2 : cos β ^ 2 = 1 := by linarith
    rw [hc2, mul_one]; linarith [sq_pos_of_pos hc]

/-- Inner product computation $\langle \partial_\beta \Phi, \partial_\beta \Phi \rangle = E$. -/
theorem inner_oblateDerivBeta_self (a c β φ : ℝ) :
    ⟪oblateDerivBeta a c β φ, oblateDerivBeta a c β φ⟫ = oblateFirstFormE a c β := by
  rw [inner_fin3_eq, oblateFirstFormE_def]
  change -(a * sin β * cos φ) * -(a * sin β * cos φ) +
      -(a * sin β * sin φ) * -(a * sin β * sin φ) + c * cos β * (c * cos β) = _
  have hfac : -(a * sin β * cos φ) * -(a * sin β * cos φ) +
      -(a * sin β * sin φ) * -(a * sin β * sin φ) =
      a ^ 2 * sin β ^ 2 * (sin φ ^ 2 + cos φ ^ 2) := by ring
  rw [hfac, sin_sq_add_cos_sq φ]; ring

/-- Inner product computation $\langle \partial_\beta \Phi, \partial_\varphi \Phi \rangle = 0$. -/
theorem inner_oblateDerivBeta_oblateDerivPhi (a c β φ : ℝ) :
    ⟪oblateDerivBeta a c β φ, oblateDerivPhi a β φ⟫ = oblateFirstFormF := by
  rw [inner_fin3_eq, oblateFirstFormF]
  change -(a * sin β * cos φ) * -(a * cos β * sin φ) +
      -(a * sin β * sin φ) * (a * cos β * cos φ) + c * cos β * 0 = 0
  ring

/-- Inner product computation $\langle \partial_\varphi \Phi, \partial_\varphi \Phi \rangle = G$. -/
theorem inner_oblateDerivPhi_self (a β φ : ℝ) :
    ⟪oblateDerivPhi a β φ, oblateDerivPhi a β φ⟫ = oblateFirstFormG a β := by
  rw [inner_fin3_eq, oblateFirstFormG_def]
  change -(a * cos β * sin φ) * -(a * cos β * sin φ) +
      a * cos β * cos φ * (a * cos β * cos φ) + 0 * 0 = _
  have hfac : -(a * cos β * sin φ) * -(a * cos β * sin φ) +
      a * cos β * cos φ * (a * cos β * cos φ) =
      a ^ 2 * cos β ^ 2 * (sin φ ^ 2 + cos φ ^ 2) := by ring
  rw [hfac, sin_sq_add_cos_sq φ]; ring

/-- Norm of the cross product $\partial_\beta \Phi \times \partial_\varphi \Phi$:
$\|\partial_\beta \Phi \times \partial_\varphi \Phi\| = a |\cos\beta| \sqrt{E(\beta)}$. -/
theorem norm_cross_oblateDerivBeta_oblateDerivPhi {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (β φ : ℝ) :
    ‖(oblateDerivBeta a c β φ).cross (oblateDerivPhi a β φ)‖ =
      a * |cos β| * Real.sqrt (oblateFirstFormE a c β) := by
  have hE : 0 ≤ oblateFirstFormE a c β := (oblateFirstFormE_pos ha hc β).le
  have hrhs : 0 ≤ a * |cos β| * Real.sqrt (oblateFirstFormE a c β) := by positivity
  have hsq : ‖(oblateDerivBeta a c β φ).cross (oblateDerivPhi a β φ)‖ ^ 2 =
      (a * |cos β| * Real.sqrt (oblateFirstFormE a c β)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_cross, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_oblateDerivBeta_self, inner_oblateDerivPhi_self,
      inner_oblateDerivBeta_oblateDerivPhi, oblateFirstFormF, oblateFirstFormG_def,
      mul_pow, mul_pow, sq_abs, Real.sq_sqrt hE]
    ring
  nlinarith [norm_nonneg ((oblateDerivBeta a c β φ).cross (oblateDerivPhi a β φ))]

/-- Outward unit normal vector $n(\beta, \varphi)$ to the oblate spheroid. -/
noncomputable def oblateUnitNormal (a c β φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (oblateFirstFormE a c β))⁻¹ •
    toLp 2 ![c * cos β * cos φ, c * cos β * sin φ, a * sin β]

/-- Definitional unfolding of `oblateUnitNormal`. -/
theorem oblateUnitNormal_def (a c β φ : ℝ) :
    oblateUnitNormal a c β φ =
      (Real.sqrt (oblateFirstFormE a c β))⁻¹ •
        toLp 2 ![c * cos β * cos φ, c * cos β * sin φ, a * sin β] := rfl

/-- The outward normal vector `oblateUnitNormal` has unit norm when $0 < a$ and $0 < c$. -/
theorem norm_oblateUnitNormal {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (β φ : ℝ) :
    ‖oblateUnitNormal a c β φ‖ = 1 := by
  have hE : 0 < oblateFirstFormE a c β := oblateFirstFormE_pos ha hc β
  have hsq : ‖oblateUnitNormal a c β φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, oblateUnitNormal_def, inner_smul_left, inner_smul_right,
      conj_trivial, inner_fin3_eq]
    change (Real.sqrt (oblateFirstFormE a c β))⁻¹ *
        ((Real.sqrt (oblateFirstFormE a c β))⁻¹ *
          (c * cos β * cos φ * (c * cos β * cos φ) + c * cos β * sin φ * (c * cos β * sin φ) +
            a * sin β * (a * sin β))) = 1
    have htrig : c * cos β * cos φ * (c * cos β * cos φ) +
        c * cos β * sin φ * (c * cos β * sin φ) + a * sin β * (a * sin β) =
        oblateFirstFormE a c β := by
      rw [oblateFirstFormE_def]
      have hfac : c * cos β * cos φ * (c * cos β * cos φ) +
          c * cos β * sin φ * (c * cos β * sin φ) =
          c ^ 2 * cos β ^ 2 * (sin φ ^ 2 + cos φ ^ 2) := by ring
      rw [hfac, sin_sq_add_cos_sq φ]; ring
    rw [htrig]
    have hs : Real.sqrt (oblateFirstFormE a c β) ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
    field_simp [hs]
    exact (Real.sq_sqrt hE.le).symm
  nlinarith [norm_nonneg (oblateUnitNormal a c β φ)]

private lemma cross_fin3_vals (u v : EuclideanSpace ℝ (Fin 3)) :
    (u.cross v) 0 = u 1 * v 2 - u 2 * v 1 ∧
      (u.cross v) 1 = u 2 * v 0 - u 0 * v 2 ∧
      (u.cross v) 2 = u 0 * v 1 - u 1 * v 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change (crossProduct (ofLp u) (ofLp v)) 0 = _; rw [cross_apply]; rfl
  · change (crossProduct (ofLp u) (ofLp v)) 1 = _; rw [cross_apply]; rfl
  · change (crossProduct (ofLp u) (ofLp v)) 2 = _; rw [cross_apply]; rfl

private lemma euclideanSpace_fin3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Relation between the cross product $\partial_\varphi \Phi \times \partial_\beta \Phi$ and
the outward unit normal `oblateUnitNormal`. -/
theorem cross_oblateDerivPhi_oblateDerivBeta (a c β φ : ℝ) :
    (oblateDerivPhi a β φ).cross (oblateDerivBeta a c β φ) =
      (a * cos β * Real.sqrt (oblateFirstFormE a c β)) • oblateUnitNormal a c β φ := by
  have h0 : 0 ≤ oblateFirstFormE a c β := by rw [oblateFirstFormE_def]; positivity
  obtain ⟨hc0, hc1, hc2⟩ := cross_fin3_vals (oblateDerivPhi a β φ) (oblateDerivBeta a c β φ)
  by_cases hE : oblateFirstFormE a c β = 0
  · have hs : a * sin β = 0 := by
      rw [oblateFirstFormE_def] at hE; nlinarith [sq_nonneg (a * sin β), sq_nonneg (c * cos β)]
    have hc : c * cos β = 0 := by
      rw [oblateFirstFormE_def] at hE; nlinarith [sq_nonneg (a * sin β), sq_nonneg (c * cos β)]
    have hE0 : Real.sqrt (oblateFirstFormE a c β) = 0 := by rw [hE, Real.sqrt_zero]
    rw [hE0, mul_zero, zero_smul]
    apply euclideanSpace_fin3_ext
    · rw [hc0]
      change a * cos β * cos φ * (c * cos β) - 0 * -(a * sin β * sin φ) = 0
      rw [hc]; ring
    · rw [hc1]
      change 0 * -(a * sin β * cos φ) - -(a * cos β * sin φ) * (c * cos β) = 0
      rw [hc]; ring
    · rw [hc2]
      change -(a * cos β * sin φ) * -(a * sin β * sin φ) -
          a * cos β * cos φ * -(a * sin β * cos φ) = 0
      have hfac : -(a * cos β * sin φ) * -(a * sin β * sin φ) -
          a * cos β * cos φ * -(a * sin β * cos φ) =
          a * cos β * (a * sin β) * (sin φ ^ 2 + cos φ ^ 2) := by ring
      rw [hfac, hs]; ring
  · have hpos : 0 < oblateFirstFormE a c β := lt_of_le_of_ne h0 (Ne.symm hE)
    have hsqrt : Real.sqrt (oblateFirstFormE a c β) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [oblateUnitNormal_def, smul_smul]
    have hcancel : a * cos β * Real.sqrt (oblateFirstFormE a c β) *
        (Real.sqrt (oblateFirstFormE a c β))⁻¹ = a * cos β := by field_simp [hsqrt]
    rw [hcancel]
    apply euclideanSpace_fin3_ext
    · rw [hc0]
      change a * cos β * cos φ * (c * cos β) - 0 * -(a * sin β * sin φ) =
        a * cos β * (c * cos β * cos φ); ring
    · rw [hc1]
      change 0 * -(a * sin β * cos φ) - -(a * cos β * sin φ) * (c * cos β) =
        a * cos β * (c * cos β * sin φ); ring
    · rw [hc2]
      change -(a * cos β * sin φ) * -(a * sin β * sin φ) -
          a * cos β * cos φ * -(a * sin β * cos φ) = a * cos β * (a * sin β)
      have hfac : -(a * cos β * sin φ) * -(a * sin β * sin φ) -
          a * cos β * cos φ * -(a * sin β * cos φ) =
          a * cos β * (a * sin β) * (sin φ ^ 2 + cos φ ^ 2) := by ring
      rw [hfac, sin_sq_add_cos_sq φ]; ring

/-- Second fundamental form coefficient $L(\beta) = ac / \sqrt{E(\beta)}$ (computed with the
inward unit normal $-n$, matching the positive curvature orientation). -/
noncomputable def oblateSecondFormL (a c β : ℝ) : ℝ :=
  a * c / Real.sqrt (oblateFirstFormE a c β)

/-- Definitional unfolding of `oblateSecondFormL`. -/
theorem oblateSecondFormL_def (a c β : ℝ) :
    oblateSecondFormL a c β = a * c / Real.sqrt (oblateFirstFormE a c β) := rfl

/-- Second fundamental form coefficient $M = 0$. -/
def oblateSecondFormM : ℝ := 0

/-- Second fundamental form coefficient $N(\beta) = a c \cos^2\beta / \sqrt{E(\beta)}$. -/
noncomputable def oblateSecondFormN (a c β : ℝ) : ℝ :=
  a * c * cos β ^ 2 / Real.sqrt (oblateFirstFormE a c β)

/-- Definitional unfolding of `oblateSecondFormN`. -/
theorem oblateSecondFormN_def (a c β : ℝ) :
    oblateSecondFormN a c β = a * c * cos β ^ 2 / Real.sqrt (oblateFirstFormE a c β) := rfl

/-- Exact second fundamental form pairing $\langle \partial_{\beta\beta} \Phi, -n \rangle = L$. -/
theorem inner_oblateDerivBetaBeta_neg_unitNormal (a c β φ : ℝ) :
    ⟪oblateDerivBetaBeta a c β φ, -(oblateUnitNormal a c β φ)⟫ = oblateSecondFormL a c β := by
  rw [inner_neg_right, oblateUnitNormal_def, inner_smul_right, inner_fin3_eq,
    oblateSecondFormL_def, div_eq_inv_mul]
  change -((Real.sqrt (oblateFirstFormE a c β))⁻¹ *
      (-(a * cos β * cos φ) * (c * cos β * cos φ) + -(a * cos β * sin φ) * (c * cos β * sin φ) +
        -(c * sin β) * (a * sin β))) = _
  have h1 : -(a * cos β * cos φ) * (c * cos β * cos φ) +
      -(a * cos β * sin φ) * (c * cos β * sin φ) + -(c * sin β) * (a * sin β) =
      -(a * c * cos β ^ 2) * (sin φ ^ 2 + cos φ ^ 2) - a * c * sin β ^ 2 := by ring
  rw [h1, sin_sq_add_cos_sq φ]
  have h2 : -(a * c * cos β ^ 2) * 1 - a * c * sin β ^ 2 = -(a * c) * (sin β ^ 2 + cos β ^ 2) := by
    ring
  rw [h2, sin_sq_add_cos_sq β]; ring

/-- Exact second fundamental form pairing $\langle \partial_{\beta\varphi} \Phi, -n \rangle = M$. -/
theorem inner_oblateDerivBetaPhi_neg_unitNormal (a c β φ : ℝ) :
    ⟪oblateDerivBetaPhi a β φ, -(oblateUnitNormal a c β φ)⟫ = oblateSecondFormM := by
  rw [inner_neg_right, oblateUnitNormal_def, inner_smul_right, inner_fin3_eq, oblateSecondFormM]
  change -((Real.sqrt (oblateFirstFormE a c β))⁻¹ *
      (a * sin β * sin φ * (c * cos β * cos φ) + -(a * sin β * cos φ) * (c * cos β * sin φ) +
        0 * (a * sin β))) = 0
  ring

/-- Exact second fundamental form pairing
$\langle \partial_{\varphi\varphi} \Phi, -n \rangle = N$. -/
theorem inner_oblateDerivPhiPhi_neg_unitNormal (a c β φ : ℝ) :
    ⟪oblateDerivPhiPhi a β φ, -(oblateUnitNormal a c β φ)⟫ = oblateSecondFormN a c β := by
  rw [inner_neg_right, oblateUnitNormal_def, inner_smul_right, inner_fin3_eq,
    oblateSecondFormN_def, div_eq_inv_mul]
  change -((Real.sqrt (oblateFirstFormE a c β))⁻¹ *
      (-(a * cos β * cos φ) * (c * cos β * cos φ) + -(a * cos β * sin φ) * (c * cos β * sin φ) +
        0 * (a * sin β))) = _
  have h1 : -(a * cos β * cos φ) * (c * cos β * cos φ) +
      -(a * cos β * sin φ) * (c * cos β * sin φ) + 0 * (a * sin β) =
      -(a * c * cos β ^ 2) * (sin φ ^ 2 + cos φ ^ 2) := by ring
  rw [h1, sin_sq_add_cos_sq φ]; ring

/-- Gaussian curvature $K(\beta) = c^2 / (a^2 \sin^2\beta + c^2 \cos^2\beta)^2$ of an oblate
spheroid with equatorial radius $a$ and polar radius $c$ at parametric latitude $\beta$. -/
noncomputable def oblateGaussianCurvature (a c β : ℝ) : ℝ :=
  c ^ 2 / (a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2) ^ 2

/-- Definitional unfolding of `oblateGaussianCurvature`. -/
theorem oblateGaussianCurvature_def (a c β : ℝ) :
    oblateGaussianCurvature a c β = c ^ 2 / (a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2) ^ 2 := rfl

/-- Classical Weingarten formula: away from the poles ($\cos\beta \ne 0$), the ratio of second to
first fundamental form determinants $(LN - M^2)/(EG - F^2)$ equals `oblateGaussianCurvature`. -/
theorem oblateGaussianCurvature_eq_second_div_first {a c β : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hcos : cos β ≠ 0) :
    (oblateSecondFormL a c β * oblateSecondFormN a c β - oblateSecondFormM ^ 2) /
        (oblateFirstFormE a c β * oblateFirstFormG a β - oblateFirstFormF ^ 2) =
      oblateGaussianCurvature a c β := by
  have hE : 0 < oblateFirstFormE a c β := oblateFirstFormE_pos ha hc β
  have hsqrt : Real.sqrt (oblateFirstFormE a c β) ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  rw [oblateSecondFormL_def, oblateSecondFormN_def, oblateSecondFormM, oblateFirstFormG_def,
    oblateFirstFormF, oblateGaussianCurvature_def, ← oblateFirstFormE_def]
  have hsq : Real.sqrt (oblateFirstFormE a c β) ^ 2 = oblateFirstFormE a c β := Real.sq_sqrt hE.le
  field_simp [ha.ne', hcos, hE.ne', hsqrt]
  rw [hsq]; ring

/-- Effective curvature radius $R(\beta) = 1 / \sqrt{K(\beta)}$ at parametric latitude $\beta$. -/
noncomputable def oblateCurvatureRadius (a c β : ℝ) : ℝ :=
  1 / Real.sqrt (oblateGaussianCurvature a c β)

/-- Definitional unfolding of `oblateCurvatureRadius`. -/
theorem oblateCurvatureRadius_def (a c β : ℝ) :
    oblateCurvatureRadius a c β = 1 / Real.sqrt (oblateGaussianCurvature a c β) := rfl

/-- Closed-form effective curvature radius $R(\beta) = (a^2\sin^2\beta + c^2\cos^2\beta)/c$. -/
theorem oblateCurvatureRadius_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (β : ℝ) :
    oblateCurvatureRadius a c β = (a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2) / c := by
  have hE : 0 < a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2 := oblateFirstFormE_pos ha hc β
  rw [oblateCurvatureRadius_def, oblateGaussianCurvature_def, Real.sqrt_div (sq_nonneg c),
    Real.sqrt_sq hc.le, Real.sqrt_sq hE.le, one_div_div]

/-- Effective curvature radius at the equator $\beta = 0$ equals $c$. -/
theorem oblateCurvatureRadius_zero {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    oblateCurvatureRadius a c 0 = c := by
  rw [oblateCurvatureRadius_eq ha hc 0, sin_zero, cos_zero]
  field_simp [hc.ne']; ring

/-- Effective curvature radius at the pole $\beta = \pi / 2$ equals $a^2 / c$. -/
theorem oblateCurvatureRadius_pi_div_two {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    oblateCurvatureRadius a c (π / 2) = a ^ 2 / c := by
  rw [oblateCurvatureRadius_eq ha hc (π / 2), sin_pi_div_two, cos_pi_div_two]; ring

/-- Range of the effective curvature radius on an oblate spheroid ($0 < c < a$):
$R(\beta) \in [c, a^2 / c]$ for all $\beta \in \mathbb{R}$. -/
theorem oblateCurvatureRadius_mem_Icc {a c : ℝ} (hc : 0 < c) (hca : c < a) (β : ℝ) :
    oblateCurvatureRadius a c β ∈ Set.Icc c (a ^ 2 / c) := by
  have ha : 0 < a := hc.trans hca
  rw [oblateCurvatureRadius_eq ha hc β]
  have htrig : sin β ^ 2 + cos β ^ 2 = 1 := sin_sq_add_cos_sq β
  have hdiff : 0 < a ^ 2 - c ^ 2 := by nlinarith
  have hrew : a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2 = c ^ 2 + (a ^ 2 - c ^ 2) * sin β ^ 2 := by
    nlinarith
  have hsin_le : sin β ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos β)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hc, hrew]; nlinarith [sq_nonneg (sin β)]
  · rw [div_le_div_iff_of_pos_right hc, hrew]; nlinarith

/-- Strict monotonicity of the effective curvature radius $\beta \mapsto R(\beta)$ on
$[0, \pi / 2]$ for an oblate spheroid ($0 < c < a$). -/
theorem strictMonoOn_oblateCurvatureRadius {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    StrictMonoOn (oblateCurvatureRadius a c) (Set.Icc 0 (π / 2)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have ha : 0 < a := hc.trans hca
  rw [oblateCurvatureRadius_eq ha hc β₁, oblateCurvatureRadius_eq ha hc β₂]
  have h1 : a ^ 2 * sin β₁ ^ 2 + c ^ 2 * cos β₁ ^ 2 = c ^ 2 + (a ^ 2 - c ^ 2) * sin β₁ ^ 2 := by
    nlinarith [sin_sq_add_cos_sq β₁]
  have h2 : a ^ 2 * sin β₂ ^ 2 + c ^ 2 * cos β₂ ^ 2 = c ^ 2 + (a ^ 2 - c ^ 2) * sin β₂ ^ 2 := by
    nlinarith [sin_sq_add_cos_sq β₂]
  rw [h1, h2, div_lt_div_iff_of_pos_right hc]
  have hsin_lt : sin β₁ < sin β₂ :=
    Real.strictMonoOn_sin ⟨by linarith [hβ₁.1, pi_pos], hβ₁.2⟩
      ⟨by linarith [hβ₂.1, pi_pos], hβ₂.2⟩ hlt
  have hsin1_nonneg : 0 ≤ sin β₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hβ₁.1 (by linarith [hβ₁.2, pi_pos])
  have hsq_lt : sin β₁ ^ 2 < sin β₂ ^ 2 := by nlinarith
  have hdiff : 0 < a ^ 2 - c ^ 2 := by nlinarith
  nlinarith

/-! ### 2. Oblate Spheroid Area Weight, Total Area, and Radius Density (Eq. (18)) -/

/-- Parametric latitude area weight $w(\beta) = 2\pi a \cos\beta \sqrt{a^2\sin^2\beta +
c^2\cos^2\beta}$ on an oblate spheroid. -/
noncomputable def oblateAreaWeight (a c β : ℝ) : ℝ :=
  2 * π * a * cos β * Real.sqrt (a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2)

/-- Definitional unfolding of `oblateAreaWeight`. -/
theorem oblateAreaWeight_def (a c β : ℝ) :
    oblateAreaWeight a c β =
      2 * π * a * cos β * Real.sqrt (a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2) := rfl

/-- Total surface area $A(a, c) = 2 \int_0^{\pi/2} w(\beta)\,d\beta$ of an oblate spheroid with
equatorial radius $a$ and polar radius $c$. -/
noncomputable def oblateTotalArea (a c : ℝ) : ℝ :=
  2 * ∫ β in (0 : ℝ)..(π / 2), oblateAreaWeight a c β

/-- Definitional unfolding of `oblateTotalArea`. -/
theorem oblateTotalArea_def (a c : ℝ) :
    oblateTotalArea a c = 2 * ∫ β in (0 : ℝ)..(π / 2), oblateAreaWeight a c β := rfl

/-- Exact probability density $p(R)$ of the effective curvature radius $R \in (c, a^2/c)$ on an
oblate spheroid of equatorial radius $a$ and polar radius $c$. -/
noncomputable def oblateRadiusDensity (a c R : ℝ) : ℝ :=
  (2 * π * a * c / (oblateTotalArea a c * Real.sqrt (a ^ 2 - c ^ 2))) *
    Real.sqrt (R / (R - c))

/-- Definitional unfolding of `oblateRadiusDensity`. -/
theorem oblateRadiusDensity_def (a c R : ℝ) :
    oblateRadiusDensity a c R =
      (2 * π * a * c / (oblateTotalArea a c * Real.sqrt (a ^ 2 - c ^ 2))) *
        Real.sqrt (R / (R - c)) := rfl

private lemma oblateAreaWeight_pos_on {a c β : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hβ : β ∈ Set.Ico 0 (π / 2)) :
    0 < oblateAreaWeight a c β := by
  rw [oblateAreaWeight_def]
  have hcos : 0 < cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩
  have hE : 0 < a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2 := oblateFirstFormE_pos ha hc β
  positivity

private lemma continuous_oblateAreaWeight (a c : ℝ) : Continuous (oblateAreaWeight a c) := by
  have heq : oblateAreaWeight a c = fun β ↦
      2 * π * a * cos β * Real.sqrt (a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2) :=
    funext (oblateAreaWeight_def a c)
  rw [heq]; fun_prop

/-- Positivity of the total surface area `oblateTotalArea a c` when $0 < a$ and $0 < c$. -/
theorem oblateTotalArea_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < oblateTotalArea a c := by
  rw [oblateTotalArea_def]
  have hint_pos : 0 < ∫ β in (0 : ℝ)..(π / 2), oblateAreaWeight a c β := by
    apply intervalIntegral.integral_pos (by positivity)
      (continuous_oblateAreaWeight a c).continuousOn
    · intro β hβ
      rw [oblateAreaWeight_def]
      have hcos : 0 ≤ cos β :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hβ.1.le, pi_pos], hβ.2⟩
      positivity
    · exact ⟨0, ⟨le_rfl, by positivity⟩, oblateAreaWeight_pos_on ha hc ⟨le_rfl, by positivity⟩⟩
  linarith

private lemma hasDerivAt_oblateArea_antideriv {a c : ℝ} (hc : 0 < c) (hca : c < a) (u : ℝ) :
    HasDerivAt
      (fun t ↦ (t * Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * t ^ 2) +
        (c ^ 2 / Real.sqrt (a ^ 2 - c ^ 2)) *
          Real.log (Real.sqrt (a ^ 2 - c ^ 2) * t +
            Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * t ^ 2))) / 2)
      (Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * u ^ 2)) u := by
  have hdiff : 0 < a ^ 2 - c ^ 2 := by nlinarith
  set k := Real.sqrt (a ^ 2 - c ^ 2)
  have hk : 0 < k := Real.sqrt_pos.mpr hdiff
  have hk2 : k ^ 2 = a ^ 2 - c ^ 2 := Real.sq_sqrt hdiff.le
  have hrad_pos : 0 < c ^ 2 + (a ^ 2 - c ^ 2) * u ^ 2 := by positivity
  set s := Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * u ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs2 : s ^ 2 = c ^ 2 + (a ^ 2 - c ^ 2) * u ^ 2 := Real.sq_sqrt hrad_pos.le
  have harg_pos : 0 < k * u + s := by
    have h1 : (k * u) ^ 2 < s ^ 2 := by rw [hs2, mul_pow, hk2]; nlinarith [sq_pos_of_pos hc]
    have hlt : |k * u| < s := by nlinarith [sq_abs (k * u)]
    linarith [neg_abs_le (k * u)]
  have hpoly : HasDerivAt (fun t ↦ c ^ 2 + (a ^ 2 - c ^ 2) * t ^ 2) (2 * (a ^ 2 - c ^ 2) * u) u :=
    (((hasDerivAt_pow 2 u).const_mul (a ^ 2 - c ^ 2)).const_add (c ^ 2)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * t ^ 2))
      ((a ^ 2 - c ^ 2) * u / s) u :=
    (hpoly.sqrt hrad_pos.ne').congr_deriv (by field_simp [hs.ne']; ring)
  have hterm1 : HasDerivAt (fun t ↦ t * Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * t ^ 2))
      (s + u * ((a ^ 2 - c ^ 2) * u / s)) u :=
    ((hasDerivAt_id u).mul hsqrt).congr_deriv (by change 1 * s + u * _ = _; ring)
  have hlin : HasDerivAt (fun t ↦ k * t + Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * t ^ 2))
      (k + (a ^ 2 - c ^ 2) * u / s) u :=
    (((hasDerivAt_id u).const_mul k).add hsqrt).congr_deriv (by ring)
  refine ((hterm1.add ((hlin.log harg_pos.ne').const_mul (c ^ 2 / k))).div_const 2).congr_deriv ?_
  have hfactor : (k + (a ^ 2 - c ^ 2) * u / s) / (k * u + s) = k / s := by
    field_simp [hs.ne', harg_pos.ne']; nlinarith [hk2]
  rw [hfactor]; field_simp [hk.ne', hs.ne']; nlinarith [hs2]

/-- Closed-form total surface area of an oblate spheroid with $0 < c < a$:
$$A(a, c) = 2\pi a^2 \left(1 + \frac{c^2}{2 a \sqrt{a^2 - c^2}}
\ln\frac{a + \sqrt{a^2 - c^2}}{a - \sqrt{a^2 - c^2}}\right).$$ -/
theorem oblateTotalArea_eq {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    oblateTotalArea a c =
      2 * π * a ^ 2 *
        (1 + (c ^ 2 / (2 * a * Real.sqrt (a ^ 2 - c ^ 2))) *
          Real.log ((a + Real.sqrt (a ^ 2 - c ^ 2)) / (a - Real.sqrt (a ^ 2 - c ^ 2)))) := by
  have ha : 0 < a := hc.trans hca
  have hdiff : 0 < a ^ 2 - c ^ 2 := by nlinarith
  set k := Real.sqrt (a ^ 2 - c ^ 2)
  have hk : 0 < k := Real.sqrt_pos.mpr hdiff
  have hk2 : k ^ 2 = a ^ 2 - c ^ 2 := Real.sq_sqrt hdiff.le
  have hk_lt_a : k < a := by nlinarith [sq_pos_of_pos hc]
  have hsub_pos : 0 < a - k := by linarith
  have hadd_pos : 0 < a + k := by linarith
  rw [oblateTotalArea_def]
  have hrew : ∀ β : ℝ, oblateAreaWeight a c β =
      (2 * π * a) * (Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * sin β ^ 2) * cos β) := by
    intro β; rw [oblateAreaWeight_def]
    have h1 : a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2 = c ^ 2 + (a ^ 2 - c ^ 2) * sin β ^ 2 := by
      nlinarith [sin_sq_add_cos_sq β]
    rw [h1]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  have hsub :
      (∫ β in (0 : ℝ)..(π / 2), Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * sin β ^ 2) * cos β) =
      ∫ u in (0 : ℝ)..(1 : ℝ), Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * u ^ 2) := by
    simpa [Real.sin_zero, Real.sin_pi_div_two] using intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := π / 2) (f := Real.sin) (f' := Real.cos)
      (g := fun u ↦ Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * u ^ 2))
      (fun x _ ↦ Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn (by fun_prop)
  rw [hsub]
  let F : ℝ → ℝ := fun t ↦
    (t * Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * t ^ 2) +
      (c ^ 2 / k) * Real.log (k * t + Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * t ^ 2))) / 2
  have hftc : (∫ u in (0 : ℝ)..(1 : ℝ), Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * u ^ 2)) =
      F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_oblateArea_antideriv hc hca u)
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * u ^ 2))
        |>.intervalIntegrable 0 1)
  rw [hftc]; dsimp only [F]
  have h1s : Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * (1 : ℝ) ^ 2) = a := by
    rw [show c ^ 2 + (a ^ 2 - c ^ 2) * (1 : ℝ) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha.le]
  have h0s : Real.sqrt (c ^ 2 + (a ^ 2 - c ^ 2) * (0 : ℝ) ^ 2) = c := by
    rw [show c ^ 2 + (a ^ 2 - c ^ 2) * (0 : ℝ) ^ 2 = c ^ 2 by ring, Real.sqrt_sq hc.le]
  rw [h1s, h0s, mul_one, mul_zero, zero_mul, zero_add, zero_add, one_mul]
  have hlog_eq : Real.log (k + a) - Real.log c = Real.log ((a + k) / (a - k)) / 2 := by
    have hprod : (a + k) * (a - k) = c ^ 2 := by nlinarith [hk2]
    have hquot : ((a + k) / c) ^ 2 = (a + k) / (a - k) := by
      field_simp [hc.ne', hsub_pos.ne']; nlinarith [hprod]
    rw [show k + a = a + k by ring, ← Real.log_div hadd_pos.ne' hc.ne']
    have h2 : Real.log ((a + k) / (a - k)) = 2 * Real.log ((a + k) / c) := by
      rw [← hquot, Real.log_pow]; ring
    linarith
  have hlog_sub : (a + c ^ 2 / k * Real.log (k + a)) / 2 - (c ^ 2 / k * Real.log c) / 2 =
      a / 2 + c ^ 2 / (2 * k) * (Real.log (k + a) - Real.log c) := by ring
  rw [hlog_sub, hlog_eq]; field_simp [ha.ne', hk.ne']

private lemma oblateCurvatureRadius_hasDerivAt {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (β : ℝ) :
    HasDerivAt (oblateCurvatureRadius a c) (2 * (a ^ 2 - c ^ 2) / c * sin β * cos β) β := by
  have heq : oblateCurvatureRadius a c = fun t ↦ c + (a ^ 2 - c ^ 2) / c * sin t ^ 2 := by
    ext t; rw [oblateCurvatureRadius_eq ha hc t]
    field_simp [hc.ne']; nlinarith [sin_sq_add_cos_sq t]
  rw [heq]
  have hd := (((Real.hasDerivAt_sin β).pow 2).const_mul ((a ^ 2 - c ^ 2) / c)).const_add c
  exact hd.congr_deriv (by ring)

private lemma oblateCurvatureRadius_deriv_nonneg {a c β : ℝ} (hc : 0 < c) (hca : c < a)
    (hβ : β ∈ Set.Ioo (min (0 : ℝ) (π / 2)) (max (0 : ℝ) (π / 2))) :
    0 ≤ 2 * (a ^ 2 - c ^ 2) / c * sin β * cos β := by
  rw [min_eq_left (by positivity), max_eq_right (by positivity)] at hβ
  have hdiff : 0 < a ^ 2 - c ^ 2 := by nlinarith
  have hs : 0 ≤ sin β := (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).le
  have hcs : 0 ≤ cos β := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).le
  positivity

private lemma oblateRadiusDensity_pullback_eq {a c β : ℝ} (hc : 0 < c) (hca : c < a)
    (hβ : β ∈ Set.Ioc 0 (π / 2)) (h : ℝ → ℝ) :
    2 * (h (oblateCurvatureRadius a c β) * oblateAreaWeight a c β) / oblateTotalArea a c =
      (h (oblateCurvatureRadius a c β) * oblateRadiusDensity a c (oblateCurvatureRadius a c β)) *
        (2 * (a ^ 2 - c ^ 2) / c * sin β * cos β) := by
  have ha : 0 < a := hc.trans hca
  have hdiff : 0 < a ^ 2 - c ^ 2 := by nlinarith
  have hA : 0 < oblateTotalArea a c := oblateTotalArea_pos ha hc
  have hk : 0 < Real.sqrt (a ^ 2 - c ^ 2) := Real.sqrt_pos.mpr hdiff
  have hsin_pos : 0 < sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])
  have hE_pos : 0 < a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2 := oblateFirstFormE_pos ha hc β
  have hf_sub : oblateCurvatureRadius a c β - c = (a ^ 2 - c ^ 2) / c * sin β ^ 2 := by
    rw [oblateCurvatureRadius_eq ha hc β]; field_simp [hc.ne']; nlinarith [sin_sq_add_cos_sq β]
  have hquot : oblateCurvatureRadius a c β / (oblateCurvatureRadius a c β - c) =
      (a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2) / ((a ^ 2 - c ^ 2) * sin β ^ 2) := by
    rw [hf_sub, oblateCurvatureRadius_eq ha hc β]; field_simp [hc.ne', hdiff.ne', hsin_pos.ne']
  have hsqrt_quot : Real.sqrt (oblateCurvatureRadius a c β / (oblateCurvatureRadius a c β - c)) =
      Real.sqrt (a ^ 2 * sin β ^ 2 + c ^ 2 * cos β ^ 2) /
        (Real.sqrt (a ^ 2 - c ^ 2) * sin β) := by
    rw [hquot, Real.sqrt_div hE_pos.le, Real.sqrt_mul hdiff.le, Real.sqrt_sq hsin_pos.le]
  rw [oblateRadiusDensity_def, oblateAreaWeight_def, hsqrt_quot]
  field_simp [hA.ne', hk.ne', hc.ne', hsin_pos.ne']
  rw [Real.sq_sqrt hdiff.le, mul_assoc]

/-- Exact change-of-variables pushforward theorem: the area-weighted average of any observable
$h(R(\beta))$ over an oblate spheroid ($0 < c < a$) equals the integral against
`oblateRadiusDensity a c R` over $R \in [c, a^2/c]$. -/
theorem integral_oblateRadiusDensity_eq {a c : ℝ} (hc : 0 < c) (hca : c < a) (h : ℝ → ℝ) :
    (2 * ∫ β in (0 : ℝ)..(π / 2), h (oblateCurvatureRadius a c β) * oblateAreaWeight a c β) /
        oblateTotalArea a c =
      ∫ R in c..(a ^ 2 / c), h R * oblateRadiusDensity a c R := by
  have ha : 0 < a := hc.trans hca
  have hcont : Continuous (oblateCurvatureRadius a c) :=
    continuous_iff_continuousAt.mpr fun β ↦ (oblateCurvatureRadius_hasDerivAt ha hc β).continuousAt
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun R ↦ h R * oblateRadiusDensity a c R) (a := (0 : ℝ)) (b := π / 2)
    hcont.continuousOn (fun β _ ↦ oblateCurvatureRadius_hasDerivAt ha hc β)
    (fun _ hβ ↦ oblateCurvatureRadius_deriv_nonneg hc hca hβ)
  rw [oblateCurvatureRadius_zero ha hc, oblateCurvatureRadius_pi_div_two ha hc] at hcov
  rw [← hcov, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun β hβ ↦ ?_)
  rw [Set.uIoc_of_le (by positivity)] at hβ
  exact oblateRadiusDensity_pullback_eq hc hca hβ h

/-- Integrability of $R \mapsto h(R) p(R)$ on $[c, a^2/c]$ for any observable $h$ continuous on
$[c, a^2/c]$ (guarding against the inverse-square-root singularity at $R = c$). -/
theorem intervalIntegrable_mul_oblateRadiusDensity {a c : ℝ} (hc : 0 < c) (hca : c < a)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc c (a ^ 2 / c))) :
    IntervalIntegrable (fun R ↦ h R * oblateRadiusDensity a c R) volume c (a ^ 2 / c) := by
  have ha : 0 < a := hc.trans hca
  have hcont : Continuous (oblateCurvatureRadius a c) :=
    continuous_iff_continuousAt.mpr fun β ↦ (oblateCurvatureRadius_hasDerivAt ha hc β).continuousAt
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun R ↦ h R * oblateRadiusDensity a c R) (a := (0 : ℝ)) (b := π / 2)
    hcont.continuousOn (fun β _ ↦ oblateCurvatureRadius_hasDerivAt ha hc β)
    (fun _ hβ ↦ oblateCurvatureRadius_deriv_nonneg hc hca hβ)
  rw [oblateCurvatureRadius_zero ha hc, oblateCurvatureRadius_pi_div_two ha hc] at hiff
  rw [← hiff]
  have hcont_lhs : ContinuousOn
      (fun β ↦ 2 * (h (oblateCurvatureRadius a c β) * oblateAreaWeight a c β) / oblateTotalArea a c)
      (Set.uIcc 0 (π / 2)) :=
    (((hh.comp hcont.continuousOn fun β _ ↦ oblateCurvatureRadius_mem_Icc hc hca β).mul
      (continuous_oblateAreaWeight a c).continuousOn).const_mul 2).div_const _
  refine hcont_lhs.intervalIntegrable.congr fun β hβ ↦ ?_
  rw [Set.uIoc_of_le (by positivity)] at hβ
  exact oblateRadiusDensity_pullback_eq hc hca hβ h

/-- Normalization of `oblateRadiusDensity`: $\int_c^{a^2/c} p(R)\,dR = 1$ for $0 < c < a$. -/
theorem integral_oblateRadiusDensity_eq_one {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    ∫ R in c..(a ^ 2 / c), oblateRadiusDensity a c R = 1 := by
  have ha : 0 < a := hc.trans hca
  have hA : oblateTotalArea a c ≠ 0 := (oblateTotalArea_pos ha hc).ne'
  have h := integral_oblateRadiusDensity_eq hc hca (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h
  rw [← h, ← oblateTotalArea_def, div_self hA]

/-- Earth maximum curvature radius bound: for $a = 6378$ and $c = 6357$,
$6399.069 < a^2 / c < 6399.070$. -/
theorem earth_max_radius_bounds :
    (6399.069 : ℝ) < (6378 : ℝ) ^ 2 / 6357 ∧ (6378 : ℝ) ^ 2 / 6357 < 6399.070 := by
  constructor <;> norm_num

/-- Constant-numerator approximation of the oblate-spheroid curvature-radius density on
$(c, R_{\max})$: $p_{\mathrm{approx}}(R) = \frac{1}{2\sqrt{R_{\max}-c}}
\frac{1}{\sqrt{R - c}}$. -/
noncomputable def approxRadiusDensity (c Rmax R : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (Rmax - c))) / Real.sqrt (R - c)

/-- Definitional unfolding of `approxRadiusDensity`. -/
theorem approxRadiusDensity_def (c Rmax R : ℝ) :
    approxRadiusDensity c Rmax R = (1 / (2 * Real.sqrt (Rmax - c))) / Real.sqrt (R - c) := rfl

private lemma integral_inv_sqrt_sub {c Rmax : ℝ} (h : c < Rmax) :
    ∫ R in c..Rmax, (Real.sqrt (R - c))⁻¹ = 2 * Real.sqrt (Rmax - c) := by
  have hshift := intervalIntegral.integral_comp_sub_right (f := fun x ↦ (Real.sqrt x)⁻¹)
    (a := c) (b := Rmax) c
  rw [sub_self] at hshift; rw [hshift]
  have hrpow : ∀ x ∈ Set.uIoc (0 : ℝ) (Rmax - c), (Real.sqrt x)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
    intro x hx; rw [Set.uIoc_of_le (by linarith)] at hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.1.le]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hrpow),
    integral_rpow (Or.inl (by norm_num))]
  have h1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]; ring

private lemma integral_sub_div_sqrt_sub {c Rmax : ℝ} (h : c < Rmax) :
    ∫ R in c..Rmax, (R - c) / Real.sqrt (R - c) = 2 / 3 * (Rmax - c) * Real.sqrt (Rmax - c) := by
  have hshift := intervalIntegral.integral_comp_sub_right (f := fun x ↦ x / Real.sqrt x)
    (a := c) (b := Rmax) c
  rw [sub_self] at hshift; rw [hshift]
  have hrpow : ∀ x ∈ Set.uIoc (0 : ℝ) (Rmax - c), x / Real.sqrt x = x ^ (1 / 2 : ℝ) := by
    intro x hx; rw [Set.uIoc_of_le (by linarith)] at hx
    rw [← Real.sqrt_eq_rpow, div_eq_iff (Real.sqrt_pos.mpr hx.1).ne', Real.mul_self_sqrt hx.1.le]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hrpow),
    integral_rpow (Or.inl (by norm_num))]
  have h1 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num), sub_zero]
  have hpow : (Rmax - c) ^ (3 / 2 : ℝ) = (Rmax - c) * Real.sqrt (Rmax - c) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' (by linarith) (by norm_num), Real.rpow_one]
  rw [hpow]; ring

/-- Normalization of `approxRadiusDensity`: $\int_c^{R_{\max}} p_{\mathrm{approx}}(R)\,dR = 1$
for $c < R_{\max}$. -/
theorem integral_approxRadiusDensity_eq_one {c Rmax : ℝ} (h : c < Rmax) :
    ∫ R in c..Rmax, approxRadiusDensity c Rmax R = 1 := by
  have hs : Real.sqrt (Rmax - c) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp_rw [approxRadiusDensity_def, div_eq_mul_inv (1 / (2 * Real.sqrt (Rmax - c)))]
  rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub h]
  field_simp [hs]

/-- Exact mean of `approxRadiusDensity` on $[c, R_{\max}]$:
$\int_c^{R_{\max}} R \, p_{\mathrm{approx}}(R)\,dR = c + (R_{\max} - c) / 3$. -/
theorem mean_approxRadiusDensity_eq {c Rmax : ℝ} (h : c < Rmax) :
    ∫ R in c..Rmax, R * approxRadiusDensity c Rmax R = c + (Rmax - c) / 3 := by
  have hs_pos : 0 < Real.sqrt (Rmax - c) := Real.sqrt_pos.mpr (by linarith)
  have hrew : ∀ R : ℝ, R * approxRadiusDensity c Rmax R =
      (1 / (2 * Real.sqrt (Rmax - c))) *
        (c * (Real.sqrt (R - c))⁻¹ + (R - c) / Real.sqrt (R - c)) := by
    intro R; rw [approxRadiusDensity_def]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun R ↦ (Real.sqrt (R - c))⁻¹) volume c Rmax := by
    have h1 : IntervalIntegrable (fun x ↦ x ^ (-(1 / 2 : ℝ))) volume 0 (Rmax - c) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun x ↦ (Real.sqrt x)⁻¹) volume 0 (Rmax - c) := by
      refine h1.congr fun x hx ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hx
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.1.le]
    simpa [sub_self] using h2.comp_sub_right c
  have hint2 : IntervalIntegrable (fun R ↦ (R - c) / Real.sqrt (R - c)) volume c Rmax := by
    have h1 : IntervalIntegrable (fun x ↦ x ^ (1 / 2 : ℝ)) volume 0 (Rmax - c) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun x ↦ x / Real.sqrt x) volume 0 (Rmax - c) := by
      refine h1.congr fun x hx ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hx
      rw [← Real.sqrt_eq_rpow, eq_div_iff (Real.sqrt_pos.mpr hx.1).ne', Real.mul_self_sqrt hx.1.le]
    simpa [sub_self] using h2.comp_sub_right c
  rw [intervalIntegral.integral_add (hint1.const_mul c) hint2,
    intervalIntegral.integral_const_mul, integral_inv_sqrt_sub h, integral_sub_div_sqrt_sub h]
  field_simp [hs_pos.ne']

/-- Earth-parameter verification of the approximate mean radius: for $c = 6357$ and
$R_{\max} = 6378^2 / 6357$, $6371.02 < c + (R_{\max} - c) / 3 < 6371.03$. -/
theorem earth_approx_mean_bounds :
    (6371.02 : ℝ) < (6357 : ℝ) + ((6378 : ℝ) ^ 2 / 6357 - 6357) / 3 ∧
      (6357 : ℝ) + ((6378 : ℝ) ^ 2 / 6357 - 6357) / 3 < 6371.03 := by
  constructor <;> norm_num


end Papers.arxiv_2212_04406

end
