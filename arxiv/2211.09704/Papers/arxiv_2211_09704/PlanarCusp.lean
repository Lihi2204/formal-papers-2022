module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Regions exhibiting
   stationary values of average cross section", arXiv:2211.09704 (v1),
   https://arxiv.org/abs/2211.09704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09704.PlanarStationary
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar Stationary Shapes ($n = 2, m = 1$): Moment Repair and Cusp Angle

Formalization of Section 7.2 (Eqs. 7.12--7.13) of `arXiv:2211.09704v1` (*Regions exhibiting
stationary values of average cross section* by Kyeong Min Kim) on canonical
`EuclideanSpace ℝ (Fin 2)`, `Convex.starSetOfSphereFun`, `axialMoment`, and
`InnerProductGeometry.angle` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
repaired critical ($e = 1$) axial moment $M$ (with the $8 / (3 \lambda^3)$ prefactor and virial
verification), Eq. (7.12) prefactor counterexample, Cartesian inverse-parabola equivalence
(Eq. 7.13), and cusp opening angle $2 \arctan\sqrt{2}$ at $(-2/\lambda, 0)$.

## Main declarations

* `Papers.«arxiv-2211.09704».axialMoment_criticalPlanarProfile`,
  `Papers.«arxiv-2211.09704».erratum_eq712_moment_prefactor_counterexample`,
  `Papers.«arxiv-2211.09704».criticalPlanar_cartesian_iff_inverseParabola`,
  `Papers.«arxiv-2211.09704».criticalPlanarCuspY`,
  `Papers.«arxiv-2211.09704».criticalPlanarCuspY_cusp_angle`.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Section 7.2, Eqs. (7.12)--(7.13)
  (`arXiv:2211.09704v1`).

## Formalization notes

* Eq. (7.12) prints a leading prefactor of $4 / \lambda^3$ instead of $8 / (3 \lambda^3)$
  for $M = \int_0^{2\pi} \frac{r(\theta)^3}{3}\cos\theta \, d\theta$, inflating $M$ by a factor
  of $3/2$ and violating the virial identity $\pi T - 2\lambda A - 3\mu M = 0$; see
  `axialMoment_criticalPlanarProfile` and `erratum_eq712_moment_prefactor_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Section 7.2: Critical axial moment repair, inverse parabola, and cusp (Eqs. 7.12--7.13) -/

private lemma integral_cos_div_one_add_sqrt_one_add_cos_cubed :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos θ / (1 + Real.sqrt (1 + Real.cos θ)) ^ 3 =
      6 * Real.log (3 + 2 * Real.sqrt 2) - 8 * Real.sqrt 2 := by
  have h32 : (3 : ℝ) + 2 * Real.sqrt 2 = (1 + Real.sqrt 2) ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog : Real.log (3 + 2 * Real.sqrt 2) = 2 * Real.log (1 + Real.sqrt 2) := by
    rw [h32, Real.log_pow]; push_cast; ring
  have hcong : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos θ / (1 + Real.sqrt (1 + Real.cos θ)) ^ 3 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / (1 + Real.sqrt (1 + Real.cos θ)) - 2 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set s := Real.sqrt (1 + Real.cos θ)
    have hcos_nn : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
    have hs2 : s ^ 2 = 1 + Real.cos θ := Real.sq_sqrt hcos_nn
    have hden_ne : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg (1 + Real.cos θ)]
    have hcos_eq : Real.cos θ = (1 + s) ^ 2 - 2 * (1 + s) := by
      calc Real.cos θ = s ^ 2 - 1 := by linarith [hs2]
        _ = (1 + s) ^ 2 - 2 * (1 + s) := by ring
    rw [hcos_eq]
    field_simp [hden_ne]
  have hi1 : IntervalIntegrable (fun θ ↦ 1 / (1 + Real.sqrt (1 + Real.cos θ))) volume 0
      (2 * Real.pi) :=
    continuous_inv_one_add_sqrt_one_add_cos.intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun θ ↦ 2 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2) volume 0
      (2 * Real.pi) :=
    ((continuous_inv_one_add_sqrt_one_add_cos.pow 2).const_mul 2).congr
      (fun θ ↦ by dsimp; rw [div_pow, one_pow]; ring) |>.intervalIntegrable 0 (2 * Real.pi)
  rw [hcong, intervalIntegral.integral_sub hi1 hi2,
    show (fun θ ↦ 2 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2) =
      fun θ ↦ 2 * (1 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2) by funext θ; ring,
    intervalIntegral.integral_const_mul, integral_inv_one_add_sqrt_one_add_cos,
    integral_inv_one_add_sqrt_one_add_cos_sq, hlog]
  ring

private lemma integral_cos_div_one_add_sqrt_one_sub_cos_cubed :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos θ / (1 + Real.sqrt (1 - Real.cos θ)) ^ 3 =
      8 * Real.sqrt 2 - 6 * Real.log (3 + 2 * Real.sqrt 2) := by
  let g : ℝ → ℝ := fun θ ↦ Real.cos θ / (1 + Real.sqrt (1 + Real.cos θ)) ^ 3
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp [g, Real.cos_add_two_pi]
  have hsh := hg_per.intervalIntegral_add_eq 0 Real.pi
  rw [zero_add] at hsh
  have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := 2 * Real.pi)
  rw [zero_add, add_comm (2 * Real.pi) Real.pi] at hcomp
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := hcomp.trans hsh.symm
  have hneg : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos θ / (1 + Real.sqrt (1 - Real.cos θ)) ^ 3 =
      -∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [← hshift, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (μ := volume) fun θ _ ↦ ?_
    dsimp only [g]
    rw [Real.cos_add_pi]
    ring
  rw [hneg, integral_cos_div_one_add_sqrt_one_add_cos_cubed]; ring

/-- Repaired axial moment $M$ (Eq. 7.12) of the critical ($e = 1$) planar stationary shape in both
orientations $\sigma = \pm 1$:
$\int_0^{2\pi} \frac{\cos\theta}{(1 + \sqrt{1 + \cos\theta})^3}\,d\theta = 6\ln(3 + 2\sqrt{2}) -
8\sqrt{2}$, so with the exact $1/3$ radial moment factor from Eq. (1.3),
$M_+ = \frac{48\ln(3 + 2\sqrt{2}) - 64\sqrt{2}}{3\lambda^3}$ (for $\mu = +\lambda^2/4$) and
$M_- = \frac{64\sqrt{2} - 48\ln(3 + 2\sqrt{2})}{3\lambda^3}$ (for $\mu = -\lambda^2/4$), both
satisfying the virial identity $\pi T(1, 2) - 2\lambda A - 3\mu M = 0$. -/
theorem axialMoment_criticalPlanarProfile {lam : ℝ} (hlam : 0 < lam) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ΩPlus := Convex.starSetOfSphereFun (criticalPlanarProfile lam 1)
    let ΩMinus := Convex.starSetOfSphereFun (criticalPlanarProfile lam (-1))
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ / (1 + Real.sqrt (1 + Real.cos θ)) ^ 3 =
      6 * Real.log (3 + 2 * Real.sqrt 2) - 8 * Real.sqrt 2) ∧
      axialMoment e₀ ΩPlus = (48 * Real.log (3 + 2 * Real.sqrt 2) - 64 * Real.sqrt 2) /
        (3 * lam ^ 3) ∧
      axialMoment e₀ ΩMinus = (64 * Real.sqrt 2 - 48 * Real.log (3 + 2 * Real.sqrt 2)) /
        (3 * lam ^ 3) ∧
      Real.pi * avgCrossSection 1 2 (by decide) ΩPlus - 2 * lam * volume.real ΩPlus -
        3 * (lam ^ 2 / 4) * axialMoment e₀ ΩPlus = 0 ∧
      Real.pi * avgCrossSection 1 2 (by decide) ΩMinus - 2 * lam * volume.real ΩMinus -
        3 * (-(lam ^ 2 / 4)) * axialMoment e₀ ΩMinus = 0 := by
  intro e₀ ΩPlus ΩMinus
  have hint_eq : ∀ σ : ℝ, axialMoment e₀ (Convex.starSetOfSphereFun (criticalPlanarProfile lam σ)) =
      (8 / (3 * lam ^ 3)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos θ / (1 + Real.sqrt (1 + σ * Real.cos θ)) ^ 3 := fun σ ↦ by
    rw [axialMoment_starSetOfSphereFun (by decide) e₀ (continuous_criticalPlanarProfile lam σ)
        (fun u ↦ (criticalPlanarProfile_pos hlam σ u).le)]
    let F : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦
      criticalPlanarProfile lam σ u ^ (2 + 1) / ((2 : ℝ) + 1) * ⟪e₀, (u : EuclideanSpace ℝ (Fin 2))⟫
    have hf_cont : Continuous F :=
      (((continuous_criticalPlanarProfile lam σ).pow 3).div_const _).mul
        ((innerSL ℝ e₀).continuous.comp continuous_subtype_val)
    change ∫ u, F u ∂_ = _
    rw [integral_toSphere_fin_two hf_cont]
    have hcongr : (fun θ ↦ F (circleUnitVec θ)) = fun θ ↦
        (8 / (3 * lam ^ 3)) * (Real.cos θ / (1 + Real.sqrt (1 + σ * Real.cos θ)) ^ 3) := by
      funext θ
      have hin : ⟪e₀, (circleUnitVec θ : EuclideanSpace ℝ (Fin 2))⟫ = Real.cos θ := by
        dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; simp
      dsimp only [F]
      rw [criticalPlanarProfile_apply, circleUnitVec_apply_zero, hin, div_pow, div_pow]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hMPlus : axialMoment e₀ ΩPlus =
      (48 * Real.log (3 + 2 * Real.sqrt 2) - 64 * Real.sqrt 2) / (3 * lam ^ 3) := by
    rw [hint_eq 1]; simp only [one_mul]
    rw [integral_cos_div_one_add_sqrt_one_add_cos_cubed]; ring
  have hMMinus : axialMoment e₀ ΩMinus =
      (64 * Real.sqrt 2 - 48 * Real.log (3 + 2 * Real.sqrt 2)) / (3 * lam ^ 3) := by
    rw [hint_eq (-1)]; simp only [neg_one_mul, ← sub_eq_add_neg]
    rw [integral_cos_div_one_add_sqrt_one_sub_cos_cubed]; ring
  have ⟨hTPlus, hTMinus⟩ := avgCrossSection_criticalPlanarProfile hlam
  have ⟨hAPlus, hAMinus⟩ := volume_real_criticalPlanarProfile hlam
  have h32 : (3 : ℝ) + 2 * Real.sqrt 2 = (1 + Real.sqrt 2) ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog : Real.log (3 + 2 * Real.sqrt 2) = 2 * Real.log (1 + Real.sqrt 2) := by
    rw [h32, Real.log_pow]; push_cast; ring
  have hvirP : Real.pi * avgCrossSection 1 2 (by decide) ΩPlus - 2 * lam * volume.real ΩPlus -
      3 * (lam ^ 2 / 4) * axialMoment e₀ ΩPlus = 0 := by
    rw [hTPlus, hAPlus, hMPlus, hlog]
    field_simp [hlam.ne', Real.pi_ne_zero]; ring
  have hvirM : Real.pi * avgCrossSection 1 2 (by decide) ΩMinus - 2 * lam * volume.real ΩMinus -
      3 * (-(lam ^ 2 / 4)) * axialMoment e₀ ΩMinus = 0 := by
    rw [hTMinus, hAMinus, hMMinus, hlog]
    field_simp [hlam.ne', Real.pi_ne_zero]; ring
  exact ⟨integral_cos_div_one_add_sqrt_one_add_cos_cubed, hMPlus, hMMinus, hvirP, hvirM⟩

/-- Counterexample to the printed prefactor in Eq. (7.12) at $\lambda = 1$: the paper prints
$\frac{4}{\lambda^3} \int_0^{2\pi} \frac{\cos\theta}{(1 + \sqrt{1+\cos\theta})^3}\,d\theta =
\frac{24\ln(3 + 2\sqrt{2}) - 32\sqrt{2}}{\lambda^3}$, whereas the true axial moment with the
$1/3$ factor from Eq. (1.3) is $\frac{2}{3}$ of that value ($\frac{48\ln(3+2\sqrt{2}) -
64\sqrt{2}}{3}$),
and the paper's RHS violates the virial identity $\pi T - 2\lambda A - \frac{3}{4}\lambda^2 M =
  0$. -/
theorem erratum_eq712_moment_prefactor_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ΩPlus := Convex.starSetOfSphereFun (criticalPlanarProfile 1 1)
    let M_paper : ℝ := 24 * Real.log (3 + 2 * Real.sqrt 2) - 32 * Real.sqrt 2
    M_paper = (4 / (1 : ℝ) ^ 3) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos θ / (1 + Real.sqrt (1 + Real.cos θ)) ^ 3 ∧
      M_paper = (3 / 2 : ℝ) * axialMoment e₀ ΩPlus ∧
      axialMoment e₀ ΩPlus < 0 ∧
      M_paper ≠ axialMoment e₀ ΩPlus ∧
      Real.pi * avgCrossSection 1 2 (by decide) ΩPlus - 2 * 1 * volume.real ΩPlus -
        3 * ((1 : ℝ) ^ 2 / 4) * M_paper ≠ 0 := by
  intro e₀ ΩPlus M_paper
  have ⟨hint, hMPlus, _, hvirP, _⟩ := axialMoment_criticalPlanarProfile (lam := 1) zero_lt_one
  have hexp_lt : (1 + Real.sqrt 2 : ℝ) ^ 3 < Real.exp (2 * Real.sqrt 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 2 * Real.sqrt 2) (by positivity) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, show Nat.factorial 3 = 6 by decide,
      show Nat.factorial 4 = 24 by decide, show Nat.factorial 5 = 120 by decide] at hsum
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (1 + Real.sqrt 2 : ℝ) ^ 3 = 7 + 5 * Real.sqrt 2 := by
      calc (1 + Real.sqrt 2 : ℝ) ^ 3
          = 1 + 3 * Real.sqrt 2 + 3 * Real.sqrt 2 ^ 2 + Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 7 + 5 * Real.sqrt 2 := by rw [hsq]; ring
    have h2 : 1 + 2 * Real.sqrt 2 + (2 * Real.sqrt 2) ^ 2 / 2 + (2 * Real.sqrt 2) ^ 3 / 6 +
        (2 * Real.sqrt 2) ^ 4 / 24 + (2 * Real.sqrt 2) ^ 5 / 120 =
        23 / 3 + (86 / 15) * Real.sqrt 2 := by
      have h3 : (2 * Real.sqrt 2) ^ 3 = 16 * Real.sqrt 2 := by nlinarith [hsq]
      have h4 : (2 * Real.sqrt 2) ^ 4 = 64 := by nlinarith [hsq]
      have h5 : (2 * Real.sqrt 2) ^ 5 = 128 * Real.sqrt 2 := by nlinarith [hsq]
      nlinarith [hsq, h3, h4, h5]
    have hlt_num : (1 + Real.sqrt 2 : ℝ) ^ 3 < 23 / 3 + (86 / 15) * Real.sqrt 2 := by
      have : 0 < Real.sqrt 2 := by positivity
      rw [h1]; linarith
    linarith [hsum, h2, hlt_num]
  have hlt : 3 * Real.log (3 + 2 * Real.sqrt 2) < 4 * Real.sqrt 2 := by
    have h1 := Real.log_lt_log (by positivity) hexp_lt
    rw [Real.log_pow, Real.log_exp] at h1
    have h32 : (3 : ℝ) + 2 * Real.sqrt 2 = (1 + Real.sqrt 2) ^ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h32, Real.log_pow]
    push_cast at h1 ⊢
    linarith
  have hM_neg : axialMoment e₀ ΩPlus < 0 := by
    rw [hMPlus, show (1 : ℝ) ^ 3 = 1 by norm_num, mul_one]; linarith
  have hMp_eq : M_paper = (3 / 2 : ℝ) * axialMoment e₀ ΩPlus := by
    rw [hMPlus, show (1 : ℝ) ^ 3 = 1 by norm_num, mul_one]; dsimp only [M_paper]; ring
  have hMp_ne : M_paper ≠ axialMoment e₀ ΩPlus := by linarith
  refine ⟨by rw [hint]; dsimp only [M_paper]; ring, hMp_eq, hM_neg, hMp_ne, ?_⟩
  intro hzero
  have hdiff : 3 * ((1 : ℝ) ^ 2 / 4) * (axialMoment e₀ ΩPlus - M_paper) = 0 := by linarith [hvirP]
  rcases mul_eq_zero.mp hdiff with h | h
  · norm_num at h
  · exact hMp_ne (sub_eq_zero.mp h).symm

/-- Cartesian inverse-parabola equation $(2/\lambda)^4 = (4/\lambda + x)^2 (x^2 + y^2)$ (Eq. 7.13):
under $x = r \cos\theta$, $y = r \sin\theta$, $r = \sqrt{x^2 + y^2}$, $r > 0$, and the
branch condition $4/\lambda + x \ge 0$, `polarStationaryEq 1 lam (lam ^ 2 / 4) r θ` is equivalent
to Eq. (7.13). -/
theorem criticalPlanar_cartesian_iff_inverseParabola {lam x y r θ : ℝ} (hlam : 0 < lam)
    (hr_pos : 0 < r) (hx : x = r * Real.cos θ) (hy : y = r * Real.sin θ)
    (hbranch : 0 ≤ 4 / lam + x) :
    polarStationaryEq 1 lam (lam ^ 2 / 4) r θ ↔
      (2 / lam) ^ 4 = (4 / lam + x) ^ 2 * (x ^ 2 + y ^ 2) := by
  have hr2 : x ^ 2 + y ^ 2 = r ^ 2 := by
    rw [hx, hy]
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hLHS : 1 - lam * r - (lam ^ 2 / 4) * r ^ 2 * Real.cos θ =
      (lam ^ 2 / 4) * (4 / lam ^ 2 - (4 / lam + x) * r) := by
    rw [hx]; field_simp [hlam.ne']; ring
  rw [polarStationaryEq_iff, pow_one, hLHS, mul_eq_zero, or_iff_right (by positivity), hr2]
  have hdiff : (4 / lam ^ 2 - (4 / lam + x) * r) * (4 / lam ^ 2 + (4 / lam + x) * r) =
      (2 / lam) ^ 4 - (4 / lam + x) ^ 2 * r ^ 2 := by ring
  have hsum_pos : 0 < 4 / lam ^ 2 + (4 / lam + x) * r := by
    have := mul_nonneg hbranch hr_pos.le
    positivity
  constructor
  · intro h
    have h0 : (2 / lam) ^ 4 - (4 / lam + x) ^ 2 * r ^ 2 = 0 := by rw [← hdiff, h, zero_mul]
    linarith
  · intro h
    have hprod : (4 / lam ^ 2 - (4 / lam + x) * r) * (4 / lam ^ 2 + (4 / lam + x) * r) = 0 := by
      rw [hdiff]; linarith
    exact (mul_eq_zero.mp hprod).resolve_right hsum_pos.ne'

/-- Upper cusp graph
$y(x) = \frac{(x + 2/\lambda) \sqrt{8/\lambda^2 - (x + 2/\lambda)^2}}{4/\lambda + x}$
for Eq. (7.13) on $[-2/\lambda, 0]$. -/
def criticalPlanarCuspY (lam x : ℝ) : ℝ :=
  ((x + 2 / lam) * Real.sqrt (8 / lam ^ 2 - (x + 2 / lam) ^ 2)) / (4 / lam + x)

theorem criticalPlanarCuspY_def (lam x : ℝ) :
    criticalPlanarCuspY lam x =
      ((x + 2 / lam) * Real.sqrt (8 / lam ^ 2 - (x + 2 / lam) ^ 2)) / (4 / lam + x) := by rfl

/-- Cusp identity and opening angle $2 \arctan \sqrt{2}$ at $(-2/\lambda, 0)$ (Eq. 7.13): for
$x \in (-2/\lambda, 0)$, $(x, \pm y(x))$ solves $(2/\lambda)^4 = (4/\lambda + x)^2 (x^2 + y^2)$,
$y(-2/\lambda) = 0$, the upper secant slope $(y(x) - 0)/(x - (-2/\lambda))$ and derivative $y'(x)$
both converge to $+\sqrt{2}$ as $x \to (-2/\lambda)^+$, and the angle between the half-tangent
rays $(1, \sqrt{2})$ and $(1, -\sqrt{2})$ equals $2 \arctan \sqrt{2}$. -/
theorem criticalPlanarCuspY_cusp_angle {lam : ℝ} (hlam : 0 < lam) :
    (∀ x ∈ Icc (-(2 / lam)) 0,
      (2 / lam) ^ 4 = (4 / lam + x) ^ 2 * (x ^ 2 + criticalPlanarCuspY lam x ^ 2)) ∧
      criticalPlanarCuspY lam (-(2 / lam)) = 0 ∧
      Tendsto (fun x ↦ criticalPlanarCuspY lam x / (x - (-(2 / lam))))
        (𝓝[>] (-(2 / lam))) (𝓝 (Real.sqrt 2)) ∧
      (∀ x ∈ Ioo (-(2 / lam)) 0, ∃ y' : ℝ, HasDerivAt (criticalPlanarCuspY lam) y' x ∧
        Tendsto (fun t ↦ deriv (criticalPlanarCuspY lam) t)
          (𝓝[>] (-(2 / lam))) (𝓝 (Real.sqrt 2))) ∧
      InnerProductGeometry.angle (WithLp.toLp 2 ![1, Real.sqrt 2])
        (WithLp.toLp 2 ![1, -Real.sqrt 2]) = 2 * Real.arctan (Real.sqrt 2) := by
  have h42 : ∀ x, -(2 / lam) ≤ x → 0 < 4 / lam + x := fun x hx ↦ by
    have : 0 < 2 / lam := by positivity
    have h4 : 4 / lam = 2 * (2 / lam) := by ring
    linarith [hx, h4]
  have hcurve : ∀ x ∈ Icc (-(2 / lam)) 0,
      (2 / lam) ^ 4 = (4 / lam + x) ^ 2 * (x ^ 2 + criticalPlanarCuspY lam x ^ 2) := by
    intro x hx
    have hden_pos : 0 < 4 / lam + x := h42 x hx.1
    have hrad_nn : 0 ≤ 8 / lam ^ 2 - (x + 2 / lam) ^ 2 := by
      have h1 : (x + 2 / lam) ^ 2 ≤ (2 / lam) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (by linarith [hx.1]), abs_of_pos (by positivity)]
        linarith [hx.2]
      have h2 : (2 / lam) ^ 2 < 8 / lam ^ 2 := by
        rw [div_pow, div_lt_div_iff₀ (sq_pos_of_ne_zero hlam.ne') (sq_pos_of_ne_zero hlam.ne')]
        nlinarith [sq_pos_of_ne_zero hlam.ne']
      linarith
    conv_rhs => rw [criticalPlanarCuspY_def, div_pow, mul_pow, Real.sq_sqrt hrad_nn]
    rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hden_pos.ne')]
    field_simp [hlam.ne']; ring
  have hzero : criticalPlanarCuspY lam (-(2 / lam)) = 0 := by
    simp [criticalPlanarCuspY_def]
  have h8_val : Real.sqrt (8 / lam ^ 2) = 2 * Real.sqrt 2 / lam := by
    rw [show (8 / lam ^ 2 : ℝ) = (2 / lam) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (8 / lam ^ 2 - (x + 2 / lam) ^ 2) / (4 / lam + x)
  have hg_cont : ContinuousAt g (-(2 / lam)) := by
    have hden0 : 4 / lam + -(2 / lam) ≠ 0 := (h42 _ le_rfl).ne'
    exact (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub ((continuousAt_id.add continuousAt_const).pow 2))).div
      (continuousAt_const.add continuousAt_id) hden0
  have hg_val : g (-(2 / lam)) = Real.sqrt 2 := by
    dsimp only [g]
    rw [neg_add_cancel, show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero, h8_val,
      show 4 / lam + -(2 / lam) = 2 / lam by ring]
    field_simp [hlam.ne']
  have hsec : Tendsto (fun x ↦ criticalPlanarCuspY lam x / (x - (-(2 / lam))))
      (𝓝[>] (-(2 / lam))) (𝓝 (Real.sqrt 2)) := by
    have hev : (fun x ↦ criticalPlanarCuspY lam x / (x -
      (-(2 / lam)))) =ᶠ[𝓝[>] (-(2 / lam))] g := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : -(2 / lam) < x)
      have hne : x + 2 / lam ≠ 0 := by linarith
      rw [criticalPlanarCuspY_def, show x - -(2 / lam) = x + 2 / lam by ring]
      dsimp only [g]
      rw [div_div, mul_comm (4 / lam + x), ← div_div, mul_div_cancel_left₀ _ hne]
    rw [← hg_val]
    exact hg_cont.continuousWithinAt.tendsto.congr' hev.symm
  let dg : ℝ → ℝ := fun x ↦
    (2 * (2 / lam) ^ 3 - 2 * (2 / lam) * (x + 2 / lam) ^ 2 - (x + 2 / lam) ^ 3) /
      (Real.sqrt (8 / lam ^ 2 - (x + 2 / lam) ^ 2) * (4 / lam + x) ^ 2)
  have hderiv_dg : ∀ x ∈ Ioo (-(2 / lam)) 0, HasDerivAt (criticalPlanarCuspY lam) (dg x) x := by
    intro x hx
    have hrad : 0 < 8 / lam ^ 2 - (x + 2 / lam) ^ 2 := by
      have h1 : (x + 2 / lam) ^ 2 < (2 / lam) ^ 2 := by
        rw [sq_lt_sq, abs_of_pos (by linarith [hx.1]), abs_of_pos (by positivity)]
        linarith [hx.2]
      have h2 : (2 / lam) ^ 2 < 8 / lam ^ 2 := by
        rw [div_pow, div_lt_div_iff₀ (sq_pos_of_ne_zero hlam.ne') (sq_pos_of_ne_zero hlam.ne')]
        nlinarith [sq_pos_of_ne_zero hlam.ne']
      linarith
    have hden : 4 / lam + x ≠ 0 := (h42 x hx.1.le).ne'
    have hu : HasDerivAt (fun t : ℝ ↦ t + 2 / lam) 1 x := (hasDerivAt_id x).add_const _
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sqrt (8 / lam ^ 2 - (t + 2 / lam) ^ 2))
        (-(x + 2 / lam) / Real.sqrt (8 / lam ^ 2 - (x + 2 / lam) ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 8 / lam ^ 2 - (t + 2 / lam) ^ 2)
          (-(2 * (x + 2 / lam))) x := by
        have hp := (hu.pow 2).const_sub (8 / lam ^ 2)
        refine hp.congr_deriv ?_; ring
      exact (h1.sqrt hrad.ne').congr_deriv (by ring)
    have hnum := hu.mul hs
    have hden_d : HasDerivAt (fun t : ℝ ↦ 4 / lam + t) 1 x := (hasDerivAt_id x).const_add _
    have hfun : criticalPlanarCuspY lam =
        fun t ↦ ((t + 2 / lam) * Real.sqrt (8 / lam ^ 2 - (t + 2 / lam) ^ 2)) / (4 / lam + t) :=
      funext (criticalPlanarCuspY_def lam)
    rw [hfun]
    refine (hnum.div hden_d hden).congr_deriv ?_
    dsimp only [dg]
    set S := Real.sqrt (8 / lam ^ 2 - (x + 2 / lam) ^ 2)
    have hsq : S ^ 2 = 8 / lam ^ 2 - (x + 2 / lam) ^ 2 := Real.sq_sqrt hrad.le
    have hrt : S ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    have hident :
        ((1 * S + (x + 2 / lam) * (-(x + 2 / lam) / S)) * (4 / lam + x) -
          (x + 2 / lam) * S * 1) / (4 / lam + x) ^ 2 =
        ((S ^ 2 - (x + 2 / lam) ^ 2) * (4 / lam + x) - (x + 2 / lam) * S ^ 2) /
          (S * (4 / lam + x) ^ 2) := by
      field_simp [hden, hrt]; ring
    simp only [Pi.mul_apply]
    rw [hident, hsq]
    field_simp [hden, hrt, hlam.ne']
    ring
  have hderiv_tendsto : Tendsto (fun t ↦ deriv (criticalPlanarCuspY lam) t)
      (𝓝[>] (-(2 / lam))) (𝓝 (Real.sqrt 2)) := by
    have hdg_cont : ContinuousAt dg (-(2 / lam)) := by
      have hrad0 : 0 < 8 / lam ^ 2 - (-(2 / lam) + 2 / lam) ^ 2 := by
        rw [neg_add_cancel, show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero]; positivity
      have hden0 : Real.sqrt (8 / lam ^ 2 - (-(2 / lam) + 2 / lam) ^ 2) *
          (4 / lam + -(2 / lam)) ^ 2 ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr hrad0).ne' (pow_ne_zero 2 (h42 _ le_rfl).ne')
      exact (ContinuousAt.div
        (((continuousAt_const.sub (continuousAt_const.mul ((continuousAt_id.add
          continuousAt_const).pow 2))).sub ((continuousAt_id.add continuousAt_const).pow 3)))
        ((Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub ((continuousAt_id.add continuousAt_const).pow 2))).mul
          ((continuousAt_const.add continuousAt_id).pow 2)) hden0)
    have hdg_val : dg (-(2 / lam)) = Real.sqrt 2 := by
      dsimp only [dg]
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, h8_val]
      rw [show 4 / lam + -(2 / lam) = 2 / lam by ring]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hlam.ne', (by positivity : Real.sqrt 2 ≠ 0)]
      nlinarith [hsq2]
    have hev : (fun t ↦ deriv (criticalPlanarCuspY lam) t) =ᶠ[𝓝[>] (-(2 / lam))] dg := by
      have hIoo : Ioo (-(2 / lam)) 0 ∈ 𝓝[>] (-(2 / lam)) :=
        Ioo_mem_nhdsGT (by linarith [div_pos two_pos hlam])
      filter_upwards [hIoo] with t ht
      exact (hderiv_dg t ht).deriv
    rw [← hdg_val]
    exact hdg_cont.continuousWithinAt.tendsto.congr' hev.symm
  have hangle : InnerProductGeometry.angle (WithLp.toLp 2 ![1, Real.sqrt 2])
      (WithLp.toLp 2 ![1, -Real.sqrt 2]) = 2 * Real.arctan (Real.sqrt 2) := by
    let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 2]
    let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -Real.sqrt 2]
    have hv1 : ‖v₁‖ = Real.sqrt 3 := by
      rw [EuclideanSpace.norm_eq]; simp [v₁, Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤
        2)]
      norm_num
    have hv2 : ‖v₂‖ = Real.sqrt 3 := by
      rw [EuclideanSpace.norm_eq]; simp [v₂, Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤
        2)]
      norm_num
    have hin : ⟪v₁, v₂⟫ = -1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [v₁, v₂, Fin.sum_univ_two, dotProduct]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcos_ang : Real.cos (InnerProductGeometry.angle v₁ v₂) = -(1 / 3 : ℝ) := by
      rw [InnerProductGeometry.cos_angle, hin, hv1, hv2, ← Real.sqrt_mul (by norm_num),
        show (3 * 3 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hcos_2atan : Real.cos (2 * Real.arctan (Real.sqrt 2)) = -(1 / 3 : ℝ) := by
      rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]
      norm_num
    have h2atan_mem : 2 * Real.arctan (Real.sqrt 2) ∈ Icc (0 : ℝ) Real.pi := by
      have ha_pos : 0 < Real.arctan (Real.sqrt 2) := Real.arctan_pos.mpr (by positivity)
      have ha_lt : Real.arctan (Real.sqrt 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      exact ⟨by linarith, by linarith⟩
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg v₁ v₂, InnerProductGeometry.angle_le_pi v₁ v₂⟩
      h2atan_mem (hcos_ang.trans hcos_2atan.symm)
  exact ⟨hcurve, hzero, hsec, fun x hx ↦ ⟨dg x, hderiv_dg x hx, hderiv_tendsto⟩, hangle⟩

end Papers.arxiv_2211_09704

end

end
