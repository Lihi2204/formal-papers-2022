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

public import Papers.arxiv_2211_09704.CrossSection
public import Papers.arxiv_2211_09704.EccentricityRegimes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrable Stationary Shapes ($n = 3, m = 2$ and $n = 5, m = 1$)

Formalization of Sections 7.4 and 7.5 of `arXiv:2211.09704v1` (*Regions exhibiting stationary
values of average cross section* by Kyeong Min Kim) on canonical `EuclideanSpace ℝ (Fin n)`,
`Convex.starSetOfSphereFun`, `cylindricalRegion`, `avgCrossSection`, `axialMoment`, and
`MeasureTheory.volume` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 7.4 ($n = 3, m = 2$, Eqs. 7.26--7.29)**: exact radial profile
  `stationaryProfile32`, quadratic branch classification of `polarStationaryEq 1`, repaired
  elementary closed-form evaluations of volume $V$, axial moment $M$, and average cross-sectional
  area $T(2, 3)$ for all $0 < e \le 1$ (including the critical $e = 1$ limit), virial
  verification, and explicit sign-reversal counterexamples at $a = 2, e = 1/2$.
* **Section 7.5 ($n = 5, m = 1$, Eqs. 7.30--7.33 and line 776)**: hyper-cylindrical equation
  `cylRadiusSq 4`, exact volume antiderivative `antiderivCylVolFour` (Eq. 7.31), repaired
  moment antiderivative `antiderivCylMomentFour` (Eq. 7.32), quintic rescaling (Eq. 7.33),
  Cardano negative root `cardanoRootFive` / `criticalZNegFour` with sign repair and uniqueness,
  explicit counterexamples for Eq. (7.32) and $z_-$, and critical $T(1, 5)$ via the virial
  identity.

## Main declarations

* `Papers.«arxiv-2211.09704».eccentricityMu_one_eq`,
  `Papers.«arxiv-2211.09704».polarStationaryEq_one_iff_inner_branch`,
  `Papers.«arxiv-2211.09704».stationaryProfile32`,
  `Papers.«arxiv-2211.09704».volume_real_stationaryProfile32_closed`,
  `Papers.«arxiv-2211.09704».axialMoment_stationaryProfile32_closed`,
  `Papers.«arxiv-2211.09704».avgCrossSection_stationaryProfile32_closed`,
  `Papers.«arxiv-2211.09704».stationaryProfile32_critical_closed`,
  `Papers.«arxiv-2211.09704».stationaryProfile32_virial_identity`,
  `Papers.«arxiv-2211.09704».erratum_eq727_volume_counterexample`,
  `Papers.«arxiv-2211.09704».erratum_eq728_moment_counterexample`,
  `Papers.«arxiv-2211.09704».erratum_eq729_thickness_counterexample`.
* `Papers.«arxiv-2211.09704».cylRadiusSq_four_eq`,
  `Papers.«arxiv-2211.09704».antiderivCylVolFour`,
  `Papers.«arxiv-2211.09704».volume_real_cylindricalRegion_four`,
  `Papers.«arxiv-2211.09704».antiderivCylMomentFour`,
  `Papers.«arxiv-2211.09704».axialMoment_cylindricalRegion_four`,
  `Papers.«arxiv-2211.09704».erratum_eq732_moment_counterexample`,
  `Papers.«arxiv-2211.09704».cardanoRootFive`,
  `Papers.«arxiv-2211.09704».criticalZNegFour`,
  `Papers.«arxiv-2211.09704».criticalZNegFour_spec`,
  `Papers.«arxiv-2211.09704».erratum_sec75_zNeg_sign_counterexample`,
  `Papers.«arxiv-2211.09704».critical_five_volume_moment_and_virial`.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Section 7.4 (Eqs. 7.26--7.29)
  and Section 7.5 (Eqs. 7.30--7.33 and line 776) (`arXiv:2211.09704v1`).

## Formalization notes

* Eqs. (7.27)--(7.29) carry reversed overall signs on $V$, $M$, and $T(2, 3)$, yielding
  negative values for positive integrals; see `erratum_eq727_volume_counterexample`,
  `erratum_eq728_moment_counterexample`, and `erratum_eq729_thickness_counterexample`.
* Eq. (7.32) omits the $z / \mu$ term and prints $210 \mu^3$ instead of $210 \mu^4$; see
  `axialMoment_cylindricalRegion_four` and `erratum_eq732_moment_counterexample`.
* Section 7.5 (line 776) prints a spurious leading minus sign on $z_-$; see
  `criticalZNegFour_spec` and `erratum_sec75_zNeg_sign_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Section 7.4: Explicit closed forms for $n = 3, m = 2$ (Eqs. 7.26--7.29) -/

/-- Exact value `eccentricityMu 1 lam e = -(lam ^ 2 / 4) * e` for codimension $k = 1$. -/
theorem eccentricityMu_one_eq (lam e : ℝ) :
    eccentricityMu 1 lam e = -(lam ^ 2 / 4) * e := by
  rw [eccentricityMu_apply, criticalMu_def]
  push_cast
  rw [show ((1 : ℝ) + 1) / (1 : ℝ) = 2 by norm_num, Real.rpow_two, Real.rpow_two]
  norm_num

/-- Quadratic factorization of `polarStationaryEq 1 lam (eccentricityMu 1 lam e) r θ` into
the inner and outer radial branches for $\lambda > 0$ and $1 - e\cos\theta \ge 0$. -/
theorem polarStationaryEq_one_iff_branches {lam : ℝ} (hlam : 0 < lam) {e r θ : ℝ}
    (h1 : 0 ≤ 1 - e * Real.cos θ) :
    polarStationaryEq 1 lam (eccentricityMu 1 lam e) r θ ↔
      r = (2 / lam) / (1 + Real.sqrt (1 - e * Real.cos θ)) ∨
        (1 - Real.sqrt (1 - e * Real.cos θ) ≠ 0 ∧
          r = (2 / lam) / (1 - Real.sqrt (1 - e * Real.cos θ))) := by
  rw [polarStationaryEq_iff, eccentricityMu_one_eq, pow_one]
  set s := Real.sqrt (1 - e * Real.cos θ)
  have hs_sq : s ^ 2 = 1 - e * Real.cos θ := Real.sq_sqrt h1
  have hfac : 1 - lam * r - -(lam ^ 2 / 4) * e * r ^ 2 * Real.cos θ =
      (1 - (lam / 2) * (1 + s) * r) * (1 - (lam / 2) * (1 - s) * r) := by
    calc 1 - lam * r - -(lam ^ 2 / 4) * e * r ^ 2 * Real.cos θ
        = 1 - lam * r + (lam / 2) ^ 2 * r ^ 2 * (1 - s ^ 2) := by rw [hs_sq]; ring
      _ = (1 - (lam / 2) * (1 + s) * r) * (1 - (lam / 2) * (1 - s) * r) := by ring
  have h1s_pos : 0 < 1 + s := by linarith [Real.sqrt_nonneg (1 - e * Real.cos θ)]
  have hplus : 1 - (lam / 2) * (1 + s) * r = 0 ↔ r = (2 / lam) / (1 + s) := by
    rw [sub_eq_zero]
    exact ⟨fun h ↦ by field_simp [hlam.ne', h1s_pos.ne']; linarith,
      fun h ↦ by rw [h]; field_simp [hlam.ne', h1s_pos.ne']⟩
  have hminus : 1 - (lam / 2) * (1 - s) * r = 0 ↔
      1 - s ≠ 0 ∧ r = (2 / lam) / (1 - s) := by
    rw [sub_eq_zero]
    refine ⟨fun h ↦ ?_, fun ⟨hne, hr⟩ ↦ by rw [hr]; field_simp [hlam.ne', hne]⟩
    have hne : 1 - s ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_mul] at h; norm_num at h
    exact ⟨hne, by field_simp [hlam.ne', hne]; linarith⟩
  rw [hfac, mul_eq_zero, hplus, hminus]

/-- Inner-branch equivalence (Eq. 7.26) on $0 \le r \le 2 / \lambda$ for $\lambda > 0$ and
$1 - e\cos\theta \ge 0$ (identical to the $n = 2, m = 1$ polar equation since $n - m = 1$). -/
theorem polarStationaryEq_one_iff_inner_branch {lam : ℝ} (hlam : 0 < lam) {e r θ : ℝ}
    (h1 : 0 ≤ 1 - e * Real.cos θ) (hr0 : 0 ≤ r) (hr : r ≤ 2 / lam) :
    polarStationaryEq 1 lam (eccentricityMu 1 lam e) r θ ↔
      r = (2 / lam) / (1 + Real.sqrt (1 - e * Real.cos θ)) := by
  rw [polarStationaryEq_one_iff_branches hlam h1]
  refine ⟨fun h ↦ h.elim id fun ⟨hne, hr2⟩ ↦ ?_, Or.inl⟩
  set s := Real.sqrt (1 - e * Real.cos θ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact absurd (hr2 ▸ div_neg_of_pos_of_neg (by positivity) hneg) (not_lt_of_ge hr0)
  · have hgt : 2 / lam ≤ (2 / lam) / (1 - s) := le_div_self (by positivity) hpos (by linarith)
    have hq : (2 / lam) / (1 - s) = 2 / lam := hr2.symm.trans (le_antisymm hr (hr2 ▸ hgt))
    have hs0 : s = 0 := by nlinarith [(div_eq_iff hpos.ne').mp hq, div_pos two_pos hlam]
    rw [hr2, hs0]; simp

/-- Radial boundary profile $r(u) = a / (1 + \sqrt{1 - e u_3})$ on $S^2 \subset \mathbb{R}^3$
for $n = 3, m = 2$ (Eq. 7.26). -/
def stationaryProfile32 (a e : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  a / (1 + Real.sqrt (1 - e * u.1 2))

theorem stationaryProfile32_def (a e : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    stationaryProfile32 a e u = a / (1 + Real.sqrt (1 - e * u.1 2)) := by rfl

@[simp]
theorem stationaryProfile32_apply (a e : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    stationaryProfile32 a e u = a / (1 + Real.sqrt (1 - e * u.1 2)) := by rfl

private lemma abs_coord_le_one_of_mem_sphere {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin n) : |u.1 i| ≤ 1 := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  simpa [Real.norm_eq_abs, hu] using PiLp.norm_apply_le u.1 i

/-- Strict positivity of `stationaryProfile32 a e` on $S^2$ for $a > 0$. -/
theorem stationaryProfile32_pos {a : ℝ} (ha : 0 < a) (e : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : 0 < stationaryProfile32 a e u :=
  div_pos ha (by linarith [Real.sqrt_nonneg (1 - e * u.1 2)])

/-- Continuity of `stationaryProfile32 a e` on $S^2$. -/
theorem continuous_stationaryProfile32 (a e : ℝ) : Continuous (stationaryProfile32 a e) := by
  rw [show stationaryProfile32 a e = fun u ↦ a / (1 + Real.sqrt (1 - e * u.1 2)) from
    funext (stationaryProfile32_apply a e)]
  refine continuous_const.div (continuous_const.add (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp
      continuous_subtype_val))))) fun u ↦ by linarith [Real.sqrt_nonneg (1 - e * u.1 2)]

/-- Every point of `stationaryProfile32 (2 / lam) e` satisfies the reduced polar stationary
equation on $S^2$ when $\lambda > 0$ and $|e| \le 1$. -/
theorem polarStationaryEq_stationaryProfile32 {lam e : ℝ} (hlam : 0 < lam) (he : |e| ≤ 1)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    1 - lam * stationaryProfile32 (2 / lam) e u ^ (3 - 2) -
      eccentricityMu 1 lam e * stationaryProfile32 (2 / lam) e u ^ (3 - 2 + 1) *
        ⟪northPole3D.1, (u : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
  have hu2 := abs_le.mp (abs_coord_le_one_of_mem_sphere u 2)
  have he' := abs_le.mp he
  have hinner : ⟪northPole3D.1, (u : EuclideanSpace ℝ (Fin 3))⟫ = u.1 2 := by
    rw [coe_northPole3D, EuclideanSpace.inner_single_left]; simp
  set s := Real.sqrt (1 - e * u.1 2)
  have hs_sq : s ^ 2 = 1 - e * u.1 2 := Real.sq_sqrt (by nlinarith)
  have hden : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg (1 - e * u.1 2)]
  rw [show (3 - 2 : ℕ) = 1 from rfl, pow_one, show (1 + 1 : ℕ) = 2 from rfl,
    stationaryProfile32_apply, eccentricityMu_one_eq, hinner]
  calc 1 - lam * (2 / lam / (1 + s)) - -(lam ^ 2 / 4) * e * (2 / lam / (1 + s)) ^ 2 * u.1 2
      = (s ^ 2 - (1 - e * u.1 2)) / (1 + s) ^ 2 := by field_simp [hlam.ne', hden]; ring
    _ = 0 := by rw [hs_sq, sub_self, zero_div]

private lemma radial_θ_pos_on_Ioo {e θ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : 0 < 1 - e * Real.cos θ := by
  have hcos : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have hcos_gt : -1 < Real.cos θ := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  nlinarith

private lemma hasDerivAt_sqrt_one_sub_e_cos {e θ : ℝ} (hpos : 0 < 1 - e * Real.cos θ) :
    HasDerivAt (fun t ↦ Real.sqrt (1 - e * Real.cos t))
      (e * Real.sin θ / (2 * Real.sqrt (1 - e * Real.cos θ))) θ :=
  (((Real.hasDerivAt_cos θ).const_mul e).const_sub 1 |>.congr_deriv (by ring)).sqrt hpos.ne'

private lemma continuous_one_add_sqrt_sub_cos_div (a e : ℝ) :
    Continuous (fun θ : ℝ ↦ a / (1 + Real.sqrt (1 - e * Real.cos θ))) :=
  continuous_const.div (continuous_const.add (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul Real.continuous_cos))))
    fun θ ↦ by linarith [Real.sqrt_nonneg (1 - e * Real.cos θ)]

/-- Closed-form $\theta$-integral for the volume of `stationaryProfile32` (Eq. 7.27, sign
repaired) for all $a \in \mathbb{R}$ and $0 < e \le 1$. -/
theorem integral_stationaryProfile32_cubed_sin (a : ℝ) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    ∫ θ in (0 : ℝ)..Real.pi, (a / (1 + Real.sqrt (1 - e * Real.cos θ))) ^ 3 * Real.sin θ =
      (2 * a ^ 3 / e) *
        ((2 * Real.sqrt (1 - e) + 1) / (2 * (Real.sqrt (1 - e) + 1) ^ 2) -
          (2 * Real.sqrt (1 + e) + 1) / (2 * (Real.sqrt (1 + e) + 1) ^ 2)) := by
  let u : ℝ → ℝ := fun θ ↦ Real.sqrt (1 - e * Real.cos θ)
  let F : ℝ → ℝ := fun θ ↦ -(2 * a ^ 3 / e) * ((2 * u θ + 1) / (2 * (u θ + 1) ^ 2))
  have hu_cont : Continuous u :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))
  have hF_cont : ContinuousOn F (Icc 0 Real.pi) := Continuous.continuousOn <|
    continuous_const.mul (((hu_cont.const_mul 2).add continuous_const).div
      (continuous_const.mul ((hu_cont.add continuous_const).pow 2))
      fun θ ↦ by have : 0 ≤ u θ := Real.sqrt_nonneg _; positivity)
  have hf_cont : Continuous (fun θ : ℝ ↦ (a / (1 + u θ)) ^ 3 * Real.sin θ) :=
    ((continuous_one_add_sqrt_sub_cos_div a e).pow 3).mul Real.continuous_sin
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt F ((a / (1 + u θ)) ^ 3 * Real.sin θ) θ := fun θ hθ ↦ by
    have hpos := radial_θ_pos_on_Ioo he0 he1 hθ
    have hu : HasDerivAt u (e * Real.sin θ / (2 * u θ)) θ := hasDerivAt_sqrt_one_sub_e_cos hpos
    have hu_pos : 0 < u θ := Real.sqrt_pos.mpr hpos
    have h1u : u θ + 1 ≠ 0 := by linarith
    refine ((((hu.const_mul 2).add_const 1).div (((hu.add_const 1).pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1u))).const_mul
      (-(2 * a ^ 3 / e))).congr_deriv ?_
    simp only [Pi.pow_apply]
    rw [div_pow, show (1 + u θ) ^ 3 = (u θ + 1) ^ 3 by ring]
    field_simp [he0.ne', hu_pos.ne', h1u]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hF_cont hderiv
    (hf_cont.intervalIntegrable 0 Real.pi)]
  dsimp only [F, u]; rw [Real.cos_pi, Real.cos_zero]; ring_nf

/-- Spherical-integral reduction of the volume of `Convex.starSetOfSphereFun (stationaryProfile32
a e)` for $a > 0$. -/
theorem volume_real_stationaryProfile32 {a : ℝ} (ha : 0 < a) (e : ℝ) :
    volume.real (Convex.starSetOfSphereFun (stationaryProfile32 a e)) =
      (2 * Real.pi / 3) *
        ∫ θ in (0 : ℝ)..Real.pi, (a / (1 + Real.sqrt (1 - e * Real.cos θ))) ^ 3 * Real.sin θ := by
  rw [volume_real_starSetOfSphereFun (by decide : 1 ≤ 3) (continuous_stationaryProfile32 a e)
      (fun u ↦ (stationaryProfile32_pos ha e u).le),
    integral_toSphere_fin_three (f := fun u ↦ stationaryProfile32 a e u ^ 3)
      ((continuous_stationaryProfile32 a e).pow 3)]
  simp_rw [stationaryProfile32_apply, sphere3UnitVec_apply_two, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]; ring

/-- Closed-form volume of `Convex.starSetOfSphereFun (stationaryProfile32 a e)` for $a > 0$
and $0 < e \le 1$ (Eq. 7.27, sign repaired). -/
theorem volume_real_stationaryProfile32_closed {a e : ℝ} (ha : 0 < a) (he0 : 0 < e)
    (he1 : e ≤ 1) :
    volume.real (Convex.starSetOfSphereFun (stationaryProfile32 a e)) =
      (4 * Real.pi * a ^ 3 / (3 * e)) *
        ((2 * Real.sqrt (1 - e) + 1) / (2 * (Real.sqrt (1 - e) + 1) ^ 2) -
          (2 * Real.sqrt (1 + e) + 1) / (2 * (Real.sqrt (1 + e) + 1) ^ 2)) := by
  rw [volume_real_stationaryProfile32 ha e, integral_stationaryProfile32_cubed_sin a he0 he1]
  ring

/-- Closed-form $\theta$-integral for the axial moment of `stationaryProfile32` (Eq. 7.28, sign
repaired) for all $a \in \mathbb{R}$ and $0 < e \le 1$. -/
theorem integral_stationaryProfile32_pow_four_cos_sin (a : ℝ) {e : ℝ} (he0 : 0 < e)
    (he1 : e ≤ 1) :
    ∫ θ in (0 : ℝ)..Real.pi,
        (a / (1 + Real.sqrt (1 - e * Real.cos θ))) ^ 4 * Real.cos θ * Real.sin θ =
      (2 * a ^ 4 / e ^ 2) *
        (Real.log ((Real.sqrt (1 - e) + 1) / (Real.sqrt (1 + e) + 1)) +
          (3 * Real.sqrt (1 - e) + 2) / (Real.sqrt (1 - e) + 1) ^ 2 -
          (3 * Real.sqrt (1 + e) + 2) / (Real.sqrt (1 + e) + 1) ^ 2) := by
  let u : ℝ → ℝ := fun θ ↦ Real.sqrt (1 - e * Real.cos θ)
  let F : ℝ → ℝ := fun θ ↦ (2 * a ^ 4 / e ^ 2) *
    (-Real.log (u θ + 1) - (3 * u θ + 2) / (u θ + 1) ^ 2)
  have hu_cont : Continuous u :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))
  have h1u_pos : ∀ θ, 0 < u θ + 1 := fun θ ↦ by linarith [Real.sqrt_nonneg (1 - e * Real.cos θ)]
  have hF_cont : ContinuousOn F (Icc 0 Real.pi) := Continuous.continuousOn <|
    continuous_const.mul (((hu_cont.add continuous_const).log (fun θ ↦ (h1u_pos θ).ne')).neg.sub
      (((hu_cont.const_mul 3).add continuous_const).div ((hu_cont.add continuous_const).pow 2)
        fun θ ↦ pow_ne_zero 2 (h1u_pos θ).ne'))
  have hf_cont : Continuous (fun θ : ℝ ↦ (a / (1 + u θ)) ^ 4 * Real.cos θ * Real.sin θ) :=
    (((continuous_one_add_sqrt_sub_cos_div a e).pow 4).mul Real.continuous_cos).mul
      Real.continuous_sin
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt F ((a / (1 + u θ)) ^ 4 * Real.cos θ * Real.sin θ) θ := fun θ hθ ↦ by
    have hpos := radial_θ_pos_on_Ioo he0 he1 hθ
    have hu : HasDerivAt u (e * Real.sin θ / (2 * u θ)) θ := hasDerivAt_sqrt_one_sub_e_cos hpos
    have hu_pos : 0 < u θ := Real.sqrt_pos.mpr hpos
    have hu_sq : u θ ^ 2 = 1 - e * Real.cos θ := Real.sq_sqrt hpos.le
    have h1u : u θ + 1 ≠ 0 := (h1u_pos θ).ne'
    refine ((((hu.add_const 1).log h1u).neg.sub
      (((hu.const_mul 3).add_const 2).div ((hu.add_const 1).pow 2) (pow_ne_zero 2 h1u))).const_mul
      (2 * a ^ 4 / e ^ 2)).congr_deriv ?_
    have hcos_eq : Real.cos θ = (1 - u θ ^ 2) / e := by
      rw [hu_sq]; field_simp [he0.ne']; ring
    simp only [Pi.pow_apply]
    rw [div_pow, show (1 + u θ) ^ 4 = (u θ + 1) ^ 4 by ring, hcos_eq]
    field_simp [he0.ne', hu_pos.ne', h1u]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hF_cont hderiv
    (hf_cont.intervalIntegrable 0 Real.pi)]
  dsimp only [F, u]; rw [Real.cos_pi, Real.cos_zero]
  have hm_pos : 0 < Real.sqrt (1 - e) + 1 := by linarith [Real.sqrt_nonneg (1 - e)]
  have hp_pos : 0 < Real.sqrt (1 + e) + 1 := by linarith [Real.sqrt_nonneg (1 + e)]
  rw [show -Real.log (Real.sqrt (1 - e * 1) + 1) = -Real.log (Real.sqrt (1 - e) + 1) by simp,
    show -Real.log (Real.sqrt (1 - e * -1) + 1) = -Real.log (Real.sqrt (1 + e) + 1) by
      simp [sub_neg_eq_add],
    ← mul_sub, Real.log_div hm_pos.ne' hp_pos.ne']
  ring_nf

/-- Spherical-integral reduction of the axial moment of `Convex.starSetOfSphereFun
(stationaryProfile32 a e)` for $a > 0$. -/
theorem axialMoment_stationaryProfile32 {a : ℝ} (ha : 0 < a) (e : ℝ) :
    axialMoment northPole3D.1 (Convex.starSetOfSphereFun (stationaryProfile32 a e)) =
      (Real.pi / 2) * ∫ θ in (0 : ℝ)..Real.pi,
        (a / (1 + Real.sqrt (1 - e * Real.cos θ))) ^ 4 * Real.cos θ * Real.sin θ := by
  rw [axialMoment_starSetOfSphereFun (by decide : 1 ≤ 3) northPole3D.1
      (continuous_stationaryProfile32 a e) (fun u ↦ (stationaryProfile32_pos ha e u).le),
    integral_toSphere_fin_three
      (f := fun u ↦ stationaryProfile32 a e u ^ (3 + 1) / ((3 : ℕ) + 1) *
        ⟪northPole3D.1, (u : EuclideanSpace ℝ (Fin 3))⟫)
      ((((continuous_stationaryProfile32 a e).pow 4).div_const _).mul
        ((innerSL ℝ northPole3D.1).continuous.comp continuous_subtype_val))]
  have hdot : ∀ θ ϕ : ℝ, ⟪northPole3D.1, (sphere3UnitVec θ ϕ : EuclideanSpace ℝ (Fin 3))⟫ =
      Real.cos θ := fun θ ϕ ↦ by
    rw [coe_northPole3D, EuclideanSpace.inner_single_left]; simp
  simp_rw [stationaryProfile32_apply, hdot, sphere3UnitVec_apply_two,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-- Closed-form axial moment of `Convex.starSetOfSphereFun (stationaryProfile32 a e)` for
$a > 0$ and $0 < e \le 1$ (Eq. 7.28, sign repaired). -/
theorem axialMoment_stationaryProfile32_closed {a e : ℝ} (ha : 0 < a) (he0 : 0 < e)
    (he1 : e ≤ 1) :
    axialMoment northPole3D.1 (Convex.starSetOfSphereFun (stationaryProfile32 a e)) =
      (Real.pi * a ^ 4 / e ^ 2) *
        (Real.log ((Real.sqrt (1 - e) + 1) / (Real.sqrt (1 + e) + 1)) +
          (3 * Real.sqrt (1 - e) + 2) / (Real.sqrt (1 - e) + 1) ^ 2 -
          (3 * Real.sqrt (1 + e) + 2) / (Real.sqrt (1 + e) + 1) ^ 2) := by
  rw [axialMoment_stationaryProfile32 ha e,
    integral_stationaryProfile32_pow_four_cos_sin a he0 he1]
  ring

/-- Closed-form $\theta$-integral for `T(2, 3)` of `stationaryProfile32` (Eq. 7.29, sign
repaired) for all $a \in \mathbb{R}$ and $0 < e \le 1$. -/
theorem integral_stationaryProfile32_sq_sin (a : ℝ) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    ∫ θ in (0 : ℝ)..Real.pi, (a / (1 + Real.sqrt (1 - e * Real.cos θ))) ^ 2 * Real.sin θ =
      (2 * a ^ 2 / e) *
        (Real.log ((1 + Real.sqrt (1 + e)) / (1 + Real.sqrt (1 - e))) +
          1 / (1 + Real.sqrt (1 + e)) - 1 / (1 + Real.sqrt (1 - e))) := by
  let u : ℝ → ℝ := fun θ ↦ Real.sqrt (1 - e * Real.cos θ)
  let F : ℝ → ℝ := fun θ ↦ (2 * a ^ 2 / e) * (Real.log (1 + u θ) + 1 / (1 + u θ))
  have hu_cont : Continuous u :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))
  have h1u_pos : ∀ θ, 0 < 1 + u θ := fun θ ↦ by linarith [Real.sqrt_nonneg (1 - e * Real.cos θ)]
  have hF_cont : ContinuousOn F (Icc 0 Real.pi) := Continuous.continuousOn <|
    continuous_const.mul (((continuous_const.add hu_cont).log fun θ ↦ (h1u_pos θ).ne').add
      (continuous_const.div (continuous_const.add hu_cont) fun θ ↦ (h1u_pos θ).ne'))
  have hf_cont : Continuous (fun θ : ℝ ↦ (a / (1 + u θ)) ^ 2 * Real.sin θ) :=
    ((continuous_one_add_sqrt_sub_cos_div a e).pow 2).mul Real.continuous_sin
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt F ((a / (1 + u θ)) ^ 2 * Real.sin θ) θ := fun θ hθ ↦ by
    have hpos := radial_θ_pos_on_Ioo he0 he1 hθ
    have hu : HasDerivAt u (e * Real.sin θ / (2 * u θ)) θ := hasDerivAt_sqrt_one_sub_e_cos hpos
    have hu_pos : 0 < u θ := Real.sqrt_pos.mpr hpos
    have h1u : 1 + u θ ≠ 0 := (h1u_pos θ).ne'
    refine (((hu.const_add 1).log h1u).add ((hasDerivAt_const θ (1 : ℝ)).div (hu.const_add 1)
      h1u) |>.const_mul (2 * a ^ 2 / e)).congr_deriv ?_
    field_simp [he0.ne', hu_pos.ne', h1u]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hF_cont hderiv
    (hf_cont.intervalIntegrable 0 Real.pi)]
  dsimp only [F, u]; rw [Real.cos_pi, Real.cos_zero]
  have hm_pos : 0 < 1 + Real.sqrt (1 - e) := by linarith [Real.sqrt_nonneg (1 - e)]
  have hp_pos : 0 < 1 + Real.sqrt (1 + e) := by linarith [Real.sqrt_nonneg (1 + e)]
  rw [show Real.log (1 + Real.sqrt (1 - e * -1)) = Real.log (1 + Real.sqrt (1 + e)) by
      simp [sub_neg_eq_add],
    show Real.log (1 + Real.sqrt (1 - e * 1)) = Real.log (1 + Real.sqrt (1 - e)) by simp,
    show 1 - e * -1 = 1 + e by ring, show 1 - e * 1 = 1 - e by ring, ← mul_sub,
    show Real.log (1 + Real.sqrt (1 + e)) + 1 / (1 + Real.sqrt (1 + e)) -
      (Real.log (1 + Real.sqrt (1 - e)) + 1 / (1 + Real.sqrt (1 - e))) =
      Real.log ((1 + Real.sqrt (1 + e)) / (1 + Real.sqrt (1 - e))) +
        1 / (1 + Real.sqrt (1 + e)) - 1 / (1 + Real.sqrt (1 - e)) by
      rw [Real.log_div hp_pos.ne' hm_pos.ne']; ring]

/-- Spherical-integral reduction of `avgCrossSection 2 3` for
`Convex.starSetOfSphereFun (stationaryProfile32 a e)` for $a > 0$. -/
theorem avgCrossSection_stationaryProfile32 {a : ℝ} (ha : 0 < a) (e : ℝ) :
    avgCrossSection 2 3 (by decide) (Convex.starSetOfSphereFun (stationaryProfile32 a e)) =
      (Real.pi / 2) *
        ∫ θ in (0 : ℝ)..Real.pi, (a / (1 + Real.sqrt (1 - e * Real.cos θ))) ^ 2 * Real.sin θ := by
  rw [avgCrossSection_starSetOfSphereFun_eq_starThickness (by decide) (by decide)
      (continuous_stationaryProfile32 a e) (fun u ↦ (stationaryProfile32_pos ha e u).le),
    starThickness_two_three,
    integral_toSphere_fin_three (f := fun u ↦ stationaryProfile32 a e u ^ 2)
      ((continuous_stationaryProfile32 a e).pow 2)]
  simp_rw [stationaryProfile32_apply, sphere3UnitVec_apply_two, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]; ring

/-- Closed-form average cross-sectional area $T(2, 3)$ of
`Convex.starSetOfSphereFun (stationaryProfile32 a e)` for $a > 0$ and $0 < e \le 1$ (Eq. 7.29,
sign repaired). -/
theorem avgCrossSection_stationaryProfile32_closed {a e : ℝ} (ha : 0 < a) (he0 : 0 < e)
    (he1 : e ≤ 1) :
    avgCrossSection 2 3 (by decide) (Convex.starSetOfSphereFun (stationaryProfile32 a e)) =
      (Real.pi * a ^ 2 / e) *
        (Real.log ((1 + Real.sqrt (1 + e)) / (1 + Real.sqrt (1 - e))) +
          1 / (1 + Real.sqrt (1 + e)) - 1 / (1 + Real.sqrt (1 - e))) := by
  rw [avgCrossSection_stationaryProfile32 ha e, integral_stationaryProfile32_sq_sin a he0 he1]
  ring

/-- Critical $e = 1$ elementary closed forms for `stationaryProfile32 a 1` ($a > 0$):
$V = \frac{4\pi a^3}{3}(3 - 2\sqrt{2})$,
$M = \pi a^4 (8 - 5\sqrt{2} - \ln(1 + \sqrt{2}))$, and
$T(2, 3) = \pi a^2 (\ln(1 + \sqrt{2}) + \sqrt{2} - 2)$. -/
theorem stationaryProfile32_critical_closed {a : ℝ} (ha : 0 < a) :
    let Ω := Convex.starSetOfSphereFun (stationaryProfile32 a 1)
    volume.real Ω = 4 * Real.pi * a ^ 3 * (3 - 2 * Real.sqrt 2) / 3 ∧
      axialMoment northPole3D.1 Ω =
        Real.pi * a ^ 4 * (8 - 5 * Real.sqrt 2 - Real.log (1 + Real.sqrt 2)) ∧
      avgCrossSection 2 3 (by decide) Ω =
        Real.pi * a ^ 2 * (Real.log (1 + Real.sqrt 2) + Real.sqrt 2 - 2) := by
  intro Ω
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1p : Real.sqrt 2 + 1 ≠ 0 := by positivity
  have hinv : 1 / (Real.sqrt 2 + 1) = Real.sqrt 2 - 1 := by
    rw [div_eq_iff h1p, show (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = Real.sqrt 2 ^ 2 - 1 by ring,
      hsq2]; norm_num
  have hinv2 : 1 / (Real.sqrt 2 + 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by
    rw [← one_div_pow, hinv, show (Real.sqrt 2 - 1) ^ 2 = Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1
      by ring, hsq2]; ring
  have hv := volume_real_stationaryProfile32_closed ha zero_lt_one le_rfl
  have hm := axialMoment_stationaryProfile32_closed ha zero_lt_one le_rfl
  have ht := avgCrossSection_stationaryProfile32_closed ha zero_lt_one le_rfl
  simp only [sub_self, Real.sqrt_zero, mul_zero, zero_add, one_pow, div_one,
    show (1 : ℝ) + 1 = 2 by norm_num] at hv hm ht
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, show (1 : ℝ) / (2 * 1) - (2 * Real.sqrt 2 + 1) / (2 * (Real.sqrt 2 + 1) ^ 2) =
        1 / 2 - (2 * Real.sqrt 2 + 1) / 2 * (1 / (Real.sqrt 2 + 1) ^ 2) by field_simp, hinv2,
      show 1 / 2 - (2 * Real.sqrt 2 + 1) / 2 * (3 - 2 * Real.sqrt 2) =
        2 * Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 - 1 by ring, hsq2]
    ring
  · rw [hm, one_div, Real.log_inv, add_comm (Real.sqrt 2) 1,
      show -(Real.log (1 + Real.sqrt 2)) + 2 - (3 * Real.sqrt 2 + 2) / (1 + Real.sqrt 2) ^ 2 =
        (2 - (3 * Real.sqrt 2 + 2) * (1 / (Real.sqrt 2 + 1) ^ 2)) - Real.log (1 + Real.sqrt 2)
        by field_simp; ring,
      hinv2, show 2 - (3 * Real.sqrt 2 + 2) * (3 - 2 * Real.sqrt 2) =
        6 * Real.sqrt 2 ^ 2 - 5 * Real.sqrt 2 - 4 by ring, hsq2]
    ring
  · rw [ht, show Real.log ((1 + Real.sqrt 2) / (1 + 0)) = Real.log (1 + Real.sqrt 2) by simp,
      add_comm 1 (Real.sqrt 2), hinv]
    ring

private lemma integral_stationaryProfile32_pow_sin_pos {a e : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < ∫ θ in (0 : ℝ)..Real.pi,
      (a / (1 + Real.sqrt (1 - e * Real.cos θ))) ^ k * Real.sin θ := by
  refine intervalIntegral.integral_pos Real.pi_pos
    (((continuous_one_add_sqrt_sub_cos_div a e).pow k).mul Real.continuous_sin).continuousOn
    (fun θ hθ ↦ mul_nonneg (pow_nonneg (div_nonneg ha.le (by positivity)) k)
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2))
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  simp only [Real.cos_pi_div_two, mul_zero, sub_zero, Real.sqrt_one, Real.sin_pi_div_two,
    mul_one]
  positivity

/-- Positivity of $V$, $M$, and $T(2, 3)$ for `stationaryProfile32 a e` when $a > 0$ and
$0 < e \le 1$. -/
theorem stationaryProfile32_pos_quantities {a e : ℝ} (ha : 0 < a) (he0 : 0 < e) (he1 : e ≤ 1) :
    let Ω := Convex.starSetOfSphereFun (stationaryProfile32 a e)
    0 < volume.real Ω ∧ 0 < axialMoment northPole3D.1 Ω ∧
      0 < avgCrossSection 2 3 (by decide) Ω := by
  intro Ω
  have hV : 0 < volume.real Ω := by
    rw [volume_real_stationaryProfile32 ha e]
    exact mul_pos (div_pos (mul_pos two_pos Real.pi_pos) (by norm_num))
      (integral_stationaryProfile32_pow_sin_pos ha 3)
  have hT : 0 < avgCrossSection 2 3 (by decide) Ω := by
    rw [avgCrossSection_stationaryProfile32 ha e]
    exact mul_pos (div_pos Real.pi_pos two_pos) (integral_stationaryProfile32_pow_sin_pos ha 2)
  have hM : 0 < axialMoment northPole3D.1 Ω := by
    rw [axialMoment_stationaryProfile32 ha e]
    refine mul_pos (div_pos Real.pi_pos two_pos) ?_
    let g : ℝ → ℝ := fun θ ↦ (a / (1 + Real.sqrt (1 - e * Real.cos θ))) ^ 4 * Real.cos θ *
      Real.sin θ
    let h : ℝ → ℝ := fun θ ↦ -(a / (1 + Real.sqrt (1 + e * Real.cos θ))) ^ 4 * Real.cos θ *
      Real.sin θ
    have hg_cont : Continuous g :=
      (((continuous_one_add_sqrt_sub_cos_div a e).pow 4).mul Real.continuous_cos).mul
        Real.continuous_sin
    have hh_cont : Continuous h :=
      ((((continuous_one_add_sqrt_sub_cos_div a (-e)).pow 4).neg.mul Real.continuous_cos).mul
        Real.continuous_sin).congr fun θ ↦ by simp [h, sub_neg_eq_add]
    have hsym : (∫ θ in (Real.pi / 2)..Real.pi, g θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
      have hsub := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
      rw [← hsub]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [g, h]
      rw [Real.cos_pi_sub, Real.sin_pi_sub, show 1 - e * -Real.cos θ = 1 + e * Real.cos θ by ring]
      ring
    change 0 < ∫ θ in (0 : ℝ)..Real.pi, g θ
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Real.pi / 2))
        (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi),
      hsym, ← intervalIntegral.integral_add (hg_cont.intervalIntegrable 0 (Real.pi / 2))
        (hh_cont.intervalIntegrable 0 (Real.pi / 2))]
    refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (hg_cont.add hh_cont).continuousOn (fun θ hθ ↦ ?_)
      ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    · have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos, hθ.2])
      have hsq := Real.sqrt_le_sqrt (by nlinarith : 1 - e * Real.cos θ ≤ 1 + e * Real.cos θ)
      have hr : a / (1 + Real.sqrt (1 + e * Real.cos θ)) ≤
          a / (1 + Real.sqrt (1 - e * Real.cos θ)) :=
        div_le_div_of_nonneg_left ha.le (by positivity) (by linarith [hsq])
      have hp4 := pow_le_pow_left₀ (by positivity) hr 4
      rw [show g θ + h θ = ((a / (1 + Real.sqrt (1 - e * Real.cos θ))) ^ 4 -
        (a / (1 + Real.sqrt (1 + e * Real.cos θ))) ^ 4) * (Real.cos θ * Real.sin θ) by
        dsimp only [g, h]; ring]
      exact mul_nonneg (sub_nonneg.mpr hp4) (mul_nonneg hcos hsin)
    · have hcos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo (x := Real.pi / 4)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsin : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have h1m : 0 ≤ 1 - e * Real.cos (Real.pi / 4) := by
        have := Real.cos_le_one (Real.pi / 4); nlinarith
      have hsq := Real.sqrt_lt_sqrt h1m
        (by nlinarith : 1 - e * Real.cos (Real.pi / 4) < 1 + e * Real.cos (Real.pi / 4))
      have hr : a / (1 + Real.sqrt (1 + e * Real.cos (Real.pi / 4))) <
          a / (1 + Real.sqrt (1 - e * Real.cos (Real.pi / 4))) :=
        div_lt_div_of_pos_left ha (by positivity) (by linarith [hsq])
      have hp4 := pow_lt_pow_left₀ hr (by positivity) (by omega : 4 ≠ 0)
      rw [show g (Real.pi / 4) + h (Real.pi / 4) =
        ((a / (1 + Real.sqrt (1 - e * Real.cos (Real.pi / 4)))) ^ 4 -
          (a / (1 + Real.sqrt (1 + e * Real.cos (Real.pi / 4)))) ^ 4) *
        (Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4)) by dsimp only [g, h]; ring]
      exact mul_pos (sub_pos.mpr hp4) (mul_pos hcos hsin)
  exact ⟨hV, hM, hT⟩

/-- Virial identity check for `stationaryProfile32 (2 / lam) e` ($\lambda > 0, |e| \le 1$):
$4 T(2, 3) - 3\lambda V - 4\mu M = 0$ (Eq. 7.6 at $n = 3, m = 2$). -/
theorem stationaryProfile32_virial_identity {lam e : ℝ} (hlam : 0 < lam) (he : |e| ≤ 1) :
    let Ω := Convex.starSetOfSphereFun (stationaryProfile32 (2 / lam) e)
    4 * avgCrossSection 2 3 (by decide) Ω - 3 * lam * volume.real Ω -
      4 * eccentricityMu 1 lam e * axialMoment northPole3D.1 Ω = 0 := by
  intro Ω
  have ha : 0 < 2 / lam := by positivity
  have hvir := stationary_virial_identity_of_polar (m := 2) (n := 3) (by decide) (by decide)
    (lam := lam) (mu := eccentricityMu 1 lam e) (e₀ := northPole3D.1)
    (f := stationaryProfile32 (2 / lam) e) (continuous_stationaryProfile32 (2 / lam) e)
    (fun u ↦ (stationaryProfile32_pos ha e u).le)
    (polarStationaryEq_stationaryProfile32 hlam he)
  rw [show (3 - 1 : ℕ) = 2 from rfl, roundSphereVolume_two,
    EuclideanSpace.unitBallVolume_two,
    show 4 * Real.pi / Real.pi = 4 by field_simp [Real.pi_ne_zero],
    ← avgCrossSection_starSetOfSphereFun_eq_starThickness (by decide) (by decide)
      (continuous_stationaryProfile32 (2 / lam) e)
      (fun u ↦ (stationaryProfile32_pos ha e u).le)] at hvir
  push_cast at hvir; linarith

/-- Counterexample to the printed sign of Eq. (7.27) ($V$) at $a = 2, e = 1 / 2$: the paper's
printed RHS is strictly negative whereas the true volume is strictly positive. -/
theorem erratum_eq727_volume_counterexample :
    let a : ℝ := 2
    let e : ℝ := 1 / 2
    let V_paper : ℝ := -(4 * Real.pi * a ^ 3 / (3 * e)) *
      ((2 * Real.sqrt (1 - e) + 1) / (2 * (Real.sqrt (1 - e) + 1) ^ 2) -
        (2 * Real.sqrt (1 + e) + 1) / (2 * (Real.sqrt (1 + e) + 1) ^ 2))
    let Ω := Convex.starSetOfSphereFun (stationaryProfile32 a e)
    0 < volume.real Ω ∧ V_paper < 0 ∧ V_paper ≠ volume.real Ω ∧ volume.real Ω = -V_paper := by
  intro a e V_paper Ω
  have hpos := (stationaryProfile32_pos_quantities (a := a) (e := e) (by norm_num) (by norm_num)
    (by norm_num)).1
  have hcl := volume_real_stationaryProfile32_closed (a := a) (e := e) (by norm_num) (by norm_num)
    (by norm_num)
  have hneg : V_paper = -volume.real Ω := by rw [hcl]; dsimp only [V_paper]; ring
  exact ⟨hpos, by linarith, by linarith, by linarith⟩

/-- Counterexample to the printed sign of Eq. (7.28) ($M$) at $a = 2, e = 1 / 2$: the paper's
printed RHS is strictly negative whereas the true axial moment is strictly positive. -/
theorem erratum_eq728_moment_counterexample :
    let a : ℝ := 2
    let e : ℝ := 1 / 2
    let M_paper : ℝ := (Real.pi * a ^ 4 / e ^ 2) *
      (Real.log ((Real.sqrt (1 + e) + 1) / (Real.sqrt (1 - e) + 1)) +
        (3 * Real.sqrt (1 + e) + 2) / (Real.sqrt (1 + e) + 1) ^ 2 -
        (3 * Real.sqrt (1 - e) + 2) / (Real.sqrt (1 - e) + 1) ^ 2)
    let Ω := Convex.starSetOfSphereFun (stationaryProfile32 a e)
    0 < axialMoment northPole3D.1 Ω ∧ M_paper < 0 ∧ M_paper ≠ axialMoment northPole3D.1 Ω ∧
      axialMoment northPole3D.1 Ω = -M_paper := by
  intro a e M_paper Ω
  have hpos := (stationaryProfile32_pos_quantities (a := a) (e := e) (by norm_num) (by norm_num)
    (by norm_num)).2.1
  have hcl := axialMoment_stationaryProfile32_closed (a := a) (e := e) (by norm_num) (by norm_num)
    (by norm_num)
  have hm : 0 < Real.sqrt (1 - e) + 1 := by positivity
  have hp : 0 < Real.sqrt (1 + e) + 1 := by positivity
  have hneg : M_paper = -axialMoment northPole3D.1 Ω := by
    rw [hcl]; dsimp only [M_paper]; rw [Real.log_div hp.ne' hm.ne', Real.log_div hm.ne' hp.ne']
    ring
  exact ⟨hpos, by linarith, by linarith, by linarith⟩

/-- Counterexample to the printed sign of Eq. (7.29) ($T(2, 3)$) at $a = 2, e = 1 / 2$: the
paper's printed RHS is strictly negative whereas the true cross-section is strictly positive. -/
theorem erratum_eq729_thickness_counterexample :
    let a : ℝ := 2
    let e : ℝ := 1 / 2
    let T_paper : ℝ := -(Real.pi * a ^ 2 / e) *
      (Real.log ((1 + Real.sqrt (1 + e)) / (1 + Real.sqrt (1 - e))) +
        1 / (1 + Real.sqrt (1 + e)) - 1 / (1 + Real.sqrt (1 - e)))
    let Ω := Convex.starSetOfSphereFun (stationaryProfile32 a e)
    0 < avgCrossSection 2 3 (by decide) Ω ∧ T_paper < 0 ∧
      T_paper ≠ avgCrossSection 2 3 (by decide) Ω ∧
      avgCrossSection 2 3 (by decide) Ω = -T_paper := by
  intro a e T_paper Ω
  have hpos := (stationaryProfile32_pos_quantities (a := a) (e := e) (by norm_num) (by norm_num)
    (by norm_num)).2.2
  have hcl := avgCrossSection_stationaryProfile32_closed (a := a) (e := e) (by norm_num)
    (by norm_num) (by norm_num)
  have hneg : T_paper = -avgCrossSection 2 3 (by decide) Ω := by
    rw [hcl]; dsimp only [T_paper]; ring
  exact ⟨hpos, by linarith, by linarith, by linarith⟩

/-! ### Section 7.5: $n = 5, m = 1$ (Eqs. 7.30--7.33 and critical Cardano root $z_-$) -/

/-- Hyper-cylindrical equation $R^2(z) = \sqrt{1 / (\lambda + \mu z)} - z^2$ for $n = 5, m = 1$
($k = 4$, Eq. 7.30). -/
theorem cylRadiusSq_four_eq (lam mu z : ℝ) :
    cylRadiusSq 4 lam mu z = Real.sqrt (1 / (lam + mu * z)) - z ^ 2 := by
  rw [cylRadiusSq_apply, Real.sqrt_eq_rpow]; norm_num

private lemma continuousOn_cylRadiusSq_four {lam mu a b : ℝ}
    (hpos : ∀ z ∈ Icc a b, 0 < lam + mu * z) :
    ContinuousOn (cylRadiusSq 4 lam mu) (Icc a b) := fun z hz ↦
  ContinuousAt.continuousWithinAt <| by
    rw [funext (cylRadiusSq_four_eq lam mu)]
    exact ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul
      continuousAt_id)) (hpos z hz).ne').sqrt).sub (continuousAt_id.pow 2)

/-- Exact antiderivative of $R^4(z) = (\sqrt{1 / (\lambda + \mu z)} - z^2)^2$ in Eq. (7.31). -/
def antiderivCylVolFour (lam mu z : ℝ) : ℝ :=
  Real.log (lam + mu * z) / mu + z ^ 5 / 5 -
    Real.sqrt (lam + mu * z) *
      (12 * mu ^ 2 * z ^ 2 - 16 * lam * mu * z + 32 * lam ^ 2) / (15 * mu ^ 3)

theorem antiderivCylVolFour_def (lam mu z : ℝ) :
    antiderivCylVolFour lam mu z =
      Real.log (lam + mu * z) / mu + z ^ 5 / 5 -
        Real.sqrt (lam + mu * z) *
          (12 * mu ^ 2 * z ^ 2 - 16 * lam * mu * z + 32 * lam ^ 2) / (15 * mu ^ 3) := by rfl

/-- Exact derivative of `antiderivCylVolFour` when $\mu \ne 0$ and $\lambda + \mu z > 0$. -/
theorem hasDerivAt_antiderivCylVolFour {lam mu z : ℝ} (hmu : mu ≠ 0) (hpos : 0 < lam + mu * z) :
    HasDerivAt (antiderivCylVolFour lam mu) (cylRadiusSq 4 lam mu z ^ 2) z := by
  rw [show antiderivCylVolFour lam mu = fun t ↦ Real.log (lam + mu * t) / mu + t ^ 5 / 5 -
      Real.sqrt (lam + mu * t) * (12 * mu ^ 2 * t ^ 2 - 16 * lam * mu * t + 32 * lam ^ 2) /
        (15 * mu ^ 3) from funext (antiderivCylVolFour_def lam mu), cylRadiusSq_four_eq]
  have hlin : HasDerivAt (fun t : ℝ ↦ lam + mu * t) mu z := by
    simpa using ((hasDerivAt_id z).const_mul mu).const_add lam
  have hpoly : HasDerivAt (fun t : ℝ ↦ 12 * mu ^ 2 * t ^ 2 - 16 * lam * mu * t + 32 * lam ^ 2)
      (24 * mu ^ 2 * z - 16 * lam * mu) z :=
    ((((hasDerivAt_pow 2 z).const_mul (12 * mu ^ 2)).sub ((hasDerivAt_id z).const_mul
      (16 * lam * mu))).add_const (32 * lam ^ 2)).congr_deriv (by ring)
  refine ((((hlin.log hpos.ne').div_const mu).add ((hasDerivAt_pow 5 z).div_const 5)).sub
    (((hlin.sqrt hpos.ne').mul hpoly).div_const (15 * mu ^ 3))).congr_deriv ?_
  set s := Real.sqrt (lam + mu * z)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = lam + mu * z := Real.sq_sqrt hpos.le
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
  rw [show lam + mu * z = s ^ 2 from hs_sq.symm, Real.sqrt_sq hs_pos.le]
  conv_lhs => rw [show lam = s ^ 2 - mu * z by linarith [hs_sq]]
  field_simp [hmu, hs_pos.ne']; ring

/-- Closed-form integral of `cylRadiusSq 4 lam mu z ^ 2` (Eq. 7.31, exact). -/
theorem integral_cylRadiusSq_four_sq {lam mu zNeg zPlus : ℝ} (hmu : mu ≠ 0) (hz : zNeg ≤ zPlus)
    (hpos : ∀ z ∈ Icc zNeg zPlus, 0 < lam + mu * z) :
    (Real.pi ^ 2 / 2) * ∫ z in zNeg..zPlus, cylRadiusSq 4 lam mu z ^ 2 =
      (Real.pi ^ 2 / 2) *
        (antiderivCylVolFour lam mu zPlus - antiderivCylVolFour lam mu zNeg) := by
  have hint : IntervalIntegrable (fun z ↦ cylRadiusSq 4 lam mu z ^ 2) volume zNeg zPlus :=
    ((continuousOn_cylRadiusSq_four hpos).pow 2).intervalIntegrable_of_Icc hz
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz' ↦ hasDerivAt_antiderivCylVolFour
    hmu (hpos z (uIcc_of_le hz ▸ hz'))) hint]

/-- Exact volume of `cylindricalRegion 4 zNeg zPlus (cylRadiusSq 4 lam mu)` (Eq. 7.31). -/
theorem volume_real_cylindricalRegion_four {lam mu zNeg zPlus : ℝ} (hmu : mu ≠ 0)
    (hz : zNeg ≤ zPlus) (hpos : ∀ z ∈ Icc zNeg zPlus, 0 < lam + mu * z)
    (hnn : ∀ z ∈ Icc zNeg zPlus, 0 ≤ cylRadiusSq 4 lam mu z) :
    volume.real (cylindricalRegion 4 zNeg zPlus (cylRadiusSq 4 lam mu)) =
      (Real.pi ^ 2 / 2) *
        (antiderivCylVolFour lam mu zPlus - antiderivCylVolFour lam mu zNeg) := by
  rw [volume_real_cylindricalRegion 4 hz (continuousOn_cylRadiusSq_four hpos) hnn,
    unitBallVolume_four, intervalIntegral.integral_const_mul,
    ← integral_cylRadiusSq_four_sq hmu hz hpos]
  congr 1; refine intervalIntegral.integral_congr fun z hz' ↦ ?_
  rw [show Real.sqrt (cylRadiusSq 4 lam mu z) ^ 4 =
      (Real.sqrt (cylRadiusSq 4 lam mu z) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (hnn z (uIcc_of_le hz ▸ hz'))]

/-- Repaired exact antiderivative of $z R^4(z) = z (\sqrt{1 / (\lambda + \mu z)} - z^2)^2$
(Eq. 7.32, restoring the missing $z / \mu$ term and correcting $210 \mu^3$ to $210 \mu^4$). -/
def antiderivCylMomentFour (lam mu z : ℝ) : ℝ :=
  z / mu - lam * Real.log (lam + mu * z) / mu ^ 2 + z ^ 6 / 6 -
    Real.sqrt (lam + mu * z) *
      (120 * mu ^ 3 * z ^ 3 - 144 * lam * mu ^ 2 * z ^ 2 +
        192 * lam ^ 2 * mu * z - 384 * lam ^ 3) / (210 * mu ^ 4)

theorem antiderivCylMomentFour_def (lam mu z : ℝ) :
    antiderivCylMomentFour lam mu z =
      z / mu - lam * Real.log (lam + mu * z) / mu ^ 2 + z ^ 6 / 6 -
        Real.sqrt (lam + mu * z) *
          (120 * mu ^ 3 * z ^ 3 - 144 * lam * mu ^ 2 * z ^ 2 +
            192 * lam ^ 2 * mu * z - 384 * lam ^ 3) / (210 * mu ^ 4) := by rfl

/-- Exact derivative of `antiderivCylMomentFour` when $\mu \ne 0$ and $\lambda + \mu z > 0$. -/
theorem hasDerivAt_antiderivCylMomentFour {lam mu z : ℝ} (hmu : mu ≠ 0)
    (hpos : 0 < lam + mu * z) :
    HasDerivAt (antiderivCylMomentFour lam mu) (z * cylRadiusSq 4 lam mu z ^ 2) z := by
  rw [show antiderivCylMomentFour lam mu = fun t ↦ t / mu - lam * Real.log (lam + mu * t) / mu ^ 2
      + t ^ 6 / 6 - Real.sqrt (lam + mu * t) * (120 * mu ^ 3 * t ^ 3 -
        144 * lam * mu ^ 2 * t ^ 2 + 192 * lam ^ 2 * mu * t - 384 * lam ^ 3) / (210 * mu ^ 4) from
      funext (antiderivCylMomentFour_def lam mu), cylRadiusSq_four_eq]
  have hlin : HasDerivAt (fun t : ℝ ↦ lam + mu * t) mu z := by
    simpa using ((hasDerivAt_id z).const_mul mu).const_add lam
  have hpoly : HasDerivAt (fun t : ℝ ↦ 120 * mu ^ 3 * t ^ 3 - 144 * lam * mu ^ 2 * t ^ 2 +
      192 * lam ^ 2 * mu * t - 384 * lam ^ 3)
      (360 * mu ^ 3 * z ^ 2 - 288 * lam * mu ^ 2 * z + 192 * lam ^ 2 * mu) z :=
    ((((((hasDerivAt_pow 3 z).const_mul (120 * mu ^ 3)).sub
      ((hasDerivAt_pow 2 z).const_mul (144 * lam * mu ^ 2))).add
      ((hasDerivAt_id z).const_mul (192 * lam ^ 2 * mu))).sub_const
      (384 * lam ^ 3))).congr_deriv (by ring)
  refine (((((hasDerivAt_id z).div_const mu).sub
    (((hlin.log hpos.ne').const_mul lam).div_const (mu ^ 2))).add
    ((hasDerivAt_pow 6 z).div_const 6)).sub
    (((hlin.sqrt hpos.ne').mul hpoly).div_const (210 * mu ^ 4))).congr_deriv ?_
  set s := Real.sqrt (lam + mu * z)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = lam + mu * z := Real.sq_sqrt hpos.le
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
  rw [show lam + mu * z = s ^ 2 from hs_sq.symm, Real.sqrt_sq hs_pos.le]
  conv_lhs => rw [show lam = s ^ 2 - mu * z by linarith [hs_sq]]
  field_simp [hmu, hs_pos.ne']; ring

/-- Closed-form integral of `z * cylRadiusSq 4 lam mu z ^ 2` (Eq. 7.32, repaired). -/
theorem integral_z_mul_cylRadiusSq_four_sq {lam mu zNeg zPlus : ℝ} (hmu : mu ≠ 0)
    (hz : zNeg ≤ zPlus) (hpos : ∀ z ∈ Icc zNeg zPlus, 0 < lam + mu * z) :
    (Real.pi ^ 2 / 2) * ∫ z in zNeg..zPlus, z * cylRadiusSq 4 lam mu z ^ 2 =
      (Real.pi ^ 2 / 2) *
        (antiderivCylMomentFour lam mu zPlus - antiderivCylMomentFour lam mu zNeg) := by
  have hint : IntervalIntegrable (fun z ↦ z * cylRadiusSq 4 lam mu z ^ 2) volume zNeg zPlus :=
    (continuousOn_id.mul ((continuousOn_cylRadiusSq_four hpos).pow 2)).intervalIntegrable_of_Icc hz
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz' ↦
    hasDerivAt_antiderivCylMomentFour hmu (hpos z (uIcc_of_le hz ▸ hz'))) hint]

/-- Repaired exact axial moment of `cylindricalRegion 4 zNeg zPlus (cylRadiusSq 4 lam mu)`
(Eq. 7.32). -/
theorem axialMoment_cylindricalRegion_four {lam mu zNeg zPlus : ℝ} (hmu : mu ≠ 0)
    (hz : zNeg ≤ zPlus) (hpos : ∀ z ∈ Icc zNeg zPlus, 0 < lam + mu * z)
    (hnn : ∀ z ∈ Icc zNeg zPlus, 0 ≤ cylRadiusSq 4 lam mu z) :
    axialMoment (EuclideanSpace.single (Fin.last 4) 1)
        (cylindricalRegion 4 zNeg zPlus (cylRadiusSq 4 lam mu)) =
      (Real.pi ^ 2 / 2) *
        (antiderivCylMomentFour lam mu zPlus - antiderivCylMomentFour lam mu zNeg) := by
  rw [axialMoment_cylindricalRegion 4 hz (continuousOn_cylRadiusSq_four hpos) hnn,
    unitBallVolume_four, ← integral_z_mul_cylRadiusSq_four_sq hmu hz hpos,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z hz' ↦ ?_
  rw [show Real.sqrt (cylRadiusSq 4 lam mu z) ^ 4 =
      (Real.sqrt (cylRadiusSq 4 lam mu z) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (hnn z (uIcc_of_le hz ▸ hz'))]; ring

/-- Critical positive root $z_+ = (5 / \lambda)^{1/4}$ and multiplier
$\mu_{\mathrm{crit}}(4, \lambda) = -4 (\lambda / 5)^{5/4}$ for $n = 5, m = 1$. -/
theorem criticalZPlus_four_eq (lam : ℝ) :
    criticalZPlus 4 lam = (5 / lam) ^ ((1 : ℝ) / 4) := by
  rw [criticalZPlus_def]; norm_num

theorem criticalMu_four_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    criticalMu 4 lam = -4 * (lam / 5) ^ ((5 : ℝ) / 4) := by
  rw [criticalMu_def]; push_cast
  rw [show (4 : ℝ) + 1 = 5 by norm_num, Real.div_rpow hlam (by norm_num : (0 : ℝ) ≤ 5)]

/-- Unique negative root $w_-$ of $4 w^3 + 3 w^2 + 2 w + 1 = 0$ via Cardano's formula
(Eq. 7.33 and line 776, with the spurious leading minus sign removed). -/
def cardanoRootFive : ℝ :=
  (1 / 12 : ℝ) *
    ((15 * (4 * Real.sqrt 6 - 9)) ^ ((1 : ℝ) / 3) -
      (15 * (4 * Real.sqrt 6 + 9)) ^ ((1 : ℝ) / 3) - 3)

theorem cardanoRootFive_def :
    cardanoRootFive = (1 / 12 : ℝ) *
      ((15 * (4 * Real.sqrt 6 - 9)) ^ ((1 : ℝ) / 3) -
        (15 * (4 * Real.sqrt 6 + 9)) ^ ((1 : ℝ) / 3) - 3) := by rfl

/-- Exact cubic annihilation $4 w_-^3 + 3 w_-^2 + 2 w_- + 1 = 0$ for `cardanoRootFive`. -/
theorem cardanoRootFive_cubic :
    4 * cardanoRootFive ^ 3 + 3 * cardanoRootFive ^ 2 + 2 * cardanoRootFive + 1 = 0 := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h9lt : 9 < 4 * Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6, hsq6]
  set A := (15 * (4 * Real.sqrt 6 - 9)) ^ ((1 : ℝ) / 3)
  set B := (15 * (4 * Real.sqrt 6 + 9)) ^ ((1 : ℝ) / 3)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have hA3 : A ^ 3 = 15 * (4 * Real.sqrt 6 - 9) := by
    rw [← Real.rpow_natCast A 3, ← Real.rpow_mul (by linarith),
      show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hB3 : B ^ 3 = 15 * (4 * Real.sqrt 6 + 9) := by
    rw [← Real.rpow_natCast B 3, ← Real.rpow_mul (by linarith),
      show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hAB3 : (A * B) ^ 3 = 15 ^ 3 := by
    calc (A * B) ^ 3 = A ^ 3 * B ^ 3 := by ring
      _ = 15 ^ 2 * (16 * Real.sqrt 6 ^ 2 - 81) := by rw [hA3, hB3]; ring
      _ = 15 ^ 3 := by rw [hsq6]; norm_num
  have hAB : A * B = 15 := by
    rcases mul_eq_zero.mp (show (A * B - 15) * ((A * B) ^ 2 + 15 * (A * B) + 225) = 0 by
      linarith) with h0 | hpos
    · linarith
    · exfalso; nlinarith [mul_pos hA_pos hB_pos]
  have hw : A - B = 12 * cardanoRootFive + 3 := by rw [cardanoRootFive_def]; ring
  have hX3 : (A - B) ^ 3 + 45 * (A - B) + 270 = 0 := by
    rw [show (A - B) ^ 3 = A ^ 3 - B ^ 3 - 3 * (A * B) * (A - B) by ring, hA3, hB3, hAB]; ring
  rw [hw] at hX3; linarith

/-- Quintic identity $5 w_-^4 - 4 w_-^5 = 1$ (Eq. 7.33) for `cardanoRootFive`. -/
theorem cardanoRootFive_quintic :
    5 * cardanoRootFive ^ 4 - 4 * cardanoRootFive ^ 5 = 1 := by
  have hc := cardanoRootFive_cubic
  have hfac := rescaled_critical_poly_factor 4 cardanoRootFive
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hfac
  push_cast at hfac
  rw [show 0 + (0 + 1) * cardanoRootFive ^ 0 + (1 + 1) * cardanoRootFive ^ 1 +
      (2 + 1) * cardanoRootFive ^ 2 + (3 + 1) * cardanoRootFive ^ 3 =
      4 * cardanoRootFive ^ 3 + 3 * cardanoRootFive ^ 2 + 2 * cardanoRootFive + 1 by ring,
    hc, mul_zero] at hfac
  linarith

/-- Tight rational bounds $-5 / 8 < w_- < -3 / 5$ on `cardanoRootFive`. -/
theorem cardanoRootFive_bounds : -5 / 8 < cardanoRootFive ∧ cardanoRootFive < -3 / 5 := by
  set p : ℝ → ℝ := fun w ↦ 4 * w ^ 3 + 3 * w ^ 2 + 2 * w + 1
  have hp_deriv : ∀ w, HasDerivAt p (12 * w ^ 2 + 6 * w + 2) w := fun w ↦
    ((((hasDerivAt_pow 3 w).const_mul 4).add ((hasDerivAt_pow 2 w).const_mul 3)).add
      ((hasDerivAt_id w).const_mul 2)).add_const 1 |>.congr_deriv (by ring)
  have hp_mono : StrictMono p := strictMono_of_deriv_pos fun w ↦ by
    rw [(hp_deriv w).deriv, show 12 * w ^ 2 + 6 * w + 2 = 12 * (w + 1 / 4) ^ 2 + 5 / 4 by ring]
    positivity
  have hw0 : p cardanoRootFive = 0 := cardanoRootFive_cubic
  exact ⟨hp_mono.lt_iff_lt.mp (by rw [hw0]; dsimp only [p]; norm_num),
    hp_mono.lt_iff_lt.mp (by rw [hw0]; dsimp only [p]; norm_num)⟩

/-- Exact Cardano negative endpoint $z_- = (5 / \lambda)^{1/4} w_-$ for the critical $n = 5$,
$m = 1$ shape (line 776, sign repaired). -/
def criticalZNegFour (lam : ℝ) : ℝ :=
  criticalZPlus 4 lam * cardanoRootFive

theorem criticalZNegFour_def (lam : ℝ) :
    criticalZNegFour lam = criticalZPlus 4 lam * cardanoRootFive := by rfl

/-- Rescaled quintic equivalence (Eq. 7.33): $1 - \lambda z^4 - \mu_{\mathrm{crit}}(4, \lambda)
z^5 = 0 \iff 5 w^4 - 4 w^5 = 1$ with $w = z (\lambda / 5)^{1/4}$. -/
theorem rescaled_quintic_critical_four {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    1 - lam * z ^ 4 - criticalMu 4 lam * z ^ 5 = 0 ↔
      5 * (z * (lam / 5) ^ ((1 : ℝ) / 4)) ^ 4 - 4 * (z * (lam / 5) ^ ((1 : ℝ) / 4)) ^ 5 = 1 := by
  have hres := rescaled_critical_eq_repair (k := 4) (by decide) hlam z
  dsimp only at hres; push_cast at hres
  have hmu : (4 : ℝ) * (lam ^ ((4 + 1 : ℝ) / 4) / (4 + 1 : ℝ) ^ ((4 + 1 : ℝ) / 4)) =
      -criticalMu 4 lam := by rw [criticalMu_def]; push_cast; ring
  have hw_eq : z / criticalZPlus 4 lam = z * (lam / 5) ^ ((1 : ℝ) / 4) := by
    rw [criticalZPlus_four_eq, show (5 : ℝ) / lam = (lam / 5)⁻¹ by ring,
      Real.inv_rpow (by positivity), div_eq_mul_inv, inv_inv]
  rw [hmu, hw_eq] at hres
  rw [show 1 - lam * z ^ 4 - criticalMu 4 lam * z ^ 5 =
      1 - lam * z ^ 4 + (-criticalMu 4 lam) * z ^ (4 + 1) by ring, hres]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Complete characterization of `criticalZNegFour lam`: negative root in $(-z_+, 0)$, unique
negative root of `cylRadiusSq 4 lam (criticalMu 4 lam)`, strictly positive $\lambda + \mu z$
on $[z_-, z_+]$, and `cylRadiusSq ≥ 0` on $[z_-, z_+]$ ($> 0$ on $(z_-, z_+)$). -/
theorem criticalZNegFour_spec {lam : ℝ} (hlam : 0 < lam) :
    let mu := criticalMu 4 lam
    let zNeg := criticalZNegFour lam
    let zPlus := criticalZPlus 4 lam
    zNeg < 0 ∧ zNeg < zPlus ∧
      cylRadiusSq 4 lam mu zNeg = 0 ∧
      (∀ z < 0, cylRadiusSq 4 lam mu z = 0 ↔ z = zNeg) ∧
      (∀ z ∈ Icc zNeg zPlus, 0 < lam + mu * z) ∧
      (∀ z ∈ Icc zNeg zPlus, 0 ≤ cylRadiusSq 4 lam mu z) ∧
      (∀ z ∈ Ioo zNeg zPlus, 0 < cylRadiusSq 4 lam mu z) := by
  intro mu zNeg zPlus
  have hzPlus_pos : 0 < zPlus := criticalZPlus_pos 4 hlam
  have hb := cardanoRootFive_bounds
  have hzNeg_neg : zNeg < 0 := by dsimp only [zNeg]; rw [criticalZNegFour_def]; nlinarith
  have hzNeg_lt : zNeg < zPlus := hzNeg_neg.trans hzPlus_pos
  obtain ⟨hiff, _⟩ := even_codim_neg_root_iff_and_unique (k := 4) (by decide) ⟨2, rfl⟩ hlam
  have hw_cubic : ∑ j ∈ Finset.range 4, ((j : ℝ) + 1) * cardanoRootFive ^ j = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; linear_combination cardanoRootFive_cubic
  have hroot : cylRadiusSq 4 lam mu zNeg = 0 := by
    refine (hiff zNeg hzNeg_neg).mpr ?_
    dsimp only [zNeg, zPlus]
    rwa [criticalZNegFour_def, mul_div_cancel_left₀ cardanoRootFive hzPlus_pos.ne']
  obtain ⟨zN', hzN'_neg, _, _, _, _, _, hIoo_pos, _⟩ :=
    critical_regime_roots_and_positivity 4 (k := 4) (by decide) hlam
  have hmu1 : eccentricityMu 4 lam 1 = mu := by simp [mu]
  have hzU : ∀ z < 0, cylRadiusSq 4 lam mu z = 0 ↔ z = zNeg := fun z hz ↦ by
    obtain ⟨zU, _, hzU_uniq⟩ := existsUnique_neg_root_cylRadiusSq (k := 4) (by decide) hlam
      zero_le_one
    rw [hmu1] at hzU_uniq
    exact ⟨fun hr ↦ (hzU_uniq z ⟨hz, hr⟩).trans (hzU_uniq zNeg ⟨hzNeg_neg, hroot⟩).symm,
      fun heq ↦ heq ▸ hroot⟩
  have hzN'_eq : zN' = zNeg := (hzU zN' hzN'_neg).mp (by rwa [← hmu1])
  rw [hzN'_eq, hmu1] at hIoo_pos
  have hpos_lin : ∀ z ∈ Icc zNeg zPlus, 0 < lam + mu * z := fun z hz ↦ by
    have hmu_neg : mu < 0 := criticalMu_neg (k := 4) (by decide) hlam
    have hpole := pos_lam_add_criticalMu_mul_criticalZPlus (k := 4) (by decide) hlam
    nlinarith [hz.2, hmu_neg]
  have hnn : ∀ z ∈ Icc zNeg zPlus, 0 ≤ cylRadiusSq 4 lam mu z := fun z hz ↦ by
    rcases hz.1.eq_or_lt with rfl | hgt
    · exact hroot.symm.le
    · rcases hz.2.eq_or_lt with rfl | hlt
      · exact (cylRadiusSq_criticalMu_criticalZPlus (k := 4) (by decide) hlam).symm.le
      · exact (hIoo_pos z ⟨hgt, hlt⟩).le
  exact ⟨hzNeg_neg, hzNeg_lt, hroot, hzU, hpos_lin, hnn, hIoo_pos⟩

/-- Counterexample to Eq. (7.32) ($M$ for $n = 5, m = 1$) at $\lambda = 5, \mu = -4$: the true
axial moment satisfies $0 < M < 1$, whereas the printed Eq. (7.32) formula (omitting $z / \mu$ and
using $210 \mu^3$ instead of $210 \mu^4$) exceeds $10$. -/
theorem erratum_eq732_moment_counterexample :
    let lam : ℝ := 5
    let mu : ℝ := -4
    let zNeg := criticalZNegFour lam
    let antiderivPaper : ℝ → ℝ := fun z ↦
      -lam * Real.log (lam + mu * z) / mu ^ 2 + z ^ 6 / 6 -
        Real.sqrt (lam + mu * z) *
          (120 * mu ^ 3 * z ^ 3 - 144 * lam * mu ^ 2 * z ^ 2 +
            192 * lam ^ 2 * mu * z - 384 * lam ^ 3) / (210 * mu ^ 3)
    let M_paper := (Real.pi ^ 2 / 2) * (antiderivPaper 1 - antiderivPaper zNeg)
    let M_true := axialMoment (EuclideanSpace.single (Fin.last 4) 1)
      (cylindricalRegion 4 zNeg 1 (cylRadiusSq 4 lam mu))
    criticalMu 4 lam = mu ∧ criticalZPlus 4 lam = 1 ∧
      0 < M_true ∧ M_true < 1 ∧ 10 < M_paper ∧ M_paper ≠ M_true := by
  intro lam mu zNeg antiderivPaper M_paper M_true
  have hzPlus : criticalZPlus 4 lam = 1 := by rw [criticalZPlus_four_eq]; norm_num
  have hmu : criticalMu 4 lam = mu := by rw [criticalMu_four_eq (by norm_num)]; norm_num
  obtain ⟨hzNeg_neg, hzNeg_lt, _, _, hpos_lin, hnn, hIoo_pos⟩ :=
    criticalZNegFour_spec (lam := lam) (by norm_num)
  rw [hzPlus] at hzNeg_lt
  rw [hzPlus, hmu] at hpos_lin hnn hIoo_pos
  have hb := cardanoRootFive_bounds
  have hzNeg_eq : zNeg = cardanoRootFive := by
    dsimp only [zNeg]; rw [criticalZNegFour_def, hzPlus, one_mul]
  have hcont := continuousOn_cylRadiusSq_four hpos_lin
  have hM_int : M_true = (Real.pi ^ 2 / 2) * ∫ z in zNeg..1, z * cylRadiusSq 4 lam mu z ^ 2 := by
    dsimp only [M_true]
    rw [axialMoment_cylindricalRegion 4 hzNeg_lt.le hcont hnn, unitBallVolume_four,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz' ↦ ?_
    rw [show Real.sqrt (cylRadiusSq 4 lam mu z) ^ 4 =
        (Real.sqrt (cylRadiusSq 4 lam mu z) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (hnn z (uIcc_of_le hzNeg_lt.le ▸ hz'))]; ring
  let g : ℝ → ℝ := fun z ↦ z * cylRadiusSq 4 lam mu z ^ 2
  have hg_cont : ContinuousOn g (Icc zNeg 1) := continuousOn_id.mul (hcont.pow 2)
  have hg_int1 : IntervalIntegrable g volume zNeg 0 :=
    (hg_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hzNeg_neg.le
  have hg_int2 : IntervalIntegrable g volume 0 1 :=
    (hg_cont.mono (Icc_subset_Icc hzNeg_neg.le le_rfl)).intervalIntegrable_of_Icc zero_le_one
  have hm_pos : 0 < M_true := by
    have hneg_lt_one : -zNeg < 1 := by rw [hzNeg_eq]; linarith
    have hg_int2a : IntervalIntegrable g volume 0 (-zNeg) :=
      (hg_cont.mono (Icc_subset_Icc hzNeg_neg.le hneg_lt_one.le)).intervalIntegrable_of_Icc
        (by linarith)
    have hg_int2b : IntervalIntegrable g volume (-zNeg) 1 :=
      (hg_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
        hneg_lt_one.le
    have hneg_sym : (∫ z in zNeg..0, g z) =
        ∫ t in (0 : ℝ)..(-zNeg), -t * cylRadiusSq 4 lam mu (-t) ^ 2 := by
      simpa [g] using (intervalIntegral.integral_comp_neg g (a := 0) (b := -zNeg)).symm
    have hg_neg_int : IntervalIntegrable (fun t ↦ -t * cylRadiusSq 4 lam mu (-t) ^ 2) volume 0
        (-zNeg) :=
      ((hg_cont.comp continuousOn_neg fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr
        fun t _ ↦ by
          dsimp only [g, Function.comp_apply]).intervalIntegrable_of_Icc (by linarith)
    have hpair : (∫ z in zNeg..0, g z) + ∫ z in (0 : ℝ)..(-zNeg), g z =
        ∫ t in (0 : ℝ)..(-zNeg),
          t * (cylRadiusSq 4 lam mu t ^ 2 - cylRadiusSq 4 lam mu (-t) ^ 2) := by
      rw [hneg_sym, ← intervalIntegral.integral_add hg_neg_int hg_int2a]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; ring
    have hsym_lt : ∀ t ∈ Ioc (0 : ℝ) (-zNeg),
        cylRadiusSq 4 lam mu (-t) < cylRadiusSq 4 lam mu t := fun t ht ↦ by
      have hpos_t := hpos_lin t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hpos_mt := hpos_lin (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [cylRadiusSq_four_eq, cylRadiusSq_four_eq]
      have h1 := Real.sqrt_lt_sqrt (one_div_pos.mpr hpos_mt).le
        (one_div_lt_one_div_of_lt hpos_t (by dsimp [mu]; linarith [ht.1]))
      linarith [show (-t) ^ 2 = t ^ 2 by ring]
    have hpair_pos : 0 < ∫ t in (0 : ℝ)..(-zNeg),
        t * (cylRadiusSq 4 lam mu t ^ 2 - cylRadiusSq 4 lam mu (-t) ^ 2) :=
      intervalIntegral.integral_pos (by linarith) (continuousOn_id.mul
        (((hcont.mono (Icc_subset_Icc hzNeg_neg.le hneg_lt_one.le)).pow 2).sub
          ((hcont.comp continuousOn_neg fun t ht ↦
            ⟨by linarith [ht.2], by linarith [ht.1]⟩).pow 2)))
        (fun t ht ↦ mul_nonneg ht.1.le (sub_nonneg.mpr (pow_le_pow_left₀
          (hnn (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
          (hsym_lt t ⟨ht.1, ht.2⟩).le 2)))
        ⟨-zNeg / 2, ⟨by linarith, by linarith⟩, mul_pos (by linarith) (sub_pos.mpr
          (pow_lt_pow_left₀ (hsym_lt (-zNeg / 2) ⟨by linarith, by linarith⟩)
            (hnn (-(-zNeg / 2)) ⟨by linarith, by linarith⟩) (by omega : 2 ≠ 0)))⟩
    have htail_pos : 0 < ∫ z in (-zNeg)..1, g z :=
      intervalIntegral.integral_pos hneg_lt_one
        (hg_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun z hz' ↦ mul_nonneg (by linarith [hz'.1]) (sq_nonneg _))
        ⟨(-zNeg + 1) / 2, ⟨by linarith, by linarith⟩,
          mul_pos (by linarith) (pow_pos (hIoo_pos ((-zNeg + 1) / 2)
            ⟨by linarith, by linarith⟩) 2)⟩
    rw [hM_int, ← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2,
      ← intervalIntegral.integral_add_adjacent_intervals hg_int2a hg_int2b]
    exact mul_pos (div_pos (pow_pos Real.pi_pos 2) two_pos) (by linarith)
  have hm_lt1 : M_true < 1 := by
    have hneg_le : ∫ z in zNeg..0, g z ≤ 0 := neg_nonneg.mp (by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hzNeg_neg.le fun z hz ↦
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hz.2 (sq_nonneg _)))
    have hpos_le : ∫ z in (0 : ℝ)..1, g z ≤ ∫ z in (0 : ℝ)..1, z / 4 := by
      refine intervalIntegral.integral_mono_on zero_le_one hg_int2
        ((continuous_id.div_const 4).intervalIntegrable 0 1) fun z hz' ↦ ?_
      have h54 : 0 < 5 - 4 * z := by linarith [hz'.2]
      have hpoly_nn : 0 ≤ (1 / 2 + z ^ 2) ^ 2 * (5 - 4 * z) - 1 := by
        rw [show (1 / 2 + z ^ 2) ^ 2 * (5 - 4 * z) - 1 =
          (z - 1 / 2) ^ 2 + 4 * z ^ 2 * (1 - z) + z ^ 4 * (5 - 4 * z) by ring]
        have h1z : 0 ≤ 1 - z := by linarith [hz'.2]
        positivity
      have hsqrt_le : Real.sqrt (1 / (5 - 4 * z)) ≤ 1 / 2 + z ^ 2 :=
        (Real.sqrt_le_sqrt ((div_le_iff₀ h54).mpr (by linarith))).trans_eq
          (Real.sqrt_sq (by positivity))
      have hR_le : cylRadiusSq 4 lam mu z ≤ 1 / 2 := by
        rw [cylRadiusSq_four_eq]; dsimp only [lam, mu]
        rw [show (5 : ℝ) + -4 * z = 5 - 4 * z by ring]; linarith
      have hsq : cylRadiusSq 4 lam mu z ^ 2 ≤ 1 / 4 := by
        nlinarith [hnn z ⟨hzNeg_neg.le.trans hz'.1, hz'.2⟩]
      dsimp only [g]; nlinarith [hz'.1]
    have hhalf : (∫ z in (0 : ℝ)..1, z / 4) = 1 / 8 := by
      rw [intervalIntegral.integral_div, integral_id]; norm_num
    rw [hM_int, ← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2]
    nlinarith [div_pos (pow_pos Real.pi_pos 2) two_pos, Real.pi_pos, Real.pi_lt_four]
  have hpap_gt10 : 10 < M_paper := by
    have hp1 : antiderivPaper 1 = -263 / 42 := by dsimp only [antiderivPaper, lam, mu]; norm_num
    have h54_ge : 37 / 5 ≤ 5 + (-4) * zNeg := by rw [hzNeg_eq]; linarith
    have hexp2 : Real.exp 2 < 37 / 5 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
    have hlog2 : 2 < Real.log (5 + (-4) * zNeg) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp2.trans_le h54_ge)
    have hsqrt_gt : 27 / 10 < Real.sqrt (5 + (-4) * zNeg) := Real.lt_sqrt_of_sq_lt (by linarith)
    let Q : ℝ → ℝ := fun z ↦ 120 * mu ^ 3 * z ^ 3 - 144 * lam * mu ^ 2 * z ^ 2 +
      192 * lam ^ 2 * mu * z - 384 * lam ^ 3
    have hQ_lt : Q zNeg < -38625 := by
      have hid : -Q zNeg - 38625 = (zNeg + 5 / 8) * (7680 * zNeg ^ 2 + 6720 * zNeg + 15000) := by
        dsimp only [Q, lam, mu]; ring
      have hquad : 0 < 7680 * zNeg ^ 2 + 6720 * zNeg + 15000 := by
        rw [show 7680 * zNeg ^ 2 + 6720 * zNeg + 15000 =
          7680 * (zNeg + 7 / 16) ^ 2 + 13530 by ring]; positivity
      have hz_gt : 0 < zNeg + 5 / 8 := by rw [hzNeg_eq]; linarith
      nlinarith
    have hz6 : zNeg ^ 6 / 6 < (5 / 8) ^ 6 / 6 := by
      have hsq : zNeg ^ 2 < (5 / 8) ^ 2 := sq_lt_sq' (by rw [hzNeg_eq]; linarith) (by linarith)
      linarith [pow_lt_pow_left₀ hsq (sq_nonneg _) (by omega : 3 ≠ 0)]
    have hpz_lt : antiderivPaper zNeg < -5 / 8 + (5 / 8) ^ 6 / 6 - 27 / 10 * 38625 / 13440 := by
      have hterm : 27 / 10 * 38625 / 13440 <
          Real.sqrt (lam + mu * zNeg) * Q zNeg / (210 * mu ^ 3) := by
        rw [show (210 : ℝ) * mu ^ 3 = -13440 by dsimp only [mu]; norm_num]
        have h1 : 27 / 10 * 38625 < Real.sqrt (5 + (-4) * zNeg) * (-Q zNeg) := by nlinarith
        dsimp only [lam, mu]; linarith
      dsimp only [antiderivPaper]; dsimp only [lam, mu] at hlog2 hsqrt_gt ⊢
      change -5 * Real.log (5 + (-4) * zNeg) / (-4) ^ 2 + zNeg ^ 6 / 6 -
        Real.sqrt (5 + (-4) * zNeg) * Q zNeg / (210 * (-4) ^ 3) < _
      linarith
    have hdiff_gt : (211 / 100 : ℝ) < antiderivPaper 1 - antiderivPaper zNeg := by
      rw [hp1]; linarith [hpz_lt, show -263 / 42 - (-5 / 8 + (5 / 8) ^ 6 / 6 -
        27 / 10 * 38625 / 13440) > (211 / 100 : ℝ) by norm_num]
    dsimp only [M_paper]; nlinarith [Real.pi_gt_d2]
  exact ⟨hmu, hzPlus, hm_pos, hm_lt1, hpap_gt10, by linarith⟩

/-- Counterexample to the spurious leading minus sign on $z_-$ in Section 7.5 (line 776) at
$\lambda = 5, \mu = -4$: the printed root $z_{\mathrm{paper}} = -w_-$ satisfies
$z_{\mathrm{paper}} > 3 / 5 > 0$, fails the cubic and quintic equations, and satisfies
$R^2(z_{\mathrm{paper}}) > 0$ (not $0$), whereas `criticalZNegFour 5 = cardanoRootFive < 0`
is the unique negative root. -/
theorem erratum_sec75_zNeg_sign_counterexample :
    let z_paper : ℝ := -cardanoRootFive
    criticalMu 4 5 = -4 ∧ criticalZPlus 4 5 = 1 ∧ criticalZNegFour 5 = cardanoRootFive ∧
      3 / 5 < z_paper ∧
      4 * z_paper ^ 3 + 3 * z_paper ^ 2 + 2 * z_paper + 1 ≠ 0 ∧
      5 * z_paper ^ 4 - 4 * z_paper ^ 5 ≠ 1 ∧
      0 < cylRadiusSq 4 5 (-4) z_paper ∧
      cylRadiusSq 4 5 (-4) z_paper ≠ 0 ∧
      cardanoRootFive < 0 ∧ cylRadiusSq 4 5 (-4) (criticalZNegFour 5) = 0 := by
  intro z_paper
  have hmu : criticalMu 4 5 = -4 := by rw [criticalMu_four_eq (by norm_num)]; norm_num
  have hzP : criticalZPlus 4 5 = 1 := by rw [criticalZPlus_four_eq]; norm_num
  have hzN : criticalZNegFour 5 = cardanoRootFive := by rw [criticalZNegFour_def, hzP, one_mul]
  have hb := cardanoRootFive_bounds
  have hz_pos : 3 / 5 < z_paper := by dsimp only [z_paper]; linarith
  have hcub : 0 < 4 * z_paper ^ 3 + 3 * z_paper ^ 2 + 2 * z_paper + 1 := by positivity
  have hquin : 5 * z_paper ^ 4 - 4 * z_paper ^ 5 ≠ 1 := by
    have hfac := rescaled_critical_poly_factor 4 z_paper
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hfac
    push_cast at hfac
    have hnz : (z_paper - 1) ^ 2 *
        (0 + (0 + 1) * z_paper ^ 0 + (1 + 1) * z_paper ^ 1 +
          (2 + 1) * z_paper ^ 2 + (3 + 1) * z_paper ^ 3) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero 2 (by dsimp only [z_paper]; linarith)) ?_
      rw [show 0 + (0 + 1) * z_paper ^ 0 + (1 + 1) * z_paper ^ 1 +
          (2 + 1) * z_paper ^ 2 + (3 + 1) * z_paper ^ 3 =
          4 * z_paper ^ 3 + 3 * z_paper ^ 2 + 2 * z_paper + 1 by ring]
      exact hcub.ne'
    intro heq
    have h1 : 1 - (4 + 1 : ℝ) * z_paper ^ 4 + 4 * z_paper ^ (4 + 1) = 0 := by
      rw [show (4 + 1 : ℕ) = 5 from rfl]; linarith
    rw [hfac] at h1; exact hnz h1
  obtain ⟨_, _, hroot, _, _, _, hIoo⟩ := criticalZNegFour_spec (lam := 5) (by norm_num)
  rw [hmu] at hroot
  rw [hmu, hzP, hzN] at hIoo
  have hrad_pos : 0 < cylRadiusSq 4 5 (-4) z_paper :=
    hIoo z_paper ⟨by linarith, by dsimp only [z_paper]; linarith⟩
  exact ⟨hmu, hzP, hzN, hz_pos, hcub.ne', hquin, hrad_pos, hrad_pos.ne', by linarith, hroot⟩

private lemma roundSphereVolume_four_eq :
    TauCeti.roundSphereVolume 4 = 8 * Real.pi ^ 2 / 3 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    show (((4 : ℕ) : ℝ) + 1) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
    Real.rpow_two, show (2 + 1 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hpi : (0 : ℝ) < Real.pi ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  field_simp; ring

/-- Critical $n = 5, m = 1$ ($e = 1$) evaluation of volume, axial moment, and average chord
thickness $T(1, 5)$ via `stationary_virial_identity_of_polar`. -/
theorem critical_five_volume_moment_and_virial {lam : ℝ} (hlam : 0 < lam) :
    let mu := criticalMu 4 lam
    let zNeg := criticalZNegFour lam
    let zPlus := criticalZPlus 4 lam
    let Ω := cylindricalRegion 4 zNeg zPlus (cylRadiusSq 4 lam mu)
    volume.real Ω = (Real.pi ^ 2 / 2) *
        (antiderivCylVolFour lam mu zPlus - antiderivCylVolFour lam mu zNeg) ∧
      axialMoment (EuclideanSpace.single (Fin.last 4) 1) Ω = (Real.pi ^ 2 / 2) *
        (antiderivCylMomentFour lam mu zPlus - antiderivCylMomentFour lam mu zNeg) ∧
      (4 * Real.pi ^ 2 / 3) * avgCrossSection 1 5 (by decide) Ω -
        5 * lam * volume.real Ω -
        6 * mu * axialMoment (EuclideanSpace.single (Fin.last 4) 1) Ω = 0 := by
  intro mu zNeg zPlus Ω
  obtain ⟨hzNeg_neg, hzNeg_lt, hroot, _, hpos_lin, hnn, _⟩ := criticalZNegFour_spec hlam
  have hmu_ne : mu ≠ 0 := (criticalMu_neg (k := 4) (by decide) hlam).ne
  have hmu_neg : mu < 0 := criticalMu_neg (k := 4) (by decide) hlam
  refine ⟨volume_real_cylindricalRegion_four hmu_ne hzNeg_lt.le hpos_lin hnn,
    axialMoment_cylindricalRegion_four hmu_ne hzNeg_lt.le hpos_lin hnn, ?_⟩
  set r₀ := -zNeg
  have hzP_pos : 0 < zPlus := criticalZPlus_pos 4 hlam
  have hzP4 := criticalZPlus_pow (k := 4) (by decide) hlam
  have hprod := criticalMu_mul_criticalZPlus (k := 4) (by decide) hlam
  norm_num at hzP4 hprod
  have hr₀_pos : 0 < r₀ := neg_pos.mpr hzNeg_neg
  have hr₀_lt : r₀ < zPlus := by
    have hb := cardanoRootFive_bounds
    dsimp only [r₀, zNeg]; rw [criticalZNegFour_def]; nlinarith
  let g : ℝ → ℝ := fun r ↦ (1 - lam * r ^ 4) / (mu * r ^ 5)
  have hg_cont : ContinuousOn g (Ioc 0 zPlus) := fun r hr ↦
    ContinuousAt.continuousWithinAt <| (continuousAt_const.sub (continuousAt_const.mul
      (continuousAt_id.pow 4))).div (continuousAt_const.mul (continuousAt_id.pow 5))
      (mul_ne_zero hmu_ne (pow_ne_zero 5 hr.1.ne'))
  have hg_mono : StrictMonoOn g (Ioc 0 zPlus) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 zPlus) hg_cont fun r hr ↦ ?_
    rw [interior_Ioc] at hr
    have hd : HasDerivAt g ((lam * r ^ 4 - 5) / (mu * r ^ 6)) r := by
      have hnum : HasDerivAt (fun t ↦ 1 - lam * t ^ 4) (-(4 * lam * r ^ 3)) r :=
        ((hasDerivAt_pow 4 r).const_mul lam).const_sub 1 |>.congr_deriv (by ring)
      have hden : HasDerivAt (fun t ↦ mu * t ^ 5) (5 * mu * r ^ 4) r :=
        ((hasDerivAt_pow 5 r).const_mul mu).congr_deriv (by ring)
      refine (hnum.div hden (mul_ne_zero hmu_ne (pow_ne_zero 5 hr.1.ne'))).congr_deriv ?_
      field_simp [hmu_ne, hr.1.ne']; ring
    rw [hd.deriv]
    have hr4 : r ^ 4 < 5 / lam := hzP4 ▸ pow_lt_pow_left₀ hr.2 hr.1.le (by decide)
    have hnum_neg : lam * r ^ 4 - 5 < 0 := by
      linarith [(lt_div_iff₀' hlam).mp hr4]
    exact div_pos_of_neg_of_neg hnum_neg (mul_neg_of_neg_of_pos hmu_neg (pow_pos hr.1 6))
  have hIcc_sub : Icc r₀ zPlus ⊆ Ioc 0 zPlus := fun _ hr ↦ ⟨hr₀_pos.trans_le hr.1, hr.2⟩
  have hg_mono_Icc : StrictMonoOn g (Icc r₀ zPlus) := hg_mono.mono hIcc_sub
  have hzN4 : (lam + mu * zNeg) * zNeg ^ 4 = 1 := by
    have hr_eq : Real.sqrt (1 / (lam + mu * zNeg)) = zNeg ^ 2 := by
      rw [cylRadiusSq_four_eq] at hroot; linarith
    have h1 := congrArg (· ^ 2) hr_eq
    have hlin := hpos_lin zNeg ⟨le_rfl, hzNeg_lt.le⟩
    rw [Real.sq_sqrt (one_div_pos.mpr hlin).le] at h1
    calc (lam + mu * zNeg) * zNeg ^ 4
        = (zNeg ^ 2) ^ 2 * (lam + criticalMu 4 lam * zNeg) := by dsimp only [mu]; ring
      _ = 1 := ((div_eq_iff hlin.ne').mp h1).symm
  have hgr₀ : g r₀ = -1 := by
    dsimp only [g, r₀]
    rw [show (-zNeg) ^ 4 = zNeg ^ 4 by ring, show (-zNeg) ^ 5 = -(zNeg ^ 5) by ring,
      show 1 - lam * zNeg ^ 4 = mu * zNeg ^ 5 by rw [pow_succ]; linarith]
    field_simp [hmu_ne, hzNeg_neg.ne]
    rw [div_self hzNeg_neg.ne]
  have hgzP : g zPlus = 1 := by
    dsimp only [g]
    have hlam_z4 : lam * zPlus ^ 4 = 5 := by rw [hzP4]; field_simp [hlam.ne']
    have hmu_z5 : mu * zPlus ^ 5 = -4 := by
      rw [pow_succ', ← mul_assoc, hprod, hzP4]; field_simp [hlam.ne']
    rw [hlam_z4, hmu_z5]; norm_num
  have himg : g '' Icc r₀ zPlus = Icc (-1) 1 := by
    rw [ContinuousOn.image_Icc_of_monotoneOn hr₀_lt.le (hg_cont.mono hIcc_sub)
      hg_mono_Icc.monotoneOn, hgr₀, hgzP]
  have : CompactSpace (Icc r₀ zPlus) := isCompact_iff_compactSpace.mp isCompact_Icc
  let toIcc : Icc r₀ zPlus → Icc (-1 : ℝ) 1 := fun y ↦ ⟨g y.1, himg ▸ mem_image_of_mem g y.2⟩
  have hto_cont : Continuous toIcc := (hg_cont.mono hIcc_sub).domRestrict.subtype_mk _
  have hbij : Function.Bijective toIcc :=
    ⟨fun x y h ↦ Subtype.ext (hg_mono_Icc.injOn x.2 y.2 (congrArg Subtype.val h)),
      fun ⟨c, hc⟩ ↦ let ⟨r, hr, hgr⟩ := himg ▸ hc; ⟨⟨r, hr⟩, Subtype.ext hgr⟩⟩
  let H := hto_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toIcc hbij)
  let e₄ : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single (Fin.last 4) 1
  let f : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → ℝ := fun u ↦
    (H.symm ⟨u.1 (Fin.last 4), abs_le.mp (abs_coord_le_one_of_mem_sphere u (Fin.last 4))⟩).1
  have hf_cont : Continuous f := continuous_subtype_val.comp (H.symm.continuous.comp
    (((EuclideanSpace.proj (Fin.last 4)).continuous.comp continuous_subtype_val).subtype_mk _))
  have hf_mem : ∀ u, f u ∈ Icc r₀ zPlus := fun u ↦ (H.symm _).2
  have hf_pos : ∀ u, 0 < f u := fun u ↦ hr₀_pos.trans_le (hf_mem u).1
  have hg_f : ∀ u, g (f u) = u.1 (Fin.last 4) := fun u ↦
    congrArg Subtype.val (H.apply_symm_apply
      ⟨u.1 (Fin.last 4), abs_le.mp (abs_coord_le_one_of_mem_sphere u (Fin.last 4))⟩)
  have hf_pol : ∀ u, 1 - lam * f u ^ (5 - 1) -
      mu * f u ^ (5 - 1 + 1) * ⟪e₄, (u : EuclideanSpace ℝ (Fin 5))⟫ = 0 := fun u ↦ by
    have hinner : ⟪e₄, (u : EuclideanSpace ℝ (Fin 5))⟫ = u.1 (Fin.last 4) := by
      dsimp only [e₄]; rw [EuclideanSpace.inner_single_left]; simp
    have hfu_ne : mu * f u ^ 5 ≠ 0 := mul_ne_zero hmu_ne (pow_ne_zero 5 (hf_pos u).ne')
    have hdiv := hg_f u
    dsimp only [g] at hdiv
    have heq := (div_eq_iff hfu_ne).mp hdiv
    rw [hinner, show (5 - 1 : ℕ) = 4 from rfl, show (4 + 1 : ℕ) = 5 from rfl]; linarith
  have hstar_eq : Convex.starSetOfSphereFun f = Ω := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      have hz0_in : (0 : ℝ) ∈ Icc zNeg zPlus := ⟨hzNeg_neg.le, hzP_pos.le⟩
      simp only [Convex.zero_mem_starSetOfSphereFun (fun u ↦ (hf_pos u).le), true_iff, Ω,
        mem_cylindricalRegion_iff, axialCoord_apply, transverseRadiusSq_apply, PiLp.zero_apply,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      exact ⟨hzNeg_neg.le, hzP_pos.le, hnn 0 hz0_in⟩
    · set r := ‖x‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hx0
      set u := radialDir x hx0
      set c := u.1 (Fin.last 4)
      have hc_mem := abs_le.mp (abs_coord_le_one_of_mem_sphere u (Fin.last 4))
      have hz_eq : axialCoord x = r * c := by
        rw [axialCoord_apply]
        have hx_eq : x = r • u.1 := by
          rw [coe_radialDir, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        conv_lhs => rw [hx_eq, PiLp.smul_apply, smul_eq_mul]
      have htr_add := transverseRadiusSq_add_axialCoord_sq x
      rw [mem_starSetOfSphereFun_of_ne_zero hx0, mem_cylindricalRegion_iff]
      refine ⟨fun hle ↦ ?_, fun ⟨hz1, hz2, htr⟩ ↦ ?_⟩
      · have hr_zP : r ≤ zPlus := hle.trans (hf_mem u).2
        have hz_le_zP : axialCoord x ≤ zPlus := by
          rw [hz_eq]; nlinarith [hc_mem.1, hc_mem.2]
        have hlin_pos : 0 < lam + mu * axialCoord x := by
          have hpole := pos_lam_add_criticalMu_mul_criticalZPlus (k := 4) (by decide) hlam
          nlinarith [hz_le_zP, hmu_neg]
        have hgr_le : g r ≤ g (f u) :=
          hg_mono.monotoneOn ⟨hr_pos, hr_zP⟩ ⟨hf_pos u, (hf_mem u).2⟩ hle
        rw [hg_f u] at hgr_le
        have hmu_r5_neg : mu * r ^ 5 < 0 := mul_neg_of_neg_of_pos hmu_neg (pow_pos hr_pos 5)
        have hpoly_r : 0 ≤ 1 - lam * r ^ 4 - mu * c * r ^ 5 := by
          have h1 := mul_le_mul_of_nonpos_left hgr_le hmu_r5_neg.le
          dsimp only [g] at h1
          rw [mul_div_cancel₀ _ hmu_r5_neg.ne] at h1
          linarith
        have hr4 : r ^ 4 ≤ 1 / (lam + mu * axialCoord x) := by
          rw [le_div_iff₀ hlin_pos, hz_eq]; linarith
        have hr2 : r ^ 2 ≤ Real.sqrt (1 / (lam + mu * axialCoord x)) :=
          (Real.sqrt_sq (sq_nonneg r)).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
        have htr_le : transverseRadiusSq x ≤ cylRadiusSq 4 lam mu (axialCoord x) := by
          rw [cylRadiusSq_four_eq]; linarith
        have hz_ge_zNeg : zNeg ≤ axialCoord x := by
          by_contra hlt
          have hlt' : axialCoord x < zNeg := not_le.mp hlt
          have htr_nn : 0 ≤ transverseRadiusSq x := by
            rw [transverseRadiusSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hrad_nn : 0 ≤ cylRadiusSq 4 lam mu (axialCoord x) := htr_nn.trans htr_le
          have hlin_zN := hpos_lin zNeg ⟨le_rfl, hzNeg_lt.le⟩
          have hlin_lt : lam + mu * zNeg < lam + mu * axialCoord x := by nlinarith
          have hz4_lt : zNeg ^ 4 < axialCoord x ^ 4 := by
            calc zNeg ^ 4 = (-zNeg) ^ 4 := by ring
              _ < (-axialCoord x) ^ 4 := pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
              _ = axialCoord x ^ 4 := by ring
          have hprod_gt : 1 < (lam + mu * axialCoord x) * axialCoord x ^ 4 := by
            calc 1 = (lam + mu * zNeg) * zNeg ^ 4 := hzN4.symm
              _ < (lam + mu * axialCoord x) * zNeg ^ 4 :=
                mul_lt_mul_of_pos_right hlin_lt ((show Even 4 from ⟨2, rfl⟩).pow_pos hzNeg_neg.ne)
              _ ≤ (lam + mu * axialCoord x) * axialCoord x ^ 4 :=
                mul_le_mul_of_nonneg_left hz4_lt.le hlin_pos.le
          have hinv_lt : 1 / (lam + mu * axialCoord x) < (axialCoord x ^ 2) ^ 2 := by
            rw [div_lt_iff₀ hlin_pos]; linarith
          have hsqrt_lt : Real.sqrt (1 / (lam + mu * axialCoord x)) < axialCoord x ^ 2 :=
            (Real.sqrt_lt_sqrt (one_div_pos.mpr hlin_pos).le hinv_lt).trans_eq
              (Real.sqrt_sq (sq_nonneg _))
          rw [cylRadiusSq_four_eq] at hrad_nn; linarith
        exact ⟨hz_ge_zNeg, hz_le_zP, htr_le⟩
      · have hlin_pos := hpos_lin (axialCoord x) ⟨hz1, hz2⟩
        have hr2 : r ^ 2 ≤ Real.sqrt (1 / (lam + mu * axialCoord x)) := by
          rw [cylRadiusSq_four_eq] at htr; linarith
        have hr4 : r ^ 4 * (lam + mu * axialCoord x) ≤ 1 := by
          have h1 := pow_le_pow_left₀ (sq_nonneg r) hr2 2
          rw [Real.sq_sqrt (one_div_pos.mpr hlin_pos).le] at h1
          exact (le_div_iff₀ hlin_pos).mp (by linarith)
        have hpoly_r : 0 ≤ 1 - lam * r ^ 4 - mu * c * r ^ 5 := by rw [hz_eq] at hr4; linarith
        have hr_le_zP : r ≤ zPlus := by
          by_contra hgt
          have hlt := not_le.mp hgt
          have hrc_zP : r * c ≤ zPlus := hz_eq ▸ hz2
          have hmu_r4 : 0 < -mu * r ^ 4 := mul_pos (neg_pos.mpr hmu_neg) (pow_pos hr_pos 4)
          have hbound : -mu * c * r ^ 5 ≤ -mu * zPlus * r ^ 4 := by
            have := mul_le_mul_of_nonneg_left hrc_zP hmu_r4.le; linarith
          have hr4_gt : 5 / lam < r ^ 4 := hzP4 ▸ pow_lt_pow_left₀ hlt hzP_pos.le (by decide)
          have h5 : 1 < (lam / 5) * r ^ 4 := by
            have := (div_lt_iff₀ hlam).mp hr4_gt; linarith
          have hlin5 : lam + mu * zPlus = lam / 5 := by linarith
          nlinarith
        by_contra hgt
        have hlt_r : f u < r := not_le.mp hgt
        have hgr_gt := hg_mono ⟨hf_pos u, (hf_mem u).2⟩ ⟨hr_pos, hr_le_zP⟩ hlt_r
        rw [hg_f u] at hgr_gt
        have hmu_r5_neg : mu * r ^ 5 < 0 := mul_neg_of_neg_of_pos hmu_neg (pow_pos hr_pos 5)
        have h1 := mul_lt_mul_of_neg_left hgr_gt hmu_r5_neg
        dsimp only [g] at h1
        rw [mul_div_cancel₀ _ hmu_r5_neg.ne] at h1
        linarith
  have hvir := stationary_virial_identity_of_polar (m := 1) (n := 5) (by decide) (by decide)
    (lam := lam) (mu := mu) (e₀ := e₄) (f := f) hf_cont (fun u ↦ (hf_pos u).le) hf_pol
  have havg := avgCrossSection_starSetOfSphereFun_eq_starThickness (m := 1) (n := 5)
    (by decide) (by decide) hf_cont (fun u ↦ (hf_pos u).le)
  rw [hstar_eq] at hvir havg
  rw [← havg, show (5 - 1 : ℕ) = 4 from rfl, roundSphereVolume_four_eq,
    EuclideanSpace.unitBallVolume_one,
    show 8 * Real.pi ^ 2 / 3 / 2 = 4 * Real.pi ^ 2 / 3 by ring] at hvir
  push_cast at hvir
  dsimp only [e₄] at hvir
  linear_combination hvir

end Papers.arxiv_2211_09704

end

end
