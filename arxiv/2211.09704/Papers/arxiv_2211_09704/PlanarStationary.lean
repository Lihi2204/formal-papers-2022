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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar Stationary Shapes ($n = 2, m = 1$): Polar Profile, Thickness, and Area

Formalization of Section 7.2 (Eqs. 7.7--7.11) of `arXiv:2211.09704v1` (*Regions exhibiting
stationary values of average cross section* by Kyeong Min Kim) on canonical
`EuclideanSpace ℝ (Fin 2)`, `Convex.starSetOfSphereFun`, `avgCrossSection`, and
`MeasureTheory.volume` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
quadratic polar branch `planarRadialProfile`, eccentricity relation `eccentricityMu_one_eq_planar`,
and exact critical ($e = 1$) evaluations of $T(1, 2)$ and planar area $A$. (Moment repair,
inverse-parabola Cartesian equivalence, and cusp angle $2\arctan\sqrt{2}$ are in
`PlanarCusp.lean`.)

## Main declarations

* `Papers.«arxiv-2211.09704».planarRadialProfile`,
  `Papers.«arxiv-2211.09704».eccentricityMu_one_eq_planar`,
  `Papers.«arxiv-2211.09704».polarStationaryEq_one_iff_eq_planarRadialProfile`,
  `Papers.«arxiv-2211.09704».criticalPlanarProfile`,
  `Papers.«arxiv-2211.09704».avgCrossSection_criticalPlanarProfile`,
  `Papers.«arxiv-2211.09704».volume_real_criticalPlanarProfile`.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Section 7.2, Eqs. (7.7)--(7.11)
  (`arXiv:2211.09704v1`).

## Formalization notes

No discrepancies in Eqs. (7.7)--(7.11); see `PlanarCusp.lean` and
`Papers/arxiv-2211.09704/README.md`
(`## Formalization Notes`) for the Eq. (7.12) axial-moment prefactor discrepancy.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Section 7.2: $n = 2, m = 1$ polar branch, critical thickness, and area (Eqs. 7.7--7.11) -/

/-- Radial profile $r(\theta) = \frac{2}{\lambda (1 + \sqrt{1 - e\cos\theta})}$ for $n = 2, m = 1$
(Eqs. 7.8--7.9). -/
def planarRadialProfile (lam e θ : ℝ) : ℝ :=
  (2 / lam) / (1 + Real.sqrt (1 - e * Real.cos θ))

theorem planarRadialProfile_def (lam e θ : ℝ) :
    planarRadialProfile lam e θ = (2 / lam) / (1 + Real.sqrt (1 - e * Real.cos θ)) := by rfl

@[simp]
theorem planarRadialProfile_apply (lam e θ : ℝ) :
    planarRadialProfile lam e θ = (2 / lam) / (1 + Real.sqrt (1 - e * Real.cos θ)) := by rfl

/-- Exact value `eccentricityMu 1 lam e = -(lam ^ 2 / 4) * e` for codimension $k = 1$ (Eq. 7.9).
-/
theorem eccentricityMu_one_eq_planar (lam e : ℝ) :
    eccentricityMu 1 lam e = -(lam ^ 2 / 4) * e := by
  rw [eccentricityMu_apply, criticalMu_def]
  push_cast
  rw [show ((1 : ℝ) + 1) / (1 : ℝ) = 2 by norm_num, Real.rpow_two, Real.rpow_two]
  norm_num

/-- Positive-branch characterization of `polarStationaryEq 1 lam mu r θ` (Eq. 7.8): for
$\lambda > 0, r > 0$, $\mu = \mathrm{eccentricityMu}\, 1\, \lambda\, e$ with $1 - e\cos\theta \ge 0$
and $r \le 2 / \lambda$, `polarStationaryEq 1 lam mu r θ ↔ r = planarRadialProfile lam e θ`, and
when $\mu \cos\theta \ne 0$, `planarRadialProfile` agrees with the quadratic-formula branch
$(-\lambda + \sqrt{\lambda^2 + 4\mu\cos\theta}) / (2\mu\cos\theta)$. -/
theorem polarStationaryEq_one_iff_eq_planarRadialProfile {lam : ℝ} (hlam : 0 < lam)
    {e r θ : ℝ} (h1 : 0 ≤ 1 - e * Real.cos θ) (hr0 : 0 < r) (hr : r ≤ 2 / lam) :
    (polarStationaryEq 1 lam (eccentricityMu 1 lam e) r θ ↔ r = planarRadialProfile lam e θ) ∧
      (eccentricityMu 1 lam e * Real.cos θ ≠ 0 →
        planarRadialProfile lam e θ =
          (-lam + Real.sqrt (lam ^ 2 + 4 * eccentricityMu 1 lam e * Real.cos θ)) /
            (2 * eccentricityMu 1 lam e * Real.cos θ)) := by
  set mu := eccentricityMu 1 lam e
  have hmu_eq : mu = -(lam ^ 2 / 4) * e := eccentricityMu_one_eq_planar lam e
  set s := Real.sqrt (1 - e * Real.cos θ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - e * Real.cos θ := Real.sq_sqrt h1
  have h1s_pos : 0 < 1 + s := by linarith
  constructor
  · rw [polarStationaryEq_iff, hmu_eq, pow_one, planarRadialProfile_apply]
    have hfac : 1 - lam * r - -(lam ^ 2 / 4) * e * r ^ 2 * Real.cos θ =
        (1 - (lam / 2) * (1 + s) * r) * (1 - (lam / 2) * (1 - s) * r) := by
      calc 1 - lam * r - -(lam ^ 2 / 4) * e * r ^ 2 * Real.cos θ
          = 1 - lam * r + (lam / 2) ^ 2 * r ^ 2 * (1 - s ^ 2) := by rw [hs_sq]; ring
        _ = (1 - (lam / 2) * (1 + s) * r) * (1 - (lam / 2) * (1 - s) * r) := by ring
    rw [hfac, mul_eq_zero]
    constructor
    · rintro (h | h)
      · field_simp [hlam.ne', h1s_pos.ne']; linarith
      · have hne : 1 - s ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_mul] at h; norm_num at h
        have hr2 : r = (2 / lam) / (1 - s) := by field_simp [hlam.ne', hne]; linarith
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · exact absurd (hr2 ▸ div_neg_of_pos_of_neg (by positivity) hneg) (not_lt_of_ge hr0.le)
        · have hgt : 2 / lam ≤ (2 / lam) / (1 - s) := le_div_self (by positivity) hpos (by linarith)
          have hq : (2 / lam) / (1 - s) = 2 / lam := hr2.symm.trans (le_antisymm hr (hr2 ▸ hgt))
          have hs0 : s = 0 := by nlinarith [(div_eq_iff hpos.ne').mp hq, div_pos two_pos hlam]
          rw [hr2, hs0]; change 2 / lam / (1 - 0) = 2 / lam / (1 + s); rw [hs0]; ring
    · intro h; left; rw [h]; field_simp [hlam.ne', h1s_pos.ne']; ring
  · intro hne
    have hrad : lam ^ 2 + 4 * mu * Real.cos θ = (lam * s) ^ 2 := by
      rw [hmu_eq]; linear_combination -lam ^ 2 * hs_sq
    rw [planarRadialProfile_apply, hrad, Real.sqrt_sq (mul_nonneg hlam.le hs_nn)]
    have hecos_ne : e * Real.cos θ ≠ 0 := by
      intro h0; apply hne; rw [hmu_eq]
      calc -(lam ^ 2 / 4) * e * Real.cos θ = -(lam ^ 2 / 4) * (e * Real.cos θ) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have h1ms : 1 - s ≠ 0 := by
      intro h0; apply hecos_ne
      have hs1 : s = 1 := by linarith
      nlinarith [hs_sq, hs1]
    have hmul : (1 + s) * (1 - s) = e * Real.cos θ := by
      have : (1 + s) * (1 - s) = 1 - s ^ 2 := by ring
      rw [this, hs_sq]; ring
    have hden_ne : 2 * mu * Real.cos θ ≠ 0 := by
      rw [mul_assoc]; exact mul_ne_zero (by norm_num) hne
    rw [eq_div_iff hden_ne]
    calc (2 / lam / (1 + s)) * (2 * mu * Real.cos θ)
        = (2 / lam / (1 + s)) * (2 * (-(lam ^ 2 / 4) * e) * Real.cos θ) := by rw [hmu_eq]
      _ = -(lam * (e * Real.cos θ)) / (1 + s) := by field_simp [hlam.ne', h1s_pos.ne']; ring
      _ = -(lam * ((1 + s) * (1 - s))) / (1 + s) := by rw [hmul]
      _ = -lam + lam * s := by field_simp [h1s_pos.ne']; ring

/-- Critical ($e = 1$) planar radial profile on $S^1 \subset \mathbb{R}^2$, parameterized in
the orientation of Eqs. (7.10)--(7.13) ($\mu = +\lambda^2 / 4$, cusp at $\theta = \pi$,
$x = -2/\lambda$), or with reversed axis sign $\sigma \in \{-1, 1\}$ ($r(u) = \frac{2}{\lambda
(1 + \sqrt{1 + \sigma u_1})}$). -/
def criticalPlanarProfile (lam σ : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  (2 / lam) / (1 + Real.sqrt (1 + σ * u.1 0))

theorem criticalPlanarProfile_def (lam σ : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    criticalPlanarProfile lam σ u = (2 / lam) / (1 + Real.sqrt (1 + σ * u.1 0)) := by rfl

@[simp]
theorem criticalPlanarProfile_apply (lam σ : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    criticalPlanarProfile lam σ u = (2 / lam) / (1 + Real.sqrt (1 + σ * u.1 0)) := by rfl

/-- Strict positivity of `criticalPlanarProfile lam σ u` for $\lambda > 0$. -/
theorem criticalPlanarProfile_pos {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : 0 < criticalPlanarProfile lam σ u := by
  rw [criticalPlanarProfile_apply]
  exact div_pos (by positivity) (by linarith [Real.sqrt_nonneg (1 + σ * u.1 0)])

/-- Continuity of `criticalPlanarProfile lam σ` on $S^1 \subset \mathbb{R}^2$. -/
theorem continuous_criticalPlanarProfile (lam σ : ℝ) :
    Continuous (criticalPlanarProfile lam σ) := by
  have heq : criticalPlanarProfile lam σ =
      fun u ↦ (2 / lam) / (1 + Real.sqrt (1 + σ * u.1 0)) :=
    funext (criticalPlanarProfile_apply lam σ)
  rw [heq]
  refine continuous_const.div (continuous_const.add (Real.continuous_sqrt.comp
    (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp
      continuous_subtype_val))))) fun u ↦ ?_
  linarith [Real.sqrt_nonneg (1 + σ * u.1 0)]

/-- Continuity of $\theta \mapsto (1 + \sqrt{1 + \cos\theta})^{-1}$ on $\mathbb{R}$. -/
theorem continuous_inv_one_add_sqrt_one_add_cos :
    Continuous (fun θ : ℝ ↦ 1 / (1 + Real.sqrt (1 + Real.cos θ))) :=
  continuous_const.div (continuous_const.add (Real.continuous_sqrt.comp
    (continuous_const.add Real.continuous_cos))) fun θ ↦ by
      linarith [Real.sqrt_nonneg (1 + Real.cos θ)]

private lemma sqrt_one_add_cos_eq_on_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    Real.sqrt (1 + Real.cos θ) = Real.sqrt 2 * Real.cos (θ / 2) := by
  have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hid : 1 + Real.cos θ = (Real.sqrt 2 * Real.cos (θ / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith
  rw [hid, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hcos_nn)]

private lemma integral_inv_one_add_sqrt_two_cos :
    ∫ x in (0 : ℝ)..(Real.pi / 2), 1 / (1 + Real.sqrt 2 * Real.cos x) =
      Real.log (1 + Real.sqrt 2) := by
  let k : ℝ := Real.sqrt 2 - 1
  have hk_pos : 0 < k := by
    have : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hk_sq : k ^ 2 = 3 - 2 * Real.sqrt 2 := by
    dsimp only [k]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let N : ℝ → ℝ := fun x ↦ Real.cos (x / 2) + k * Real.sin (x / 2)
  let D : ℝ → ℝ := fun x ↦ Real.cos (x / 2) - k * Real.sin (x / 2)
  have hD_pos : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < D x := fun x hx ↦ by
    have hcos : Real.sqrt 2 / 2 ≤ Real.cos (x / 2) := by
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [hx.2] : x / 2 ≤ Real.pi / 4)
      simpa [Real.cos_pi_div_four] using h1
    have hsin : Real.sin (x / 2) ≤ Real.sqrt 2 / 2 := by
      have h1 := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [hx.2] : x / 2 ≤ Real.pi / 4)
      simpa [Real.sin_pi_div_four] using h1
    have hk_lt1 : k < 1 := by
      have : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      linarith
    have hsin_nn : 0 ≤ Real.sin (x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
    dsimp only [D]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hN_pos : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < N x := fun x hx ↦ by
    have hD := hD_pos x hx
    have hsin_nn : 0 ≤ Real.sin (x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
    dsimp only [N, D] at hD ⊢; nlinarith
  let F : ℝ → ℝ := fun x ↦ Real.log (N x / D x)
  have hF_cont : ContinuousOn F (Icc 0 (Real.pi / 2)) := fun x hx ↦
    ((ContinuousAt.div ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt.add
        (continuousAt_const.mul
          (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt))
      ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt.sub
        (continuousAt_const.mul
          (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt))
      (hD_pos x hx).ne').log (div_pos (hN_pos x hx) (hD_pos x hx)).ne').continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (1 / (1 + Real.sqrt 2 * Real.cos x)) x := fun x hx ↦ by
    have hIcc : x ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hx.1.le, hx.2.le⟩
    have hx_half : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-(1 / 2) * Real.sin (x / 2)) x := by
      change HasDerivAt (Real.cos ∘ fun t : ℝ ↦ t / 2) _ x
      simpa [mul_comm] using (Real.hasDerivAt_cos (x / 2)).comp x hx_half
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) ((1 / 2) * Real.cos (x / 2)) x := by
      change HasDerivAt (Real.sin ∘ fun t : ℝ ↦ t / 2) _ x
      simpa [mul_comm] using (Real.hasDerivAt_sin (x / 2)).comp x hx_half
    have hN_d : HasDerivAt N (-(1 / 2) * Real.sin (x / 2) + k * ((1 / 2) * Real.cos (x / 2))) x :=
      hc.add (hs.const_mul k)
    have hD_d : HasDerivAt D (-(1 / 2) * Real.sin (x / 2) - k * ((1 / 2) * Real.cos (x / 2))) x :=
      hc.sub (hs.const_mul k)
    have hQ := (hN_d.div hD_d (hD_pos x hIcc).ne').log (div_pos (hN_pos x hIcc) (hD_pos x hIcc)).ne'
    refine hQ.congr_deriv ?_
    have hND : N x * D x = k * (1 + Real.sqrt 2 * Real.cos x) := by
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      have hsin_sq : Real.sin (x / 2) ^ 2 = 1 - Real.cos (x / 2) ^ 2 := by linarith
      have h2c : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
        simpa [show 2 * (x / 2) = x by ring] using Real.cos_two_mul (x / 2)
      dsimp only [N, D]
      calc (Real.cos (x / 2) + k * Real.sin (x / 2)) * (Real.cos (x / 2) - k * Real.sin (x / 2))
          = Real.cos (x / 2) ^ 2 - k ^ 2 * Real.sin (x / 2) ^ 2 := by ring
        _ = Real.cos (x / 2) ^ 2 - k ^ 2 * (1 - Real.cos (x / 2) ^ 2) := by rw [hsin_sq]
        _ = (4 - 2 * Real.sqrt 2) * Real.cos (x / 2) ^ 2 + (2 * Real.sqrt 2 - 3) := by
              rw [hk_sq]; ring
        _ = k * (1 + Real.sqrt 2 * (2 * Real.cos (x / 2) ^ 2 - 1)) := by
              dsimp only [k]; ring_nf; rw [hsqrt2]; ring
        _ = k * (1 + Real.sqrt 2 * Real.cos x) := by rw [← h2c]
    have hden_pos : 0 < 1 + Real.sqrt 2 * Real.cos x := by
      have := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      positivity
    have h1 := Real.sin_sq_add_cos_sq (x / 2)
    have h2 : (-(1 / 2) * Real.sin (x / 2) + k * ((1 / 2) * Real.cos (x / 2))) * D x -
        N x * (-(1 / 2) * Real.sin (x / 2) - k * ((1 / 2) * Real.cos (x / 2))) = k := by
      dsimp only [N, D]; linear_combination k * h1
    have h2_clear : (-Real.sin (x / 2) + k * Real.cos (x / 2)) * D x -
        N x * (-Real.sin (x / 2) - k * Real.cos (x / 2)) = 2 * k := by linarith
    calc ((-(1 / 2) * Real.sin (x / 2) + k * ((1 / 2) * Real.cos (x / 2))) * D x -
            N x * (-(1 / 2) * Real.sin (x / 2) - k * ((1 / 2) * Real.cos (x / 2)))) /
          D x ^ 2 / (N x / D x)
        = k / (N x * D x) := by
            field_simp [(hD_pos x hIcc).ne', (hN_pos x hIcc).ne']
            rw [h2_clear]
      _ = k / (k * (1 + Real.sqrt 2 * Real.cos x)) := by rw [hND]
      _ = 1 / (1 + Real.sqrt 2 * Real.cos x) := by
          field_simp [hk_pos.ne', hden_pos.ne']
  have hint_c : ContinuousOn (fun x : ℝ ↦ 1 / (1 + Real.sqrt 2 * Real.cos x))
      (uIcc 0 (Real.pi / 2)) := by
    rw [uIcc_of_le (by positivity)]
    intro x hx
    have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hpos : 0 < 1 + Real.sqrt 2 * Real.cos x := by positivity
    exact (ContinuousAt.div continuousAt_const
      (continuousAt_const.add (continuousAt_const.mul Real.continuous_cos.continuousAt))
      hpos.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hF_cont hderiv
    hint_c.intervalIntegrable]
  have hF0 : F 0 = 0 := by simp [F, N, D]
  have hFpi : F (Real.pi / 2) = Real.log (1 + Real.sqrt 2) := by
    dsimp only [F, N, D]
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hrat : (Real.sqrt 2 / 2 + k * (Real.sqrt 2 / 2)) /
        (Real.sqrt 2 / 2 - k * (Real.sqrt 2 / 2)) = 1 + Real.sqrt 2 := by
      dsimp only [k]
      have hne : Real.sqrt 2 / 2 - (Real.sqrt 2 - 1) * (Real.sqrt 2 / 2) ≠ 0 := by
        nlinarith [hsqrt2, Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]
      rw [div_eq_iff hne]
      nlinarith [hsqrt2]
    rw [hrat]
  rw [hF0, hFpi, sub_zero]

private lemma integral_zero_two_pi_even_symm (g : ℝ → ℝ) (hg : Continuous g)
    (heven : ∀ θ, g (2 * Real.pi - θ) = g θ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 Real.pi)
    (hg.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hsub := intervalIntegral.integral_comp_sub_left g (2 * Real.pi) (a := 0) (b := Real.pi)
  rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub
  have hpi : ∫ θ in Real.pi..(2 * Real.pi), g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    calc ∫ θ in Real.pi..(2 * Real.pi), g θ
        = ∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.pi - θ) := by
            rw [← hsub, intervalIntegral.integral_symm]
      _ = ∫ θ in (0 : ℝ)..Real.pi, g θ := intervalIntegral.integral_congr fun θ _ ↦ heven θ
  linarith

/-- Exact integral $\int_0^{2\pi} (1 + \sqrt{1 + \cos\theta})^{-1}\,d\theta =
2\ln(3 + 2\sqrt{2})$ (Eq. 7.10). -/
theorem integral_inv_one_add_sqrt_one_add_cos :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (1 + Real.sqrt (1 + Real.cos θ)) =
      2 * Real.log (3 + 2 * Real.sqrt 2) := by
  have h32 : (3 : ℝ) + 2 * Real.sqrt 2 = (1 + Real.sqrt 2) ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [integral_zero_two_pi_even_symm _ continuous_inv_one_add_sqrt_one_add_cos
    (fun θ ↦ by simp [Real.cos_two_pi_sub])]
  have hcong : ∫ θ in (0 : ℝ)..Real.pi, 1 / (1 + Real.sqrt (1 + Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, 1 / (1 + Real.sqrt 2 * Real.cos (θ / 2)) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    rw [sqrt_one_add_cos_eq_on_Icc hθ]
  have hsub := intervalIntegral.integral_comp_div
    (f := fun x : ℝ ↦ 1 / (1 + Real.sqrt 2 * Real.cos x)) (a := 0) (b := Real.pi) (c := 2)
    (by norm_num)
  simp only [zero_div, smul_eq_mul] at hsub
  rw [hcong, hsub, integral_inv_one_add_sqrt_two_cos, h32, Real.log_pow]
  push_cast; ring

/-- Exact integral $\int_0^{2\pi} (1 + \sqrt{1 + \cos\theta})^{-2}\,d\theta =
4\sqrt{2} - 4\ln(1 + \sqrt{2})$ (Eq. 7.11). -/
theorem integral_inv_one_add_sqrt_one_add_cos_sq :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2 =
      4 * Real.sqrt 2 - 4 * Real.log (1 + Real.sqrt 2) := by
  rw [integral_zero_two_pi_even_symm _
    ((continuous_inv_one_add_sqrt_one_add_cos.pow 2).congr fun θ ↦ by dsimp; rw [div_pow, one_pow])
    (fun θ ↦ by simp [Real.cos_two_pi_sub])]
  have hcong : ∫ θ in (0 : ℝ)..Real.pi, 1 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2 =
      ∫ θ in (0 : ℝ)..Real.pi, 1 / (1 + Real.sqrt 2 * Real.cos (θ / 2)) ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    rw [sqrt_one_add_cos_eq_on_Icc hθ]
  have hsub := intervalIntegral.integral_comp_div
    (f := fun x : ℝ ↦ 1 / (1 + Real.sqrt 2 * Real.cos x) ^ 2) (a := 0) (b := Real.pi) (c := 2)
    (by norm_num)
  simp only [zero_div, smul_eq_mul] at hsub
  have hpi2 : ∫ x in (0 : ℝ)..(Real.pi / 2), 1 / (1 + Real.sqrt 2 * Real.cos x) ^ 2 =
      Real.sqrt 2 - Real.log (1 + Real.sqrt 2) := by
    let F : ℝ → ℝ := fun x ↦ Real.sqrt 2 * (Real.sin x / (1 + Real.sqrt 2 * Real.cos x))
    have hden_pos : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < 1 + Real.sqrt 2 * Real.cos x :=
      fun x hx ↦ by
        have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
        positivity
    have hF_cont : ContinuousOn F (Icc 0 (Real.pi / 2)) := fun x hx ↦
      (ContinuousAt.const_mul (Real.continuous_sin.continuousAt.div
        (continuousAt_const.add (continuousAt_const.mul Real.continuous_cos.continuousAt))
        (hden_pos x hx).ne') _).continuousWithinAt
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivAt F (1 / (1 + Real.sqrt 2 * Real.cos x) +
          1 / (1 + Real.sqrt 2 * Real.cos x) ^ 2) x := fun x hx ↦ by
      have hden_ne := (hden_pos x ⟨hx.1.le, hx.2.le⟩).ne'
      have hd := (Real.hasDerivAt_sin x).div
        (((Real.hasDerivAt_cos x).const_mul (Real.sqrt 2)).const_add 1) hden_ne
      refine (hd.const_mul (Real.sqrt 2)).congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq x
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hden_ne]
      nlinarith [hsc, hsq2]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ 1 / (1 + Real.sqrt 2 * Real.cos x))
        volume 0 (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by positivity) fun x hx ↦ ?_
      exact (ContinuousAt.div continuousAt_const
        (continuousAt_const.add (continuousAt_const.mul Real.continuous_cos.continuousAt))
        (hden_pos x hx).ne').continuousWithinAt
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ 1 / (1 + Real.sqrt 2 * Real.cos x) ^ 2)
        volume 0 (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by positivity) fun x hx ↦ ?_
      exact (ContinuousAt.div continuousAt_const
        ((continuousAt_const.add (continuousAt_const.mul Real.continuous_cos.continuousAt)).pow 2)
        (pow_ne_zero 2 (hden_pos x hx).ne')).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hF_cont
      hderiv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, integral_inv_one_add_sqrt_two_cos] at hftc
    dsimp only [F] at hftc
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, add_zero, div_one,
      Real.sin_zero, zero_div, mul_one, sub_zero] at hftc
    linarith
  rw [hcong, hsub, hpi2]; ring

/-- Average 1D thickness $T(1, 2) = \frac{4 \ln(3 + 2\sqrt{2})}{\pi \lambda}$ of the critical
($e = 1$) planar stationary shape in both orientations $\sigma = \pm 1$ (Eq. 7.10). -/
theorem avgCrossSection_criticalPlanarProfile {lam : ℝ} (hlam : 0 < lam) :
    let ΩPlus := Convex.starSetOfSphereFun (criticalPlanarProfile lam 1)
    let ΩMinus := Convex.starSetOfSphereFun (criticalPlanarProfile lam (-1))
    avgCrossSection 1 2 (by decide) ΩPlus = 4 * Real.log (3 + 2 * Real.sqrt 2) / (Real.pi * lam) ∧
      avgCrossSection 1 2 (by decide) ΩMinus =
        4 * Real.log (3 + 2 * Real.sqrt 2) / (Real.pi * lam) := by
  intro ΩPlus ΩMinus
  have hP : avgCrossSection 1 2 (by decide) ΩPlus =
      (2 / (Real.pi * lam)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        1 / (1 + Real.sqrt (1 + Real.cos θ)) := by
    rw [avgCrossSection_starSetOfSphereFun_eq_starThickness (by decide) (by decide)
        (continuous_criticalPlanarProfile lam 1) (fun u ↦ (criticalPlanarProfile_pos hlam 1 u).le),
      starThickness_one_two (continuous_criticalPlanarProfile lam 1)]
    simp only [criticalPlanarProfile_apply, circleUnitVec_apply_zero, one_mul]
    have hcongr : (fun θ : ℝ ↦ (2 / lam) / (1 + Real.sqrt (1 + Real.cos θ))) =
        fun θ : ℝ ↦ (2 / lam) * (1 / (1 + Real.sqrt (1 + Real.cos θ))) := funext fun _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_const_mul]; ring
  have hM : avgCrossSection 1 2 (by decide) ΩMinus = avgCrossSection 1 2 (by decide) ΩPlus := by
    rw [avgCrossSection_starSetOfSphereFun_eq_starThickness (by decide) (by decide)
        (continuous_criticalPlanarProfile lam (-1))
        (fun u ↦ (criticalPlanarProfile_pos hlam (-1) u).le),
      starThickness_one_two (continuous_criticalPlanarProfile lam (-1)), hP]
    simp only [criticalPlanarProfile_apply, circleUnitVec_apply_zero, neg_one_mul]
    let g : ℝ → ℝ := fun θ ↦ (2 / lam) / (1 + Real.sqrt (1 + Real.cos θ))
    have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
      simp [g, Real.cos_add_two_pi]
    have hsh := hg_per.intervalIntegral_add_eq 0 Real.pi
    rw [zero_add] at hsh
    have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi) Real.pi] at hcomp
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := hcomp.trans hsh.symm
    have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 / lam) / (1 + Real.sqrt (1 + -Real.cos θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      rw [← hshift]
      refine intervalIntegral.integral_congr (μ := volume) fun θ _ ↦ ?_
      dsimp only [g]
      rw [Real.cos_add_pi]
    rw [hint]
    have hcongr : g = fun θ ↦ (2 / lam) * (1 / (1 + Real.sqrt (1 + Real.cos θ))) :=
      funext fun _ ↦ by dsimp only [g]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]; ring
  rw [hP, integral_inv_one_add_sqrt_one_add_cos] at hM ⊢
  refine ⟨by ring, by rw [hM]; ring⟩

/-- Planar area $A = \frac{8\sqrt{2} - 8\ln(1 + \sqrt{2})}{\lambda^2}$ of the critical ($e = 1$)
planar stationary shape in both orientations $\sigma = \pm 1$ (Eq. 7.11). -/
theorem volume_real_criticalPlanarProfile {lam : ℝ} (hlam : 0 < lam) :
    let ΩPlus := Convex.starSetOfSphereFun (criticalPlanarProfile lam 1)
    let ΩMinus := Convex.starSetOfSphereFun (criticalPlanarProfile lam (-1))
    volume.real ΩPlus = (8 * Real.sqrt 2 - 8 * Real.log (1 + Real.sqrt 2)) / lam ^ 2 ∧
      volume.real ΩMinus = (8 * Real.sqrt 2 - 8 * Real.log (1 + Real.sqrt 2)) / lam ^ 2 := by
  intro ΩPlus ΩMinus
  have hP : volume.real ΩPlus =
      (2 / lam ^ 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        1 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2 := by
    rw [volume_real_starSetOfSphereFun (by decide) (continuous_criticalPlanarProfile lam 1)
        (fun u ↦ (criticalPlanarProfile_pos hlam 1 u).le)]
    have hint := integral_toSphere_fin_two (f := fun u ↦ criticalPlanarProfile lam 1 u ^ 2)
      ((continuous_criticalPlanarProfile lam 1).pow 2)
    rw [hint]
    simp only [criticalPlanarProfile_apply, circleUnitVec_apply_zero, one_mul]
    have hcongr : (fun θ : ℝ ↦ ((2 / lam) / (1 + Real.sqrt (1 + Real.cos θ))) ^ 2) =
        fun θ : ℝ ↦ (2 / lam) ^ 2 * (1 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2) :=
      funext fun _ ↦ by rw [div_pow]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]; ring
  have hM : volume.real ΩMinus = volume.real ΩPlus := by
    rw [volume_real_starSetOfSphereFun (by decide) (continuous_criticalPlanarProfile lam (-1))
        (fun u ↦ (criticalPlanarProfile_pos hlam (-1) u).le)]
    have hint0 := integral_toSphere_fin_two (f := fun u ↦ criticalPlanarProfile lam (-1) u ^ 2)
      ((continuous_criticalPlanarProfile lam (-1)).pow 2)
    rw [hint0, hP]
    simp only [criticalPlanarProfile_apply, circleUnitVec_apply_zero, neg_one_mul]
    let g : ℝ → ℝ := fun θ ↦ (2 / lam) ^ 2 * (1 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2)
    have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
      simp [g, Real.cos_add_two_pi]
    have hsh := hg_per.intervalIntegral_add_eq 0 Real.pi
    rw [zero_add] at hsh
    have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi) Real.pi] at hcomp
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := hcomp.trans hsh.symm
    have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 / lam) / (1 + Real.sqrt (1 + -Real.cos θ))) ^ 2 =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      rw [← hshift]
      refine intervalIntegral.integral_congr (μ := volume) fun θ _ ↦ ?_
      dsimp only [g]
      rw [Real.cos_add_pi, div_pow]
      ring
    rw [hint, show (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
        (2 / lam) ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / (1 + Real.sqrt (1 + Real.cos θ)) ^ 2
        from intervalIntegral.integral_const_mul _ _]
    ring
  rw [hP, integral_inv_one_add_sqrt_one_add_cos_sq] at hM ⊢
  refine ⟨by ring, by rw [hM]; ring⟩

end Papers.arxiv_2211_09704

end

end
