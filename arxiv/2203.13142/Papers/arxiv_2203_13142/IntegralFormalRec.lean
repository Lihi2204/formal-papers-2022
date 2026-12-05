module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.IntegralAsymptotics

import Papers.arxiv_2203_13142.CanonicalCoordinates

/-!
# Formal Dubrovin Recursion for Asymptotics, Non-Completeness, and Monodromy

This module formalizes Sections 6.5–6.6 of Carlet–Hernández Iglesias (`arXiv:2203.13142v1`),
proving Proposition 6.4 (that the asymptotic coefficients `asympCoeffCircle`, `asympCoeffZero`, and
`asympCoeffOne` satisfy the formal Dubrovin recursion `IsFormalDubrovinCotangent`), Remark 6.5
(non-completeness of the integral differentials `dy_σ(ζ)` at the special point `λ̂₀`), and
Remark 6.6 (`2πi` monodromy `dy_σ(ζ e^{2πi}) = -dy_σ(ζ)`).
-/

namespace Papers.arxiv_2203_13142

public section

open Complex Filter Metric Set TauCeti Topology MeasureTheory
open scoped Real

/-! ### 1. Proposition 6.4: Formal Dubrovin recursion for asymptotic coefficients -/

private lemma circleIntegral_eq_zero_of_analyticOnNhd {F : ℂ → ℂ} {z' : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : AnalyticOnNhd ℂ F (closedBall z' ρ)) :
    (∮ z in C(z', ρ), F z) = 0 :=
  circleIntegral_eq_zero_of_differentiable_on_off_countable hρ Set.countable_empty
    (fun z hz ↦ (hF z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hF z (Metric.ball_subset_closedBall hz.1)).differentiableAt)

private lemma circleIntegral_deriv_div_morse_eq_zero {H w : ℂ → ℂ} {z' s_c : ℂ} {ρ : ℝ}
    (k : ℕ) (hρ : 0 < ρ)
    (hH : AnalyticOnNhd ℂ H (closedBall z' ρ)) (hw : AnalyticOnNhd ℂ w (closedBall z' ρ))
    (hs_c : s_c ≠ 0) (hw_ne : ∀ z ∈ sphere z' ρ, w z ≠ 0) :
    (∮ z in C(z', ρ), deriv (fun ζ ↦ H ζ / (s_c * w ζ) ^ (2 * k + 1)) z) = 0 := by
  let F : ℂ → ℂ := fun z ↦ H z / (s_c * w z) ^ (2 * k + 1)
  have hF_an : ∀ z ∈ sphere z' ρ, AnalyticAt ℂ F z := by
    intro z hz
    have hmem := Metric.sphere_subset_closedBall hz
    exact (hH z hmem).fun_div (((analyticAt_const.mul (hw z hmem)).pow (2 * k + 1)))
      (pow_ne_zero _ (mul_ne_zero hs_c (hw_ne z hz)))
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ F (circleMap z' ρ t))
        (deriv (circleMap z' ρ) θ • deriv F (circleMap z' ρ θ)) θ := by
    intro θ _
    have hd1 := (hF_an _ (circleMap_mem_sphere z' hρ.le θ)).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (circleMap z' ρ) (deriv (circleMap z' ρ) θ) θ := by
      rw [deriv_circleMap]
      exact hasDerivAt_circleMap z' ρ θ
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hd1.comp θ hd2
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap z' ρ) θ • deriv F (circleMap z' ρ θ))
      volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcm : Continuous (circleMap z' ρ) := continuous_circleMap z' ρ
    have hdcm : Continuous (fun θ ↦ deriv (circleMap z' ρ) θ) := by
      have : (fun θ ↦ deriv (circleMap z' ρ) θ) = fun θ ↦ circleMap 0 ρ θ * Complex.I :=
        funext fun θ ↦ deriv_circleMap z' ρ θ
      rw [this]
      exact (continuous_circleMap 0 ρ).mul continuous_const
    have hF' : ContinuousOn (deriv F) (sphere z' ρ) :=
      fun z hz ↦ (hF_an z hz).deriv.continuousAt.continuousWithinAt
    exact hdcm.continuousOn.smul
      (hF'.comp hcm.continuousOn fun θ _ ↦ circleMap_mem_sphere z' hρ.le θ)
  rw [circleIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [circleMap, Complex.exp_two_pi_mul_I]

private lemma exists_small_morse_ball {f : ℂ → ℂ} {z' s_c : ℂ}
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0)
    (hs_c : s_c ^ 2 = deriv (deriv f) z' / 2) :
    ∃ r₁ > 0, AnalyticOnNhd ℂ (morseCoord f z') (ball z' r₁) ∧
      (∀ z ∈ ball z' r₁, f z = f z' + (s_c * morseCoord f z' z) ^ 2) ∧
      (∀ z ∈ ball z' r₁, deriv f z =
        2 * s_c * morseCoord f z' z * (s_c * deriv (morseCoord f z') z)) ∧
      (∀ z ∈ ball z' r₁, z ≠ z' → morseCoord f z' z ≠ 0) := by
  obtain ⟨_, r, _, hr, _, hw_an, hw_0, _, hw_quad, _, _, _, _, hleft⟩ :=
    exists_morse_sqrt_coord hf hf1 hf2
  set w := morseCoord f z'
  refine ⟨r, hr, hw_an, ?_, ?_, ?_⟩
  · intro z hz
    have h1 := hw_quad z hz
    calc f z = f z' + (f z - f z') := by ring
      _ = f z' + (deriv (deriv f) z' / 2) * w z ^ 2 := by rw [h1]
      _ = f z' + (s_c * w z) ^ 2 := by rw [← hs_c]; ring
  · intro z hz
    have heq : f =ᶠ[𝓝 z] fun ζ ↦ f z' + (s_c * w ζ) ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      have h1 := hw_quad ζ hζ
      calc f ζ = f z' + (f ζ - f z') := by ring
        _ = f z' + (deriv (deriv f) z' / 2) * w ζ ^ 2 := by rw [h1]
        _ = f z' + (s_c * w ζ) ^ 2 := by rw [← hs_c]; ring
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun ζ ↦ f z' + (s_c * w ζ) ^ 2)
        (2 * s_c * w z * (s_c * deriv w z)) z := by
      have h1 : HasDerivAt (fun ζ ↦ s_c * w ζ) (s_c * deriv w z) z :=
        (hw_an z hz).differentiableAt.hasDerivAt.const_mul s_c
      convert (h1.pow 2).const_add (f z') using 1
      ring
    exact hd.deriv
  · intro z hz hne hwz
    have hl := hleft z hz
    rw [hwz] at hl
    have hl' := hleft z' (mem_ball_self hr)
    rw [hw_0] at hl'
    exact hne (hl.symm.trans hl')

private lemma formalDubrovin_morse_zero {f hX hUX g : ℂ → ℂ} {z' s_c C : ℂ}
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0)
    (hs_c : s_c ^ 2 = deriv (deriv f) z' / 2)
    (hhX : AnalyticAt ℂ hX z') (hhUX : AnalyticAt ℂ hUX z') (hg : AnalyticAt ℂ g z')
    (hkey : ∀ᶠ z in 𝓝 z', hUX z - f z * hX z = deriv f z * (g z + C)) :
    morseSaddleCoeff f (fun z ↦ f z' * hX z - hUX z) z' s_c 0 = 0 := by
  have hc_ne : deriv (deriv f) z' / 2 ≠ 0 := div_ne_zero hf2 (by norm_num)
  have hs_ne : s_c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hs_c
    exact hc_ne hs_c.symm
  obtain ⟨r₁, hr₁, hw_an, hw_eq, hderiv_f, hw_ne⟩ :=
    exists_small_morse_ball hf hf1 hf2 hs_c
  set w := morseCoord f z'
  obtain ⟨ρ₀, hρ₀, hres⟩ := morseSaddleCoeff_eq_residueAt (g := fun z ↦ f z' * hX z - hUX z)
    hf hf1 hf2 ((analyticAt_const.mul hhX).sub hhUX) hs_c
  obtain ⟨r₂, hr₂, hball_key⟩ := Metric.eventually_nhds_iff.mp hkey
  obtain ⟨r₃, hr₃, hball_g⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ g) z' hg
  obtain ⟨r₄, hr₄, hball_hX⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ hX) z' hhX
  let m : ℝ := min (min (min r₁ r₂) (min r₃ r₄)) ρ₀
  have hm_pos : 0 < m := by positivity
  let ρ : ℝ := m / 2
  have hρ_pos : 0 < ρ := half_pos hm_pos
  have hρ_lt_m : ρ < m := half_lt_self hm_pos
  have hρ_lt_ρ₀ : ρ < ρ₀ := hρ_lt_m.trans_le (min_le_right _ _)
  have hρ_lt_r₁ : ρ < r₁ :=
    hρ_lt_m.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρ_lt_r₂ : ρ < r₂ :=
    hρ_lt_m.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ_lt_r₃ : ρ < r₃ :=
    hρ_lt_m.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_lt_r₄ : ρ < r₄ :=
    hρ_lt_m.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [hres 0 ρ ⟨hρ_pos, hρ_lt_ρ₀⟩, residueAt_apply]
  have hcongr : (∮ z in C(z', ρ),
        (f z' * hX z - hUX z) / (s_c * w z) ^ (2 * 0 + 1)) =
      ∮ z in C(z', ρ), (-2 * s_c * deriv w z * (g z + C) - s_c * w z * hX z) := by
    refine circleIntegral.integral_congr hρ_pos.le fun z hz ↦ ?_
    have hdist : dist z z' = ρ := Metric.mem_sphere.mp hz
    have hzne : z ≠ z' := by intro h0; rw [h0, dist_self] at hdist; linarith
    have hz1 : z ∈ ball z' r₁ := by rw [Metric.mem_ball, hdist]; exact hρ_lt_r₁
    have hsw : s_c * w z ≠ 0 := mul_ne_zero hs_ne (hw_ne z hz1 hzne)
    have hk := hball_key (by rw [hdist]; exact hρ_lt_r₂)
    have hfq := hw_eq z hz1
    have hfd := hderiv_f z hz1
    have hnum : f z' * hX z - hUX z =
        (s_c * w z) * (-2 * s_c * deriv w z * (g z + C) - s_c * w z * hX z) := by
      calc f z' * hX z - hUX z
          = -(hUX z - f z * hX z) - (f z - f z') * hX z := by ring
        _ = -(deriv f z * (g z + C)) - ((s_c * w z) ^ 2) * hX z := by rw [hk, hfq]; ring
        _ = -(2 * s_c * w z * (s_c * deriv w z) * (g z + C)) - ((s_c * w z) ^ 2) * hX z := by
            rw [hfd]
        _ = (s_c * w z) * (-2 * s_c * deriv w z * (g z + C) - s_c * w z * hX z) := by ring
    simp only [Nat.mul_zero, Nat.zero_add, pow_one, hnum, mul_div_cancel_left₀ _ hsw]
  have hhol : AnalyticOnNhd ℂ (fun z ↦ -2 * s_c * deriv w z * (g z + C) - s_c * w z * hX z)
      (closedBall z' ρ) := by
    intro z hz
    have hdist : dist z z' ≤ ρ := Metric.mem_closedBall.mp hz
    exact (((analyticAt_const.mul
      (hw_an z (by rw [Metric.mem_ball]; linarith)).deriv).mul
      ((hball_g (by rw [Metric.mem_ball]; linarith)).add analyticAt_const)).sub
      ((analyticAt_const.mul (hw_an z (by rw [Metric.mem_ball]; linarith))).mul
        (hball_hX (by rw [Metric.mem_ball]; linarith))))
  rw [hcongr, circleIntegral_eq_zero_of_analyticOnNhd hρ_pos.le hhol, mul_zero, mul_zero]

private lemma formalDubrovin_morse_succ {f hX hUX hVX g : ℂ → ℂ} {z' s_c C : ℂ} (k : ℕ)
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0)
    (hs_c : s_c ^ 2 = deriv (deriv f) z' / 2)
    (hhX : AnalyticAt ℂ hX z') (hhUX : AnalyticAt ℂ hUX z') (hhVX : AnalyticAt ℂ hVX z')
    (hg : AnalyticAt ℂ g z')
    (hkey : ∀ᶠ z in 𝓝 z', hUX z - f z * hX z = deriv f z * (g z + C))
    (hdg : ∀ᶠ z in 𝓝 z', deriv g z = hVX z - ((k : ℂ) + 1 / 2) * hX z) :
    morseSaddleCoeff f (fun z ↦ f z' * hX z - hUX z) z' s_c (k + 1) =
      morseSaddleCoeff f hVX z' s_c k := by
  have hc_ne : deriv (deriv f) z' / 2 ≠ 0 := div_ne_zero hf2 (by norm_num)
  have hs_ne : s_c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hs_c
    exact hc_ne hs_c.symm
  obtain ⟨r₁, hr₁, hw_an, hw_eq, hderiv_f, hw_ne⟩ :=
    exists_small_morse_ball hf hf1 hf2 hs_c
  set w := morseCoord f z'
  obtain ⟨ρ₁, hρ₁, hres1⟩ := morseSaddleCoeff_eq_residueAt (g := fun z ↦ f z' * hX z - hUX z)
    hf hf1 hf2 ((analyticAt_const.mul hhX).sub hhUX) hs_c
  obtain ⟨ρ₂, hρ₂, hres2⟩ := morseSaddleCoeff_eq_residueAt hf hf1 hf2 hhVX hs_c
  obtain ⟨r₂, hr₂, hball_key⟩ := Metric.eventually_nhds_iff.mp hkey
  obtain ⟨r₃, hr₃, hball_dg⟩ := Metric.eventually_nhds_iff.mp hdg
  obtain ⟨r₄, hr₄, hball_g⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ g) z' hg
  obtain ⟨r₅, hr₅, hball_hX⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ hX) z' hhX
  obtain ⟨r₆, hr₆, hball_hVX⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ hVX) z' hhVX
  let m : ℝ := min (min (min r₁ r₂) (min r₃ r₄)) (min (min r₅ r₆) (min ρ₁ ρ₂))
  have hm_pos : 0 < m := by positivity
  let ρ : ℝ := m / 2
  have hρ_pos : 0 < ρ := half_pos hm_pos
  have hρ_lt_m : ρ < m := half_lt_self hm_pos
  have hρ_lt_ρ₁ : ρ < ρ₁ :=
    hρ_lt_m.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_lt_ρ₂ : ρ < ρ₂ :=
    hρ_lt_m.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_lt_r₁ : ρ < r₁ :=
    hρ_lt_m.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρ_lt_r₂ : ρ < r₂ :=
    hρ_lt_m.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ_lt_r₃ : ρ < r₃ :=
    hρ_lt_m.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_lt_r₄ : ρ < r₄ :=
    hρ_lt_m.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_lt_r₆ : ρ < r₆ :=
    hρ_lt_m.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  rw [hres1 (k + 1) ρ ⟨hρ_pos, hρ_lt_ρ₁⟩, hres2 k ρ ⟨hρ_pos, hρ_lt_ρ₂⟩,
    residueAt_apply, residueAt_apply]
  have hm_ne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_ibp : (∮ z in C(z', ρ),
        deriv (fun ζ ↦ (g ζ + C) / (s_c * w ζ) ^ (2 * k + 1)) z) = 0 :=
    circleIntegral_deriv_div_morse_eq_zero k hρ_pos
      (fun z hz ↦ (hball_g (by rw [Metric.mem_ball]; have :=
        Metric.mem_closedBall.mp hz; linarith)).add
        analyticAt_const)
      (fun z hz ↦ hw_an z (by rw [Metric.mem_ball]; have := Metric.mem_closedBall.mp hz; linarith))
      hs_ne
      (fun z hz ↦ hw_ne z
        (by rw [Metric.mem_ball, Metric.mem_sphere.mp hz]; exact hρ_lt_r₁)
        (by intro h0; rw [h0] at hz; have hdist := Metric.mem_sphere.mp hz; rw [dist_self] at hdist
            linarith))
  have hderiv_quot : ∀ z ∈ sphere z' ρ,
      deriv (fun ζ ↦ (g ζ + C) / (s_c * w ζ) ^ (2 * k + 1)) z =
        deriv g z / (s_c * w z) ^ (2 * k + 1) -
          ((2 * k + 1 : ℕ) : ℂ) * (s_c * deriv w z) * (g z + C) /
            (s_c * w z) ^ (2 * k + 2) := by
    intro z hz
    have hdist : dist z z' = ρ := Metric.mem_sphere.mp hz
    have hzne : z ≠ z' := by intro h0; rw [h0, dist_self] at hdist; linarith
    have hz1 : z ∈ ball z' r₁ := by rw [Metric.mem_ball, hdist]; exact hρ_lt_r₁
    have hz4 : z ∈ ball z' r₄ := by rw [Metric.mem_ball, hdist]; exact hρ_lt_r₄
    have hsw : s_c * w z ≠ 0 := mul_ne_zero hs_ne (hw_ne z hz1 hzne)
    have hd1 : HasDerivAt (fun ζ ↦ g ζ + C) (deriv g z) z :=
      ((hball_g hz4).differentiableAt.hasDerivAt).add_const C
    have hd2 : HasDerivAt (fun ζ ↦ (s_c * w ζ) ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℂ) * (s_c * w z) ^ (2 * k) * (s_c * deriv w z)) z :=
      (((hw_an z hz1).differentiableAt.hasDerivAt.const_mul s_c).pow (2 * k + 1))
    rw [(hd1.fun_div hd2 (pow_ne_zero _ hsw)).deriv,
      show (s_c * w z) ^ (2 * k + 2) = (s_c * w z) ^ (2 * k + 1) * (s_c * w z) by ring,
      show ((s_c * w z) ^ (2 * k + 1)) ^ 2 =
        (s_c * w z) ^ (2 * k) * (s_c * w z) ^ (2 * k + 2) by ring]
    field_simp [hs_ne, hw_ne z hz1 hzne, hm_ne]
    ring
  have hpoint2 : ∀ z ∈ sphere z' ρ,
      (f z' * hX z - hUX z) / (s_c * w z) ^ (2 * (k + 1) + 1) =
        -(2 / ((2 * k + 1 : ℕ) : ℂ)) * (hVX z / (s_c * w z) ^ (2 * k + 1)) +
          (2 / ((2 * k + 1 : ℕ) : ℂ)) *
            deriv (fun ζ ↦ (g ζ + C) / (s_c * w ζ) ^ (2 * k + 1)) z := by
    intro z hz
    have hdist : dist z z' = ρ := Metric.mem_sphere.mp hz
    have hzne : z ≠ z' := by intro h0; rw [h0, dist_self] at hdist; linarith
    have hz1 : z ∈ ball z' r₁ := by rw [Metric.mem_ball, hdist]; exact hρ_lt_r₁
    have hsw : s_c * w z ≠ 0 := mul_ne_zero hs_ne (hw_ne z hz1 hzne)
    have hk := hball_key (by rw [hdist]; exact hρ_lt_r₂)
    have hdg_z := hball_dg (by rw [hdist]; exact hρ_lt_r₃)
    have hfq := hw_eq z hz1
    have hfd := hderiv_f z hz1
    rw [hderiv_quot z hz, hdg_z]
    have hnum : f z' * hX z - hUX z =
        -2 * (s_c * w z) * (s_c * deriv w z) * (g z + C) -
          (s_c * w z) ^ 2 * hX z := by
      calc f z' * hX z - hUX z
          = -(hUX z - f z * hX z) - (f z - f z') * hX z := by ring
        _ = -(deriv f z * (g z + C)) - ((s_c * w z) ^ 2) * hX z := by rw [hk, hfq]; ring
        _ = -2 * (s_c * w z) * (s_c * deriv w z) * (g z + C) -
              (s_c * w z) ^ 2 * hX z := by rw [hfd]; ring
    have hk12 : ((2 * k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + 1 := by push_cast; ring
    have h2k_ne : 2 * (k : ℂ) + 1 ≠ 0 := by rw [← hk12]; exact hm_ne
    have hd2_ne : (k : ℂ) + 1 / 2 ≠ 0 := by intro h0; apply h2k_ne; linear_combination 2 * h0
    rw [hnum, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      pow_add, show (s_c * w z) ^ (2 * k + 2) = (s_c * w z) ^ (2 * k + 1) * (s_c * w z) by ring,
      hk12]
    field_simp [hs_ne, hw_ne z hz1 hzne, h2k_ne, hd2_ne]
    ring
  have hi_vx : CircleIntegrable (fun z ↦ hVX z / (s_c * w z) ^ (2 * k + 1)) z' ρ := by
    refine ContinuousOn.circleIntegrable hρ_pos.le fun z hz ↦ ?_
    have hdist : dist z z' = ρ := Metric.mem_sphere.mp hz
    have hzne : z ≠ z' := by intro h0; rw [h0, dist_self] at hdist; linarith
    have hz1 : z ∈ ball z' r₁ := by rw [Metric.mem_ball, hdist]; exact hρ_lt_r₁
    have hz6 : z ∈ ball z' r₆ := by rw [Metric.mem_ball, hdist]; exact hρ_lt_r₆
    exact ((hball_hVX hz6).fun_div ((analyticAt_const.mul (hw_an z hz1)).pow (2 * k + 1))
      (pow_ne_zero _ (mul_ne_zero hs_ne (hw_ne z hz1 hzne)))).continuousAt.continuousWithinAt
  have hi_d : CircleIntegrable
      (deriv (fun ζ ↦ (g ζ + C) / (s_c * w ζ) ^ (2 * k + 1))) z' ρ := by
    refine ContinuousOn.circleIntegrable hρ_pos.le fun z hz ↦ ?_
    have hdist : dist z z' = ρ := Metric.mem_sphere.mp hz
    have hzne : z ≠ z' := by intro h0; rw [h0, dist_self] at hdist; linarith
    have hz1 : z ∈ ball z' r₁ := by rw [Metric.mem_ball, hdist]; exact hρ_lt_r₁
    have hz4 : z ∈ ball z' r₄ := by rw [Metric.mem_ball, hdist]; exact hρ_lt_r₄
    have hF_an : AnalyticAt ℂ (fun ζ ↦ (g ζ + C) / (s_c * w ζ) ^ (2 * k + 1)) z :=
      ((hball_g hz4).add analyticAt_const).fun_div
        ((analyticAt_const.mul (hw_an z hz1)).pow (2 * k + 1))
        (pow_ne_zero _ (mul_ne_zero hs_ne (hw_ne z hz1 hzne)))
    exact hF_an.deriv.continuousAt.continuousWithinAt
  have hint_eq : (∮ z in C(z', ρ),
        (f z' * hX z - hUX z) / (s_c * w z) ^ (2 * (k + 1) + 1)) =
      -(2 / ((2 * k + 1 : ℕ) : ℂ)) *
        ∮ z in C(z', ρ), hVX z / (s_c * w z) ^ (2 * k + 1) := by
    have hc := circleIntegral.integral_congr hρ_pos.le hpoint2
    have hci1 : CircleIntegrable (fun z ↦
        -(2 / ((2 * k + 1 : ℕ) : ℂ)) * (hVX z / (s_c * w z) ^ (2 * k + 1))) z' ρ :=
      IntervalIntegrable.const_mul hi_vx _
    have hci2 : CircleIntegrable (fun z ↦
        (2 / ((2 * k + 1 : ℕ) : ℂ)) *
          deriv (fun ζ ↦ (g ζ + C) / (s_c * w ζ) ^ (2 * k + 1)) z) z' ρ :=
      IntervalIntegrable.const_mul hi_d _
    have hadd : (∮ z in C(z', ρ),
          (-(2 / ((2 * k + 1 : ℕ) : ℂ)) * (hVX z / (s_c * w z) ^ (2 * k + 1)) +
            (2 / ((2 * k + 1 : ℕ) : ℂ)) *
              deriv (fun ζ ↦ (g ζ + C) / (s_c * w ζ) ^ (2 * k + 1)) z)) =
        (∮ z in C(z', ρ),
          -(2 / ((2 * k + 1 : ℕ) : ℂ)) * (hVX z / (s_c * w z) ^ (2 * k + 1))) +
        ∮ z in C(z', ρ),
          (2 / ((2 * k + 1 : ℕ) : ℂ)) *
            deriv (fun ζ ↦ (g ζ + C) / (s_c * w ζ) ^ (2 * k + 1)) z :=
      circleIntegral.integral_add hci1 hci2
    rw [hc, hadd, circleIntegral.integral_const_mul, circleIntegral.integral_const_mul, h_ibp,
      mul_zero, add_zero]
  rw [hint_eq]
  have hgamma : Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)) =
      -(((2 * k + 1 : ℕ) : ℂ) / 2) * Complex.Gamma ((1 / 2 : ℂ) - ((k + 1 : ℕ) : ℂ)) := by
    have h1 : (1 / 2 : ℂ) - (k : ℂ) = ((1 / 2 : ℂ) - ((k + 1 : ℕ) : ℂ)) + 1 := by
      push_cast
      ring
    have h2 : (1 / 2 : ℂ) - ((k + 1 : ℕ) : ℂ) = -(((2 * k + 1 : ℕ) : ℂ) / 2) := by
      push_cast
      ring
    rw [h1, Complex.Gamma_add_one _
      (by rw [h2]; exact neg_ne_zero.mpr (div_ne_zero hm_ne (by norm_num))), h2]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hgamma]
  field_simp [hpi, Complex.I_ne_zero, hm_ne]
  ring

private lemma circle_key_and_deriv_eventuallyEq (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle)
    (X : TodaWTangent) (k : ℕ) :
    let σ := evalCircle (wCoordSigma pt) p
    let f := lambdaSigmaFun pt σ
    let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
    let C : ℂ := laurentCoeff 0 ((1 - divCircle pt.w (coordZ * derivCircle pt.w)) * X.1) - X.2.1
    (∀ᶠ z in 𝓝 p,
      dLambdaSigmaFun pt σ (opU pt X) z / z - f z * (dLambdaSigmaFun pt σ X z / z) =
        deriv f z * (-dLambdaSigmaFun pt σ Y z + C)) ∧
    (∀ᶠ z in 𝓝 p,
      deriv (fun ζ ↦ -dLambdaSigmaFun pt σ Y ζ) z =
        dLambdaSigmaFun pt σ
          (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) z / z -
          ((k : ℂ) + 1 / 2) * (dLambdaSigmaFun pt σ X z / z)) := by
  intro σ f Y C
  obtain ⟨hf_an, hf_eq⟩ := lambdaSigmaFun_spec pt σ
  have hz0 : p ≠ 0 := ne_zero_of_mem_unitCircle hp
  refine ⟨?_, ?_⟩
  · refine eventuallyEq_nhds_of_analyticAt_unitCircle hp
      (((analyticAt_dLambdaSigmaFun pt σ (opU pt X) hp).fun_div analyticAt_id hz0).sub
        ((hf_an p hp).mul ((analyticAt_dLambdaSigmaFun pt σ X hp).fun_div analyticAt_id hz0)))
      ((hf_an p hp).deriv.mul ((analyticAt_dLambdaSigmaFun pt σ Y hp).neg.add analyticAt_const))
      fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := ne_zero_of_mem_unitCircle hz
    dsimp only [f]
    rw [dLambdaSigmaFun_eq_on_unitCircle pt σ (opU pt X) hz,
      dLambdaSigmaFun_eq_on_unitCircle pt σ X hz,
      dLambdaSigmaFun_eq_on_unitCircle pt σ Y hz, hf_eq z hz, deriv_lambdaSigmaFun_eq pt σ hz]
    apply mul_right_cancel₀ hz_ne
    have hkey := keyLemma_circle pt σ X hz
    dsimp only [Y, C] at hkey ⊢
    field_simp [hz_ne]
    linear_combination hkey
  · refine eventuallyEq_nhds_of_analyticAt_unitCircle hp
      (analyticAt_dLambdaSigmaFun pt σ Y hp).neg.deriv
      (((analyticAt_dLambdaSigmaFun pt σ _ hp).fun_div analyticAt_id hz0).sub
        (analyticAt_const.mul ((analyticAt_dLambdaSigmaFun pt σ X hp).fun_div
          analyticAt_id hz0)))
      fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := ne_zero_of_mem_unitCircle hz
    have hneg_d : deriv (fun ζ ↦ -dLambdaSigmaFun pt σ Y ζ) z =
        -deriv (dLambdaSigmaFun pt σ Y) z := deriv.neg
    rw [hneg_d, dLambdaSigmaFun_eq_on_unitCircle pt σ _ hz,
      dLambdaSigmaFun_eq_on_unitCircle pt σ X hz]
    have hmul := mul_deriv_dLambdaSigmaFun_eq pt σ Y hz
    have hopV : dLambdaSigma pt.u σ z hz (opV pt X) +
        (1 / 2 : ℂ) * dLambdaSigma pt.u σ z hz X =
        dLambdaSigma pt.u σ z hz (coordZ * derivCircle Y.1, 0, -Y.2.2) := by
      have hvec : opV pt X + (1 / 2 : ℂ) • X = (coordZ * derivCircle Y.1, 0, -Y.2.2) := by
        ext <;> simp [Y, opV_apply, smul_eq_mul] <;> ring
      rw [← hvec, map_add, map_smul, smul_eq_mul]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul, smul_eq_mul]
    apply mul_right_cancel₀ hz_ne
    field_simp [hz_ne]
    linear_combination -2 * hmul + 2 * hopV

private lemma deriv_deriv_lambdaSigmaFun_ne_zero (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle) :
    deriv (deriv (lambdaSigmaFun pt (evalCircle (wCoordSigma pt) p))) p ≠ 0 := by
  let σ : ℂ := evalCircle (wCoordSigma pt) p
  let f : ℂ → ℂ := lambdaSigmaFun pt σ
  obtain ⟨hf_an, hf_eq⟩ := lambdaSigmaFun_spec pt σ
  have hnd := nondeggg_on_unitCircle pt hp
  have hd2 : evalCircle (derivCircle (derivCircle (lambdaSigma pt σ))) p ≠ 0 := by
    have hw0 := isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) p hp
    have hsig : σ * evalCircle (derivCircle pt.w) p =
        evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p := by
      rw [show σ = evalCircle (wCoordSigma pt) p from rfl, wCoordSigma_def, todaSigma_def,
        todaLambda_wCoordToManifold, todaW_wCoordToManifold,
        evalCircle_divCircle _ (derivW_nonvanishing pt) hp, div_mul_cancel₀ _ hw0]
    have hw_sum : evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p +
        evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) p =
        evalCircle (derivCircle pt.w) p := by
      have hw := todaW_wCoordToManifold pt.toWCoordPoint
      rw [todaW_def, todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold] at hw
      simpa [evalCircle_add] using congrArg (fun q ↦ evalCircle (derivCircle q) p) hw
    rw [lambdaSigma_def, map_add, derivCircle.map_smul, derivCircle.map_smul,
      map_add, derivCircle.map_smul, derivCircle.map_smul, evalCircle_add,
      evalCircle_smul, evalCircle_smul]
    intro h0
    apply hnd
    have h4 := congrArg (· * evalCircle (derivCircle pt.w) p) h0
    simp only [zero_mul] at h4
    linear_combination h4 -
      (evalCircle (derivCircle (derivCircle (wCoordLambda pt.toWCoordPoint))) p +
        evalCircle (derivCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint))) p) * hsig -
      evalCircle (derivCircle (derivCircle (wCoordLambda pt.toWCoordPoint))) p * hw_sum
  have hof : ofFunCircle f hf_an = lambdaSigma pt σ :=
    evalCircle_ext fun z hz ↦ by rw [evalCircle_ofFunCircle _ hf_an hz, hf_eq z hz]
  have hf_an' : AnalyticOnNhd ℂ (deriv f) unitCircle := fun z hz ↦ (hf_an z hz).deriv
  have hof' : ofFunCircle (deriv f) hf_an' = derivCircle (lambdaSigma pt σ) := by
    rw [← hof, derivCircle_ofFunCircle f hf_an hf_an']
  rw [← evalCircle_derivCircle_ofFunCircle (deriv f) hf_an' hp, hof']
  exact hd2

private lemma dLambdaSigmaFun_sub_opU_eventuallyEq (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle)
    (X : TodaWTangent) :
    let σ := evalCircle (wCoordSigma pt) p
    (fun z ↦ dLambdaSigmaFun pt σ
        ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X) z / z)
      =ᶠ[𝓝 p]
      fun z ↦ lambdaSigmaFun pt σ p * (dLambdaSigmaFun pt σ X z / z) -
        dLambdaSigmaFun pt σ (opU pt X) z / z := by
  intro σ
  have hfp : lambdaSigmaFun pt σ p = continuousU pt p := by
    rw [(lambdaSigmaFun_spec pt σ).2 p hp, ← continuousU_apply]
  have hlin : (continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X =
      continuousU pt p • X - opU pt X := rfl
  rw [hlin, sub_eq_add_neg, ← neg_one_smul ℂ (opU pt X)]
  filter_upwards [dLambdaSigmaFun_add_eventuallyEq pt σ (continuousU pt p • X)
    ((-1 : ℂ) • opU pt X) hp,
    dLambdaSigmaFun_smul_eventuallyEq pt σ (continuousU pt p) X hp,
    dLambdaSigmaFun_smul_eventuallyEq pt σ (-1) (opU pt X) hp] with z h1 h2 h3
  rw [h1, h2, h3, hfp]
  ring

/-- **Proposition 6.4 (`prop:asymptoticsdysigma`, `k = 0`, `σ ∈ Σ`)**:
The leading asymptotic coefficient `r_p^0` satisfies `r_p^0 ((u_p - 𝒰) X) = 0`. -/
theorem asympCoeffCircle_formalDubrovin_zero (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle)
    {s_c : ℂ} (X : TodaWTangent)
    (hs_c : s_c ^ 2 = deriv (deriv (lambdaSigmaFun pt (evalCircle (wCoordSigma pt) p))) p / 2) :
    asympCoeffCircle pt p hp s_c 0
      ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X) = 0 := by
  let σ : ℂ := evalCircle (wCoordSigma pt) p
  let f : ℂ → ℂ := lambdaSigmaFun pt σ
  let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
  obtain ⟨hf_an, _⟩ := lambdaSigmaFun_spec pt σ
  have hz0 : p ≠ 0 := ne_zero_of_mem_unitCircle hp
  have hf1 : deriv f p = 0 := by
    rw [deriv_lambdaSigmaFun_eq pt σ hp, evalCircle_derivCircle_lambdaSigma_crit pt hp]
  have hf2 : deriv (deriv f) p ≠ 0 := deriv_deriv_lambdaSigmaFun_ne_zero pt hp
  obtain ⟨hkey, _⟩ := circle_key_and_deriv_eventuallyEq pt hp X 0
  rw [asympCoeffCircle_apply,
    morseSaddleCoeff_congr 0 (dLambdaSigmaFun_sub_opU_eventuallyEq pt hp X)]
  exact formalDubrovin_morse_zero (hf_an p hp) hf1 hf2 hs_c
    ((analyticAt_dLambdaSigmaFun pt σ X hp).fun_div analyticAt_id hz0)
    ((analyticAt_dLambdaSigmaFun pt σ (opU pt X) hp).fun_div analyticAt_id hz0)
    (analyticAt_dLambdaSigmaFun pt σ Y hp).neg hkey

/-- **Proposition 6.4 (`prop:asymptoticsdysigma`, `k + 1`, `σ ∈ Σ`)**:
The asymptotic coefficients `r_p^k` satisfy `r_p^{k+1}((u_p - 𝒰) X) = r_p^k((k - 𝒱) X)`. -/
theorem asympCoeffCircle_formalDubrovin_succ (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle)
    {s_c : ℂ} (k : ℕ) (X : TodaWTangent)
    (hs_c : s_c ^ 2 = deriv (deriv (lambdaSigmaFun pt (evalCircle (wCoordSigma pt) p))) p / 2) :
    asympCoeffCircle pt p hp s_c (k + 1)
        ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X) =
      asympCoeffCircle pt p hp s_c k
        (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) := by
  let σ : ℂ := evalCircle (wCoordSigma pt) p
  let f : ℂ → ℂ := lambdaSigmaFun pt σ
  let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
  obtain ⟨hf_an, _⟩ := lambdaSigmaFun_spec pt σ
  have hz0 : p ≠ 0 := ne_zero_of_mem_unitCircle hp
  have hf1 : deriv f p = 0 := by
    rw [deriv_lambdaSigmaFun_eq pt σ hp, evalCircle_derivCircle_lambdaSigma_crit pt hp]
  have hf2 : deriv (deriv f) p ≠ 0 := deriv_deriv_lambdaSigmaFun_ne_zero pt hp
  obtain ⟨hkey, hdg⟩ := circle_key_and_deriv_eventuallyEq pt hp X k
  simp only [asympCoeffCircle_apply]
  rw [morseSaddleCoeff_congr (k + 1) (dLambdaSigmaFun_sub_opU_eventuallyEq pt hp X)]
  exact formalDubrovin_morse_succ k (hf_an p hp) hf1 hf2 hs_c
    ((analyticAt_dLambdaSigmaFun pt σ X hp).fun_div analyticAt_id hz0)
    ((analyticAt_dLambdaSigmaFun pt σ (opU pt X) hp).fun_div analyticAt_id hz0)
    ((analyticAt_dLambdaSigmaFun pt σ
      (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) hp).fun_div
      analyticAt_id hz0)
    (analyticAt_dLambdaSigmaFun pt σ Y hp).neg hkey hdg

private lemma exterior_key_and_deriv_eventuallyEq (pt : WCoordM0) {z_j : ℂ}
    (hz_j : z_j ∈ lambdaCritSet pt) (X : TodaWTangent) (k : ℕ) :
    let f : ℂ → ℂ := fun z ↦ -evalLambda pt z
    let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
    let C : ℂ := -(laurentCoeff 0 ((1 - divCircle pt.w (coordZ * derivCircle pt.w)) * X.1) - X.2.1)
    (∀ᶠ z in 𝓝 z_j,
      dLambdaFun pt (opU pt X) z / z - f z * (dLambdaFun pt X z / z) =
        deriv f z * (-dLambdaFun pt Y z + C)) ∧
    (∀ᶠ z in 𝓝 z_j,
      deriv (fun ζ ↦ -dLambdaFun pt Y ζ) z =
        dLambdaFun pt
          (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) z / z -
          ((k : ℂ) + 1 / 2) * (dLambdaFun pt X z / z)) := by
  intro f Y C
  have hgt : 1 < ‖z_j‖ := lambdaCritSet_subset_one_lt_norm pt z_j hz_j
  have hmem : {z : ℂ | 1 < ‖z‖} ∈ 𝓝 z_j :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
  refine ⟨?_, ?_⟩
  · have heqOn : EqOn
        (fun z ↦ dLambdaFun pt (opU pt X) z / z - f z * (dLambdaFun pt X z / z))
        (fun z ↦ deriv f z * (-dLambdaFun pt Y z + C)) {z : ℂ | 1 ≤ ‖z‖} := by
      refine eqOn_exterior_of_analytic_unitCircle
        (fun z hz ↦ ((analyticOnNhd_dLambdaFun pt (opU pt X) z hz).fun_div analyticAt_id
          (by intro h0; change z = 0 at h0; rw [h0] at hz
              simp only [Set.mem_ofPred_eq, norm_zero] at hz; linarith)).sub
          ((analyticOnNhd_evalLambda pt z hz).neg.mul
            ((analyticOnNhd_dLambdaFun pt X z hz).fun_div analyticAt_id
              (by intro h0; change z = 0 at h0; rw [h0] at hz
                  simp only [Set.mem_ofPred_eq, norm_zero] at hz; linarith))))
        (fun z hz ↦ (analyticOnNhd_evalLambda pt z hz).neg.deriv.mul
          ((analyticOnNhd_dLambdaFun pt Y z hz).neg.add analyticAt_const))
        fun p hp ↦ ?_
      have hp1 : 1 ≤ ‖p‖ := (mem_unitCircle_iff.mp hp).ge
      have hp0 : p ≠ 0 := ne_zero_of_mem_unitCircle hp
      have hfp : f p = evalCircle (lambdaSigma pt 0) p := by
        dsimp only [f]
        rw [evalLambda_eq_evalCircle pt hp, lambdaSigma_def]
        simp
      have hfd : deriv f p = evalCircle (derivCircle (lambdaSigma pt 0)) p := by
        have h1 : deriv f p = -deriv (evalLambda pt) p := deriv.neg
        rw [h1, deriv_evalLambda_eq_evalCircle pt hp, lambdaSigma_def]
        simp
      rw [dLambdaFun_eq_on_exterior pt (opU pt X) hp1, dLambdaFun_eq_on_exterior pt X hp1,
        dLambdaFun_eq_on_exterior pt Y hp1, dLambda_unitCircle_eq pt.u hp, hfp, hfd]
      apply mul_right_cancel₀ hp0
      have hkey := keyLemma_circle pt 0 X hp
      dsimp only [Y, C] at hkey ⊢
      simp only [LinearMap.neg_apply]
      field_simp [hp0]
      linear_combination -hkey
    filter_upwards [hmem] with z hz using heqOn hz.le
  · have heqOn : EqOn (deriv (fun ζ ↦ -dLambdaFun pt Y ζ))
        (fun z ↦ dLambdaFun pt
            (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) z / z -
          ((k : ℂ) + 1 / 2) * (dLambdaFun pt X z / z)) {z : ℂ | 1 ≤ ‖z‖} := by
      refine eqOn_exterior_of_analytic_unitCircle
        (fun z hz ↦ (analyticOnNhd_dLambdaFun pt Y z hz).neg.deriv)
        (fun z hz ↦ ((analyticOnNhd_dLambdaFun pt _ z hz).fun_div analyticAt_id
          (by intro h0; change z = 0 at h0; rw [h0] at hz
              simp only [Set.mem_ofPred_eq, norm_zero] at hz; linarith)).sub
          (analyticAt_const.mul ((analyticOnNhd_dLambdaFun pt X z hz).fun_div analyticAt_id
            (by intro h0; change z = 0 at h0; rw [h0] at hz
                simp only [Set.mem_ofPred_eq, norm_zero] at hz; linarith))))
        fun p hp ↦ ?_
      have hp1 : 1 ≤ ‖p‖ := (mem_unitCircle_iff.mp hp).ge
      have hp0 : p ≠ 0 := ne_zero_of_mem_unitCircle hp
      have hneg_d : deriv (fun ζ ↦ -dLambdaFun pt Y ζ) p = -deriv (dLambdaFun pt Y) p := deriv.neg
      have hd_eq : deriv (dLambdaFun pt Y) p = -deriv (dLambdaSigmaFun pt 0 Y) p := by
        have hev := eventuallyEq_nhds_of_analyticAt_unitCircle hp
          (analyticOnNhd_dLambdaFun pt Y p hp1) (analyticAt_dLambdaSigmaFun pt 0 Y hp).neg
          fun z hz ↦ by
            rw [dLambdaFun_eq_on_exterior pt Y (mem_unitCircle_iff.mp hz).ge,
              dLambda_unitCircle_eq pt.u hz]
            simp only [Pi.neg_apply, LinearMap.neg_apply,
              dLambdaSigmaFun_eq_on_unitCircle pt 0 Y hz]
        rw [hev.deriv_eq]
        exact deriv.neg
      rw [hneg_d, hd_eq, neg_neg, dLambdaFun_eq_on_exterior pt _ hp1,
        dLambdaFun_eq_on_exterior pt X hp1, dLambda_unitCircle_eq pt.u hp]
      have hmul := mul_deriv_dLambdaSigmaFun_eq pt 0 Y hp
      have hopV : dLambdaSigma pt.u 0 p hp (opV pt X) +
          (1 / 2 : ℂ) * dLambdaSigma pt.u 0 p hp X =
          dLambdaSigma pt.u 0 p hp (coordZ * derivCircle Y.1, 0, -Y.2.2) := by
        have hvec : opV pt X + (1 / 2 : ℂ) • X = (coordZ * derivCircle Y.1, 0, -Y.2.2) := by
          ext <;> simp [Y, opV_apply, smul_eq_mul] <;> ring
        rw [← hvec, map_add, map_smul, smul_eq_mul]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
        map_smul, smul_eq_mul, LinearMap.neg_apply]
      apply mul_right_cancel₀ hp0
      field_simp [hp0]
      linear_combination 2 * hmul - 2 * hopV
    filter_upwards [hmem] with z hz using heqOn hz.le

private lemma dLambdaFun_sub_opU_eventuallyEq (pt : WCoordM0) {z_j : ℂ}
    (hz_j : z_j ∈ lambdaCritSet pt) (X : TodaWTangent) :
    (fun z ↦ dLambdaFun pt
        ((critValU pt z_j • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X) z / z)
      =ᶠ[𝓝 z_j]
      fun z ↦ (-evalLambda pt z_j) * (dLambdaFun pt X z / z) - dLambdaFun pt (opU pt X) z / z := by
  have hgt : 1 < ‖z_j‖ := lambdaCritSet_subset_one_lt_norm pt z_j hz_j
  have hlin : (critValU pt z_j • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X =
      critValU pt z_j • X - opU pt X := rfl
  rw [hlin, sub_eq_add_neg, ← neg_one_smul ℂ (opU pt X)]
  have hmem : {z : ℂ | 1 < ‖z‖} ∈ 𝓝 z_j :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
  filter_upwards [hmem] with z hz
  rw [dLambdaFun_add_on_exterior pt _ _ hz.le]
  dsimp only
  rw [dLambdaFun_smul_on_exterior pt _ X hz.le,
    dLambdaFun_smul_on_exterior pt (-1) (opU pt X) hz.le, critValU_apply]
  ring

/-- **Proposition 6.4 (`prop:asymptoticsdysigma`, `k = 0`, `σ = 0`)**:
For `z_j ∈ lambdaCritSet pt` with non-degenerate second derivative, `r_{z_j}^0 ((u_j - 𝒰) X) =
  0`. -/
theorem asympCoeffZero_formalDubrovin_zero (pt : WCoordM0) {z_j : ℂ} (hz_j : z_j ∈ lambdaCritSet pt)
    {s_c : ℂ} (X : TodaWTangent)
    (hf2 : deriv (deriv (fun z ↦ -evalLambda pt z)) z_j ≠ 0)
    (hs_c : s_c ^ 2 = deriv (deriv (fun z ↦ -evalLambda pt z)) z_j / 2) :
    asympCoeffZero pt z_j hz_j s_c 0
      ((critValU pt z_j • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X) = 0 := by
  let f : ℂ → ℂ := fun z ↦ -evalLambda pt z
  let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
  have hgt : 1 < ‖z_j‖ := lambdaCritSet_subset_one_lt_norm pt z_j hz_j
  have hz0 : z_j ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
  have hf1 : deriv f z_j = 0 := by
    have h1 : deriv f z_j = -deriv (evalLambda pt) z_j := deriv.neg
    rw [h1, (mem_lambdaCritSet_iff.mp hz_j).2, neg_zero]
  obtain ⟨hkey, _⟩ := exterior_key_and_deriv_eventuallyEq pt hz_j X 0
  rw [asympCoeffZero_apply, morseSaddleCoeff_congr 0 (dLambdaFun_sub_opU_eventuallyEq pt hz_j X),
    formalDubrovin_morse_zero (f := f)
      (hX := fun z ↦ dLambdaFun pt X z / z)
      (hUX := fun z ↦ dLambdaFun pt (opU pt X) z / z)
      (analyticOnNhd_evalLambda pt z_j hgt.le).neg hf1 hf2 hs_c
      ((analyticOnNhd_dLambdaFun pt X z_j hgt.le).fun_div analyticAt_id hz0)
      ((analyticOnNhd_dLambdaFun pt (opU pt X) z_j hgt.le).fun_div analyticAt_id hz0)
      (analyticOnNhd_dLambdaFun pt Y z_j hgt.le).neg hkey, neg_zero]

/-- **Proposition 6.4 (`prop:asymptoticsdysigma`, `k + 1`, `σ = 0`)**:
For `z_j ∈ lambdaCritSet pt` with non-degenerate second derivative,
`r_{z_j}^{k+1}((u_j - 𝒰) X) = r_{z_j}^k((k - 𝒱) X)`. -/
theorem asympCoeffZero_formalDubrovin_succ (pt : WCoordM0) {z_j : ℂ} (hz_j : z_j ∈ lambdaCritSet pt)
    {s_c : ℂ} (k : ℕ) (X : TodaWTangent)
    (hf2 : deriv (deriv (fun z ↦ -evalLambda pt z)) z_j ≠ 0)
    (hs_c : s_c ^ 2 = deriv (deriv (fun z ↦ -evalLambda pt z)) z_j / 2) :
    asympCoeffZero pt z_j hz_j s_c (k + 1)
        ((critValU pt z_j • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X) =
      asympCoeffZero pt z_j hz_j s_c k
        (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) := by
  let f : ℂ → ℂ := fun z ↦ -evalLambda pt z
  let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
  have hgt : 1 < ‖z_j‖ := lambdaCritSet_subset_one_lt_norm pt z_j hz_j
  have hz0 : z_j ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
  have hf1 : deriv f z_j = 0 := by
    have h1 : deriv f z_j = -deriv (evalLambda pt) z_j := deriv.neg
    rw [h1, (mem_lambdaCritSet_iff.mp hz_j).2, neg_zero]
  obtain ⟨hkey, hdg⟩ := exterior_key_and_deriv_eventuallyEq pt hz_j X k
  simp only [asympCoeffZero_apply]
  rw [morseSaddleCoeff_congr (k + 1) (dLambdaFun_sub_opU_eventuallyEq pt hz_j X)]
  congr 1
  exact formalDubrovin_morse_succ k (f := f)
    (hX := fun z ↦ dLambdaFun pt X z / z)
    (hUX := fun z ↦ dLambdaFun pt (opU pt X) z / z)
    (hVX := fun z ↦ dLambdaFun pt
      (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) z / z)
    (analyticOnNhd_evalLambda pt z_j hgt.le).neg hf1 hf2 hs_c
    ((analyticOnNhd_dLambdaFun pt X z_j hgt.le).fun_div analyticAt_id hz0)
    ((analyticOnNhd_dLambdaFun pt (opU pt X) z_j hgt.le).fun_div analyticAt_id hz0)
    ((analyticOnNhd_dLambdaFun pt
      (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) z_j
      hgt.le).fun_div analyticAt_id hz0)
    (analyticOnNhd_dLambdaFun pt Y z_j hgt.le).neg hkey hdg

private lemma puncturedDisc_key_and_deriv_eventuallyEq (pt : WCoordM0) {z_j : ℂ}
    (hz_j : z_j ∈ barLambdaCritSet pt) (X : TodaWTangent) (k : ℕ) :
    let f : ℂ → ℂ := evalBarLambda pt
    let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
    let C : ℂ := laurentCoeff 0 ((1 - divCircle pt.w (coordZ * derivCircle pt.w)) * X.1) - X.2.1
    (∀ᶠ z in 𝓝 z_j,
      dBarLambdaFun pt (opU pt X) z / z - f z * (dBarLambdaFun pt X z / z) =
        deriv f z * (-dBarLambdaFun pt Y z + C)) ∧
    (∀ᶠ z in 𝓝 z_j,
      deriv (fun ζ ↦ -dBarLambdaFun pt Y ζ) z =
        dBarLambdaFun pt
          (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) z / z -
          ((k : ℂ) + 1 / 2) * (dBarLambdaFun pt X z / z)) := by
  intro f Y C
  have hz0 : z_j ≠ 0 := (mem_barLambdaCritSet_iff.mp hz_j).1
  have hlt : ‖z_j‖ < 1 := (barLambdaCritSet_subset_norm_lt_one pt z_j hz_j).2
  have hmem : {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} ∈ 𝓝 z_j :=
    (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz0, hlt⟩
  refine ⟨?_, ?_⟩
  · have heqOn : EqOn
        (fun z ↦ dBarLambdaFun pt (opU pt X) z / z - f z * (dBarLambdaFun pt X z / z))
        (fun z ↦ deriv f z * (-dBarLambdaFun pt Y z + C)) (closedUnitDisc \ {0}) := by
      refine eqOn_puncturedDisc_of_analytic_unitCircle
        (fun z hz ↦
          ((analyticOnNhd_dBarLambdaFun pt (opU pt X) z hz).fun_div analyticAt_id hz.2).sub
            ((analyticOnNhd_evalBarLambda pt z hz).mul
              ((analyticOnNhd_dBarLambdaFun pt X z hz).fun_div analyticAt_id hz.2)))
        (fun z hz ↦ (analyticOnNhd_evalBarLambda pt z hz).deriv.mul
          ((analyticOnNhd_dBarLambdaFun pt Y z hz).neg.add analyticAt_const))
        fun p hp ↦ ?_
      have hp1 : p ≠ 0 ∧ ‖p‖ ≤ 1 := ⟨ne_zero_of_mem_unitCircle hp, (mem_unitCircle_iff.mp hp).le⟩
      have hfp : f p = evalCircle (lambdaSigma pt 1) p := by
        dsimp only [f]
        rw [evalBarLambda_eq_evalCircle pt hp, lambdaSigma_def]
        simp
      have hfd : deriv f p = evalCircle (derivCircle (lambdaSigma pt 1)) p := by
        dsimp only [f]
        rw [deriv_evalBarLambda_eq_evalCircle pt hp, lambdaSigma_def]
        simp
      rw [dBarLambdaFun_eq_on_puncturedDisc pt (opU pt X) hp1,
        dBarLambdaFun_eq_on_puncturedDisc pt X hp1,
        dBarLambdaFun_eq_on_puncturedDisc pt Y hp1, dBarLambda_unitCircle_eq pt.u hp, hfp, hfd]
      apply mul_right_cancel₀ hp1.1
      have hkey := keyLemma_circle pt 1 X hp
      dsimp only [Y, C] at hkey ⊢
      field_simp [hp1.1]
      linear_combination hkey
    filter_upwards [hmem] with z hz using heqOn ⟨mem_closedUnitDisc_iff.mpr hz.2.le, hz.1⟩
  · have heqOn : EqOn (deriv (fun ζ ↦ -dBarLambdaFun pt Y ζ))
        (fun z ↦ dBarLambdaFun pt
            (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) z / z -
          ((k : ℂ) + 1 / 2) * (dBarLambdaFun pt X z / z)) (closedUnitDisc \ {0}) := by
      refine eqOn_puncturedDisc_of_analytic_unitCircle
        (fun z hz ↦ (analyticOnNhd_dBarLambdaFun pt Y z hz).neg.deriv)
        (fun z hz ↦ ((analyticOnNhd_dBarLambdaFun pt _ z hz).fun_div analyticAt_id hz.2).sub
          (analyticAt_const.mul ((analyticOnNhd_dBarLambdaFun pt X z hz).fun_div
            analyticAt_id hz.2)))
        fun p hp ↦ ?_
      have hp1 : p ≠ 0 ∧ ‖p‖ ≤ 1 := ⟨ne_zero_of_mem_unitCircle hp, (mem_unitCircle_iff.mp hp).le⟩
      have hneg_d : deriv (fun ζ ↦ -dBarLambdaFun pt Y ζ) p = -deriv (dBarLambdaFun pt Y) p :=
        deriv.neg
      have hd_eq : deriv (dBarLambdaFun pt Y) p = deriv (dLambdaSigmaFun pt 1 Y) p := by
        have hev := eventuallyEq_nhds_of_analyticAt_unitCircle hp
          (analyticOnNhd_dBarLambdaFun pt Y p ⟨unitCircle_subset_closedUnitDisc hp, hp1.1⟩)
          (analyticAt_dLambdaSigmaFun pt 1 Y hp) fun z hz ↦ by
            rw [dBarLambdaFun_eq_on_puncturedDisc pt Y
              ⟨ne_zero_of_mem_unitCircle hz, (mem_unitCircle_iff.mp hz).le⟩,
              dLambdaSigmaFun_eq_on_unitCircle pt 1 Y hz, dBarLambda_unitCircle_eq pt.u hz]
        exact hev.deriv_eq
      rw [hneg_d, hd_eq, dBarLambdaFun_eq_on_puncturedDisc pt _ hp1,
        dBarLambdaFun_eq_on_puncturedDisc pt X hp1, dBarLambda_unitCircle_eq pt.u hp]
      have hmul := mul_deriv_dLambdaSigmaFun_eq pt 1 Y hp
      have hopV : dLambdaSigma pt.u 1 p hp (opV pt X) +
          (1 / 2 : ℂ) * dLambdaSigma pt.u 1 p hp X =
          dLambdaSigma pt.u 1 p hp (coordZ * derivCircle Y.1, 0, -Y.2.2) := by
        have hvec : opV pt X + (1 / 2 : ℂ) • X = (coordZ * derivCircle Y.1, 0, -Y.2.2) := by
          ext <;> simp [Y, opV_apply, smul_eq_mul] <;> ring
        rw [← hvec, map_add, map_smul, smul_eq_mul]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
        map_smul, smul_eq_mul]
      apply mul_right_cancel₀ hp1.1
      field_simp [hp1.1]
      linear_combination -2 * hmul + 2 * hopV
    filter_upwards [hmem] with z hz using heqOn ⟨mem_closedUnitDisc_iff.mpr hz.2.le, hz.1⟩

private lemma dBarLambdaFun_sub_opU_eventuallyEq (pt : WCoordM0) {z_j : ℂ}
    (hz_j : z_j ∈ barLambdaCritSet pt) (X : TodaWTangent) :
    (fun z ↦ dBarLambdaFun pt
        ((critValBarU pt z_j • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X)
        z / z) =ᶠ[𝓝 z_j]
      fun z ↦ evalBarLambda pt z_j * (dBarLambdaFun pt X z / z) -
        dBarLambdaFun pt (opU pt X) z / z := by
  have hz0 : z_j ≠ 0 := (mem_barLambdaCritSet_iff.mp hz_j).1
  have hlt : ‖z_j‖ < 1 := (barLambdaCritSet_subset_norm_lt_one pt z_j hz_j).2
  have hlin : (critValBarU pt z_j • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X =
      critValBarU pt z_j • X - opU pt X := rfl
  rw [hlin, sub_eq_add_neg, ← neg_one_smul ℂ (opU pt X)]
  have hmem : {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} ∈ 𝓝 z_j :=
    (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz0, hlt⟩
  filter_upwards [hmem] with z hz
  have hzp : z ∈ closedUnitDisc \ {0} := ⟨mem_closedUnitDisc_iff.mpr hz.2.le, hz.1⟩
  rw [dBarLambdaFun_add_on_puncturedDisc pt _ _ hzp]
  dsimp only
  rw [dBarLambdaFun_smul_on_puncturedDisc pt _ X hzp,
    dBarLambdaFun_smul_on_puncturedDisc pt (-1) (opU pt X) hzp, critValBarU_apply]
  ring

/-- **Proposition 6.4 (`prop:asymptoticsdysigma`, `k = 0`, `σ = 1`)**:
For `z_j ∈ barLambdaCritSet pt` with non-degenerate second derivative,
`r_{\bar z_j}^0 ((\bar u_j - 𝒰) X) = 0`. -/
theorem asympCoeffOne_formalDubrovin_zero (pt : WCoordM0) {z_j : ℂ}
    (hz_j : z_j ∈ barLambdaCritSet pt) {s_c : ℂ} (X : TodaWTangent)
    (hf2 : deriv (deriv (evalBarLambda pt)) z_j ≠ 0)
    (hs_c : s_c ^ 2 = deriv (deriv (evalBarLambda pt)) z_j / 2) :
    asympCoeffOne pt z_j hz_j s_c 0
      ((critValBarU pt z_j • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X) = 0 := by
  let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
  have hz0 : z_j ≠ 0 := (mem_barLambdaCritSet_iff.mp hz_j).1
  have hlt : ‖z_j‖ < 1 := (barLambdaCritSet_subset_norm_lt_one pt z_j hz_j).2
  obtain ⟨hkey, _⟩ := puncturedDisc_key_and_deriv_eventuallyEq pt hz_j X 0
  rw [asympCoeffOne_apply,
    morseSaddleCoeff_congr 0 (dBarLambdaFun_sub_opU_eventuallyEq pt hz_j X)]
  exact formalDubrovin_morse_zero (f := evalBarLambda pt)
    (hX := fun z ↦ dBarLambdaFun pt X z / z)
    (hUX := fun z ↦ dBarLambdaFun pt (opU pt X) z / z)
    (analyticOnNhd_evalBarLambda pt z_j ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩)
    (mem_barLambdaCritSet_iff.mp hz_j).2.2 hf2 hs_c
    ((analyticOnNhd_dBarLambdaFun pt X z_j
      ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩).fun_div analyticAt_id hz0)
    ((analyticOnNhd_dBarLambdaFun pt (opU pt X) z_j
      ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩).fun_div analyticAt_id hz0)
    (analyticOnNhd_dBarLambdaFun pt Y z_j
      ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩).neg hkey

/-- **Proposition 6.4 (`prop:asymptoticsdysigma`, `k + 1`, `σ = 1`)**:
For `z_j ∈ barLambdaCritSet pt` with non-degenerate second derivative,
`r_{\bar z_j}^{k+1} ((\bar u_j - 𝒰) X) = r_{\bar z_j}^k ((k - 𝒱) X)`. -/
theorem asympCoeffOne_formalDubrovin_succ (pt : WCoordM0) {z_j : ℂ}
    (hz_j : z_j ∈ barLambdaCritSet pt) {s_c : ℂ} (k : ℕ) (X : TodaWTangent)
    (hf2 : deriv (deriv (evalBarLambda pt)) z_j ≠ 0)
    (hs_c : s_c ^ 2 = deriv (deriv (evalBarLambda pt)) z_j / 2) :
    asympCoeffOne pt z_j hz_j s_c (k + 1)
        ((critValBarU pt z_j • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt) X) =
      asympCoeffOne pt z_j hz_j s_c k
        (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) := by
  let Y : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
  have hz0 : z_j ≠ 0 := (mem_barLambdaCritSet_iff.mp hz_j).1
  have hlt : ‖z_j‖ < 1 := (barLambdaCritSet_subset_norm_lt_one pt z_j hz_j).2
  obtain ⟨hkey, hdg⟩ := puncturedDisc_key_and_deriv_eventuallyEq pt hz_j X k
  simp only [asympCoeffOne_apply]
  rw [morseSaddleCoeff_congr (k + 1) (dBarLambdaFun_sub_opU_eventuallyEq pt hz_j X)]
  exact formalDubrovin_morse_succ k (f := evalBarLambda pt)
    (hX := fun z ↦ dBarLambdaFun pt X z / z)
    (hUX := fun z ↦ dBarLambdaFun pt (opU pt X) z / z)
    (hVX := fun z ↦ dBarLambdaFun pt
      (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) z / z)
    (analyticOnNhd_evalBarLambda pt z_j ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩)
    (mem_barLambdaCritSet_iff.mp hz_j).2.2 hf2 hs_c
    ((analyticOnNhd_dBarLambdaFun pt X z_j
      ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩).fun_div analyticAt_id hz0)
    ((analyticOnNhd_dBarLambdaFun pt (opU pt X) z_j
      ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩).fun_div analyticAt_id hz0)
    ((analyticOnNhd_dBarLambdaFun pt
      (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) z_j
      ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩).fun_div analyticAt_id hz0)
    (analyticOnNhd_dBarLambdaFun pt Y z_j
      ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩).neg hkey hdg

/-! ### 2. Remarks 6.5 & 6.6: Non-completeness at `λ̂₀` and `2πi` monodromy -/

/-- The non-zero annihilator tangent vector `X̂ = ((1 - e^{-ζ e^u / z}) z, 0, -1)` at `λ̂₀`
from Remark 6.5 (Eq. (6.15)). -/
noncomputable def specialNoncompleteVec (u w : ℂ) : TodaWTangent :=
  (coordZ - ofFunCircle (fun z ↦ z * Complex.exp (-Complex.exp w * Complex.exp u / z))
    (fun _ hz ↦ analyticAt_id.mul
      ((analyticAt_const.div analyticAt_id (ne_zero_of_mem_unitCircle hz)).cexp)),
   0, -1)

/-- Unapplied definitional equation for `specialNoncompleteVec`. -/
theorem specialNoncompleteVec_def (u w : ℂ) :
    specialNoncompleteVec u w =
      (coordZ - ofFunCircle (fun z ↦ z * Complex.exp (-Complex.exp w * Complex.exp u / z))
        (fun _ hz ↦ analyticAt_id.mul
          ((analyticAt_const.div analyticAt_id (ne_zero_of_mem_unitCircle hz)).cexp)),
       0, -1) :=
  (rfl)

/-- `specialNoncompleteVec u w` is non-zero for all `u, w : ℂ`. -/
theorem specialNoncompleteVec_ne_zero (u w : ℂ) : specialNoncompleteVec u w ≠ 0 := by
  intro h
  have h3 : (specialNoncompleteVec u w).2.2 = (0 : TodaWTangent).2.2 :=
    congrArg (fun X : TodaWTangent ↦ X.2.2) h
  norm_num [specialNoncompleteVec] at h3

private lemma projGe_one_specialNoncompleteVec_fst (u w : ℂ) :
    projGe 1 (specialNoncompleteVec u w).1 = 0 := by
  refine laurentCoeff_ext fun k ↦ ?_
  rw [laurentCoeff_projGe, map_zero]
  split_ifs with hk
  · let a : ℂ := -Complex.exp w * Complex.exp u
    let φ : ℂ → ℂ := fun z ↦ z - z * Complex.exp (a / z)
    have hφ_an : AnalyticOnNhd ℂ φ unitCircle := fun _ hz ↦
      analyticAt_id.sub (analyticAt_id.mul
        ((analyticAt_const.div analyticAt_id (ne_zero_of_mem_unitCircle hz)).cexp))
    have hof : (specialNoncompleteVec u w).1 = ofFunCircle φ hφ_an := by
      refine evalCircle_ext fun z hz ↦ ?_
      have hev1 := evalCircle_ofFunCircle
        (fun z ↦ z * Complex.exp (-Complex.exp w * Complex.exp u / z))
        (fun _ hz ↦ analyticAt_id.mul
          ((analyticAt_const.div analyticAt_id (ne_zero_of_mem_unitCircle hz)).cexp)) hz
      rw [specialNoncompleteVec_def, evalCircle_sub, evalCircle_coordZ hz, hev1,
        evalCircle_ofFunCircle φ hφ_an hz]
    rw [hof, laurentCoeff_ofFunCircle]
    refine tendsto_nhds_unique
      (f := fun _ : ℝ ↦ circleLaurentCoeff φ 0 1 k) (l := atTop) tendsto_const_nhds ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max (max 2 ‖a‖) (4 * ‖a‖ / ε + 1), fun R hR ↦ ?_⟩
    have hR2 : 2 ≤ R := ((le_max_left 2 ‖a‖).trans (le_max_left _ _)).trans hR
    have hRa : ‖a‖ ≤ R := ((le_max_right 2 ‖a‖).trans (le_max_left _ _)).trans hR
    have hR_pos : 0 < R := by linarith
    have hR_gt1 : 1 < R := by linarith
    have hcl_eq : circleLaurentCoeff φ 0 1 k = circleLaurentCoeff φ 0 R k := by
      simp only [circleLaurentCoeff_def, sub_zero]
      congr 1
      refine (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
        zero_lt_one hR_gt1.le Set.countable_empty ?_ ?_).symm
      · intro z hz
        have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0] at hz; exact hz.2 (mem_ball_self zero_lt_one)
        exact ((DifferentiableAt.zpow differentiableAt_id (Or.inl hz0)).mul
          (differentiableAt_id.sub (differentiableAt_id.mul
            (((differentiableAt_const a).div differentiableAt_id
              hz0).cexp)))).continuousAt.continuousWithinAt
      · intro z hz
        have hz0 : z ≠ 0 :=
          fun h0 ↦ by rw [h0] at hz; exact hz.1.2 (mem_closedBall_self zero_le_one)
        exact (DifferentiableAt.zpow differentiableAt_id (Or.inl hz0)).mul
          (differentiableAt_id.sub (differentiableAt_id.mul
            (((differentiableAt_const a).div differentiableAt_id hz0).cexp)))
    rw [hcl_eq, dist_zero_right]
    have hbound : ∀ z ∈ sphere (0 : ℂ) R,
        ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ * ((z - 0) ^ (-k - 1) * φ z)‖ ≤
          (2 * Real.pi)⁻¹ * (2 * ‖a‖ / R ^ 2) := by
      intro z hz
      have hzn : ‖z‖ = R := by simpa [dist_eq_norm] using hz
      have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; linarith
      have haz : ‖a / z‖ ≤ 1 := by rw [norm_div, hzn]; exact div_le_one_of_le₀ hRa hR_pos.le
      have hexp1 : ‖Complex.exp (a / z) - 1‖ ≤ 2 * ‖a / z‖ :=
        Complex.norm_exp_sub_one_le haz
      have hφz1 : ‖φ z‖ ≤ 2 * ‖a‖ := by
        have hfac : φ z = -z * (Complex.exp (a / z) - 1) := by dsimp only [φ]; ring
        rw [hfac, norm_mul, norm_neg, hzn]
        calc R * ‖Complex.exp (a / z) - 1‖
            ≤ R * (2 * ‖a / z‖) := mul_le_mul_of_nonneg_left hexp1 hR_pos.le
          _ = R * (2 * (‖a‖ / R)) := by rw [norm_div, hzn]
          _ = 2 * ‖a‖ := by field_simp [hR_pos.ne']
      have hzpow : ‖(z - 0) ^ (-k - 1)‖ ≤ (R ^ 2)⁻¹ := by
        rw [sub_zero, norm_zpow, hzn]
        have hle : (-k - 1 : ℤ) ≤ -2 := by omega
        calc R ^ (-k - 1 : ℤ)
            = R ^ ((-k - 1 : ℤ) : ℝ) := (Real.rpow_intCast R (-k - 1)).symm
          _ ≤ R ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_gt1.le (by exact_mod_cast hle)
          _ = (R ^ 2)⁻¹ := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR_pos.le,
                Real.rpow_natCast]
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖(z - 0) ^ (-k - 1)‖ * ‖φ z‖
          ≤ (R ^ 2)⁻¹ * (2 * ‖a‖) := mul_le_mul hzpow hφz1 (norm_nonneg _) (by positivity)
        _ = 2 * ‖a‖ / R ^ 2 := by ring
    have hci := circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le hbound
    have heq_cl : circleLaurentCoeff φ 0 R k =
        ∮ z in C(0, R), (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((z - 0) ^ (-k - 1) * φ z) := by
      rw [circleLaurentCoeff_def, circleIntegral.integral_const_mul]
      simp only [smul_eq_mul]
    rw [heq_cl]
    refine hci.trans_lt ?_
    have h1 : 4 * ‖a‖ / ε + 1 ≤ R := (le_max_right _ _).trans hR
    have h2 : 4 * ‖a‖ / ε < R := by linarith
    have h3 : 4 * ‖a‖ < R * ε := (div_lt_iff₀ hε).mp h2
    calc 2 * Real.pi * R * ((2 * Real.pi)⁻¹ * (2 * ‖a‖ / R ^ 2))
        = 2 * ‖a‖ / R := by field_simp [Real.pi_ne_zero, hR_pos.ne']
      _ < R * ε / R := div_lt_div_of_pos_right (by linarith [norm_nonneg a, h3]) hR_pos
      _ = ε := by field_simp [hR_pos.ne']
  · rfl

/-- **Remark 6.5 (`remark:noncomplete`)**: At the special point `pt = specialPoint v u hu`, for
every `w : ℂ`, `X := specialNoncompleteVec u w` is non-zero yet satisfies
`∀ σ : ℂ, dIntegralSolYUniv pt σ w X = 0`. -/
theorem dIntegralSolYUniv_noncomplete_specialPoint (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (w : ℂ) :
    specialNoncompleteVec u w ≠ 0 ∧
      ∀ σ : ℂ, dIntegralSolYUniv (specialPoint v u hu) σ w (specialNoncompleteVec u w) = 0 := by
  refine ⟨specialNoncompleteVec_ne_zero u w, fun σ ↦ ?_⟩
  let pt := specialPoint v u hu
  let X := specialNoncompleteVec u w
  have hpt_w : pt.w = coordZ := specialPoint_w v u hu
  have hpt_v : pt.v = v := specialPoint_v v u hu
  have hpt_u : pt.u = u := specialPoint_u v u hu
  have hlam : ∀ z ∈ unitCircle,
      evalCircle (lambdaSigma pt σ) z =
        (σ - 1) * z + v + Complex.exp u * z⁻¹ := by
    intro z hz
    rw [lambdaSigma_eq, hpt_w, hpt_v, hpt_u]
    have hpg : projGe 1 coordZ = coordZ := by
      refine laurentCoeff_ext fun k ↦ ?_
      rw [laurentCoeff_projGe, laurentCoeff_coordZ]
      split_ifs with h1 h2 <;> first | rfl | omega
    rw [hpg]
    simp only [evalCircle_add, evalCircle_sub, evalCircle_smul, evalCircle_coordZ hz,
      evalCircle_algebraMap _ hz, evalCircle_coordZInv hz]
    ring
  have hdl : ∀ z (hz : z ∈ unitCircle),
      dLambdaSigma pt.u σ z hz X =
        (σ - 1) * (z - z * Complex.exp (-Complex.exp w * Complex.exp u / z)) -
          Complex.exp u / z := by
    intro z hz
    rw [dLambdaSigma_apply, hpt_u, projGe_one_specialNoncompleteVec_fst u w, evalCircle_zero,
      add_zero]
    have hX1 : evalCircle X.1 z = z - z * Complex.exp (-Complex.exp w * Complex.exp u / z) := by
      dsimp only [X]
      have hev := evalCircle_ofFunCircle
        (fun z ↦ z * Complex.exp (-Complex.exp w * Complex.exp u / z))
        (fun _ hz ↦ analyticAt_id.mul
          ((analyticAt_const.div analyticAt_id (ne_zero_of_mem_unitCircle hz)).cexp)) hz
      rw [specialNoncompleteVec_def, evalCircle_sub, evalCircle_coordZ hz, hev]
    have hX21 : X.2.1 = 0 := rfl
    have hX22 : X.2.2 = -1 := rfl
    rw [hX1, hX21, hX22]
    ring
  let F : ℂ → ℂ := fun z ↦
    (Complex.exp w)⁻¹ *
      (Complex.exp (Complex.exp w * ((σ - 1) * z + v) + Complex.exp w * Complex.exp u / z) -
        Complex.exp (Complex.exp w * ((σ - 1) * z + v)))
  have hF_an : AnalyticOnNhd ℂ F unitCircle := by
    intro z hz
    have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
    have h1 : AnalyticAt ℂ (fun ζ ↦
        Complex.exp w * ((σ - 1) * ζ + v) + Complex.exp w * Complex.exp u / ζ) z :=
      (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const)).add
        ((analyticAt_const (v := Complex.exp w * Complex.exp u)).fun_div analyticAt_id hz0)
    have h2 : AnalyticAt ℂ (fun ζ ↦ Complex.exp w * ((σ - 1) * ζ + v)) z :=
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    exact analyticAt_const.mul (h1.cexp.sub h2.cexp)
  have hF_deriv : ∀ (z : ℂ) (hz : z ∈ unitCircle),
      deriv F z =
        Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
          dLambdaSigma pt.u σ z hz X / z := by
    intro z hz
    have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
    have hd1 : HasDerivAt
        (fun ζ ↦ Complex.exp w * ((σ - 1) * ζ + v) + Complex.exp w * Complex.exp u / ζ)
        (Complex.exp w * (σ - 1) - Complex.exp w * Complex.exp u / z ^ 2) z := by
      have ha : HasDerivAt (fun ζ ↦ Complex.exp w * ((σ - 1) * ζ + v))
          (Complex.exp w * (σ - 1)) z := by
        simpa using (((hasDerivAt_id z).const_mul (σ - 1)).add_const v).const_mul (Complex.exp w)
      have hb : HasDerivAt (fun ζ ↦ Complex.exp w * Complex.exp u / ζ)
          ((0 * z - Complex.exp w * Complex.exp u * 1) / z ^ 2) z :=
        (hasDerivAt_const z (Complex.exp w * Complex.exp u)).fun_div (hasDerivAt_id z) hz0
      convert ha.add hb using 1
      ring
    have hd2 : HasDerivAt (fun ζ ↦ Complex.exp w * ((σ - 1) * ζ + v))
        (Complex.exp w * (σ - 1)) z := by
      simpa using (((hasDerivAt_id z).const_mul (σ - 1)).add_const v).const_mul (Complex.exp w)
    have hdF : deriv F z =
        (Complex.exp w)⁻¹ *
          (Complex.exp (Complex.exp w * ((σ - 1) * z + v) + Complex.exp w * Complex.exp u / z) *
              (Complex.exp w * (σ - 1) - Complex.exp w * Complex.exp u / z ^ 2) -
            Complex.exp (Complex.exp w * ((σ - 1) * z + v)) * (Complex.exp w * (σ - 1))) :=
      ((hd1.cexp.sub hd2.cexp).const_mul (Complex.exp w)⁻¹).deriv
    rw [hdF, hlam z hz, hdl z hz]
    have hexp_prod :
        Complex.exp (Complex.exp w * ((σ - 1) * z + v) + Complex.exp w * Complex.exp u / z) *
          Complex.exp (-Complex.exp w * Complex.exp u / z) =
        Complex.exp (Complex.exp w * ((σ - 1) * z + v)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hexp_lam :
        Complex.exp (Complex.exp w * ((σ - 1) * z + v + Complex.exp u * z⁻¹)) =
        Complex.exp (Complex.exp w * ((σ - 1) * z + v) + Complex.exp w * Complex.exp u / z) := by
      congr 1
      field_simp [hz0]
    rw [hexp_lam]
    calc (Complex.exp w)⁻¹ *
          (Complex.exp (Complex.exp w * ((σ - 1) * z + v) + Complex.exp w * Complex.exp u / z) *
              (Complex.exp w * (σ - 1) - Complex.exp w * Complex.exp u / z ^ 2) -
            Complex.exp (Complex.exp w * ((σ - 1) * z + v)) * (Complex.exp w * (σ - 1)))
        = (Complex.exp w)⁻¹ *
            (Complex.exp (Complex.exp w * ((σ - 1) * z + v) + Complex.exp w * Complex.exp u / z) *
                (Complex.exp w * (σ - 1) - Complex.exp w * Complex.exp u / z ^ 2) -
              Complex.exp (Complex.exp w * ((σ - 1) * z + v) + Complex.exp w * Complex.exp u / z) *
                Complex.exp (-Complex.exp w * Complex.exp u / z) *
                (Complex.exp w * (σ - 1))) := by
          rw [hexp_prod]
      _ = Complex.exp (Complex.exp w * ((σ - 1) * z + v) + Complex.exp w * Complex.exp u / z) *
            ((σ - 1) * (z - z * Complex.exp (-Complex.exp w * Complex.exp u / z)) -
              Complex.exp u / z) / z := by
          field_simp [hz0, Complex.exp_ne_zero w]
          ring
  rw [dIntegralSolYUniv_apply]
  have hcongr : (∮ z in C(0, 1),
        Complex.exp (Complex.exp w * evalCircle (lambdaSigma pt σ) z) *
          (@dite ℂ (z ∈ unitCircle) (Classical.dec _)
            (fun hp ↦ dLambdaSigma pt.u σ z hp X) (fun _ ↦ 0)) / z) =
      ∮ z in C(0, 1), deriv F z := by
    refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
    rw [← unitCircle_def] at hz
    rw [dite_eq_left hz, hF_deriv z hz]
  rw [hcongr, circleIntegral_deriv_eq_zero hF_an, mul_zero]

/-- **Remark 6.6 (`remark:monodromy`)**: Shifting `w ↦ w + 2πi` negates `dIntegralSolYUniv pt σ w`,
expressing the trivial monodromy `dy_σ(ζ e^{2πi}) = -dy_σ(ζ)`. -/
theorem dIntegralSolYUniv_monodromy (pt : WCoordM0) (σ w : ℂ) :
    dIntegralSolYUniv pt σ (w + 2 * Real.pi * Complex.I) = -dIntegralSolYUniv pt σ w := by
  refine LinearMap.ext fun X ↦ ?_
  rw [LinearMap.neg_apply, dIntegralSolYUniv_apply, dIntegralSolYUniv_apply]
  have h1 : Complex.exp ((w + 2 * Real.pi * Complex.I) / 2) = -Complex.exp (w / 2) := by
    rw [add_div, Complex.exp_add, show (2 * Real.pi * Complex.I : ℂ) / 2 = Real.pi * Complex.I by
      ring, Complex.exp_pi_mul_I, mul_neg_one]
  have h2 : Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [h1, h2]
  ring

end

end Papers.arxiv_2203_13142
