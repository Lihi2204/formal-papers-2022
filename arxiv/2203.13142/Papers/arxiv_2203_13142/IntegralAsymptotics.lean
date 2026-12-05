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

public import Papers.arxiv_2203_13142.SaddlePoint
public import Papers.arxiv_2203_13142.IntegralSolutions

import Papers.arxiv_2203_13142.CanonicalCoordinates

/-!
# Saddle-Point Asymptotics of the Integral Solutions

This module formalizes Section 6.4 (`prop:asymptoticsdysigma`) of Carlet–Hernández Iglesias
(`arXiv:2203.13142v1`), defining the asymptotic coefficients `asympCoeffCircle`,
`asympCoeffZero`, and `asympCoeffOne` along rays in `Σ ∪ {0, 1}` together with the Morse
saddle-point coefficient infrastructure `morseSaddleCoeff`, and proving Proposition 6.3 (the
all-orders Poincaré saddle-point asymptotic expansions of `dy_σ(ζ)` as `ζ → ∞` along steepest
descent rays).
-/

namespace Papers.arxiv_2203_13142

public section

open Complex Filter Metric Set TauCeti Topology MeasureTheory
open scoped Real

/-! ### 1. Morse saddle-point coefficients and local linearity helpers -/

private noncomputable def localMorseInv (f : ℂ → ℂ) (z' : ℂ) : ℂ → ℂ :=
  @dite (ℂ → ℂ) (AnalyticAt ℂ f z' ∧ deriv f z' = 0 ∧ deriv (deriv f) z' ≠ 0) (Classical.dec _)
    (fun h ↦ (exists_morse_sqrt_coord h.1 h.2.1 h.2.2).choose)
    (fun _ _ ↦ z')

private lemma localMorseInv_spec (f : ℂ → ℂ) (z' : ℂ) :
    AnalyticAt ℂ (localMorseInv f z') 0 ∧ localMorseInv f z' 0 = z' := by
  dsimp only [localMorseInv]
  by_cases h : AnalyticAt ℂ f z' ∧ deriv f z' = 0 ∧ deriv (deriv f) z' ≠ 0
  · rw [dite_eq_left h]
    obtain ⟨_, R, _, hR, _, _, _, _, hzInv_an, hzInv_0, _, _, _⟩ :=
      (exists_morse_sqrt_coord h.1 h.2.1 h.2.2).choose_spec
    exact ⟨hzInv_an 0 (Metric.mem_ball_self hR), hzInv_0⟩
  · rw [dite_eq_right h]
    exact ⟨analyticAt_const, rfl⟩

private lemma saddleCoeff_eq_localMorseInv {f g : ℂ → ℂ} {z' s_c : ℂ} (n : ℕ)
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0) :
    saddleCoeff f g z' s_c n =
      Complex.I * (-1 : ℂ) ^ n * Complex.Gamma ((n : ℂ) + 1 / 2) * (s_c ^ (2 * n + 1))⁻¹ *
        (iteratedDeriv (2 * n)
          (fun u ↦ g (localMorseInv f z' u) * deriv (localMorseInv f z') u) 0 /
          ((2 * n).factorial : ℂ)) := by
  have h : AnalyticAt ℂ f z' ∧ deriv f z' = 0 ∧ deriv (deriv f) z' ≠ 0 := ⟨hf, hf1, hf2⟩
  obtain ⟨_, R, _, hR, _, _, _, _, hzInv_an, hzInv_0, _, hzInv_right, _⟩ :=
    (exists_morse_sqrt_coord hf hf1 hf2).choose_spec
  have hinv_eq : localMorseInv f z' = (exists_morse_sqrt_coord hf hf1 hf2).choose := by
    dsimp only [localMorseInv]
    exact dite_eq_left h
  rw [hinv_eq]
  exact saddleCoeff_eq_iteratedDeriv n hf hf1 hf2 hzInv_0
    (hzInv_an 0 (Metric.mem_ball_self hR)).continuousAt
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR) fun u hu ↦ (hzInv_right u hu).1)

/-- Normalized Morse saddle-point coefficient `(2πi)⁻¹ d_k` defined via `localMorseInv` so that
it is unconditionally `ℂ`-linear in `g` near `z'`. -/
noncomputable def morseSaddleCoeff (f g : ℂ → ℂ) (z' s_c : ℂ) (k : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    (Complex.I * (-1 : ℂ) ^ k * Complex.Gamma ((k : ℂ) + 1 / 2) * (s_c ^ (2 * k + 1))⁻¹ *
      (iteratedDeriv (2 * k)
        (fun u ↦ g (localMorseInv f z' u) * deriv (localMorseInv f z') u) 0 /
        ((2 * k).factorial : ℂ)))

/-- Congruence in the integrand `g` on a neighborhood of `z'` for `morseSaddleCoeff`. -/
theorem morseSaddleCoeff_congr {f g₁ g₂ : ℂ → ℂ} {z' s_c : ℂ} (k : ℕ)
    (hg : g₁ =ᶠ[𝓝 z'] g₂) :
    morseSaddleCoeff f g₁ z' s_c k = morseSaddleCoeff f g₂ z' s_c k := by
  obtain ⟨hzInv_an, hzInv_0⟩ := localMorseInv_spec f z'
  have hcomp : (fun u ↦ g₁ (localMorseInv f z' u) * deriv (localMorseInv f z') u) =ᶠ[𝓝 0]
      (fun u ↦ g₂ (localMorseInv f z' u) * deriv (localMorseInv f z') u) := by
    have ht : Tendsto (localMorseInv f z') (𝓝 0) (𝓝 z') := by
      simpa only [hzInv_0] using hzInv_an.continuousAt.tendsto
    filter_upwards [ht.eventually hg] with u hu
    rw [hu]
  simp only [morseSaddleCoeff, hcomp.iteratedDeriv_eq (2 * k)]

/-- Additivity in analytic integrands `g₁, g₂` at `z'` for `morseSaddleCoeff`. -/
theorem morseSaddleCoeff_add {f g₁ g₂ : ℂ → ℂ} {z' s_c : ℂ} (k : ℕ)
    (hg₁ : AnalyticAt ℂ g₁ z') (hg₂ : AnalyticAt ℂ g₂ z') :
    morseSaddleCoeff f (fun z ↦ g₁ z + g₂ z) z' s_c k =
      morseSaddleCoeff f g₁ z' s_c k + morseSaddleCoeff f g₂ z' s_c k := by
  obtain ⟨hzInv_an, hzInv_0⟩ := localMorseInv_spec f z'
  have h1 : ContDiffAt ℂ (2 * k)
      (fun u ↦ g₁ (localMorseInv f z' u) * deriv (localMorseInv f z') u) 0 :=
    ((hg₁.comp_of_eq hzInv_an hzInv_0).mul hzInv_an.deriv).contDiffAt (n := (2 * k : ℕ))
  have h2 : ContDiffAt ℂ (2 * k)
      (fun u ↦ g₂ (localMorseInv f z' u) * deriv (localMorseInv f z') u) 0 :=
    ((hg₂.comp_of_eq hzInv_an hzInv_0).mul hzInv_an.deriv).contDiffAt (n := (2 * k : ℕ))
  have hfun : (fun u ↦ (g₁ (localMorseInv f z' u) + g₂ (localMorseInv f z' u)) *
      deriv (localMorseInv f z') u) =
      (fun u ↦ g₁ (localMorseInv f z' u) * deriv (localMorseInv f z') u) +
      (fun u ↦ g₂ (localMorseInv f z' u) * deriv (localMorseInv f z') u) := by
    ext u
    simp only [Pi.add_apply]
    ring
  simp only [morseSaddleCoeff, hfun, iteratedDeriv_add h1 h2]
  ring

/-- Scalar homogeneity in the integrand `g` for `morseSaddleCoeff`. -/
theorem morseSaddleCoeff_smul {f g : ℂ → ℂ} {z' s_c : ℂ} (k : ℕ) (c : ℂ) :
    morseSaddleCoeff f (fun z ↦ c * g z) z' s_c k = c * morseSaddleCoeff f g z' s_c k := by
  have hfun : (fun u ↦ (c * g (localMorseInv f z' u)) * deriv (localMorseInv f z') u) =
      c • (fun u ↦ g (localMorseInv f z' u) * deriv (localMorseInv f z') u) := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [morseSaddleCoeff, morseSaddleCoeff, hfun, iteratedDeriv_const_smul_field, smul_eq_mul]
  ring

/-- Identification `morseSaddleCoeff f g z' s_c k = (2πi)⁻¹ * saddleCoeff f g z' s_c k` at a
simple critical point `z'`. -/
theorem morseSaddleCoeff_eq_saddleCoeff {f g : ℂ → ℂ} {z' s_c : ℂ} (k : ℕ)
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0) :
    morseSaddleCoeff f g z' s_c k = (2 * Real.pi * Complex.I : ℂ)⁻¹ * saddleCoeff f g z' s_c k := by
  rw [morseSaddleCoeff, saddleCoeff_eq_localMorseInv k hf hf1 hf2]

/-- Residue representation of `morseSaddleCoeff` on sufficiently small circles around `z'`. -/
theorem morseSaddleCoeff_eq_residueAt {f g : ℂ → ℂ} {z' s_c : ℂ}
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0)
    (hg : AnalyticAt ℂ g z') (hs_c : s_c ^ 2 = deriv (deriv f) z' / 2) :
    ∃ ρ₀ > 0, ∀ (k : ℕ) (ρ : ℝ), ρ ∈ Ioo 0 ρ₀ →
      morseSaddleCoeff f g z' s_c k =
        (2 * Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)))⁻¹ *
          residueAt z' (fun z ↦ g z / (s_c * morseCoord f z' z) ^ (2 * k + 1)) ρ := by
  obtain ⟨ρ₀, hρ₀, hres⟩ := saddleCoeff_eq_residueAt hf hf1 hf2 hg hs_c
  refine ⟨ρ₀, hρ₀, fun k ρ hρ ↦ ?_⟩
  rw [morseSaddleCoeff_eq_saddleCoeff k hf hf1 hf2, hres k ρ hρ, inv_two_mul_gamma_half_sub_nat k]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]

/-- Local additivity of `dLambdaSigmaFun pt σ` in `𝓝 p` at `p ∈ unitCircle`. -/
theorem dLambdaSigmaFun_add_eventuallyEq (pt : WCoordM0) (σ : ℂ) (X Y : TodaWTangent)
    {p : ℂ} (hp : p ∈ unitCircle) :
    dLambdaSigmaFun pt σ (X + Y) =ᶠ[𝓝 p]
      fun z ↦ dLambdaSigmaFun pt σ X z + dLambdaSigmaFun pt σ Y z := by
  refine eventuallyEq_nhds_of_analyticAt_unitCircle hp
    (analyticAt_dLambdaSigmaFun pt σ (X + Y) hp)
    ((analyticAt_dLambdaSigmaFun pt σ X hp).add (analyticAt_dLambdaSigmaFun pt σ Y hp))
    fun z hz ↦ ?_
  simp only [dLambdaSigmaFun_eq_on_unitCircle pt σ _ hz, map_add]

/-- Local scalar homogeneity of `dLambdaSigmaFun pt σ` in `𝓝 p` at `p ∈ unitCircle`. -/
theorem dLambdaSigmaFun_smul_eventuallyEq (pt : WCoordM0) (σ c : ℂ) (X : TodaWTangent)
    {p : ℂ} (hp : p ∈ unitCircle) :
    dLambdaSigmaFun pt σ (c • X) =ᶠ[𝓝 p] fun z ↦ c * dLambdaSigmaFun pt σ X z := by
  refine eventuallyEq_nhds_of_analyticAt_unitCircle hp
    (analyticAt_dLambdaSigmaFun pt σ (c • X) hp)
    (analyticAt_const.mul (analyticAt_dLambdaSigmaFun pt σ X hp))
    fun z hz ↦ ?_
  simp only [dLambdaSigmaFun_eq_on_unitCircle pt σ _ hz, map_smul, smul_eq_mul]

/-! ### 2. Asymptotic coefficient covectors (§6.4, Eq. (6.5)–(6.7)) -/

/-- Asymptotic coefficient `r_p^k` at a critical point `p ∈ unitCircle` of `λ_{σ(p)}`
(Eq. (6.5)). -/
noncomputable def asympCoeffCircle (pt : WCoordM0) (p : ℂ) (hp : p ∈ unitCircle)
    (s_c : ℂ) (k : ℕ) : TodaCotangent where
  toFun X :=
    morseSaddleCoeff (lambdaSigmaFun pt (evalCircle (wCoordSigma pt) p))
      (fun z ↦ dLambdaSigmaFun pt (evalCircle (wCoordSigma pt) p) X z / z) p s_c k
  map_add' X Y := by
    have hz0 : p ≠ 0 := ne_zero_of_mem_unitCircle hp
    have hcongr : (fun z ↦ dLambdaSigmaFun pt (evalCircle (wCoordSigma pt) p) (X + Y) z / z) =ᶠ[𝓝 p]
        (fun z ↦ dLambdaSigmaFun pt (evalCircle (wCoordSigma pt) p) X z / z +
          dLambdaSigmaFun pt (evalCircle (wCoordSigma pt) p) Y z / z) := by
      filter_upwards [dLambdaSigmaFun_add_eventuallyEq pt (evalCircle (wCoordSigma pt) p) X Y hp]
        with z hz
      rw [hz, add_div]
    rw [morseSaddleCoeff_congr k hcongr]
    exact morseSaddleCoeff_add k
      ((analyticAt_dLambdaSigmaFun pt _ X hp).fun_div analyticAt_id hz0)
      ((analyticAt_dLambdaSigmaFun pt _ Y hp).fun_div analyticAt_id hz0)
  map_smul' c X := by
    have hcongr : (fun z ↦ dLambdaSigmaFun pt (evalCircle (wCoordSigma pt) p) (c • X) z / z) =ᶠ[𝓝 p]
        (fun z ↦ c * (dLambdaSigmaFun pt (evalCircle (wCoordSigma pt) p) X z / z)) := by
      filter_upwards [dLambdaSigmaFun_smul_eventuallyEq pt (evalCircle (wCoordSigma pt) p) c X hp]
        with z hz
      rw [hz]
      ring
    rw [morseSaddleCoeff_congr k hcongr, morseSaddleCoeff_smul, RingHom.id_apply, smul_eq_mul]

/-- Pointwise evaluation of `asympCoeffCircle`. -/
@[simp] theorem asympCoeffCircle_apply (pt : WCoordM0) (p : ℂ) (hp : p ∈ unitCircle)
    (s_c : ℂ) (k : ℕ) (X : TodaWTangent) :
    asympCoeffCircle pt p hp s_c k X =
      morseSaddleCoeff (lambdaSigmaFun pt (evalCircle (wCoordSigma pt) p))
        (fun z ↦ dLambdaSigmaFun pt (evalCircle (wCoordSigma pt) p) X z / z) p s_c k :=
  (rfl)

/-- Asymptotic coefficient `r_{z_j}^k` at an exterior critical point `z_j ∈ lambdaCritSet pt`
(`σ = 0`, Eq. (6.6)). -/
noncomputable def asympCoeffZero (pt : WCoordM0) (z_j : ℂ) (hz_j : z_j ∈ lambdaCritSet pt)
    (s_c : ℂ) (k : ℕ) : TodaCotangent where
  toFun X :=
    -morseSaddleCoeff (fun z ↦ -evalLambda pt z) (fun z ↦ dLambdaFun pt X z / z) z_j s_c k
  map_add' X Y := by
    have hgt : 1 < ‖z_j‖ := lambdaCritSet_subset_one_lt_norm pt z_j hz_j
    have hz0 : z_j ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hgt
      linarith
    have hcongr : (fun z ↦ dLambdaFun pt (X + Y) z / z) =ᶠ[𝓝 z_j]
        (fun z ↦ dLambdaFun pt X z / z + dLambdaFun pt Y z / z) := by
      have hmem : {z : ℂ | 1 < ‖z‖} ∈ 𝓝 z_j :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
      filter_upwards [hmem] with z hz
      rw [dLambdaFun_add_on_exterior pt X Y hz.le, add_div]
    rw [morseSaddleCoeff_congr k hcongr,
      morseSaddleCoeff_add (g₁ := fun z ↦ dLambdaFun pt X z / z)
        (g₂ := fun z ↦ dLambdaFun pt Y z / z) k
        ((analyticOnNhd_dLambdaFun pt X z_j hgt.le).fun_div analyticAt_id hz0)
        ((analyticOnNhd_dLambdaFun pt Y z_j hgt.le).fun_div analyticAt_id hz0)]
    ring
  map_smul' c X := by
    have hgt : 1 < ‖z_j‖ := lambdaCritSet_subset_one_lt_norm pt z_j hz_j
    have hcongr : (fun z ↦ dLambdaFun pt (c • X) z / z) =ᶠ[𝓝 z_j]
        (fun z ↦ c * (dLambdaFun pt X z / z)) := by
      have hmem : {z : ℂ | 1 < ‖z‖} ∈ 𝓝 z_j :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
      filter_upwards [hmem] with z hz
      rw [dLambdaFun_smul_on_exterior pt c X hz.le]
      ring
    rw [morseSaddleCoeff_congr k hcongr, morseSaddleCoeff_smul, RingHom.id_apply, smul_eq_mul]
    ring

/-- Pointwise evaluation of `asympCoeffZero`. -/
@[simp] theorem asympCoeffZero_apply (pt : WCoordM0) (z_j : ℂ) (hz_j : z_j ∈ lambdaCritSet pt)
    (s_c : ℂ) (k : ℕ) (X : TodaWTangent) :
    asympCoeffZero pt z_j hz_j s_c k X =
      -morseSaddleCoeff (fun z ↦ -evalLambda pt z) (fun z ↦ dLambdaFun pt X z / z) z_j s_c k :=
  (rfl)

/-- Asymptotic coefficient `r_{\bar z_j}^k` at an interior critical point
`z_j ∈ barLambdaCritSet pt` (`σ = 1`, Eq. (6.7)). -/
noncomputable def asympCoeffOne (pt : WCoordM0) (z_j : ℂ) (hz_j : z_j ∈ barLambdaCritSet pt)
    (s_c : ℂ) (k : ℕ) : TodaCotangent where
  toFun X := morseSaddleCoeff (evalBarLambda pt) (fun z ↦ dBarLambdaFun pt X z / z) z_j s_c k
  map_add' X Y := by
    have hz0 : z_j ≠ 0 := (mem_barLambdaCritSet_iff.mp hz_j).1
    have hlt : ‖z_j‖ < 1 := (barLambdaCritSet_subset_norm_lt_one pt z_j hz_j).2
    have hcongr : (fun z ↦ dBarLambdaFun pt (X + Y) z / z) =ᶠ[𝓝 z_j]
        (fun z ↦ dBarLambdaFun pt X z / z + dBarLambdaFun pt Y z / z) := by
      have hmem : {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} ∈ 𝓝 z_j :=
        (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz0, hlt⟩
      filter_upwards [hmem] with z hz
      rw [dBarLambdaFun_add_on_puncturedDisc pt X Y
        ⟨mem_closedUnitDisc_iff.mpr hz.2.le, hz.1⟩, add_div]
    rw [morseSaddleCoeff_congr k hcongr]
    exact morseSaddleCoeff_add (g₁ := fun z ↦ dBarLambdaFun pt X z / z)
      (g₂ := fun z ↦ dBarLambdaFun pt Y z / z) k
      ((analyticOnNhd_dBarLambdaFun pt X z_j
        ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩).fun_div analyticAt_id hz0)
      ((analyticOnNhd_dBarLambdaFun pt Y z_j
        ⟨mem_closedUnitDisc_iff.mpr hlt.le, hz0⟩).fun_div analyticAt_id hz0)
  map_smul' c X := by
    have hz0 : z_j ≠ 0 := (mem_barLambdaCritSet_iff.mp hz_j).1
    have hlt : ‖z_j‖ < 1 := (barLambdaCritSet_subset_norm_lt_one pt z_j hz_j).2
    have hcongr : (fun z ↦ dBarLambdaFun pt (c • X) z / z) =ᶠ[𝓝 z_j]
        (fun z ↦ c * (dBarLambdaFun pt X z / z)) := by
      have hmem : {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} ∈ 𝓝 z_j :=
        (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz0, hlt⟩
      filter_upwards [hmem] with z hz
      rw [dBarLambdaFun_smul_on_puncturedDisc pt c X
        ⟨mem_closedUnitDisc_iff.mpr hz.2.le, hz.1⟩]
      ring
    rw [morseSaddleCoeff_congr k hcongr, morseSaddleCoeff_smul, RingHom.id_apply, smul_eq_mul]

/-- Pointwise evaluation of `asympCoeffOne`. -/
@[simp] theorem asympCoeffOne_apply (pt : WCoordM0) (z_j : ℂ) (hz_j : z_j ∈ barLambdaCritSet pt)
    (s_c : ℂ) (k : ℕ) (X : TodaWTangent) :
    asympCoeffOne pt z_j hz_j s_c k X =
      morseSaddleCoeff (evalBarLambda pt) (fun z ↦ dBarLambdaFun pt X z / z) z_j s_c k :=
  (rfl)

/-! ### 3. Proposition 6.3 (`prop:asymptoticsdysigma`): Saddle-point asymptotics -/

private lemma circleIntegral_eq_interval_symm (F : ℂ → ℂ) {p : ℂ} (hp : p ∈ unitCircle) :
    (∮ z in C(0, 1), F z) =
      ∫ t in (-Real.pi)..Real.pi, F (p * Complex.exp (Complex.I * t)) * (Complex.I * p *
        Complex.exp (Complex.I * t)) := by
  let θ₀ : ℝ := Complex.arg p
  have hθ₀ : Complex.exp ((θ₀ : ℂ) * Complex.I) = p := by
    simpa [θ₀, mem_unitCircle_iff.mp hp] using Complex.norm_mul_exp_arg_mul_I p
  have hper : Function.Periodic (fun t : ℝ ↦
      deriv (circleMap 0 1) t • F (circleMap 0 1 t)) (2 * Real.pi) := by
    intro t
    have hcm : circleMap 0 1 (t + 2 * Real.pi) = circleMap 0 1 t := by
      simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
    have hdcm : deriv (circleMap 0 1) (t + 2 * Real.pi) = deriv (circleMap 0 1) t := by
      rw [deriv_circleMap, deriv_circleMap, hcm]
    dsimp only
    rw [hcm, hdcm]
  rw [circleIntegral]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) (θ₀ - Real.pi)
  have hper_pi : (∫ t in (-Real.pi)..(-Real.pi + 2 * Real.pi),
      deriv (circleMap 0 1) t • F (circleMap 0 1 t)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 1) t • F (circleMap 0 1 t) := by
    have := hper.intervalIntegral_add_eq (-Real.pi) 0
    simpa [zero_add] using this
  have hsub1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hsub2 : θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi := by ring
  rw [hsub1] at hshift hper_pi
  rw [hsub2] at hshift
  have hc := intervalIntegral.integral_comp_add_right
    (fun t : ℝ ↦ deriv (circleMap 0 1) t • F (circleMap 0 1 t)) θ₀
    (a := -Real.pi) (b := Real.pi)
  rw [show -Real.pi + θ₀ = θ₀ - Real.pi by ring,
    show Real.pi + θ₀ = θ₀ + Real.pi by ring] at hc
  rw [← hper_pi, hshift, ← hc]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hcm_eq : circleMap 0 1 (t + θ₀) = p * Complex.exp (Complex.I * t) := by
    have ht : ((t + θ₀ : ℝ) : ℂ) * Complex.I = (θ₀ : ℂ) * Complex.I + Complex.I * (t : ℂ) := by
      push_cast
      ring
    simp only [circleMap, zero_add, ht, Complex.exp_add, hθ₀, Complex.ofReal_one, one_mul]
  rw [deriv_circleMap, hcm_eq, smul_eq_mul]
  ring

private lemma exp_half_log_add_I_mul {r : ℝ} (hr : 0 < r) (ψ : ℝ) :
    Complex.exp ((Real.log r + Complex.I * ψ) / 2) =
      (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2) := by
  have hsq : Real.exp (Real.log r / 2) = Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, mul_one_div]
  rw [add_div, Complex.exp_add,
    show (Real.log r : ℂ) / 2 = ((Real.log r / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, hsq]

private lemma exp_log_add_I_mul {r : ℝ} (hr : 0 < r) (ψ : ℝ) :
    Complex.exp (Real.log r + Complex.I * ψ) = (r : ℂ) * Complex.exp (Complex.I * ψ) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

/-- **Proposition 6.3 (`prop:asymptoticsdysigma`, `σ ∈ Σ`, Eq. (6.5))**:
Along any ray `ζ = r e^{iψ}` (`r → +∞`) where `Re(e^{iψ} λ_{σ(p)})` attains its strict maximum on
`unitCircle` at `p`, `dy_{σ(p)}(ζ)` admits the all-orders Poincaré saddle-point expansion with
coefficients `asympCoeffCircle`. -/
theorem asymptotics_dIntegralSolY_circle (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle)
    {s_c : ℂ} {ψ : ℝ} (X : TodaWTangent)
    (hs_c : s_c ^ 2 = deriv (deriv (lambdaSigmaFun pt (evalCircle (wCoordSigma pt) p))) p / 2)
    (hmax : ∀ t ∈ Icc (-Real.pi) Real.pi, t ≠ 0 →
      (Complex.exp (Complex.I * ψ) *
        lambdaSigmaFun pt (evalCircle (wCoordSigma pt) p)
          (p * Complex.exp (Complex.I * t))).re <
      (Complex.exp (Complex.I * ψ) * continuousU pt p).re)
    (hdesc : (Complex.exp (Complex.I * ψ) *
      deriv (deriv (lambdaSigmaFun pt (evalCircle (wCoordSigma pt) p))) p *
        (Complex.I * p) ^ 2).re < 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun n (r : ℝ) ↦ (((r : ℂ) * Complex.exp (Complex.I * ψ)) ^ n)⁻¹)
        (fun r ↦ Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * continuousU pt p) *
          dIntegralSolYUniv pt (evalCircle (wCoordSigma pt) p)
            (Real.log r + Complex.I * ψ) X)
        (fun k ↦ asympCoeffCircle pt p hp (ε * s_c) k X) := by
  let σ : ℂ := evalCircle (wCoordSigma pt) p
  let f : ℂ → ℂ := lambdaSigmaFun pt σ
  let g : ℂ → ℂ := fun z ↦ dLambdaSigmaFun pt σ X z / z
  let γ : ℝ → ℂ := fun t ↦ p * Complex.exp (Complex.I * t)
  obtain ⟨hf_an, hf_eq⟩ := lambdaSigmaFun_spec pt σ
  have hfp : f p = continuousU pt p := by
    dsimp only [f]
    rw [hf_eq p hp, ← continuousU_apply]
  have hf1 : deriv f p = 0 := by
    rw [deriv_lambdaSigmaFun_eq pt σ hp, evalCircle_derivCircle_lambdaSigma_crit pt hp]
  have hf2 : deriv (deriv f) p ≠ 0 := by
    intro h0
    dsimp only [f] at h0
    rw [h0, mul_zero, zero_mul, Complex.zero_re] at hdesc
    exact lt_irrefl 0 hdesc
  have hγ_deriv : ∀ t : ℝ, deriv γ t = Complex.I * p * Complex.exp (Complex.I * t) := by
    intro t
    have hd_c : HasDerivAt (fun z : ℂ ↦ p * Complex.exp (Complex.I * z))
        (p * (Complex.exp (Complex.I * (t : ℂ)) * (Complex.I * 1))) (t : ℂ) :=
      (((hasDerivAt_id (t : ℂ)).const_mul Complex.I).cexp).const_mul p
    rw [hd_c.comp_ofReal.deriv]
    ring
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ'0 : deriv γ 0 = Complex.I * p := by simp [hγ_deriv 0]
  have hγ'_ne : deriv γ 0 ≠ 0 :=
    hγ'0 ▸ mul_ne_zero Complex.I_ne_zero (ne_zero_of_mem_unitCircle hp)
  have hγ_diff : ContDiffOn ℝ 1 γ (Icc (-Real.pi) Real.pi) :=
    (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)).contDiffOn
  have hγ_mem : γ '' Icc (-Real.pi) Real.pi ⊆ {z : ℂ | AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z} := by
    rintro _ ⟨t, _, rfl⟩
    have ht : γ t ∈ unitCircle := by
      rw [mem_unitCircle_iff, norm_mul, mem_unitCircle_iff.mp hp, one_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    exact ⟨hf_an _ ht, (analyticAt_dLambdaSigmaFun pt σ X ht).fun_div analyticAt_id
      (ne_zero_of_mem_unitCircle ht)⟩
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z}
  have hU : IsOpen U := (isOpen_analyticAt ℂ f).inter (isOpen_analyticAt ℂ g)
  obtain ⟨ε, hε, hexp⟩ := saddlepoint_steepestDescent hU ⟨hf_an p hp,
    (analyticAt_dLambdaSigmaFun pt σ X hp).fun_div analyticAt_id (ne_zero_of_mem_unitCircle hp)⟩
    (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.2) hf1 hf2 hs_c
    (by linarith [Real.pi_pos] : -Real.pi < 0) Real.pi_pos hγ_diff
    hγ_mem hγ0 hγ'_ne (fun t ht hne ↦ by rw [hfp]; exact hmax t ht hne) (by rw [hγ'0]; exact hdesc)
  have hε_sq : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  have hscale := hexp.const_smul (ε * (2 * Real.pi * Complex.I : ℂ)⁻¹)
  have hcoeff : ∀ k : ℕ,
      (ε * (2 * Real.pi * Complex.I : ℂ)⁻¹) • saddleCoeff f g p s_c k =
        asympCoeffCircle pt p hp (ε * s_c) k X := by
    intro k
    simp only [smul_eq_mul, asympCoeffCircle_apply]
    rw [morseSaddleCoeff_eq_saddleCoeff k (hf_an p hp) hf1 hf2]
    have hneg : saddleCoeff f g p (ε * s_c) k = ε * saddleCoeff f g p s_c k := by
      rcases hε with rfl | rfl
      · simp
      · simp [saddleCoeff_neg_sqrt]
    rw [hneg]
    ring
  have heq_r : (fun r : ℝ ↦
        (ε * (2 * Real.pi * Complex.I : ℂ)⁻¹) •
          ((ε * (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2)) *
            Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * f p) *
            ∫ t in (-Real.pi)..Real.pi,
              Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f (γ t)) *
                g (γ t) * deriv γ t)) =ᶠ[atTop]
      fun r : ℝ ↦ Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * continuousU pt p) *
        dIntegralSolYUniv pt σ (Real.log r + Complex.I * ψ) X := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hlog := exp_half_log_add_I_mul hr ψ
    have hexp_w := exp_log_add_I_mul hr ψ
    have hci : (∮ z in C(0, 1),
          Complex.exp (Complex.exp (Real.log r + Complex.I * ψ) * lambdaSigmaFun pt σ z) *
            dLambdaSigmaFun pt σ X z / z) =
        ∫ t in (-Real.pi)..Real.pi,
          Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f (γ t)) *
            g (γ t) * deriv γ t := by
      rw [circleIntegral_eq_interval_symm _ hp]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hγ_deriv t, hexp_w]
      dsimp only [f, g, γ]
      ring
    simp only [smul_eq_mul, dIntegralSolYUniv_apply_fun]
    rw [hci, hlog, hfp]
    calc (ε * (2 * Real.pi * Complex.I : ℂ)⁻¹) *
          ((ε * (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2)) *
            Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * continuousU pt p) *
            ∫ t in (-Real.pi)..Real.pi,
              Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f (γ t)) *
                g (γ t) * deriv γ t)
        = (ε ^ 2) * (Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * continuousU pt p) *
            ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2) *
              (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∫ t in (-Real.pi)..Real.pi,
                Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f (γ t)) * g (γ t) *
                  deriv γ t)) := by ring
      _ = Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * continuousU pt p) *
            ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2) *
              (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∫ t in (-Real.pi)..Real.pi,
                Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f (γ t)) * g (γ t) *
                  deriv γ t) := by rw [hε_sq, one_mul]
  exact ⟨ε, hε, fun N ↦ ((hscale N).congr_coeff fun k _ ↦ hcoeff k).congr_left heq_r⟩

/-- **Proposition 6.3 (`prop:asymptoticsdysigma`, `σ = 0`, Eq. (6.6))**:
Along any ray `ζ = r e^{iψ}` (`r → +∞`) where `unitCircle` deforms in `{1 ≤ ‖z‖}` to a
steepest-descent contour through `z_j ∈ lambdaCritSet pt`, `dy_0(ζ)` admits the Poincaré asymptotic
expansion with coefficients `asympCoeffZero`. -/
theorem asymptotics_dIntegralSolY_zero (pt : WCoordM0) {z_j : ℂ} (hz_j : z_j ∈ lambdaCritSet pt)
    {s_c : ℂ} {γ : ℝ → ℂ} {a t₀ b ψ : ℝ} (X : TodaWTangent)
    (hs_c : s_c ^ 2 = deriv (deriv (fun z ↦ -evalLambda pt z)) z_j / 2)
    (hat₀ : a < t₀) (ht₀b : t₀ < b) (hγ_diff : ContDiffOn ℝ 1 γ (Icc a b))
    (hγ_mem : γ '' Icc a b ⊆ {z : ℂ | 1 ≤ ‖z‖}) (hγ_t₀ : γ t₀ = z_j)
    (hγ'_ne : deriv γ t₀ ≠ 0)
    (hhom : ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z : ℂ | 1 ≤ ‖z‖} →
      (∫ t in a..b, H (γ t) * deriv γ t) = ∮ z in C(0, 1), H z)
    (hmax : ∀ t ∈ Icc a b, t ≠ t₀ →
      (Complex.exp (Complex.I * ψ) * (-evalLambda pt (γ t))).re <
        (Complex.exp (Complex.I * ψ) * critValU pt z_j).re)
    (hdesc : (Complex.exp (Complex.I * ψ) *
      deriv (deriv (fun z ↦ -evalLambda pt z)) z_j * deriv γ t₀ ^ 2).re < 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun n (r : ℝ) ↦ (((r : ℂ) * Complex.exp (Complex.I * ψ)) ^ n)⁻¹)
        (fun r ↦ Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValU pt z_j) *
          dIntegralSolYUniv pt 0 (Real.log r + Complex.I * ψ) X)
        (fun k ↦ asympCoeffZero pt z_j hz_j (ε * s_c) k X) := by
  let f : ℂ → ℂ := fun z ↦ -evalLambda pt z
  let g : ℂ → ℂ := fun z ↦ dLambdaFun pt X z / z
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z}
  have hU : IsOpen U := (isOpen_analyticAt ℂ f).inter (isOpen_analyticAt ℂ g)
  have hsubU : {z : ℂ | 1 ≤ ‖z‖} ⊆ U := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      simp only [h0, Set.mem_ofPred_eq, norm_zero] at hz
      linarith
    exact ⟨(analyticOnNhd_evalLambda pt z hz).neg,
      (analyticOnNhd_dLambdaFun pt X z hz).fun_div analyticAt_id hz0⟩
  have hf1 : deriv f z_j = 0 := by
    have h1 : deriv f z_j = -deriv (evalLambda pt) z_j := deriv.neg
    rw [h1, (mem_lambdaCritSet_iff.mp hz_j).2, neg_zero]
  have hf2 : deriv (deriv f) z_j ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul, Complex.zero_re] at hdesc
    exact lt_irrefl 0 hdesc
  have hf_crit : f z_j = critValU pt z_j := (critValU_apply pt z_j).symm
  obtain ⟨ε, hε, hexp⟩ := saddlepoint_steepestDescent hU
    (hsubU (mem_lambdaCritSet_iff.mp hz_j).1)
    (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.2) hf1 hf2 hs_c hat₀ ht₀b hγ_diff (hγ_mem.trans hsubU)
    hγ_t₀ hγ'_ne (fun t ht hne ↦ by rw [hf_crit]; exact hmax t ht hne) hdesc
  have hε_sq : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  have hscale := hexp.const_smul (-ε * (2 * Real.pi * Complex.I : ℂ)⁻¹)
  have hcoeff : ∀ k : ℕ,
      (-ε * (2 * Real.pi * Complex.I : ℂ)⁻¹) • saddleCoeff f g z_j s_c k =
        asympCoeffZero pt z_j hz_j (ε * s_c) k X := by
    intro k
    simp only [smul_eq_mul, asympCoeffZero_apply]
    rw [morseSaddleCoeff_eq_saddleCoeff k (hsubU (mem_lambdaCritSet_iff.mp hz_j).1).1 hf1 hf2]
    have hneg : saddleCoeff f g z_j (ε * s_c) k = ε * saddleCoeff f g z_j s_c k := by
      rcases hε with rfl | rfl
      · simp
      · simp [saddleCoeff_neg_sqrt]
    rw [hneg]
    ring
  have heq_r : (fun r : ℝ ↦
        (-ε * (2 * Real.pi * Complex.I : ℂ)⁻¹) •
          ((ε * (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2)) *
            Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z_j) *
            ∫ t in a..b,
              Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f (γ t)) *
                g (γ t) * deriv γ t)) =ᶠ[atTop]
      fun r : ℝ ↦ Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValU pt z_j) *
        dIntegralSolYUniv pt 0 (Real.log r + Complex.I * ψ) X := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hlog := exp_half_log_add_I_mul hr ψ
    have hexp_w := exp_log_add_I_mul hr ψ
    have hhom_r := hhom (fun z ↦
      Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z) (fun z hz ↦
      ((analyticAt_const.mul (hsubU hz).1).cexp).mul (hsubU hz).2)
    have hci : (∮ z in C(0, 1),
          Complex.exp (Complex.exp (Real.log r + Complex.I * ψ) * evalCircle (lambdaSigma pt 0) z) *
            (@dite ℂ (z ∈ unitCircle) (Classical.dec _)
              (fun hp ↦ dLambdaSigma pt.u 0 z hp X) (fun _ ↦ 0)) / z) =
        -(∮ z in C(0, 1),
          Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z) := by
      rw [show -(∮ z in C(0, 1),
            Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z) =
          (-1 : ℂ) * ∮ z in C(0, 1),
            Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z by ring,
        ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [← unitCircle_def] at hz
      have hlam0 : evalCircle (lambdaSigma pt 0) z = f z := by
        rw [lambdaSigma_def, zero_smul, zero_sub, neg_one_smul, zero_add, evalCircle_neg,
          ← evalLambda_eq_evalCircle pt hz]
      have hdl0 : dLambdaSigma pt.u 0 z hz X = -dLambdaFun pt X z := by
        rw [dLambdaFun_eq_on_exterior pt X (mem_unitCircle_iff.mp hz).ge,
          dLambda_unitCircle_eq pt.u hz, LinearMap.neg_apply, neg_neg]
      rw [dite_eq_left hz, hlam0, hdl0, hexp_w]
      dsimp only [g]
      ring
    simp only [smul_eq_mul, dIntegralSolYUniv_apply]
    rw [hhom_r, hci, hlog, hf_crit]
    calc (-ε * (2 * Real.pi * Complex.I : ℂ)⁻¹) *
          ((ε * (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2)) *
            Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValU pt z_j) *
            ∮ z in C(0, 1), Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z)
        = (ε ^ 2) * (Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValU pt z_j) *
            ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2) *
              (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              -(∮ z in C(0, 1),
                Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z))) := by ring
      _ = Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValU pt z_j) *
            ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2) *
              (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              -(∮ z in C(0, 1),
                Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z)) := by
          rw [hε_sq, one_mul]
  exact ⟨ε, hε, fun N ↦ ((hscale N).congr_coeff fun k _ ↦ hcoeff k).congr_left heq_r⟩

/-- **Proposition 6.3 (`prop:asymptoticsdysigma`, `σ = 1`, Eq. (6.7))**:
Along any ray `ζ = r e^{iψ}` (`r → +∞`) where `unitCircle` deforms in `closedUnitDisc \ {0}` to a
steepest-descent contour through `z_j ∈ barLambdaCritSet pt`, `dy_1(ζ)` admits the Poincaré
asymptotic expansion with coefficients `asympCoeffOne`. -/
theorem asymptotics_dIntegralSolY_one (pt : WCoordM0) {z_j : ℂ} (hz_j : z_j ∈ barLambdaCritSet pt)
    {s_c : ℂ} {γ : ℝ → ℂ} {a t₀ b ψ : ℝ} (X : TodaWTangent)
    (hs_c : s_c ^ 2 = deriv (deriv (evalBarLambda pt)) z_j / 2)
    (hat₀ : a < t₀) (ht₀b : t₀ < b) (hγ_diff : ContDiffOn ℝ 1 γ (Icc a b))
    (hγ_mem : γ '' Icc a b ⊆ closedUnitDisc \ {0}) (hγ_t₀ : γ t₀ = z_j)
    (hγ'_ne : deriv γ t₀ ≠ 0)
    (hhom : ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedUnitDisc \ {0}) →
      (∫ t in a..b, H (γ t) * deriv γ t) = ∮ z in C(0, 1), H z)
    (hmax : ∀ t ∈ Icc a b, t ≠ t₀ →
      (Complex.exp (Complex.I * ψ) * evalBarLambda pt (γ t)).re <
        (Complex.exp (Complex.I * ψ) * critValBarU pt z_j).re)
    (hdesc : (Complex.exp (Complex.I * ψ) *
      deriv (deriv (evalBarLambda pt)) z_j * deriv γ t₀ ^ 2).re < 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun n (r : ℝ) ↦ (((r : ℂ) * Complex.exp (Complex.I * ψ)) ^ n)⁻¹)
        (fun r ↦ Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValBarU pt z_j) *
          dIntegralSolYUniv pt 1 (Real.log r + Complex.I * ψ) X)
        (fun k ↦ asympCoeffOne pt z_j hz_j (ε * s_c) k X) := by
  let f : ℂ → ℂ := evalBarLambda pt
  let g : ℂ → ℂ := fun z ↦ dBarLambdaFun pt X z / z
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z}
  have hU : IsOpen U := (isOpen_analyticAt ℂ f).inter (isOpen_analyticAt ℂ g)
  have hsubU : closedUnitDisc \ {0} ⊆ U := fun z hz ↦
    ⟨analyticOnNhd_evalBarLambda pt z hz,
      (analyticOnNhd_dBarLambdaFun pt X z hz).fun_div analyticAt_id hz.2⟩
  have hmem_j : z_j ∈ closedUnitDisc \ {0} :=
    ⟨mem_closedUnitDisc_iff.mpr (mem_barLambdaCritSet_iff.mp hz_j).2.1,
      (mem_barLambdaCritSet_iff.mp hz_j).1⟩
  have hf1 : deriv f z_j = 0 := (mem_barLambdaCritSet_iff.mp hz_j).2.2
  have hf2 : deriv (deriv f) z_j ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul, Complex.zero_re] at hdesc
    exact lt_irrefl 0 hdesc
  have hf_crit : f z_j = critValBarU pt z_j := (critValBarU_apply pt z_j).symm
  obtain ⟨ε, hε, hexp⟩ := saddlepoint_steepestDescent hU (hsubU hmem_j)
    (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.2) hf1 hf2 hs_c hat₀ ht₀b hγ_diff (hγ_mem.trans hsubU)
    hγ_t₀ hγ'_ne (fun t ht hne ↦ by rw [hf_crit]; exact hmax t ht hne) hdesc
  have hε_sq : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  have hscale := hexp.const_smul (ε * (2 * Real.pi * Complex.I : ℂ)⁻¹)
  have hcoeff : ∀ k : ℕ,
      (ε * (2 * Real.pi * Complex.I : ℂ)⁻¹) • saddleCoeff f g z_j s_c k =
        asympCoeffOne pt z_j hz_j (ε * s_c) k X := by
    intro k
    simp only [smul_eq_mul, asympCoeffOne_apply]
    rw [morseSaddleCoeff_eq_saddleCoeff k (hsubU hmem_j).1 hf1 hf2]
    have hneg : saddleCoeff f g z_j (ε * s_c) k = ε * saddleCoeff f g z_j s_c k := by
      rcases hε with rfl | rfl
      · simp
      · simp [saddleCoeff_neg_sqrt]
    rw [hneg]
    ring
  have heq_r : (fun r : ℝ ↦
        (ε * (2 * Real.pi * Complex.I : ℂ)⁻¹) •
          ((ε * (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2)) *
            Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z_j) *
            ∫ t in a..b,
              Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f (γ t)) *
                g (γ t) * deriv γ t)) =ᶠ[atTop]
      fun r : ℝ ↦ Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValBarU pt z_j) *
        dIntegralSolYUniv pt 1 (Real.log r + Complex.I * ψ) X := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hlog := exp_half_log_add_I_mul hr ψ
    have hexp_w := exp_log_add_I_mul hr ψ
    have hhom_r := hhom (fun z ↦
      Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z) (fun z hz ↦
      ((analyticAt_const.mul (hsubU hz).1).cexp).mul (hsubU hz).2)
    have hci : (∮ z in C(0, 1),
          Complex.exp (Complex.exp (Real.log r + Complex.I * ψ) * evalCircle (lambdaSigma pt 1) z) *
            (@dite ℂ (z ∈ unitCircle) (Classical.dec _)
              (fun hp ↦ dLambdaSigma pt.u 1 z hp X) (fun _ ↦ 0)) / z) =
        ∮ z in C(0, 1),
          Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [← unitCircle_def] at hz
      have hlam1 : evalCircle (lambdaSigma pt 1) z = f z := by
        rw [lambdaSigma_def, one_smul, sub_self, zero_smul, add_zero,
          ← evalBarLambda_eq_evalCircle pt hz]
      have hdl1 : dLambdaSigma pt.u 1 z hz X = dBarLambdaFun pt X z := by
        rw [dBarLambdaFun_eq_on_puncturedDisc pt X
          ⟨ne_zero_of_mem_unitCircle hz, (mem_unitCircle_iff.mp hz).le⟩,
          dBarLambda_unitCircle_eq pt.u hz]
      rw [dite_eq_left hz, hlam1, hdl1, hexp_w]
      dsimp only [g]
      ring
    simp only [smul_eq_mul, dIntegralSolYUniv_apply]
    rw [hhom_r, hci, hlog, hf_crit]
    calc (ε * (2 * Real.pi * Complex.I : ℂ)⁻¹) *
          ((ε * (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2)) *
            Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValBarU pt z_j) *
            ∮ z in C(0, 1), Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z)
        = (ε ^ 2) * (Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValBarU pt z_j) *
            ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2) *
              (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z in C(0, 1),
                Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z)) := by ring
      _ = Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * ψ)) * critValBarU pt z_j) *
            ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * ψ / 2) *
              (2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z in C(0, 1),
                Complex.exp (((r : ℂ) * Complex.exp (Complex.I * ψ)) * f z) * g z) := by
          rw [hε_sq, one_mul]
  exact ⟨ε, hε, fun N ↦ ((hscale N).congr_coeff fun k _ ↦ hcoeff k).congr_left heq_r⟩

end

end Papers.arxiv_2203_13142
