/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fábio Natali, Giovana Alves, "Monotonicity
   of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$", arXiv:2212.07561,
   https://arxiv.org/abs/2212.07561, DOI: https://doi.org/10.1007/s00605-024-01969-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07561.PlanarBase

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sign-Changing, Negative Homoclinic, and Negative Periodic Orbits

Formalization of the odd-power sign-changing (zero-mean, positive-energy) periodic orbits,
negative homoclinic separatrix lobe `-homoclinicWave`, and negative periodic orbits around `(-1, 0)`
in Section 2 of Giovana Alves and Fábio Natali, *Monotonicity of the period map for the equation
$-\varphi''+\varphi-\varphi^{k}=0$* (`arXiv:2212.07561`), built under standard Lean axioms on
top of `Papers.«arxiv-2212.07561».PlanarBase` and `PaperLib.Analysis.PlanarHamiltonian`
(re-exporting `PlanarBase` for downstream modules).

## Main declarations

* **Sign-changing periodic family** (`k : ℕ`, `1 < k`, `Odd k`, `0 < B`, Section 2, line 239):
  `signChangingAmplitude`, `signChangingPeriodMap`, `signChangingPeriodicProfile`,
  `hasDerivAt_signChangingAmplitude`, even/half-period/odd-translate properties, zero mean
  (`integral_signChangingPeriodicProfile_eq_zero`), quadrature period formula
  (`signChangingPeriodMap_eq_integral_and_min_max`), two-zero derivative count on `[0, L)`
  (`deriv_signChangingPeriodicProfile_eq_zero_iff`), complete classification up to shift
  (`signChangingPeriodic_classification`), endpoint limits
  (`tendsto_signChangingPeriodMap_zero`, `tendsto_signChangingPeriodMap_atTop`), and exact
  image (`image_signChangingPeriodMap`).
* **Odd-`k` negation symmetry and negative homoclinic lobe** (line 220 & `fig2.jpeg`):
  `IsPowerWaveSol.neg_of_odd`, `powerWaveEnergy_neg_of_odd`, `isPowerWaveSol_negHomoclinicWave`,
  `powerWaveEnergy_negHomoclinicWave`, `tendsto_iteratedDeriv_negHomoclinicWave`.
* **Negative periodic orbits around `(-1, 0)`** (lines 220, 229 & `fig2.jpeg`):
  `negPeriodicProfile`, `negPeriodicProfile_neg`, `negPeriodicProfile_even`,
  `isPowerWaveSol_negPeriodicProfile`, `powerWaveEnergy_negPeriodicProfile`,
  `isLeastPosPeriod_negPeriodicProfile`, `negPeriodic_quadrature_and_min_max`,
  `deriv_negPeriodicProfile_eq_zero_iff`, `negPeriodic_classification`.

## Source correspondence

* `monot-per-map3-ip.tex`, Section 2 (lines 204–249):
  Section 2 quadrature formula (line 239), negative homoclinic lobe and negative periodic orbits
  around `(-1, 0)` (`fig2.jpeg`, lines 220–229), and Section 2 sign-changing asymptotic limits
  (line 247).
-/

public section

namespace Papers.arxiv_2212_07561

open _root_.ODE Filter MeasureTheory Set Topology

/-! ### 3. Sign-Changing Periodic Family (`k : ℕ`, `1 < k`, `Odd k`, `0 < B`) -/

/-- Turning-point amplitude `b₂(B) > 1` of the sign-changing periodic orbit at energy `B > 0`. -/
noncomputable def signChangingAmplitude (k : ℕ) (B : ℝ) : ℝ :=
  signChangingTurningPoint (-1) (-1) (k : ℝ) (Real.sqrt (2 * B))

theorem signChangingAmplitude_def (k : ℕ) :
    signChangingAmplitude k = fun B ↦
      signChangingTurningPoint (-1) (-1) (k : ℝ) (Real.sqrt (2 * B)) := by
  unfold signChangingAmplitude; rfl

@[simp, grind =]
theorem signChangingAmplitude_apply (k : ℕ) (B : ℝ) :
    signChangingAmplitude k B =
      signChangingTurningPoint (-1) (-1) (k : ℝ) (Real.sqrt (2 * B)) := by
  unfold signChangingAmplitude; rfl

/-- Period map `L(B)` of the sign-changing periodic orbit at energy `B > 0`. -/
noncomputable def signChangingPeriodMap (k : ℕ) (B : ℝ) : ℝ :=
  signChangingPeriodByVelocity (-1) (-1) (k : ℝ) (Real.sqrt (2 * B))

theorem signChangingPeriodMap_def (k : ℕ) :
    signChangingPeriodMap k = fun B ↦
      signChangingPeriodByVelocity (-1) (-1) (k : ℝ) (Real.sqrt (2 * B)) := by
  unfold signChangingPeriodMap; rfl

@[simp, grind =]
theorem signChangingPeriodMap_apply (k : ℕ) (B : ℝ) :
    signChangingPeriodMap k B =
      signChangingPeriodByVelocity (-1) (-1) (k : ℝ) (Real.sqrt (2 * B)) := by
  unfold signChangingPeriodMap; rfl

/-- Even sign-changing periodic profile `φ_B` solving `-φ'' + φ - φ^k = 0` at energy `B > 0`,
normalized so `φ_B(0) = b₂ > 1`, `φ_B(-x) = φ_B(x)`, and `φ_B(x - L/4)` is odd. -/
noncomputable def signChangingPeriodicProfile (k : ℕ) (B x : ℝ) : ℝ :=
  symmPeriodicSol (planarPotentialU (-1) (-1) (k : ℝ))
    (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
    (signChangingAmplitude k B) (x + signChangingPeriodMap k B / 4)

theorem signChangingPeriodicProfile_def (k : ℕ) (B : ℝ) :
    signChangingPeriodicProfile k B = fun x ↦
      symmPeriodicSol (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        (signChangingAmplitude k B) (x + signChangingPeriodMap k B / 4) := by
  unfold signChangingPeriodicProfile; rfl

@[simp, grind =]
theorem signChangingPeriodicProfile_apply (k : ℕ) (B x : ℝ) :
    signChangingPeriodicProfile k B x =
      symmPeriodicSol (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        (signChangingAmplitude k B) (x + signChangingPeriodMap k B / 4) := by
  unfold signChangingPeriodicProfile; rfl

private lemma planarZeroIntercept_neg_one (k : ℕ) (hk : 1 < k) :
    1 < planarZeroIntercept (-1) (k : ℝ) := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk
  simpa [planarCriticalPoint_apply] using
    planarCriticalPoint_lt_planarZeroIntercept (μ := -1) (q := (k : ℝ))
      (by norm_num) (zero_lt_one.trans hk_real) hk_real.ne'

private lemma signChangingAmplitude_spec {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B) :
    let b₂ := signChangingAmplitude k B
    planarZeroIntercept (-1) (k : ℝ) < b₂ ∧ 1 < b₂ ∧
      planarPotentialU (-1) (-1) (k : ℝ) b₂ = 2 * B ∧
      powerWaveEnergy (k : ℝ) b₂ 0 = B ∧ b₂ - b₂ ^ (k : ℝ) < 0 ∧
      (∀ x ∈ Ico 0 b₂, planarPotentialU (-1) (-1) (k : ℝ) x < 2 * B) ∧
      planarForceQ (-1) (-1) (k : ℝ) b₂ < 0 := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have hsq2B : 0 < Real.sqrt (2 * B) := Real.sqrt_pos.mpr (by linarith)
  have hinv := turningPoint_neg_one_of_one_lt_neg (μ := -1) (q := (k : ℝ)) (by norm_num) hk_real
  obtain ⟨hturn, hxs_lt⟩ := hinv.1 (Real.sqrt (2 * B)) hsq2B
  set b₂ := signChangingAmplitude k B
  have h1_lt : 1 < b₂ := (planarZeroIntercept_neg_one k hk1).trans hxs_lt
  have hUb : planarPotentialU (-1) (-1) (k : ℝ) b₂ = 2 * B := by
    have h21 := hturn.2.1; rw [← signChangingAmplitude_apply] at h21
    rw [h21, Real.sq_sqrt (by linarith)]
  have hEb : powerWaveEnergy (k : ℝ) b₂ 0 = B := by
    have h := two_mul_powerWaveEnergy_eq_planarEnergyE_of_nonneg (k := (k : ℝ))
      (by linarith) (zero_lt_one.trans h1_lt).le (ξ := 0)
    rw [planarEnergyE_zero_right, hUb] at h; linarith
  have hQ_neg : planarForceQ (-1) (-1) (k : ℝ) b₂ < 0 := by
    have hb_pos : 0 < b₂ := zero_lt_one.trans h1_lt
    have hpow := Real.rpow_lt_rpow zero_le_one h1_lt (sub_pos.mpr hk_real)
    rw [Real.one_rpow] at hpow
    have hfac : b₂ ^ (k : ℝ) = b₂ * b₂ ^ ((k : ℝ) - 1) := by
      calc b₂ ^ (k : ℝ) = b₂ ^ (1 + ((k : ℝ) - 1)) := by ring_nf
        _ = b₂ ^ (1 : ℝ) * b₂ ^ ((k : ℝ) - 1) := Real.rpow_add hb_pos 1 _
        _ = b₂ * b₂ ^ ((k : ℝ) - 1) := by rw [Real.rpow_one]
    rw [planarForceQ_of_pos hb_pos]; nlinarith
  have hdiff_neg : b₂ - b₂ ^ (k : ℝ) < 0 := by
    rw [planarForceQ_of_pos (zero_lt_one.trans h1_lt)] at hQ_neg; linarith
  have hlt : ∀ x ∈ Ico 0 b₂, planarPotentialU (-1) (-1) (k : ℝ) x < 2 * B := fun x hx ↦ by
    have h := hturn.2.2 x hx; rwa [Real.sq_sqrt (by linarith : 0 ≤ 2 * B)] at h
  exact ⟨hxs_lt, h1_lt, hUb, hEb, hdiff_neg, hlt, hQ_neg⟩

private lemma tendsto_signChangingAmplitude_zero {k : ℕ} (hk1 : 1 < k) :
    Tendsto (signChangingAmplitude k) (𝓝[>] 0)
      (𝓝[>] (planarZeroIntercept (-1) (k : ℝ))) := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have htp := (turningPoint_neg_one_of_one_lt_neg (μ := -1) (q := (k : ℝ))
    (by norm_num) hk_real).2.2.2.2.2.1
  have hs : Tendsto (fun B : ℝ ↦ Real.sqrt (2 * B)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun B : ℝ ↦ Real.sqrt (2 * B)) :=
        (continuous_const.mul continuous_id).sqrt
      have h0 : Real.sqrt (2 * (0 : ℝ)) = 0 := by simp
      simpa [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with B (hB : 0 < B)
      exact Real.sqrt_pos.mpr (by linarith)
  exact htp.comp hs

private lemma tendsto_signChangingAmplitude_atTop {k : ℕ} (hk1 : 1 < k) :
    Tendsto (signChangingAmplitude k) atTop atTop := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have htp := (turningPoint_neg_one_of_one_lt_neg (μ := -1) (q := (k : ℝ))
    (by norm_num) hk_real).2.2.2.2.2.2
  have hs : Tendsto (fun B : ℝ ↦ Real.sqrt (2 * B)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    refine ⟨(max b 0) ^ 2 / 2, fun B hB ↦ ?_⟩
    exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (by linarith))
  exact htp.comp hs

/-- Energy derivative of `signChangingAmplitude k`: `db₂/dB = -(b₂ - b₂^k)⁻¹` for `B > 0`. -/
theorem hasDerivAt_signChangingAmplitude {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B) :
    HasDerivAt (signChangingAmplitude k)
      (-(signChangingAmplitude k B - signChangingAmplitude k B ^ (k : ℝ))⁻¹) B := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have hinv := turningPoint_neg_one_of_one_lt_neg (μ := -1) (q := (k : ℝ)) (by norm_num) hk_real
  have hcont : ContinuousAt (signChangingAmplitude k) B := by
    have h1 := hinv.2.2.2.1.continuousAt
      (Ioi_mem_nhds (Real.sqrt_pos.mpr (by linarith : 0 < 2 * B)))
    have h2 : ContinuousAt (fun x : ℝ ↦ Real.sqrt (2 * x)) B :=
      ((continuous_const.mul continuous_id).sqrt).continuousAt
    exact ContinuousAt.comp (g := signChangingTurningPoint (-1) (-1) (k : ℝ))
      (f := fun x : ℝ ↦ Real.sqrt (2 * x)) h1 h2
  have hspec := signChangingAmplitude_spec hk1 hB
  set b₂ := signChangingAmplitude k B
  have hU_deriv : HasDerivAt (fun x : ℝ ↦ planarPotentialU (-1) (-1) (k : ℝ) x / 2)
      (-(b₂ - b₂ ^ (k : ℝ))) b₂ := by
    refine ((hasDerivAt_planarPotentialU_of_pos (-1) (-1) (zero_lt_one.trans hk_real)
      (zero_lt_one.trans hspec.2.1)).div_const 2).congr_deriv ?_
    rw [planarPotentialUDeriv1_apply]; ring
  have hinv_nhds : ∀ᶠ B' in 𝓝 B,
      (fun x : ℝ ↦ planarPotentialU (-1) (-1) (k : ℝ) x / 2) (signChangingAmplitude k B') = B' := by
    filter_upwards [Ioi_mem_nhds hB] with B' hB'
    have hs' := signChangingAmplitude_spec hk1 hB'
    change planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B') / 2 = B'
    rw [hs'.2.2.1]; ring
  exact (hU_deriv.of_local_left_inverse hcont (neg_ne_zero.mpr hspec.2.2.2.2.1.ne)
    hinv_nhds).congr_deriv inv_neg

private lemma signChanging_quad_facts {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B) :
    let U := planarPotentialU (-1) (-1) (k : ℝ)
    let b₂ := signChangingAmplitude k B
    0 < b₂ ∧ Continuous U ∧ (∀ x, U (-x) = U x) ∧ (∀ x ∈ Ico 0 b₂, U x < U b₂) ∧
      IntervalIntegrable (fun u ↦ (Real.sqrt (U b₂ - U u))⁻¹) volume 0 b₂ ∧
      planarForceQ (-1) (-1) (k : ℝ) b₂ < 0 ∧
      4 * quadratureTime U (U b₂) 0 b₂ = signChangingPeriodMap k B := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have hq0 : 0 < (k : ℝ) := zero_lt_one.trans hk_real
  have hspec := signChangingAmplitude_spec hk1 hB
  have hb₂_pos : 0 < signChangingAmplitude k B := zero_lt_one.trans hspec.2.1
  have hUc := continuous_planarPotentialU_of_neg_one_lt (-1) (-1) (q := (k : ℝ)) (by linarith)
  have hlt : ∀ x ∈ Ico 0 (signChangingAmplitude k B),
      planarPotentialU (-1) (-1) (k : ℝ) x <
        planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B) := fun x hx ↦ by
    rw [hspec.2.2.1]; exact hspec.2.2.2.2.2.1 x hx
  have hint := intervalIntegrable_inv_sqrt_right_turning hb₂_pos
    (hasDerivAt_planarPotentialU (-1) (-1) hq0) hlt rfl hspec.2.2.2.2.2.2
  have hL : 4 * quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
      (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B)) 0
      (signChangingAmplitude k B) = signChangingPeriodMap k B := by
    rw [four_mul_quadratureTime_eq_signChangingTimeMap, signChangingPeriodMap_apply,
      signChangingPeriodByVelocity_apply, signChangingAmplitude_apply]
  exact ⟨hb₂_pos, hUc, planarPotentialU_neg (-1) (-1) (k : ℝ), hlt, hint,
    hspec.2.2.2.2.2.2, hL⟩

/-- `signChangingPeriodicProfile k B` is a global `C²` solution of `-φ'' + φ - φ ^ k = 0`. -/
theorem isPowerWaveSol_signChangingPeriodicProfile {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {B : ℝ} (hB : 0 < B) :
    IsPowerWaveSol (k : ℝ) (signChangingPeriodicProfile k B) := by
  have hq0 : 0 < (k : ℝ) := by exact_mod_cast zero_lt_one.trans hk1
  obtain ⟨hb₂, _, _, hlt, _, hQb, _⟩ := signChanging_quad_facts hk1 hB
  rw [isPowerWaveSol_iff_isAngularODESol_of_odd hk1 hkodd]
  exact (isAngularODESol_symmPeriodicSol hq0 hb₂ hlt hQb).shift (signChangingPeriodMap k B / 4)

/-- `signChangingPeriodMap k B` is the least positive period of
`signChangingPeriodicProfile k B`. -/
theorem isLeastPosPeriod_signChangingPeriodicProfile {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B) :
    IsLeastPosPeriod (signChangingPeriodMap k B) (signChangingPeriodicProfile k B) := by
  have hq0 : 0 < (k : ℝ) := by exact_mod_cast zero_lt_one.trans hk1
  obtain ⟨hb₂, _, _, hlt, _, hQb, hL⟩ := signChanging_quad_facts hk1 hB
  rw [← hL, four_mul_quadratureTime_eq_signChangingTimeMap]
  exact (isLeastPosPeriod_symmPeriodicSol hq0 hb₂ hlt hQb).shift (signChangingPeriodMap k B / 4)

/-- Translating `signChangingPeriodicProfile k B` by `-L / 4` yields `symmPeriodicSol`, which is
an odd function. -/
theorem signChangingPeriodicProfile_sub_quarter_odd {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B)
    (x : ℝ) :
    let ψ := fun t ↦ signChangingPeriodicProfile k B (t - signChangingPeriodMap k B / 4)
    ψ (-x) = -ψ x := by
  obtain ⟨hb₂, hUc, hUeven, hlt, hint, _, _⟩ := signChanging_quad_facts hk1 hB
  dsimp only; simp only [signChangingPeriodicProfile_apply, sub_add_cancel]
  exact symmPeriodicSol_neg hb₂ hUc hUeven hlt hint x

/-- Evenness of `signChangingPeriodicProfile k B`: `φ_B (-x) = φ_B x`. -/
theorem signChangingPeriodicProfile_even {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B) (x : ℝ) :
    signChangingPeriodicProfile k B (-x) = signChangingPeriodicProfile k B x := by
  obtain ⟨hb₂, hUc, hUeven, hlt, hint, _, hL⟩ := signChanging_quad_facts hk1 hB
  have hquad : signChangingPeriodMap k B / 4 =
      quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        0 (signChangingAmplitude k B) := by linarith
  rw [signChangingPeriodicProfile_apply, signChangingPeriodicProfile_apply, hquad]
  have h := symmPeriodicSol_reflect hb₂ hUc hUeven hlt hint
    (x + quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
      (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
      0 (signChangingAmplitude k B))
  rwa [show 2 * quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
      (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
      0 (signChangingAmplitude k B) -
      (x + quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        0 (signChangingAmplitude k B)) =
      -x + quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        0 (signChangingAmplitude k B) by ring] at h

/-- Half-period anti-symmetry of `signChangingPeriodicProfile k B`:
`φ_B (x + L / 2) = -φ_B x`. -/
theorem signChangingPeriodicProfile_add_half {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B) (x : ℝ) :
    signChangingPeriodicProfile k B (x + signChangingPeriodMap k B / 2) =
      -signChangingPeriodicProfile k B x := by
  obtain ⟨hb₂, hUc, hUeven, hlt, hint, _, hL⟩ := signChanging_quad_facts hk1 hB
  have hhalf : signChangingPeriodMap k B / 2 =
      2 * quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        0 (signChangingAmplitude k B) := by linarith
  rw [signChangingPeriodicProfile_apply, signChangingPeriodicProfile_apply, hhalf,
    show x + 2 * quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
      (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
      0 (signChangingAmplitude k B) + signChangingPeriodMap k B / 4 =
      (x + signChangingPeriodMap k B / 4) + 2 * quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        0 (signChangingAmplitude k B) by ring]
  exact symmPeriodicSol_add_half hb₂ hUc hUeven hlt hint _

/-- Sign-changing property and explicit turning values `φ_B(0) = b₂ > 1` and `φ_B(L / 2) = -b₂`. -/
theorem signChangingPeriodicProfile_changes_sign {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B) :
    signChangingPeriodicProfile k B 0 = signChangingAmplitude k B ∧
      1 < signChangingAmplitude k B ∧
      signChangingPeriodicProfile k B (signChangingPeriodMap k B / 2) =
        -signChangingAmplitude k B ∧
      (∃ x₁ : ℝ, 0 < signChangingPeriodicProfile k B x₁) ∧
      (∃ x₂ : ℝ, signChangingPeriodicProfile k B x₂ < 0) := by
  obtain ⟨hb₂, hUc, hUeven, hlt, hint, _, hL⟩ := signChanging_quad_facts hk1 hB
  have hquad : signChangingPeriodMap k B / 4 =
      quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        0 (signChangingAmplitude k B) := by linarith
  have h0 : signChangingPeriodicProfile k B 0 = signChangingAmplitude k B := by
    rw [signChangingPeriodicProfile_apply, zero_add, hquad]
    exact symmPeriodicSol_quarter hb₂ hUc hUeven hlt hint
  have hhalf : signChangingPeriodicProfile k B (signChangingPeriodMap k B / 2) =
      -signChangingAmplitude k B := by
    have h := signChangingPeriodicProfile_add_half hk1 hB 0; rw [zero_add, h0] at h; exact h
  have h1 := (signChangingAmplitude_spec hk1 hB).2.1
  exact ⟨h0, h1, hhalf, ⟨0, by linarith⟩, ⟨signChangingPeriodMap k B / 2, by linarith⟩⟩

/-- Zero mean over `[0, L]` of `signChangingPeriodicProfile k B`. -/
theorem integral_signChangingPeriodicProfile_eq_zero {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B) :
    ∫ x in (0 : ℝ)..signChangingPeriodMap k B, signChangingPeriodicProfile k B x = 0 := by
  set L := signChangingPeriodMap k B
  have hLpos := (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).pos
  have hint : IntervalIntegrable (signChangingPeriodicProfile k B) volume 0 L := by
    obtain ⟨hb₂, _, _, hlt, _, hQb, _⟩ := signChanging_quad_facts hk1 hB
    exact ((isAngularODESol_symmPeriodicSol (by exact_mod_cast zero_lt_one.trans hk1)
      hb₂ hlt hQb).continuous.comp (continuous_id.add continuous_const)).intervalIntegrable 0 L
  have hsplit : (∫ x in (0 : ℝ)..L / 2, signChangingPeriodicProfile k B x) +
      ∫ x in L / 2..L, signChangingPeriodicProfile k B x =
      ∫ x in (0 : ℝ)..L, signChangingPeriodicProfile k B x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ L / 2), uIcc_of_le hLpos.le]
        exact Icc_subset_Icc_right (by linarith)))
      (hint.mono_set (by
        rw [uIcc_of_le (by linarith : L / 2 ≤ L), uIcc_of_le hLpos.le]
        exact Icc_subset_Icc_left (by linarith)))
  have hshift : ∫ x in L / 2..L, signChangingPeriodicProfile k B x =
      ∫ x in (0 : ℝ)..L / 2, signChangingPeriodicProfile k B (x + L / 2) := by
    simpa [zero_add, add_halves] using
      (intervalIntegral.integral_comp_add_right (signChangingPeriodicProfile k B) (L / 2)
        (a := (0 : ℝ)) (b := L / 2)).symm
  have hneg : ∫ x in (0 : ℝ)..L / 2, signChangingPeriodicProfile k B (x + L / 2) =
      -∫ x in (0 : ℝ)..L / 2, signChangingPeriodicProfile k B x := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ signChangingPeriodicProfile_add_half hk1 hB x
  change (∫ x in (0 : ℝ)..L, signChangingPeriodicProfile k B x) = 0; linarith [hsplit, hshift, hneg]

/-- Constant Hamiltonian energy `powerWaveEnergy (k : ℝ) (φ_B x) (deriv φ_B x) = B`. -/
theorem powerWaveEnergy_signChangingPeriodicProfile {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {B : ℝ} (hB : 0 < B) (x : ℝ) :
    powerWaveEnergy (k : ℝ) (signChangingPeriodicProfile k B x)
      (deriv (signChangingPeriodicProfile k B) x) = B := by
  have hq0 : 0 < (k : ℝ) := by exact_mod_cast zero_lt_one.trans hk1
  obtain ⟨hb₂, _, _, hlt, _, hQb, _⟩ := signChanging_quad_facts hk1 hB
  have hE := planarEnergyE_symmPeriodicSol hq0 hb₂ hlt hQb (x + signChangingPeriodMap k B / 4)
  have hd : deriv (signChangingPeriodicProfile k B) x =
      deriv (symmPeriodicSol (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        (signChangingAmplitude k B)) (x + signChangingPeriodMap k B / 4) := by
    rw [signChangingPeriodicProfile_def, deriv_comp_add_const]
  rw [← signChangingPeriodicProfile_apply, ← hd] at hE
  rw [(signChangingAmplitude_spec hk1 hB).2.2.1] at hE
  have hrel := two_mul_powerWaveEnergy_eq_planarEnergyE_of_odd hkodd
    (signChangingPeriodicProfile k B x) (deriv (signChangingPeriodicProfile k B) x)
  linarith

/-- Exact quadrature period formula (Section 2, line 239) for sign-changing periodic orbits, and
min/max `-b₂` and `b₂` on `[0, L]`. -/
theorem signChangingPeriodMap_eq_integral_and_min_max {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {B : ℝ} (hB : 0 < B) :
    signChangingPeriodMap k B =
      2 * ∫ h in (-signChangingAmplitude k B)..(signChangingAmplitude k B),
        (Real.sqrt (-(2 * h ^ (k + 1) / ((k : ℝ) + 1)) + h ^ 2 + 2 * B))⁻¹ ∧
      IsLeast ((signChangingPeriodicProfile k B) '' Set.Icc 0 (signChangingPeriodMap k B))
        (-signChangingAmplitude k B) ∧
      IsGreatest ((signChangingPeriodicProfile k B) '' Set.Icc 0 (signChangingPeriodMap k B))
        (signChangingAmplitude k B) := by
  obtain ⟨hb₂, _, hUeven, hlt, hint, hQb, hL⟩ := signChanging_quad_facts hk1 hB
  have heq_int : (∫ h in (-signChangingAmplitude k B)..(signChangingAmplitude k B),
        (Real.sqrt (-(2 * h ^ (k + 1) / ((k : ℝ) + 1)) + h ^ 2 + 2 * B))⁻¹) =
      quadratureTime (planarPotentialU (-1) (-1) (k : ℝ))
        (planarPotentialU (-1) (-1) (k : ℝ) (signChangingAmplitude k B))
        (-signChangingAmplitude k B) (signChangingAmplitude k B) := by
    rw [quadratureTime_def, (signChangingAmplitude_spec hk1 hB).2.2.1]
    refine intervalIntegral.integral_congr fun h _ ↦ ?_
    have hpow : |h| ^ ((k : ℝ) + 1) = h ^ (k + 1) := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        hkodd.add_one.pow_abs]
    rw [planarPotentialU_apply, hpow]
    congr 2; ring
  have hper : signChangingPeriodMap k B =
      2 * ∫ h in (-signChangingAmplitude k B)..(signChangingAmplitude k B),
        (Real.sqrt (-(2 * h ^ (k + 1) / ((k : ℝ) + 1)) + h ^ 2 + 2 * B))⁻¹ := by
    rw [heq_int, quadratureTime_even_symm hUeven hint]; linarith
  have hmem : ∀ x, signChangingPeriodicProfile k B x ∈
      Icc (-signChangingAmplitude k B) (signChangingAmplitude k B) := fun x ↦ by
    have hq0 : 0 < (k : ℝ) := by exact_mod_cast zero_lt_one.trans hk1
    rw [signChangingPeriodicProfile_apply]; exact symmPeriodicSol_mem_Icc hq0 hb₂ hlt hQb _
  have hcs := signChangingPeriodicProfile_changes_sign hk1 hB
  have hLpos := (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).pos
  refine ⟨hper, ⟨⟨signChangingPeriodMap k B / 2, ⟨by linarith, by linarith⟩, hcs.2.2.1⟩, ?_⟩,
    ⟨⟨0, ⟨le_rfl, hLpos.le⟩, hcs.1⟩, ?_⟩⟩
  · rintro _ ⟨x, _, rfl⟩; exact (hmem x).1
  · rintro _ ⟨x, _, rfl⟩; exact (hmem x).2

/-- Exact two-zero property of `deriv (signChangingPeriodicProfile k B)` on `[0, L)`: the zeros are
precisely `0` and `L / 2` (and hence `.ncard = 2`). -/
theorem deriv_signChangingPeriodicProfile_eq_zero_iff {k : ℕ} (hk1 : 1 < k)
    {B : ℝ} (hB : 0 < B) :
    {x ∈ Set.Ico 0 (signChangingPeriodMap k B) |
        deriv (signChangingPeriodicProfile k B) x = 0} =
      {0, signChangingPeriodMap k B / 2} ∧
      {x ∈ Set.Ico 0 (signChangingPeriodMap k B) |
        deriv (signChangingPeriodicProfile k B) x = 0}.ncard = 2 := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have hq0 : 0 < (k : ℝ) := zero_lt_one.trans hk_real
  obtain ⟨hb₂, hUc, hUeven, hlt, hint, hQb, hL⟩ := signChanging_quad_facts hk1 hB
  set U := planarPotentialU (-1) (-1) (k : ℝ); set b₂ := signChangingAmplitude k B
  set T := quadratureTime U (U b₂) 0 b₂
  have hTpos : 0 < T := quadratureTime_pos hb₂ hUc hint (fun x hx ↦ hlt x ⟨hx.1.le, hx.2⟩)
  have hT2 : quadratureTime U (U b₂) (-b₂) b₂ = 2 * T := quadratureTime_even_symm hUeven hint
  have hint_all : IntervalIntegrable (fun u ↦ (Real.sqrt (U b₂ - U u))⁻¹) volume (-b₂) b₂ :=
    (show IntervalIntegrable _ volume (-b₂) 0 from by
      simpa [hUeven] using (hint.comp_sub_left 0).symm).trans hint
  have hlt_all : ∀ x ∈ Ioo (-b₂) b₂, U x < U b₂ := fun x hx ↦ by
    rcases le_or_gt 0 x with h | h
    · exact hlt x ⟨h, hx.2⟩
    · rw [← hUeven]; exact hlt (-x) ⟨by linarith, by linarith [hx.1]⟩
  have hderiv : ∀ x : ℝ, deriv (signChangingPeriodicProfile k B) x =
      asymmPeriodicSolDeriv U (U b₂) (-b₂) b₂ (x + 2 * T) := fun x ↦ by
    have hq_shift : signChangingPeriodMap k B / 4 = T := by linarith
    have hcomp : signChangingPeriodicProfile k B =
        fun t ↦ symmPeriodicSol U (U b₂) b₂ (t + T) := funext fun t ↦ by
      rw [signChangingPeriodicProfile_apply, hq_shift]
    rw [hcomp, deriv_comp_add_const]
    have hd := symmPeriodicSol_hasDerivAt hb₂ (hasDerivAt_planarPotentialU (-1) (-1) hq0) hUeven
      hlt rfl hQb (continuous_planarForceQ_of_pos (-1) (-1) hq0) (x + T)
    rw [hd.1.deriv, symmPeriodicSolDeriv_def]; congr 1; ring
  have hset : {x ∈ Set.Ico 0 (signChangingPeriodMap k B) |
      deriv (signChangingPeriodicProfile k B) x = 0} = {0, signChangingPeriodMap k B / 2} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, hderiv, ← hL]
    constructor
    · rintro ⟨⟨hx0, hx4T⟩, hdx⟩
      rcases hx0.eq_or_lt with rfl | hxpos
      · left; rfl
      · rcases lt_trichotomy x (2 * T) with h1 | h2 | h3
        · exact False.elim ((asymmPeriodicSolDeriv_neg_of_mem_Ioo (by linarith : -b₂ < b₂) hUc
            hint_all hlt_all (t := x + 2 * T)
            (by rw [hT2]; exact ⟨by linarith, by linarith⟩)).ne hdx)
        · right; linarith
        · have hper := asymmPeriodicSolDeriv_periodic (U := U) (E := U b₂) (y := -b₂) (z := b₂)
            (by rw [hT2]; linarith) (x - 2 * T)
          have hshift : x - 2 * T + 2 * quadratureTime U (U b₂) (-b₂) b₂ = x + 2 * T := by
            rw [hT2]; ring
          rw [hshift] at hper; rw [hper] at hdx
          exact False.elim ((asymmPeriodicSolDeriv_pos_of_mem_Ioo (by linarith : -b₂ < b₂) hUc
            hint_all hlt_all (t := x - 2 * T) (by rw [hT2]; exact ⟨by linarith, by linarith⟩)).ne'
            hdx)
    · rintro (rfl | rfl)
      · refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
        rw [zero_add, ← hT2]
        exact asymmPeriodicSolDeriv_half (by linarith) hUc hint_all hlt_all (by rw [hUeven]) rfl
      · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have hper := asymmPeriodicSolDeriv_periodic (U := U) (E := U b₂) (y := -b₂) (z := b₂)
           (by rw [hT2]; linarith) 0
        rw [zero_add, hT2] at hper
        rw [show 4 * T / 2 + 2 * T = 2 * (2 * T) by ring, hper]
        exact asymmPeriodicSolDeriv_zero (by linarith) hUc hint_all hlt_all (by rw [hUeven]) rfl
  have hne : (0 : ℝ) ≠ signChangingPeriodMap k B / 2 := by
    have := (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).pos; linarith
  exact ⟨hset, by rw [hset, Set.ncard_pair hne]⟩

private lemma integral_pos_of_periodic_exists_pos {φ : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hcont : Continuous φ) (hper : Function.Periodic φ P) (hge0 : ∀ x, 0 ≤ φ x)
    (hne : ∃ x₁ x₂, φ x₁ ≠ φ x₂) : 0 < ∫ x in (0 : ℝ)..P, φ x := by
  have hgt0 : ∃ x, 0 < φ x := by
    by_contra hall; push Not at hall
    exact hne.elim fun x₁ ⟨x₂, hne'⟩ ↦
      hne' ((le_antisymm (hall x₁) (hge0 x₁)).trans (le_antisymm (hall x₂) (hge0 x₂)).symm)
  obtain ⟨x₀, hx₀⟩ := hgt0
  let n : ℤ := ⌊x₀ / P⌋; let r : ℝ := x₀ - n * P
  have hr_mem : r ∈ Icc 0 P := ⟨by linarith [(le_div_iff₀ hP).mp (Int.floor_le (x₀ / P))],
    by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x₀ / P))]⟩
  have hφr : 0 < φ r := by
    have hp := hper.int_mul n r
    rw [show r + (n : ℝ) * P = x₀ by dsimp [r]; ring] at hp; linarith
  exact intervalIntegral.integral_pos hP hcont.continuousOn (fun x _ ↦ hge0 x) ⟨r, hr_mem, hφr⟩

private lemma periodic_signChanging_classification_aux {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {P : ℝ} {φ : ℝ → ℝ} (hsol : IsPowerWaveSol (k : ℝ) φ) (hP : 0 < P)
    (hper : Function.Periodic φ P) :
    (0 < powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0) →
      let B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)
      IsLeastPosPeriod (signChangingPeriodMap k B) φ ∧
        (∃ x₀ : ℝ, ∀ x : ℝ, φ x = signChangingPeriodicProfile k B (x + x₀)) ∧
        ((∃ x₁ : ℝ, 0 < φ x₁) ∧ (∃ x₂ : ℝ, φ x₂ < 0)) ∧
        (∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) ∧ ∫ x in (0 : ℝ)..P, φ x = 0) ∧
    (((∃ x₁ : ℝ, 0 < φ x₁) ∧ (∃ x₂ : ℝ, φ x₂ < 0)) →
      0 < powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)) ∧
    (((∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) ∧ ∫ x in (0 : ℝ)..P, φ x = 0) →
      (∃ x₁ : ℝ, 0 < φ x₁) ∧ (∃ x₂ : ℝ, φ x₂ < 0)) := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have hq0 : 0 < (k : ℝ) := zero_lt_one.trans hk_real
  have hμq : 0 < (-1 : ℝ) * (1 - (k : ℝ)) := by linarith
  have hε : (-1 : ℝ) * |(-1 : ℝ)| = -1 := by norm_num
  have hcp : planarCriticalPoint (-1) (k : ℝ) = 1 := by simp [planarCriticalPoint_apply]
  have hang := (isPowerWaveSol_iff_isAngularODESol_of_odd hk1 hkodd φ).mp hsol
  refine ⟨?_, ?_, ?_⟩
  · intro hBpos
    set B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)
    obtain ⟨tmin, tmax, _, ⟨_, hQmin⟩, ⟨_, hQmax⟩, ⟨hUm, hUM⟩, _, hE⟩ :=
      exists_min_max_of_isAngularODESol_periodic hq0 hang hP hper
    set m := φ tmin; set M := φ tmax
    have hspec := signChangingAmplitude_spec hk1 hBpos; set b₂ := signChangingAmplitude k B
    have hb₂_pos : 0 < b₂ := zero_lt_one.trans hspec.2.1
    have h2B : planarEnergyE (-1) (-1) (k : ℝ) (φ 0) (deriv φ 0) = 2 * B :=
      (two_mul_powerWaveEnergy_eq_planarEnergyE_of_odd hkodd _ _).symm
    have hUxs : planarPotentialU (-1) (-1) (k : ℝ) (planarZeroIntercept (-1) (k : ℝ)) = 0 :=
      planarPotentialU_planarZeroIntercept (by norm_num) (by linarith) hk_real.ne' hε
    have hmono_tail : StrictMonoOn (planarPotentialU (-1) (-1) (k : ℝ)) (Ici 1) :=
      strictMonoOn_of_deriv_pos (convex_Ici 1)
        (continuous_planarPotentialU_of_neg_one_lt (-1) (-1) (q := (k : ℝ))
          (by linarith)).continuousOn
        fun x hx ↦ by
          rw [interior_Ici] at hx
          rw [(hasDerivAt_planarPotentialU_of_pos (-1) (-1) hq0 (zero_lt_one.trans hx)).deriv]
          exact planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε (by rw [hcp]; exact hx)
    have hU_nonpos : ∀ x ∈ Icc 0 (planarZeroIntercept (-1) (k : ℝ)),
        planarPotentialU (-1) (-1) (k : ℝ) x ≤ 0 := fun x hx ↦ by
      rcases le_total x 1 with h1 | h1
      · have hle := (strictAntiOn_positiveEnergyOffset hμq hq0 hε).antitoneOn
          ⟨le_rfl, by rw [hcp]; norm_num⟩ ⟨hx.1, by rw [hcp]; exact h1⟩ hx.1
        rw [positiveEnergyOffset_apply, positiveEnergyOffset_apply,
          planarPotentialU_zero (by linarith)] at hle; linarith
      · exact (hmono_tail.monotoneOn h1 (planarZeroIntercept_neg_one k hk1).le hx.2).trans_eq hUxs
    have habs_gt : ∀ x, planarPotentialU (-1) (-1) (k : ℝ) x = 2 * B →
        planarZeroIntercept (-1) (k : ℝ) < |x| := fun x hUx ↦ by
      by_contra hle; push Not at hle; have h1 := hU_nonpos |x| ⟨abs_nonneg x, hle⟩
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h, hUx] at h1; linarith
      · rw [abs_of_neg h, planarPotentialU_neg, hUx] at h1; linarith
    have hm_abs := habs_gt m (by rw [hUm, h2B]); have hM_abs := habs_gt M (by rw [hUM, h2B])
    have hQtail : ∀ x, planarZeroIntercept (-1) (k : ℝ) < x →
        planarForceQ (-1) (-1) (k : ℝ) x < 0 := fun x hx ↦ by
      have h1lt : 1 < x := (planarZeroIntercept_neg_one k hk1).trans hx
      have hD := planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε
        (by rw [hcp]; exact h1lt)
      have hU' := (hasDerivAt_planarPotentialU_of_pos (-1) (-1) hq0 (zero_lt_one.trans h1lt)).unique
        (hasDerivAt_planarPotentialU (-1) (-1) hq0 x)
      linarith
    have hM_pos : planarZeroIntercept (-1) (k : ℝ) < M := by_contra fun hle ↦ by
      push Not at hle
      have hM_lt_neg : M < -planarZeroIntercept (-1) (k : ℝ) := by
        rcases lt_abs.mp hM_abs with h | h <;> linarith
      have := hQtail (-M) (by linarith); rw [planarForceQ_neg] at this; linarith
    have hm_neg : m < -planarZeroIntercept (-1) (k : ℝ) := by_contra fun hle ↦ by
      push Not at hle
      linarith [hQtail m ((lt_abs.mp hm_abs).elim id fun h ↦ by linarith)]
    have hM_eq : M = b₂ := hmono_tail.injOn ((planarZeroIntercept_neg_one k hk1).le.trans hM_pos.le)
      hspec.2.1.le (by rw [hUM, h2B, hspec.2.2.1])
    have hm_eq : m = -b₂ := by
      have heq := hmono_tail.injOn
        ((planarZeroIntercept_neg_one k hk1).le.trans
          (by linarith : planarZeroIntercept (-1) (k : ℝ) < -m).le)
        hspec.2.1.le (by rw [planarPotentialU_neg, hUm, h2B, hspec.2.2.1])
      linarith
    obtain ⟨_, _, _, hlt, _, hQb, _⟩ := signChanging_quad_facts hk1 hBpos
    obtain ⟨t₀, ht₀⟩ := exists_shift_eq_symmPeriodicSol hq0 hb₂_pos hlt hQb hang (t₁ := tmax)
      (by rw [hE tmax, h2B, hspec.2.2.1])
      (by change M ∈ Icc (-b₂) b₂; rw [hM_eq]; exact ⟨by linarith, le_rfl⟩)
    let x₀ := t₀ - signChangingPeriodMap k B / 4
    have hx₀ : ∀ x, φ x = signChangingPeriodicProfile k B (x + x₀) := fun x ↦ by
      rw [ht₀ x, signChangingPeriodicProfile_apply]; congr 1; dsimp [x₀]; ring
    have hper_L := (isLeastPosPeriod_signChangingPeriodicProfile hk1 hBpos).shift x₀
    rw [show (fun x ↦ signChangingPeriodicProfile k B (x + x₀)) = φ from
      funext fun x ↦ (hx₀ x).symm] at hper_L
    obtain ⟨m_nat, _, hPm⟩ := exists_nat_mul_eq_of_isLeastPosPeriod_of_periodic hper_L hP hper
    set L := signChangingPeriodMap k B
    have hint_sum : ∀ n : ℕ,
        ∫ x in (0 : ℝ)..(n : ℝ) * L, signChangingPeriodicProfile k B x = 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have hcont := ((isPowerWaveSol_iff _ _).mp
          (isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hBpos)).1.continuous
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 ((n : ℝ) * L))
          (hcont.intervalIntegrable ((n : ℝ) * L) (((n + 1 : ℕ) : ℝ) * L)), ih, zero_add]
        have hsh := intervalIntegral.integral_comp_add_right (signChangingPeriodicProfile k B)
          ((n : ℝ) * L) (a := (0 : ℝ)) (b := L)
        rw [zero_add, show L + (n : ℝ) * L = ((n + 1 : ℕ) : ℝ) * L by push_cast; ring] at hsh
        rw [← hsh, intervalIntegral.integral_congr (fun x _ ↦
          (isLeastPosPeriod_signChangingPeriodicProfile hk1 hBpos).periodic.nat_mul n x),
          integral_signChangingPeriodicProfile_eq_zero hk1 hBpos]
    have hint_P : ∫ x in (0 : ℝ)..P, φ x = 0 := by
      rw [intervalIntegral.integral_congr (fun x _ ↦ hx₀ x),
        intervalIntegral.integral_comp_add_right (signChangingPeriodicProfile k B) x₀]
      have hP_per : Function.Periodic (signChangingPeriodicProfile k B) P := fun x ↦ by
        rw [hPm, mul_comm (m_nat : ℝ) L]
        have hnat :=
          (isLeastPosPeriod_signChangingPeriodicProfile hk1 hBpos).periodic.nat_mul m_nat x
        rwa [mul_comm (m_nat : ℝ) (signChangingPeriodMap k B)] at hnat
      have hper_int := hP_per.intervalIntegral_add_eq x₀ 0; rw [zero_add] at hper_int
      rw [show 0 + x₀ = x₀ by ring, show P + x₀ = x₀ + P by ring, hper_int, hPm]
      exact hint_sum m_nat
    exact ⟨hper_L, ⟨x₀, hx₀⟩, ⟨⟨tmax, by linarith [hM_eq, hb₂_pos]⟩,
      ⟨tmin, by linarith [hm_eq, hb₂_pos]⟩⟩, hper_L.exists_ne, hint_P⟩
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    have hE_ne : ∀ t, planarEnergyE (-1) (-1) (k : ℝ) (φ t) (deriv φ t) ≠ 0 :=
      energy_ne_zero_of_nonconstant_periodic_neg_one_of_one_lt_neg (μ := -1) (q := (k : ℝ))
        (by norm_num) hk_real hang ⟨x₁, x₂, (hx₂.trans hx₁).ne'⟩ hP hper
    obtain ⟨z, hz⟩ : ∃ z, φ z = 0 := by
      rcases le_total x₁ x₂ with hle | hle
      · obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hle hang.continuous.continuousOn
          ⟨hx₂.le, hx₁.le⟩
        exact ⟨z, hz⟩
      · obtain ⟨z, _, hz⟩ := intermediate_value_Icc hle hang.continuous.continuousOn
          ⟨hx₂.le, hx₁.le⟩
        exact ⟨z, hz⟩
    have hEz_nn : 0 ≤ planarEnergyE (-1) (-1) (k : ℝ) (φ z) (deriv φ z) := by
      rw [planarEnergyE_apply, hz, planarPotentialU_zero (by linarith), add_zero]; exact sq_nonneg _
    have hEc := planarEnergyE_eq_const_of_isPlanarSystemSol hq0 hang.isPlanarSystemSol 0 z
    have hrel := two_mul_powerWaveEnergy_eq_planarEnergyE_of_odd hkodd (φ 0) (deriv φ 0)
    linarith [lt_of_le_of_ne hEz_nn (hE_ne z).symm]
  · rintro ⟨⟨x₁, x₂, hne⟩, hint0⟩
    by_contra hnot; rw [not_and_or, not_exists, not_exists] at hnot
    rcases hnot with hnonpos | hnonneg
    · have h_int := integral_pos_of_periodic_exists_pos hP hang.continuous.neg
        (fun x ↦ by simp [hper x]) (fun x ↦ by dsimp; linarith [hnonpos x])
        ⟨x₁, x₂, fun h ↦ hne (neg_inj.mp h)⟩
      change 0 < ∫ x in (0 : ℝ)..P, -φ x at h_int
      rw [intervalIntegral.integral_neg, hint0, neg_zero] at h_int; exact lt_irrefl 0 h_int
    · exact (lt_irrefl 0) (hint0 ▸ integral_pos_of_periodic_exists_pos hP hang.continuous hper
        (fun x ↦ by linarith [hnonneg x]) ⟨x₁, x₂, hne⟩)

/-- Complete classification of sign-changing (equivalently zero-mean or positive-energy) periodic
solutions of `-φ'' + φ - φ ^ k = 0` for odd `k : ℕ`, `1 < k`:
(a) sign-changing, non-constant zero-mean on `[0, P]`, and strictly positive energy
    `0 < powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)` are pairwise equivalent;
(b) under any of these conditions, setting `B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0) > 0`,
    `φ` has least positive period `signChangingPeriodMap k B`, is a time shift of
    `signChangingPeriodicProfile k B`, and its derivative has exactly `2` zeros on `[0, L)`. -/
theorem signChangingPeriodic_classification {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) {P : ℝ}
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol (k : ℝ) φ) (hP : 0 < P)
    (hper : Function.Periodic φ P) :
    (((∃ x₁ : ℝ, 0 < φ x₁) ∧ (∃ x₂ : ℝ, φ x₂ < 0)) ↔
        ((∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) ∧ ∫ x in (0 : ℝ)..P, φ x = 0)) ∧
      (((∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) ∧ ∫ x in (0 : ℝ)..P, φ x = 0) ↔
        0 < powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)) ∧
      (0 < powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0) →
        let B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)
        IsLeastPosPeriod (signChangingPeriodMap k B) φ ∧
          (∃ x₀ : ℝ, ∀ x : ℝ, φ x = signChangingPeriodicProfile k B (x + x₀)) ∧
          (∀ L : ℝ, IsLeastPosPeriod L φ →
            L = signChangingPeriodMap k B ∧ {x ∈ Set.Ico 0 L | deriv φ x = 0}.ncard = 2)) := by
  obtain ⟨hposB, hsc_B, hzm_sc⟩ := periodic_signChanging_classification_aux hk1 hkodd hsol hP hper
  refine ⟨⟨fun hsc ↦ let h := hposB (hsc_B hsc); ⟨h.2.2.2.1, h.2.2.2.2⟩, hzm_sc⟩,
    ⟨fun hzm ↦ hsc_B (hzm_sc hzm), fun hB ↦ let h := hposB hB; ⟨h.2.2.2.1, h.2.2.2.2⟩⟩,
    fun hB ↦ ?_⟩
  set B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)
  obtain ⟨hper_L, ⟨x₀, hx₀⟩, _, _, _⟩ := hposB hB
  refine ⟨hper_L, ⟨x₀, hx₀⟩, fun L hL ↦ ?_⟩
  have hLeq := hL.eq_of_isLeastPosPeriod hper_L; subst hLeq
  refine ⟨rfl, ?_⟩
  rw [ncard_deriv_eq_zero_shift hper_L.pos
    (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic hx₀]
  exact (deriv_signChangingPeriodicProfile_eq_zero_iff hk1 hB).2

/-- Asymptotic blow-up of the sign-changing period as `B → 0⁺`: `L(B) → +∞`. -/
theorem tendsto_signChangingPeriodMap_zero {k : ℕ} (hk1 : 1 < k) :
    Tendsto (signChangingPeriodMap k) (𝓝[>] 0) atTop := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  exact (tendsto_signChangingTimeMap_neg_one_nhdsGT_zeroIntercept_of_one_lt
    (μ := -1) (q := (k : ℝ)) (by norm_num) hk_real).comp (tendsto_signChangingAmplitude_zero hk1)

/-- Asymptotic decay of the sign-changing period as `B → +∞`: `L(B) → 0`. -/
theorem tendsto_signChangingPeriodMap_atTop {k : ℕ} (hk1 : 1 < k) :
    Tendsto (signChangingPeriodMap k) atTop (𝓝 0) := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  exact (tendsto_signChangingTimeMap_neg_one_atTop_of_one_lt
    (μ := -1) (q := (k : ℝ)) hk_real).comp (tendsto_signChangingAmplitude_atTop hk1)

/-- Exact image of `signChangingPeriodMap k` on `(0, +∞)`: `(0, +∞)`. -/
theorem image_signChangingPeriodMap {k : ℕ} (hk1 : 1 < k) :
    signChangingPeriodMap k '' Set.Ioi 0 = Set.Ioi 0 := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have himg_s : (fun B : ℝ ↦ Real.sqrt (2 * B)) '' Ioi 0 = Ioi 0 := by
    ext s; constructor
    · rintro ⟨B, hB, rfl⟩; exact Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hB])
    · intro hs
      have hs_pos : 0 < s := mem_Ioi.mp hs
      refine ⟨s ^ 2 / 2, mem_Ioi.mpr (by positivity), ?_⟩
      dsimp only; rw [show 2 * (s ^ 2 / 2) = s ^ 2 by ring, Real.sqrt_sq hs_pos.le]
  rw [signChangingPeriodMap_def, show (fun B ↦ signChangingPeriodByVelocity (-1) (-1) (k : ℝ)
      (Real.sqrt (2 * B))) = signChangingPeriodByVelocity (-1) (-1) (k : ℝ) ∘
      (fun B : ℝ ↦ Real.sqrt (2 * B)) from rfl, image_comp, himg_s]
  exact image_signChangingPeriodByVelocity_neg_one_of_one_lt_neg (μ := -1) (q := (k : ℝ))
    (by norm_num) hk_real

/-! ### 4. Odd-`k` Negation Symmetry, Negative Homoclinic Lobe, and Negative Periodic Orbits -/

/-- For odd integer `k : ℕ`, the nonlinear wave equation `-φ'' + φ - φ^k = 0` is invariant under
negation `φ ↦ -φ`. -/
theorem IsPowerWaveSol.neg_of_odd {k : ℕ} (hkodd : Odd k) {φ : ℝ → ℝ}
    (hsol : IsPowerWaveSol (k : ℝ) φ) :
    IsPowerWaveSol (k : ℝ) (fun x ↦ -φ x) := by
  rw [isPowerWaveSol_iff] at hsol ⊢
  refine ⟨hsol.1.neg, fun x ↦ ?_⟩
  have hdd : iteratedDeriv 2 (fun t ↦ -φ t) x = -iteratedDeriv 2 φ x := by
    change iteratedDeriv 2 (-φ) x = -iteratedDeriv 2 φ x
    exact iteratedDeriv_neg 2 φ x
  have hpow : (-φ x) ^ (k : ℝ) = -(φ x ^ (k : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_natCast, hkodd.neg_pow]
  rw [hdd, hpow]
  linarith [hsol.2 x]

/-- For odd integer `k : ℕ`, the energy first integral is even under `(φ, ξ) ↦ (-φ, -ξ)`. -/
theorem powerWaveEnergy_neg_of_odd {k : ℕ} (hkodd : Odd k) (φ ξ : ℝ) :
    powerWaveEnergy (k : ℝ) (-φ) (-ξ) = powerWaveEnergy (k : ℝ) φ ξ := by
  rw [powerWaveEnergy_apply, powerWaveEnergy_apply, neg_sq, neg_sq]
  have hpow : (-φ) ^ ((k : ℝ) + 1) = φ ^ ((k : ℝ) + 1) := by
    rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast, hkodd.add_one.neg_pow]
  rw [hpow]

/-- For odd `k : ℕ`, `1 < k`, `-homoclinicWave (k : ℝ)` is a global classical solution of
`-φ'' + φ - φ^k = 0` forming the negative homoclinic separatrix lobe (`fig2.jpeg`, line 220). -/
theorem isPowerWaveSol_negHomoclinicWave {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) :
    IsPowerWaveSol (k : ℝ) (fun x ↦ -homoclinicWave (k : ℝ) x) :=
  (isPowerWaveSol_homoclinicWave (by exact_mod_cast hk1)).neg_of_odd hkodd

/-- The negative homoclinic separatrix lobe lies on the zero-energy level `ℰ = 0`. -/
theorem powerWaveEnergy_negHomoclinicWave {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) (x : ℝ) :
    powerWaveEnergy (k : ℝ) (-homoclinicWave (k : ℝ) x)
      (deriv (fun t ↦ -homoclinicWave (k : ℝ) t) x) = 0 := by
  have hd : deriv (fun t ↦ -homoclinicWave (k : ℝ) t) x = -deriv (homoclinicWave (k : ℝ)) x := by
    change deriv (-homoclinicWave (k : ℝ)) x = -deriv (homoclinicWave (k : ℝ)) x
    exact deriv.neg
  rw [hd, powerWaveEnergy_neg_of_odd hkodd]
  exact powerWaveEnergy_homoclinicWave (by exact_mod_cast hk1) x

/-- Exponential decay of all derivatives of the negative homoclinic lobe `-homoclinicWave` as
`x → ±∞` (`fig2.jpeg`, line 220). -/
theorem tendsto_iteratedDeriv_negHomoclinicWave {k : ℕ} (hk1 : 1 < k) (n : ℕ) :
    Tendsto (iteratedDeriv n (fun x ↦ -homoclinicWave (k : ℝ) x)) atTop (𝓝 0) ∧
      Tendsto (iteratedDeriv n (fun x ↦ -homoclinicWave (k : ℝ) x)) atBot (𝓝 0) := by
  have heq : iteratedDeriv n (fun x ↦ -homoclinicWave (k : ℝ) x) =
      fun x ↦ -iteratedDeriv n (homoclinicWave (k : ℝ)) x :=
    funext fun x ↦ iteratedDeriv_neg n (homoclinicWave (k : ℝ)) x
  have hlim := tendsto_iteratedDeriv_homoclinicWave (k := (k : ℝ)) (by exact_mod_cast hk1) n
  rw [heq]
  exact ⟨by simpa using hlim.1.neg, by simpa using hlim.2.neg⟩

/-- Even negative periodic profile `φ_B⁻ := -posPeriodicProfile k B` spinning around the symmetric
center `(-1, 0)` for odd integer `k > 1` and `B ∈ (powerWaveMinEnergy k, 0)`
(`monot-per-map3-ip.tex`, lines 220, 229; `fig2.jpeg`). -/
noncomputable def negPeriodicProfile (k : ℕ) (B x : ℝ) : ℝ :=
  -posPeriodicProfile (k : ℝ) B x

theorem negPeriodicProfile_def (k : ℕ) (B : ℝ) :
    negPeriodicProfile k B = fun x ↦ -posPeriodicProfile (k : ℝ) B x := by
  unfold negPeriodicProfile; rfl

@[simp, grind =]
theorem negPeriodicProfile_apply (k : ℕ) (B x : ℝ) :
    negPeriodicProfile k B x = -posPeriodicProfile (k : ℝ) B x := by
  unfold negPeriodicProfile; rfl

/-- `negPeriodicProfile k B` is strictly negative everywhere on `ℝ`. -/
theorem negPeriodicProfile_neg {k : ℕ} (hk1 : 1 < k) {B : ℝ}
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0) (x : ℝ) :
    negPeriodicProfile k B x < 0 := by
  rw [negPeriodicProfile_apply]
  exact neg_lt_zero.mpr (posPeriodicProfile_pos (by exact_mod_cast hk1) hB x)

/-- Evenness of `negPeriodicProfile k B`: `φ_B⁻(-x) = φ_B⁻(x)`. -/
theorem negPeriodicProfile_even {k : ℕ} (hk1 : 1 < k) {B : ℝ}
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0) (x : ℝ) :
    negPeriodicProfile k B (-x) = negPeriodicProfile k B x := by
  simp only [negPeriodicProfile_apply, posPeriodicProfile_even (by exact_mod_cast hk1) hB x]

/-- `negPeriodicProfile k B` is a global classical solution of `-φ'' + φ - φ^k = 0`. -/
theorem isPowerWaveSol_negPeriodicProfile {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) {B : ℝ}
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0) :
    IsPowerWaveSol (k : ℝ) (negPeriodicProfile k B) := by
  rw [negPeriodicProfile_def]
  exact (isPowerWaveSol_posPeriodicProfile (by exact_mod_cast hk1) hB).neg_of_odd hkodd

/-- Constant Hamiltonian energy `powerWaveEnergy (k : ℝ) (φ_B⁻ x) (deriv φ_B⁻ x) = B`. -/
theorem powerWaveEnergy_negPeriodicProfile {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) {B : ℝ}
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0) (x : ℝ) :
    powerWaveEnergy (k : ℝ) (negPeriodicProfile k B x)
      (deriv (negPeriodicProfile k B) x) = B := by
  have hd : deriv (negPeriodicProfile k B) x = -deriv (posPeriodicProfile (k : ℝ) B) x := by
    rw [negPeriodicProfile_def]
    change deriv (-posPeriodicProfile (k : ℝ) B) x = -deriv (posPeriodicProfile (k : ℝ) B) x
    exact deriv.neg
  rw [negPeriodicProfile_apply, hd, powerWaveEnergy_neg_of_odd hkodd]
  exact powerWaveEnergy_posPeriodicProfile (by exact_mod_cast hk1) hB x

/-- `posPeriodMap (k : ℝ) B` is the least positive period of `negPeriodicProfile k B`. -/
theorem isLeastPosPeriod_negPeriodicProfile {k : ℕ} (hk1 : 1 < k) {B : ℝ}
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0) :
    IsLeastPosPeriod (posPeriodMap (k : ℝ) B) (negPeriodicProfile k B) := by
  rw [negPeriodicProfile_def]
  exact (isLeastPosPeriod_posPeriodicProfile (by exact_mod_cast hk1) hB).neg

/-- Exact quadrature period formula (Section 2, line 239) and min/max turning points `-b₂`, `-b₁`
over `[0, L]` for `negPeriodicProfile k B`. -/
theorem negPeriodic_quadrature_and_min_max {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) {B : ℝ}
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0) :
    posPeriodMap (k : ℝ) B =
      2 * ∫ h in (-posUpperTurning (k : ℝ) B)..(-posLowerTurning (k : ℝ) B),
        (Real.sqrt (-(2 * h ^ (k + 1) / ((k : ℝ) + 1)) + h ^ 2 + 2 * B))⁻¹ ∧
      IsLeast ((negPeriodicProfile k B) '' Set.Icc 0 (posPeriodMap (k : ℝ) B))
        (-posUpperTurning (k : ℝ) B) ∧
      IsGreatest ((negPeriodicProfile k B) '' Set.Icc 0 (posPeriodMap (k : ℝ) B))
        (-posLowerTurning (k : ℝ) B) := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have hq := posPeriodMap_eq_integral hk_real hB
  have hcomp := intervalIntegral.integral_comp_neg
    (a := posLowerTurning (k : ℝ) B) (b := posUpperTurning (k : ℝ) B)
    (fun h : ℝ ↦ (Real.sqrt (-(2 * h ^ (k + 1) / ((k : ℝ) + 1)) + h ^ 2 + 2 * B))⁻¹)
  have hcongr : ∫ h in posLowerTurning (k : ℝ) B..posUpperTurning (k : ℝ) B,
        (Real.sqrt (-(2 * h ^ ((k : ℝ) + 1) / ((k : ℝ) + 1)) + h ^ 2 + 2 * B))⁻¹ =
      ∫ h in posLowerTurning (k : ℝ) B..posUpperTurning (k : ℝ) B,
        (Real.sqrt (-(2 * (-h) ^ (k + 1) / ((k : ℝ) + 1)) + (-h) ^ 2 + 2 * B))⁻¹ := by
    refine intervalIntegral.integral_congr fun h _ ↦ ?_
    have hpow : h ^ ((k : ℝ) + 1) = (-h) ^ (k + 1) := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, hkodd.add_one.neg_pow]
    rw [hpow, neg_sq]
  have hper : posPeriodMap (k : ℝ) B =
      2 * ∫ h in (-posUpperTurning (k : ℝ) B)..(-posLowerTurning (k : ℝ) B),
        (Real.sqrt (-(2 * h ^ (k + 1) / ((k : ℝ) + 1)) + h ^ 2 + 2 * B))⁻¹ := by
    rw [hq, hcongr, hcomp]
  obtain ⟨⟨⟨x_min, hx_min, hv_min⟩, hmin_le⟩, ⟨⟨x_max, hx_max, hv_max⟩, hmax_ge⟩⟩ :=
    posPeriodicProfile_min_max hk_real hB
  refine ⟨hper, ⟨⟨x_max, hx_max, ?_⟩, ?_⟩, ⟨⟨x_min, hx_min, ?_⟩, ?_⟩⟩
  · rw [negPeriodicProfile_apply, hv_max]
  · rintro _ ⟨x, hx, rfl⟩
    rw [negPeriodicProfile_apply]
    exact neg_le_neg (hmax_ge ⟨x, hx, rfl⟩)
  · rw [negPeriodicProfile_apply, hv_min]
  · rintro _ ⟨x, hx, rfl⟩
    rw [negPeriodicProfile_apply]
    exact neg_le_neg (hmin_le ⟨x, hx, rfl⟩)

/-- Exact two-zero property of `deriv (negPeriodicProfile k B)` on `[0, L)`: the zeros are
precisely `0` and `L / 2` (and hence `.ncard = 2`). -/
theorem deriv_negPeriodicProfile_eq_zero_iff {k : ℕ} (hk1 : 1 < k) {B : ℝ}
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0) :
    {x ∈ Set.Ico 0 (posPeriodMap (k : ℝ) B) | deriv (negPeriodicProfile k B) x = 0} =
      {0, posPeriodMap (k : ℝ) B / 2} ∧
      {x ∈ Set.Ico 0 (posPeriodMap (k : ℝ) B) |
        deriv (negPeriodicProfile k B) x = 0}.ncard = 2 := by
  have hset : {x ∈ Set.Ico 0 (posPeriodMap (k : ℝ) B) | deriv (negPeriodicProfile k B) x = 0} =
      {x ∈ Set.Ico 0 (posPeriodMap (k : ℝ) B) | deriv (posPeriodicProfile (k : ℝ) B) x = 0} := by
    ext x
    have hd : deriv (negPeriodicProfile k B) x = -deriv (posPeriodicProfile (k : ℝ) B) x := by
      rw [negPeriodicProfile_def]
      change deriv (-posPeriodicProfile (k : ℝ) B) x = -deriv (posPeriodicProfile (k : ℝ) B) x
      exact deriv.neg
    simp [hd]
  rw [hset]
  exact deriv_posPeriodicProfile_eq_zero_iff (by exact_mod_cast hk1) hB

/-- Complete classification of negative non-constant periodic solutions of `-φ'' + φ - φ^k = 0`
for odd integer `k > 1`: every such solution has energy `B ∈ (powerWaveMinEnergy k, 0)`, least
positive period `posPeriodMap (k : ℝ) B`, is a time shift of `negPeriodicProfile k B`, and its
derivative has exactly `2` zeros on `[0, L)`. -/
theorem negPeriodic_classification {k : ℕ} {P : ℝ} {φ : ℝ → ℝ} (hk1 : 1 < k) (hkodd : Odd k)
    (hsol : IsPowerWaveSol (k : ℝ) φ) (hneg : ∀ x : ℝ, φ x < 0) (hP : 0 < P)
    (hper : Function.Periodic φ P) (hne : ∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) :
    let B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)
    B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0 ∧
      IsLeastPosPeriod (posPeriodMap (k : ℝ) B) φ ∧
      (∃ x₀ : ℝ, ∀ x : ℝ, φ x = negPeriodicProfile k B (x + x₀)) ∧
      (∀ L : ℝ, IsLeastPosPeriod L φ →
        L = posPeriodMap (k : ℝ) B ∧ {x ∈ Set.Ico 0 L | deriv φ x = 0}.ncard = 2) := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  let ψ : ℝ → ℝ := fun x ↦ -φ x
  have hψ_sol : IsPowerWaveSol (k : ℝ) ψ := hsol.neg_of_odd hkodd
  have hψ_pos : ∀ x : ℝ, 0 < ψ x := fun x ↦ neg_pos.mpr (hneg x)
  have hψ_per : Function.Periodic ψ P := fun x ↦ by simp [ψ, hper x]
  have hψ_ne : ∃ x₁ x₂ : ℝ, ψ x₁ ≠ ψ x₂ :=
    let ⟨x₁, x₂, hx⟩ := hne; ⟨x₁, x₂, fun h ↦ hx (neg_inj.mp h)⟩
  have hcls := posPeriodic_classification hk_real hψ_sol hψ_pos hP hψ_per hψ_ne
  have hdψ : deriv ψ 0 = -deriv φ 0 := by
    change deriv (-φ) 0 = -deriv φ 0; exact deriv.neg
  have hE : powerWaveEnergy (k : ℝ) (ψ 0) (deriv ψ 0) =
      powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0) := by
    dsimp [ψ]; rw [hdψ]; exact powerWaveEnergy_neg_of_odd hkodd (φ 0) (deriv φ 0)
  dsimp only at hcls ⊢
  rw [hE] at hcls
  refine ⟨hcls.1, ?_, ?_, fun L hL ↦ ?_⟩
  · simpa [ψ] using hcls.2.1.neg
  · obtain ⟨x₀, hx₀⟩ := hcls.2.2.1
    exact ⟨x₀, fun x ↦ by
      have h := congrArg Neg.neg (hx₀ x)
      simpa [ψ, negPeriodicProfile_apply] using h⟩
  · have hψ_L : IsLeastPosPeriod L ψ := hL.neg
    have hres := hcls.2.2.2 L hψ_L
    refine ⟨hres.1, ?_⟩
    have hset : {x ∈ Set.Ico 0 L | deriv φ x = 0} = {x ∈ Set.Ico 0 L | deriv ψ x = 0} := by
      ext x
      have hd : deriv ψ x = -deriv φ x := by change deriv (-φ) x = -deriv φ x; exact deriv.neg
      simp [hd]
    rw [hset]
    exact hres.2

end Papers.arxiv_2212_07561
