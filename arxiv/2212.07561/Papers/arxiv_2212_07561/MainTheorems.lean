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

public import Papers.arxiv_2212_07561.SpectralInertia

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Range Completion, Positive-Wave Spectral Inertia, and Main Monotonicity Theorems

Formalization of Section 3 (`\label{teospec}`, unconditional `\label{1range}` and `\label{phirange}`
for positive waves) and Theorem `\label{mainT}` (plus the odd-`k` negative-orbit counterpart around
`(-1, 0)` from `fig2.jpeg`) of Giovana Alves and Fábio Natali, *Monotonicity of the period map for
the equation $-\varphi''+\varphi-\varphi^{k}=0$* (`arXiv:2212.07561`), built under standard Lean
axioms on top of `Papers.«arxiv-2212.07561».SpectralInertia`, together with Erratum 3
counterexamples for positive periodic waves (`monot-per-map3-ip.tex`, lines 386–394 and 474–487).

## Main declarations

* **Positive and negative periodic families** (`\label{teospec}`, `\label{1range}`,
  `\label{phirange}`): `teospec`, `teospec_of_isPowerWaveSol`, `teospec_of_isPowerWaveSol_neg`,
  `one_mem_range_linearizedHillOp_pos`, `phi_pow_sub_one_mem_range_linearizedHillOp_pos`.
* **Main monotonicity theorems** (`\label{mainT}`): `strictAntiOn_signChangingPeriodMap`,
  `strictMonoOn_posPeriodMap_of_teospec`, `mainT`, `mainT_neg`.
* **Erratum 3 counterexamples**: `pos_shifted_companion_not_periodic_not_odd`,
  `erratum3_pos_shifted_companion_not_periodic_not_odd`, `pos_k2_companion_integral_eq`,
  `erratum3_pos_k2_companion_integral_at_neg_twelfth`.

## Source correspondence

* `monot-per-map3-ip.tex`, Section 1 (lines 180–184), Section 2
  (line 220, `fig2.jpeg`), and Section 3 (lines 386–415, 468–488): Lemma `\label{teospec}`,
  unconditional Lemmas `\label{1range}` and `\label{phirange}`, and Theorem `\label{mainT}`.
-/

public section

namespace Papers.arxiv_2212_07561

open _root_.ODE AddCircle HillOperator Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Real Topology

/-! ### 1. Chicone–ACP Wronskian Potential Identity and Lemma `\label{teospec}` -/

private noncomputable def chiconePotential (k h : ℝ) : ℝ :=
  (h ^ (k + 1) - 1) / (k + 1) - (h ^ 2 - 1) / 2

private noncomputable def chiconeQuotient (k h : ℝ) : ℝ :=
  if h = 1 then 0 else -chiconePotential k h / (h ^ k - h)

private lemma rpow_sub_self_ne_zero {k h : ℝ} (hk : 1 < k) (hh0 : 0 < h) (hh1 : h ≠ 1) :
    h ^ k - h ≠ 0 := by
  rcases lt_or_gt_of_ne hh1 with hlt | hgt
  · have := Real.rpow_lt_rpow_of_exponent_gt hh0 hlt hk
    rw [Real.rpow_one] at this
    exact sub_ne_zero.mpr this.ne
  · have := Real.rpow_lt_rpow_of_exponent_lt hgt hk
    rw [Real.rpow_one] at this
    exact sub_ne_zero.mpr this.ne'

private lemma hasDerivAt_chiconePotential {k h : ℝ} (hk : 1 < k) (hh0 : 0 < h) :
    HasDerivAt (chiconePotential k) (h ^ k - h) h := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ (k + 1) - 1) / (k + 1)) (h ^ k) h := by
    have hp := (hasDerivAt_id h).rpow_const (p := k + 1) (Or.inl hh0.ne')
    refine ((hp.sub_const 1).div_const (k + 1)).congr_deriv ?_
    simp only [id_eq, add_sub_cancel_right]
    field_simp [show k + 1 ≠ 0 by linarith]
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) / 2) h h := by
    refine (((hasDerivAt_id h).pow 2).sub_const 1 |>.div_const 2).congr_deriv ?_
    simp only [id_eq]
    ring
  exact h1.sub h2

private lemma hasDerivAt_chiconeQuotient_ne_one {k h : ℝ} (hk : 1 < k) (hh0 : 0 < h)
    (hh1 : h ≠ 1) :
    HasDerivAt (chiconeQuotient k)
      (-1 + chiconePotential k h * (k * h ^ (k - 1) - 1) / (h ^ k - h) ^ 2) h := by
  have hev : chiconeQuotient k =ᶠ[𝓝 h] fun t ↦ -chiconePotential k t / (t ^ k - t) := by
    filter_upwards [(isOpen_ne (x := (1 : ℝ))).mem_nhds hh1] with t ht
    simp [chiconeQuotient, ht]
  have hnum : HasDerivAt (fun t ↦ -chiconePotential k t) (-(h ^ k - h)) h :=
    (hasDerivAt_chiconePotential hk hh0).neg
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ k - t) (k * h ^ (k - 1) - 1) h := by
    have hp := (hasDerivAt_id h).rpow_const (p := k) (Or.inl hh0.ne')
    exact (hp.sub (hasDerivAt_id h)).congr_deriv (by simp)
  have hne := rpow_sub_self_ne_zero hk hh0 hh1
  refine (hnum.div hden hne).congr_of_eventuallyEq hev |>.congr_deriv ?_
  field_simp [hne]
  ring

private lemma hasDerivAt_chiconeQuotient_at_one {k : ℝ} (hk : 1 < k) :
    HasDerivAt (chiconeQuotient k) (-1 / 2) 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hden_deriv : HasDerivAt (fun t : ℝ ↦ t ^ k - t) (k - 1) 1 := by
    have hp := (hasDerivAt_id (1 : ℝ)).rpow_const (p := k) (Or.inl one_ne_zero)
    exact (hp.sub (hasDerivAt_id 1)).congr_deriv (by simp)
  have hden_slope : Tendsto (fun t : ℝ ↦ (t ^ k - t) / (t - 1)) (𝓝[≠] 1) (𝓝 (k - 1)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hden_deriv
    refine h.congr fun t ↦ ?_
    simp [slope_def_field]
  have hlhop : Tendsto (fun t : ℝ ↦ chiconePotential k t / (t - 1) ^ 2)
      (𝓝[≠] 1) (𝓝 ((k - 1) / 2)) := by
    have hnhds : ∀ᶠ t : ℝ in 𝓝[≠] 1, t ∈ Set.Ioi (0 : ℝ) :=
      nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
    have hnum_d : ∀ᶠ t : ℝ in 𝓝[≠] 1,
        HasDerivAt (chiconePotential k) (t ^ k - t) t :=
      hnhds.mono fun t ht ↦ hasDerivAt_chiconePotential hk ht
    have hden_d : ∀ᶠ t : ℝ in 𝓝[≠] 1, HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (t - 1)) t :=
      Eventually.of_forall fun t ↦
        (((hasDerivAt_id t).sub_const 1).pow 2).congr_deriv (by simp)
    have hg' : ∀ᶠ t : ℝ in 𝓝[≠] 1, 2 * (t - 1) ≠ 0 :=
      eventually_nhdsWithin_of_forall fun t ht ↦
        mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht)
    have hfa : Tendsto (chiconePotential k) (𝓝[≠] 1) (𝓝 0) := by
      have hc := (hasDerivAt_chiconePotential hk one_pos).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      have h0 : chiconePotential k 1 = 0 := by
        dsimp only [chiconePotential]
        rw [Real.one_rpow, one_pow, sub_self, zero_div, zero_div, sub_zero]
      rwa [h0] at hc
    have hga : Tendsto (fun t : ℝ ↦ (t - 1) ^ 2) (𝓝[≠] 1) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (t - 1) ^ 2) := (continuous_id.sub continuous_const).pow 2
      have h := hc.continuousAt (x := (1 : ℝ)) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      simpa using h
    have hdiv : Tendsto (fun t : ℝ ↦ (t ^ k - t) / (2 * (t - 1)))
        (𝓝[≠] 1) (𝓝 ((k - 1) / 2)) := by
      have h := hden_slope.div_const 2
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 1)
      have ht0 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
      field_simp [ht0]
    exact HasDerivAt.lhopital_zero_nhdsNE hnum_d hden_d hg' hfa hga hdiv
  have hlim : Tendsto (fun t : ℝ ↦
      -(chiconePotential k t / (t - 1) ^ 2) / ((t ^ k - t) / (t - 1)))
      (𝓝[≠] 1) (𝓝 (-(k - 1) / 2 / (k - 1))) := by
    have h1 := (hlhop.neg.div hden_slope (sub_ne_zero.mpr hk.ne'))
    convert h1 using 2
    ring
  have hval : -(k - 1) / 2 / (k - 1) = -1 / 2 := by
    have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk.ne'
    field_simp [hk1]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 1)
  have ht0 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  rw [slope_def_field]
  have h1 : chiconeQuotient k 1 = 0 := by
    dsimp only [chiconeQuotient]; exact ite_eq_left_iff.2 fun h ↦ absurd rfl h
  have h2 : chiconeQuotient k t = -chiconePotential k t / (t ^ k - t) := by
    dsimp only [chiconeQuotient]; exact ite_eq_right_iff.2 fun h ↦ absurd h ht
  rw [h1, h2, sub_zero]
  field_simp [ht0]

private lemma chicone_lyapunov_lt_zero {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let φ := posPeriodicProfile k B
    let L := posPeriodMap k B
    let hL : 0 < L := (isLeastPosPeriod_posPeriodicProfile hk hB).pos
    let hspec := isHillSol_deriv_posPeriodicProfile hk hB
    let hQ : Continuous (linearizedPotential k φ) := continuous_linearizedPotential_pos hk hB
    let hperQ : Function.Periodic (linearizedPotential k φ) L :=
      periodic_linearizedPotential_pos hk hB
    let hp : IsHillSol (linearizedPotential k φ) (deriv φ) := by
      rw [linearizedPotential_def]; exact hspec.1
    floquetShift hL hQ hperQ hp hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) < 0 := by
  intro φ L hL hspec hQ hperQ hp
  let yBar := normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1
  let θ := floquetShift hL hQ hperQ hp hspec.2.1 hspec.2.2.1
    (normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1)
    (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
  have hsol := isPowerWaveSol_posPeriodicProfile hk hB
  have hpos := posPeriodicProfile_pos hk hB
  have hyBar := normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1
  have hφ_diff : Differentiable ℝ φ := hsol.contDiff.differentiable (by decide)
  have hdφ_diff : Differentiable ℝ (deriv φ) :=
    (isHillSol_iff _ _ |>.mp hp).1.differentiable (by decide)
  have hyBar_diff : Differentiable ℝ yBar :=
    (isHillSol_iff _ _ |>.mp hyBar).1.differentiable (by decide)
  have hdyBar_diff : Differentiable ℝ (deriv yBar) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := yBar)).mp
      (isHillSol_iff _ _ |>.mp hyBar).1).2.2.differentiable one_ne_zero
  have hddφ : ∀ x : ℝ, deriv (deriv φ) x = φ x - φ x ^ k := fun x ↦ by
    have h2 := hsol.ode x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
    linarith
  have hddyBar : ∀ x : ℝ, deriv (deriv yBar) x = (1 - k * φ x ^ (k - 1)) * yBar x := fun x ↦ by
    have h2 := (isHillSol_iff _ _ |>.mp hyBar).2 x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      linearizedPotential_apply] at h2
    linarith
  have hW : ∀ x : ℝ, deriv φ x * deriv yBar x = 1 + (φ x - φ x ^ k) * yBar x := fun x ↦ by
    have hx := hillWronskian_normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1 x
    rw [hillWronskian_apply] at hx
    change deriv φ x * deriv yBar x - deriv (deriv φ) x * yBar x = 1 at hx
    rw [hddφ x] at hx
    linarith
  let c₀ : ℝ := k / (6 * (k - 1))
  let G : ℝ → ℝ := fun x ↦
    chiconeQuotient k (φ x) * deriv yBar x + (1 / 2 : ℝ) * deriv φ x * yBar x + c₀ * deriv φ x
  let Ψ : ℝ → ℝ := fun x ↦
    if φ x = 1 then 0
    else -acpConvexityF (-1) (-1) k (φ x) /
      (2 * planarPotentialUDeriv1 (-1) (-1) k (φ x) ^ 2)
  have hΨ_nonpos : ∀ x : ℝ, Ψ x ≤ 0 := fun x ↦ by
    dsimp only [Ψ]
    split_ifs with h1
    · exact le_rfl
    · have hμq : 0 < (-1 : ℝ) * (1 - k) := by nlinarith
      have hq0 : 0 < k := zero_lt_one.trans hk
      have hε : (-1 : ℝ) * |(-1 : ℝ)| = -1 := by norm_num
      have hcp : planarCriticalPoint (-1) k = 1 := by simp [planarCriticalPoint_apply]
      have hF : 0 < acpConvexityF (-1) (-1) k (φ x) :=
        acpConvexityF_pos hμq hq0 hε (hpos x) (by rw [hcp]; exact h1)
      have hU1 : planarPotentialUDeriv1 (-1) (-1) k (φ x) ≠ 0 := by
        rw [planarPotentialUDeriv1_apply]
        have hne := rpow_sub_self_ne_zero hk (hpos x) h1
        intro hz
        apply hne
        linarith
      exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr hF)
        (mul_pos two_pos (sq_pos_of_ne_zero hU1))).le
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (Ψ x) x := fun x ↦ by
    have hdφ := (hφ_diff x).hasDerivAt
    have hddφ_x := (hdφ_diff x).hasDerivAt
    rw [hddφ x] at hddφ_x
    have hdyBar := (hyBar_diff x).hasDerivAt
    have hddyBar_x := (hdyBar_diff x).hasDerivAt
    rw [hddyBar x] at hddyBar_x
    by_cases h1 : φ x = 1
    · have hU : HasDerivAt (fun t ↦ chiconeQuotient k (φ t)) (-1 / 2 * deriv φ x) x := by
        have h : HasDerivAt (chiconeQuotient k) (-1 / 2) (φ x) := by
          rw [h1]; exact hasDerivAt_chiconeQuotient_at_one hk
        exact h.comp x hdφ
      have hUval : chiconeQuotient k (φ x) = 0 := by
        dsimp only [chiconeQuotient]; exact ite_eq_left_iff.2 fun h ↦ absurd h1 h
      have hG1 := hU.mul hddyBar_x
      have hG2 := (hddφ_x.const_mul (1 / 2 : ℝ)).mul hdyBar
      have hG3 := hddφ_x.const_mul c₀
      have hΨ_eq : Ψ x = 0 := by
        dsimp only [Ψ]; exact ite_eq_left_iff.2 fun h ↦ absurd h1 h
      rw [hΨ_eq]
      refine ((hG1.add hG2).add hG3).congr_deriv ?_
      rw [hUval, h1]
      simp only [Real.one_rpow, sub_self, mul_zero]
      ring
    · have hU : HasDerivAt (fun t ↦ chiconeQuotient k (φ t))
          ((-1 + chiconePotential k (φ x) * (k * φ x ^ (k - 1) - 1) /
            (φ x ^ k - φ x) ^ 2) * deriv φ x) x :=
        (hasDerivAt_chiconeQuotient_ne_one hk (hpos x) h1).comp x hdφ
      have hG1 := hU.mul hddyBar_x
      have hG2 := (hddφ_x.const_mul (1 / 2 : ℝ)).mul hdyBar
      have hG3 := hddφ_x.const_mul c₀
      refine ((hG1.add hG2).add hG3).congr_deriv ?_
      have hΨ_eq : Ψ x = -acpConvexityF (-1) (-1) k (φ x) /
          (2 * planarPotentialUDeriv1 (-1) (-1) k (φ x) ^ 2) := by
        dsimp only [Ψ]; exact ite_eq_right_iff.2 fun h ↦ absurd h h1
      rw [hΨ_eq]
      set u := φ x
      set v := deriv φ x
      set y := yBar x
      set yp := deriv yBar x
      set W := chiconePotential k u
      set W1 := u ^ k - u
      set W2 := k * u ^ (k - 1) - 1
      have hW1_ne : W1 ≠ 0 := rpow_sub_self_ne_zero hk (hpos x) h1
      have hU_val : chiconeQuotient k u = -W / W1 := by
        dsimp only [chiconeQuotient]; exact ite_eq_right_iff.2 fun h ↦ absurd h h1
      have hW_rel : v * yp = 1 - W1 * y := by
        have hx := hW x; dsimp only [v, yp, u, y, W1] at *; linarith
      have hk1_ne : k - 1 ≠ 0 := sub_ne_zero.mpr hk.ne'
      have hk_add_ne : k + 1 ≠ 0 := by linarith
      have hcp1 : planarCriticalPoint (-1) k = 1 := by simp [planarCriticalPoint_apply]
      have hposU : positiveEnergyOffset (-1) (-1) k u = 2 * W := by
        rw [positiveEnergyOffset_apply, planarPotentialU_apply, planarPotentialU_apply, hcp1,
          abs_of_pos (hpos x), abs_one, Real.one_rpow]
        dsimp only [W, chiconePotential]
        field_simp [hk_add_ne]
        ring
      have hU1_eq : planarPotentialUDeriv1 (-1) (-1) k u = 2 * W1 := by
        rw [planarPotentialUDeriv1_apply]; dsimp only [W1]; ring
      have hU2_eq : planarPotentialUDeriv2 (-1) (-1) k u = 2 * W2 := by
        rw [planarPotentialUDeriv2_apply]; dsimp only [W2]; ring
      have hc_eq : planarPotentialUDeriv3 (-1) k (planarCriticalPoint (-1) k) /
          (3 * planarPotentialUDeriv2 (-1) (-1) k (planarCriticalPoint (-1) k) ^ 2) = c₀ := by
        rw [hcp1, planarPotentialUDeriv3_apply, planarPotentialUDeriv2_apply,
          Real.one_rpow, Real.one_rpow, mul_one, mul_one]
        dsimp only [c₀]
        have hden : (2 * (-1 : ℝ) - 2 * (-1) * k) ^ 2 = 4 * (k - 1) ^ 2 := by ring
        rw [hden]
        field_simp [hk1_ne]
        ring
      have hF_eq : acpConvexityF (-1) (-1) k u =
          4 * (W1 ^ 2 - 2 * W * W2 + 2 * c₀ * W1 ^ 3) := by
        rw [acpConvexityF_apply, hposU, hU1_eq, hU2_eq, hc_eq]
        ring
      have hterm1 : ((-1 + W * W2 / W1 ^ 2) * v) * yp =
          (-1 + W * W2 / W1 ^ 2) * (1 - W1 * y) := by
        rw [mul_assoc, hW_rel]
      have hterm2 : (1 / 2 : ℝ) * (u - u ^ k) * y + (1 / 2 : ℝ) * v * yp =
          1 / 2 - W1 * y := by
        have : u - u ^ k = -W1 := by dsimp [W1]; ring
        rw [this, mul_assoc (1 / 2 : ℝ) v yp, hW_rel]
        ring
      have hterm3 : c₀ * (u - u ^ k) = -c₀ * W1 := by
        have : u - u ^ k = -W1 := by dsimp [W1]; ring
        rw [this]; ring
      rw [hU_val, hF_eq, hU1_eq, show (1 - k * u ^ (k - 1)) = -W2 by dsimp [W2]; ring,
        hterm1, show (-1 + W * W2 / W1 ^ 2) * (1 - W1 * y) +
          (-W / W1 * (-W2 * y)) + ((1 / 2 : ℝ) * (u - u ^ k) * y + (1 / 2 : ℝ) * v * yp) +
          c₀ * (u - u ^ k) =
          ((-1 + W * W2 / W1 ^ 2) * (1 - W1 * y) + (-W / W1 * (-W2 * y))) +
          ((1 / 2 : ℝ) * (u - u ^ k) * y + (1 / 2 : ℝ) * v * yp) + c₀ * (u - u ^ k) by ring,
        hterm2, hterm3]
      field_simp [hW1_ne]
      ring
  have hG_anti : Antitone G :=
    antitone_of_deriv_nonpos (fun x ↦ (hG_deriv x).differentiableAt)
      (fun x ↦ by rw [(hG_deriv x).deriv]; exact hΨ_nonpos x)
  have hφ0_lt1 : φ 0 < 1 := by
    have hdd0 : 0 < φ 0 - φ 0 ^ k := by
      have h2 := hspec.2.2.2.2; rwa [hddφ 0] at h2
    by_contra hge1
    have h1le := not_lt.mp hge1
    rcases eq_or_lt_of_le h1le with h1eq | h1lt
    · rw [← h1eq, Real.one_rpow, sub_self] at hdd0; exact lt_irrefl 0 hdd0
    · have := Real.rpow_lt_rpow_of_exponent_lt h1lt hk
      rw [Real.rpow_one] at this
      linarith
  have hΨ0_neg : Ψ 0 < 0 := by
    have hΨ_eq : Ψ 0 = -acpConvexityF (-1) (-1) k (φ 0) /
        (2 * planarPotentialUDeriv1 (-1) (-1) k (φ 0) ^ 2) := by
      dsimp only [Ψ]; exact ite_eq_right_iff.2 fun h ↦ absurd h hφ0_lt1.ne
    rw [hΨ_eq]
    have hμq : 0 < (-1 : ℝ) * (1 - k) := by nlinarith
    have hq0 : 0 < k := zero_lt_one.trans hk
    have hε : (-1 : ℝ) * |(-1 : ℝ)| = -1 := by norm_num
    have hcp : planarCriticalPoint (-1) k = 1 := by simp [planarCriticalPoint_apply]
    have hF : 0 < acpConvexityF (-1) (-1) k (φ 0) :=
      acpConvexityF_pos hμq hq0 hε (hpos 0) (by rw [hcp]; exact hφ0_lt1.ne)
    have hU1 : planarPotentialUDeriv1 (-1) (-1) k (φ 0) ≠ 0 := by
      rw [planarPotentialUDeriv1_apply]
      have hne := rpow_sub_self_ne_zero hk (hpos 0) hφ0_lt1.ne
      intro hz; apply hne; linarith
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hF) (mul_pos two_pos (sq_pos_of_ne_zero hU1))
  have hGt_neg : ∃ t ∈ Set.Ioo 0 L, G t < G 0 := by
    have hlim := hasDerivAt_iff_tendsto_slope.mp (hG_deriv 0)
    have hev := hlim.eventually (Iio_mem_nhds hΨ0_neg)
    have hev_gt : ∀ᶠ t : ℝ in 𝓝[>] 0, slope G 0 t < 0 :=
      (hev.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).mono fun _ ht ↦ ht
    obtain ⟨t, ht_slope, ht_mem⟩ := (hev_gt.and (Ioo_mem_nhdsGT hL)).exists
    rw [slope_def_field, sub_zero] at ht_slope
    have ht_diff : G t - G 0 < 0 := (div_neg_iff.mp ht_slope).elim
      (fun h ↦ absurd h.2 (not_lt_of_gt ht_mem.1)) (fun h ↦ h.1)
    exact ⟨t, ht_mem, sub_neg.mp ht_diff⟩
  obtain ⟨t, ht_mem, hGt_lt⟩ := hGt_neg
  have hGL_lt : G L < G 0 := (hG_anti ht_mem.2.le).trans_lt hGt_lt
  have hdyL : deriv yBar L = θ * deriv (deriv φ) 0 := by
    have hpeq := (normalizedFloquetSol_period_eq hL hQ hperQ hp hspec.2.1
      hspec.2.2.1 hspec.2.2.2.1).2
    have hdp0 : deriv (deriv φ) 0 ≠ 0 := hspec.2.2.2.2.ne'
    change θ = deriv yBar L / deriv (deriv φ) 0 at hpeq
    exact ((eq_div_iff hdp0).mp hpeq).symm
  have hG0 : G 0 = 0 := by
    have hdy0 : deriv yBar 0 = 0 := by
      have hspec_fn : (fun x ↦ yBar (x + L)) = fun x ↦ yBar x + θ * deriv φ x :=
        funext (floquetShift_spec hL hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar
          (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero))
      have hd := congrFun (congrArg deriv hspec_fn) 0
      have hdL : deriv (fun x ↦ yBar (x + L)) 0 = deriv yBar L := by
        rw [deriv_comp_add_const, zero_add]
      have hdR : deriv (fun x ↦ yBar x + θ * deriv φ x) 0 =
          deriv yBar 0 + θ * deriv (deriv φ) 0 :=
        ((hyBar_diff 0).hasDerivAt.add ((hdφ_diff 0).hasDerivAt.const_mul θ)).deriv
      rw [hdL, hdR, hdyL] at hd
      linarith
    dsimp only [G]
    rw [hdy0, hspec.2.2.2.1, mul_zero, mul_zero, zero_mul, mul_zero, add_zero, add_zero]
  let E : ℝ := B - powerWaveMinEnergy k
  have hE_pos : 0 < E := sub_pos.mpr hB.1
  have hW_at0 : chiconePotential k (φ 0) = E := by
    have hEn := powerWaveEnergy_posPeriodicProfile hk hB 0
    rw [powerWaveEnergy_apply, hspec.2.2.2.1, zero_pow two_ne_zero, zero_div, zero_sub] at hEn
    dsimp only [E, chiconePotential]
    rw [powerWaveMinEnergy_apply, ← hEn]
    have hk_add : k + 1 ≠ 0 := by linarith
    field_simp [hk_add]
    ring
  have hφL : φ L = φ 0 := by
    simpa [φ, L] using (isLeastPosPeriod_posPeriodicProfile hk hB).periodic 0
  have hdφL : deriv φ L = 0 := by
    have hp_per := hspec.2.1 0
    rw [zero_add] at hp_per
    exact hp_per.trans hspec.2.2.2.1
  have hGL_eq : G L = E * θ := by
    dsimp only [G]
    rw [hφL, hdφL, mul_zero, zero_mul, mul_zero, add_zero, add_zero, hdyL]
    have hU0 : chiconeQuotient k (φ 0) = E / deriv (deriv φ) 0 := by
      have hU0_eq : chiconeQuotient k (φ 0) = -chiconePotential k (φ 0) / (φ 0 ^ k - φ 0) := by
        dsimp only [chiconeQuotient]; exact ite_eq_right_iff.2 fun h ↦ absurd h hφ0_lt1.ne
      rw [hU0_eq, hW_at0, hddφ 0]
      have hne : φ 0 - φ 0 ^ k ≠ 0 := by rw [← hddφ 0]; exact hspec.2.2.2.2.ne'
      have hne' : φ 0 ^ k - φ 0 ≠ 0 := fun h ↦ hne (by linarith)
      field_simp [hne, hne']
      ring
    rw [hU0]
    have hdp0 : deriv (deriv φ) 0 ≠ 0 := hspec.2.2.2.2.ne'
    field_simp [hdp0]
  rw [hG0, hGL_eq] at hGL_lt
  exact (mul_neg_iff.mp hGL_lt).elim (fun h ↦ h.2)
    (fun h ↦ absurd h.1 (not_lt_of_gt hE_pos))

/-- **Lemma `\label{teospec}`**: for any `k > 1` and `B ∈ (powerWaveMinEnergy k, 0)`, the
linearized Hill operator around the positive periodic solution `φ = posPeriodicProfile k B`
satisfies `n(ℒ) = 1`, `z(ℒ) = 1`, `ker(ℒ) = span {φ'}`, `θ < 0`, and `∂L/∂B > 0`. -/
theorem teospec {k B : ℝ} (hk : 1 < k) (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let φ := posPeriodicProfile k B
    let L := posPeriodMap k B
    let hL : Fact (0 < L) := ⟨(isLeastPosPeriod_posPeriodicProfile hk hB).pos⟩
    let hQ : Continuous (linearizedPotential k φ) := continuous_linearizedPotential_pos hk hB
    let hperQ : Function.Periodic (linearizedPotential k φ) L :=
      periodic_linearizedPotential_pos hk hB
    let Q := AddCircle.liftContinuous L hQ hperQ
    let hspec := isHillSol_deriv_posPeriodicProfile hk hB
    let hp : IsHillSol (linearizedPotential k φ) (deriv φ) := by
      rw [linearizedPotential_def]; exact hspec.1
    let θ := floquetShift hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
    hillNegIndex L Q = 1 ∧
      hillNullity L Q = 1 ∧
      Module.finrank ℝ (LinearMap.ker (linearizedHillOp L k φ hQ hperQ).toLinearMap) = 1 ∧
      (∀ p : AddCircle.PeriodicH L 2, linearizedHillOp L k φ hQ hperQ p = 0 →
        ∃ c : ℝ, ∀ x : ℝ, p.toContinuousMap L (by decide) (x : AddCircle L) = c * deriv φ x) ∧
      θ < 0 ∧
      HasDerivAt (posPeriodMap k) (-θ) B ∧
      0 < deriv (posPeriodMap k) B := by
  intro φ L hL hQ hperQ Q hspec hp θ
  have hsol := isPowerWaveSol_posPeriodicProfile hk hB
  have hpos := posPeriodicProfile_pos hk hB
  have hper := (isLeastPosPeriod_posPeriodicProfile hk hB).periodic
  have hne : ∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂ := by
    have hLper := isLeastPosPeriod_posPeriodicProfile hk hB
    by_contra hconst
    push Not at hconst
    have hper1 : Function.Periodic φ (L / 2) := fun x ↦ hconst (x + L / 2) x
    linarith [hLper.le_of_periodic (by linarith [hL.out]) hper1, hL.out]
  have hconv := lemamin_converse hk hsol hpos (isLeastPosPeriod_posPeriodicProfile hk hB) hne
  let f : AddCircle.PeriodicH L 1 →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun v _ ↦ ∫ x in (0 : ℝ)..L, φ x ^ k * v.toContinuousMap L le_rfl (x : AddCircle L)
      map_add' := fun u v ↦ by
        ext _
        have hcu : Continuous
            (fun x : ℝ ↦ φ x ^ k * u.toContinuousMap L le_rfl (x : AddCircle L)) :=
          (hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne').mul
            ((u.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L))
        have hcv : Continuous
            (fun x : ℝ ↦ φ x ^ k * v.toContinuousMap L le_rfl (x : AddCircle L)) :=
          (hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne').mul
            ((v.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L))
        simp only [Pi.add_apply, map_add, ContinuousMap.add_apply, mul_add]
        exact intervalIntegral.integral_add
          (hcu.intervalIntegrable 0 L) (hcv.intervalIntegrable 0 L)
      map_smul' := fun c v ↦ by
        ext _
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_smul,
          ContinuousMap.smul_apply]
        have heq : (fun x : ℝ ↦ φ x ^ k * (c * v.toContinuousMap L le_rfl (x : AddCircle L))) =
            fun x : ℝ ↦ c * (φ x ^ k * v.toContinuousMap L le_rfl (x : AddCircle L)) := by
          funext x; ring
        rw [heq, intervalIntegral.integral_const_mul] }
  have hle1 : hillNegIndex L Q ≤ 1 := by
    refine hillNegIndex_le_of_nonneg_on_ker L Q f fun v hv ↦ ?_
    rw [LinearMap.mem_ker] at hv
    have hv0 : ∫ x in (0 : ℝ)..L, φ x ^ k * v.toContinuousMap L le_rfl (x : AddCircle L) = 0 :=
      congrFun hv 0
    rw [← linearizedHillForm_apply L k φ hQ hperQ v v]
    exact hconv.2.2 v hv0
  have hge1 : 1 ≤ hillNegIndex L Q := by
    let u := AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
      (AddCircle.PeriodicH.ofContDiffTwo L hsol.contDiff hper)
    have hform_neg : hillForm L Q u u < 0 := by
      rw [← linearizedHillForm_apply L k φ hQ hperQ u u]
      exact (linearizedHillForm_self_neg L hk hsol hper hpos hQ hperQ).2
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      rw [hu0, hillForm_zero_left] at hform_neg
      exact lt_irrefl 0 hform_neg
    let W := Submodule.span ℝ ({u} : Set (AddCircle.PeriodicH L 1))
    have hfinW : Module.finrank ℝ W = 1 := finrank_span_singleton hu_ne
    refine le_hillNegIndex_of_neg_on_submodule L Q W hfinW fun w hw hwne ↦ ?_
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    have hc : c ≠ 0 := fun h ↦ hwne (by simp [h])
    rw [hillForm_smul_left, hillForm_smul_right]
    have hmul : c * (c * hillForm L Q u u) = c ^ 2 * hillForm L Q u u := by ring
    rw [hmul]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hform_neg
  have hneg1 : hillNegIndex L Q = 1 := le_antisymm hle1 hge1
  have hθ_neg : θ < 0 := chicone_lyapunov_lt_zero hk hB
  obtain ⟨_, hnull, hfin, _⟩ := (specprop_pos hk hB).2 hθ_neg
  have hker := ker_eq_span_deriv_of_finrank_one hQ hperQ hp hspec.2.1 hspec.2.2.1
    (by rw [linearizedHillOp_def] at hfin; exact hfin)
  have hQ'_cont : Continuous (fun x ↦ 1 - k * φ x ^ (k - 1)) :=
    continuous_const.sub (continuous_const.mul
      ((isPowerWaveSol_posPeriodicProfile hk hB).contDiff.continuous.rpow_const
        fun x ↦ Or.inl (posPeriodicProfile_pos hk hB x).ne'))
  have hQ'_per : Function.Periodic (fun x ↦ 1 - k * φ x ^ (k - 1)) L := fun x ↦ by
    dsimp only [φ, L]
    rw [(isLeastPosPeriod_posPeriodicProfile hk hB).periodic x]
  have hθ_congr : θ = floquetShift hL.out hQ'_cont hQ'_per hspec.1 hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ'_cont hspec.1 hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) :=
    floquetShift_congr_pot hL.out (linearizedPotential_def k φ) hQ hperQ hp
      hQ'_cont hQ'_per hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
  have hderiv_at : HasDerivAt (posPeriodMap k) (-θ) B := by
    rw [hθ_congr]
    exact hasDerivAt_posPeriodMap hk hB
  have hderiv_pos : 0 < deriv (posPeriodMap k) B := by
    have heq := deriv_posPeriodMap_eq_neg_floquetShift hk hB
    dsimp only at heq
    rw [heq, ← hθ_congr]
    exact neg_pos.mpr hθ_neg
  exact ⟨hneg1, hnull, hfin,
    fun p hp_k ↦ hker p (by rw [← linearizedHillOp_def]; exact hp_k),
    hθ_neg, hderiv_at, hderiv_pos⟩

/-- Unconditional Lemma `\label{1range}` for the positive periodic family
(`1 < k`, `B ∈ (powerWaveMinEnergy k, 0)`): `1 ∈ range(ℒ)`. -/
theorem one_mem_range_linearizedHillOp_pos {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let _hL : Fact (0 < posPeriodMap k B) := ⟨(isLeastPosPeriod_posPeriodicProfile hk hB).pos⟩
    AddCircle.liftRealL2 (posPeriodMap k B) (continuous_const (y := (1 : ℝ))) (fun _ ↦ rfl) ∈
      Set.range (linearizedHillOp (posPeriodMap k B) k (posPeriodicProfile k B)
        (continuous_linearizedPotential_pos hk hB)
        (periodic_linearizedPotential_pos hk hB)) := by
  intro _hL
  exact one_mem_range_linearizedHillOp_pos_of_ker_eq_span hk hB (teospec hk hB).2.2.2.1

/-- Unconditional Lemma `\label{phirange}` (`φ^{k - 1} ∈ range(ℒ)`) for the positive periodic
family (`1 < k`, `B ∈ (powerWaveMinEnergy k, 0)`). -/
theorem phi_pow_sub_one_mem_range_linearizedHillOp_pos {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let _hL : Fact (0 < posPeriodMap k B) := ⟨(isLeastPosPeriod_posPeriodicProfile hk hB).pos⟩
    let hpow : Continuous (fun x ↦ posPeriodicProfile k B x ^ (k - 1)) :=
      (isPowerWaveSol_posPeriodicProfile hk hB).contDiff.continuous.rpow_const
        fun x ↦ Or.inl (posPeriodicProfile_pos hk hB x).ne'
    let hperpow : Function.Periodic (fun x ↦ posPeriodicProfile k B x ^ (k - 1))
        (posPeriodMap k B) := fun x ↦ by
      dsimp only
      rw [(isLeastPosPeriod_posPeriodicProfile hk hB).periodic x]
    AddCircle.liftRealL2 (posPeriodMap k B) hpow hperpow ∈
      Set.range (linearizedHillOp (posPeriodMap k B) k (posPeriodicProfile k B)
        (continuous_linearizedPotential_pos hk hB)
        (periodic_linearizedPotential_pos hk hB)) := by
  intro _hL hpow hperpow
  exact phi_pow_sub_one_mem_range_linearizedHillOp_pos_of_ker_eq_span hk hB (teospec hk hB).2.2.2.1

/-- General solution-classification form of Lemma `\label{teospec}` for any `k > 1` and any
positive non-constant `P`-periodic solution `φ` of `-φ'' + φ - φ^k = 0`. -/
theorem teospec_of_isPowerWaveSol {k P : ℝ} {φ : ℝ → ℝ} (hk : 1 < k)
    (hsol : IsPowerWaveSol k φ) (hpos : ∀ x : ℝ, 0 < φ x) (hP : 0 < P)
    (hper : Function.Periodic φ P) (hne : ∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) :
    let B := powerWaveEnergy k (φ 0) (deriv φ 0)
    let L := posPeriodMap k B
    B ∈ Set.Ioo (powerWaveMinEnergy k) 0 ∧
      IsLeastPosPeriod L φ ∧
      ∃ (_hL : Fact (0 < L))
        (hQ : Continuous (linearizedPotential k φ))
        (hperQ : Function.Periodic (linearizedPotential k φ) L),
        hillNegIndex L (AddCircle.liftContinuous L hQ hperQ) = 1 ∧
          hillNullity L (AddCircle.liftContinuous L hQ hperQ) = 1 ∧
          Module.finrank ℝ
            (LinearMap.ker (linearizedHillOp L k φ hQ hperQ).toLinearMap) = 1 ∧
          0 < deriv (posPeriodMap k) B := by
  intro B L
  obtain ⟨hB, hleast, ⟨x₀, hx₀⟩, _⟩ := posPeriodic_classification hk hsol hpos hP hper hne
  have hL : Fact (0 < L) := ⟨hleast.pos⟩
  have hQ : Continuous (linearizedPotential k φ) := by
    rw [linearizedPotential_def]
    exact continuous_const.sub (continuous_const.mul
      (hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'))
  have hperQ : Function.Periodic (linearizedPotential k φ) L := fun x ↦ by
    simp only [linearizedPotential_apply]
    rw [hleast.periodic x]
  refine ⟨hB, hleast, hL, hQ, hperQ, ?_⟩
  let φ₀ := posPeriodicProfile k B
  have hQ₀ : Continuous (linearizedPotential k φ₀) := by
    dsimp only [φ₀]
    exact continuous_linearizedPotential_pos hk hB
  have hperQ₀ : Function.Periodic (linearizedPotential k φ₀) L := by
    dsimp only [φ₀, L]
    exact periodic_linearizedPotential_pos hk hB
  have hQ_eq : AddCircle.liftContinuous L hQ hperQ =
      AddCircle.liftContinuous L (hQ₀.comp (continuous_id.sub continuous_const))
        (fun x ↦ (congrArg (linearizedPotential k φ₀)
          (add_sub_right_comm x L (-x₀))).trans (hperQ₀ (x - (-x₀)))) := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp only [AddCircle.liftContinuous_coe, linearizedPotential_apply, Function.comp_def,
      Pi.sub_apply, id_eq, sub_neg_eq_add]
    dsimp only [φ₀, B]
    rw [hx₀ x]
  have hts := teospec hk hB
  have hidx_eq : hillNegIndex L (AddCircle.liftContinuous L hQ hperQ) =
      hillNegIndex L (AddCircle.liftContinuous L hQ₀ hperQ₀) := by
    rw [hQ_eq]; exact HillOperator.hillNegIndex_translate hQ₀ hperQ₀ (-x₀)
  have hnull_eq : hillNullity L (AddCircle.liftContinuous L hQ hperQ) =
      hillNullity L (AddCircle.liftContinuous L hQ₀ hperQ₀) := by
    rw [hQ_eq]; exact HillOperator.hillNullity_translate hQ₀ hperQ₀ (-x₀)
  refine ⟨hidx_eq.trans hts.1, hnull_eq.trans hts.2.1, ?_, hts.2.2.2.2.2.2⟩
  rw [linearizedHillOp_def, finrank_ker_hillOp_eq_hillNullity, hnull_eq]
  exact hts.2.1

/-- General solution-classification form of Lemma `\label{teospec}` for any odd integer `k > 1`
and any negative non-constant `P`-periodic solution `φ` of `-φ'' + φ - φ^k = 0` spinning around
`(-1, 0)` (`fig2.jpeg`, line 220). -/
theorem teospec_of_isPowerWaveSol_neg {k : ℕ} {P : ℝ} {φ : ℝ → ℝ} (hk1 : 1 < k) (hkodd : Odd k)
    (hsol : IsPowerWaveSol (k : ℝ) φ) (hneg : ∀ x : ℝ, φ x < 0) (hP : 0 < P)
    (hper : Function.Periodic φ P) (hne : ∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) :
    let B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)
    let L := posPeriodMap (k : ℝ) B
    B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0 ∧
      IsLeastPosPeriod L φ ∧
      ∃ (_hL : Fact (0 < L))
        (hQ : Continuous (linearizedPotential (k : ℝ) φ))
        (hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L),
        hillNegIndex L (AddCircle.liftContinuous L hQ hperQ) = 1 ∧
          hillNullity L (AddCircle.liftContinuous L hQ hperQ) = 1 ∧
          Module.finrank ℝ
            (LinearMap.ker (linearizedHillOp L (k : ℝ) φ hQ hperQ).toLinearMap) = 1 ∧
          0 < deriv (posPeriodMap (k : ℝ)) B := by
  intro B L
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  let ψ : ℝ → ℝ := fun x ↦ -φ x
  have hψ_sol : IsPowerWaveSol (k : ℝ) ψ := hsol.neg_of_odd hkodd
  have hψ_pos : ∀ x : ℝ, 0 < ψ x := fun x ↦ neg_pos.mpr (hneg x)
  have hψ_per : Function.Periodic ψ P := fun x ↦ by simp [ψ, hper x]
  have hψ_ne : ∃ x₁ x₂ : ℝ, ψ x₁ ≠ ψ x₂ :=
    let ⟨x₁, x₂, hx⟩ := hne; ⟨x₁, x₂, fun h ↦ hx (neg_inj.mp h)⟩
  have hts := teospec_of_isPowerWaveSol hk_real hψ_sol hψ_pos hP hψ_per hψ_ne
  have hdψ : deriv ψ 0 = -deriv φ 0 := by
    change deriv (-φ) 0 = -deriv φ 0; exact deriv.neg
  have hE : powerWaveEnergy (k : ℝ) (ψ 0) (deriv ψ 0) =
      powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0) := by
    dsimp [ψ]; rw [hdψ]; exact powerWaveEnergy_neg_of_odd hkodd (φ 0) (deriv φ 0)
  dsimp only at hts
  rw [hE] at hts
  obtain ⟨hB, hleast_ψ, hL, hQψ, hperQψ, hidx, hnull, hfin, hderiv⟩ := hts
  have := hL
  have hleast : IsLeastPosPeriod L φ := by simpa only [ψ, neg_neg] using hleast_ψ.neg
  have hpot_eq : linearizedPotential (k : ℝ) ψ = linearizedPotential (k : ℝ) φ := by
    rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1) ψ,
      ← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1) φ]
    funext x
    have heven : Even (k - 1) := Nat.Odd.sub_odd hkodd odd_one
    simp only [linearizedPotentialNat_apply, ψ, heven.neg_pow]
  have hQ : Continuous (linearizedPotential (k : ℝ) φ) := hpot_eq ▸ hQψ
  have hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L := hpot_eq ▸ hperQψ
  have hlift_eq : AddCircle.liftContinuous L hQ hperQ = AddCircle.liftContinuous L hQψ hperQψ := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp [AddCircle.liftContinuous_coe, hpot_eq]
  refine ⟨hB, hleast, hL, hQ, hperQ, ?_, ?_, ?_, hderiv⟩
  · rwa [hlift_eq]
  · rwa [hlift_eq]
  · rwa [linearizedHillOp_def, hlift_eq, ← linearizedHillOp_def]

/-! ### 2. Theorem `\label{mainT}`: Monotonicity of the Period Map -/

/-- Strict anti-monotonicity of the sign-changing period map `B ↦ signChangingPeriodMap k B` on
`(0, +∞)` for odd integer `k > 1`, proved from `condzero` (`∂L/∂B < 0`). -/
theorem strictAntiOn_signChangingPeriodMap {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) :
    StrictAntiOn (signChangingPeriodMap k) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hB ↦ (hasDerivAt_signChangingPeriodMap hk1 hkodd hB).continuousAt.continuousWithinAt)
    fun _ hB ↦ (condzero hk1 hkodd (by simpa [interior_Ioi] using hB)).2.2.2.2.2.2

/-- Strict monotonicity of the positive-orbit period map `B ↦ posPeriodMap k B` on
`(powerWaveMinEnergy k, 0)` for real `k > 1`, proved via `teospec` (`∂L/∂B > 0`). -/
theorem strictMonoOn_posPeriodMap_of_teospec {k : ℝ} (hk : 1 < k) :
    StrictMonoOn (posPeriodMap k) (Set.Ioo (powerWaveMinEnergy k) 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hB ↦ (hasDerivAt_posPeriodMap hk hB).continuousAt.continuousWithinAt)
    fun _ hB ↦ (teospec hk (by simpa [interior_Ioo] using hB)).2.2.2.2.2.2

/-- **Theorem `\label{mainT}`**: Monotonicity of the period map `L = L(B)` for
`-\varphi'' + \varphi - \varphi^k = 0`:
(i) For odd integer `k > 1`, `∂L/∂B < 0` on `(0, +∞)`, `signChangingPeriodMap k` is strictly
    decreasing on `(0, +∞)`, and every sign-changing periodic solution has positive energy `B > 0`,
    least positive period `signChangingPeriodMap k B`, and `∂L/∂B < 0`.
(ii) For real `k > 1`, `∂L/∂B > 0` on `(powerWaveMinEnergy k, 0)`, `posPeriodMap k` is strictly
     increasing on `(powerWaveMinEnergy k, 0)`, and every positive non-constant periodic solution
     has energy `B ∈ (powerWaveMinEnergy k, 0)`, least positive period `posPeriodMap k B`, and
     `∂L/∂B > 0`.
(For negative non-constant periodic orbits around `(-1, 0)` when `k` is odd, see `mainT_neg`.) -/
theorem mainT :
    (∀ {k : ℕ}, 1 < k → Odd k →
      (∀ B ∈ Set.Ioi (0 : ℝ), deriv (signChangingPeriodMap k) B < 0) ∧
        StrictAntiOn (signChangingPeriodMap k) (Set.Ioi 0) ∧
        (∀ {P : ℝ} {φ : ℝ → ℝ}, IsPowerWaveSol (k : ℝ) φ → 0 < P → Function.Periodic φ P →
          (∃ x₁ : ℝ, 0 < φ x₁) → (∃ x₂ : ℝ, φ x₂ < 0) →
          let B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)
          0 < B ∧ IsLeastPosPeriod (signChangingPeriodMap k B) φ ∧
            deriv (signChangingPeriodMap k) B < 0)) ∧
    (∀ {k : ℝ}, 1 < k →
      (∀ B ∈ Set.Ioo (powerWaveMinEnergy k) 0, 0 < deriv (posPeriodMap k) B) ∧
        StrictMonoOn (posPeriodMap k) (Set.Ioo (powerWaveMinEnergy k) 0) ∧
        (∀ {P : ℝ} {φ : ℝ → ℝ}, IsPowerWaveSol k φ → (∀ x : ℝ, 0 < φ x) → 0 < P →
          Function.Periodic φ P → (∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) →
          let B := powerWaveEnergy k (φ 0) (deriv φ 0)
          B ∈ Set.Ioo (powerWaveMinEnergy k) 0 ∧ IsLeastPosPeriod (posPeriodMap k B) φ ∧
            0 < deriv (posPeriodMap k) B)) := by
  refine ⟨fun {k} hk1 hkodd ↦ ?_, fun {k} hk ↦ ?_⟩
  · refine ⟨fun B hB ↦ (condzero hk1 hkodd hB).2.2.2.2.2.2,
      strictAntiOn_signChangingPeriodMap hk1 hkodd,
      fun {P} {φ} hsol hP hper hpos hneg ↦ ?_⟩
    have hcl := signChangingPeriodic_classification hk1 hkodd hsol hP hper
    have hB : 0 < powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0) :=
      hcl.2.1.mp (hcl.1.mp ⟨hpos, hneg⟩)
    obtain ⟨hleast, _⟩ := hcl.2.2 hB
    exact ⟨hB, hleast, (condzero hk1 hkodd hB).2.2.2.2.2.2⟩
  · refine ⟨fun B hB ↦ (teospec hk hB).2.2.2.2.2.2,
      strictMonoOn_posPeriodMap_of_teospec hk,
      fun {P} {φ} hsol hpos hP hper hne ↦ ?_⟩
    obtain ⟨hB, hleast, _, _, _, _, _, _, hderiv⟩ :=
      teospec_of_isPowerWaveSol hk hsol hpos hP hper hne
    exact ⟨hB, hleast, hderiv⟩

/-- Companion to Theorem `\label{mainT}` for negative non-constant periodic solutions
(`odd k > 1`, `φ < 0`, `B ∈ (powerWaveMinEnergy k, 0)`) spinning around `(-1, 0)`
(`fig2.jpeg`, line 220): `∂L/∂B > 0`, `posPeriodMap k` is strictly increasing, and every negative
non-constant periodic solution has energy `B ∈ (powerWaveMinEnergy k, 0)`, least positive period
`posPeriodMap k B`, and `0 < deriv (posPeriodMap k) B`. -/
theorem mainT_neg {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) :
    (∀ B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0, 0 < deriv (posPeriodMap (k : ℝ)) B) ∧
      StrictMonoOn (posPeriodMap (k : ℝ)) (Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0) ∧
      (∀ {P : ℝ} {φ : ℝ → ℝ}, IsPowerWaveSol (k : ℝ) φ → (∀ x : ℝ, φ x < 0) → 0 < P →
        Function.Periodic φ P → (∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) →
        let B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)
        B ∈ Set.Ioo (powerWaveMinEnergy (k : ℝ)) 0 ∧
          IsLeastPosPeriod (posPeriodMap (k : ℝ) B) φ ∧
          0 < deriv (posPeriodMap (k : ℝ)) B) := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  refine ⟨fun B hB ↦ (teospec hk_real hB).2.2.2.2.2.2,
    strictMonoOn_posPeriodMap_of_teospec hk_real,
    fun {P} {φ} hsol hneg hP hper hne ↦ ?_⟩
  obtain ⟨hB, hleast, _, _, _, _, _, _, hderiv⟩ :=
    teospec_of_isPowerWaveSol_neg hk1 hkodd hsol hneg hP hper hne
  exact ⟨hB, hleast, hderiv⟩

/-! ### 3. Erratum 3 Theorems (Lines 386–394 and 474–487 for Positive Waves) -/

/-- For every `k > 1` and `B ∈ (powerWaveMinEnergy k, 0)`, the quarter-period-shifted companion
solution `χ(t) := yBar(t - L / 4)` around `φ = posPeriodicProfile k B` is neither `L`-periodic nor
odd, refuting the positive-wave assumption in lines 390–394 of `monot-per-map3-ip.tex`. -/
theorem pos_shifted_companion_not_periodic_not_odd {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let φ := posPeriodicProfile k B
    let L := posPeriodMap k B
    let hspec := isHillSol_deriv_posPeriodicProfile hk hB
    let hQ : Continuous (linearizedPotential k φ) := continuous_linearizedPotential_pos hk hB
    let hp : IsHillSol (linearizedPotential k φ) (deriv φ) := by
      rw [linearizedPotential_def]; exact hspec.1
    let yBar := normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1
    let χ : ℝ → ℝ := fun t ↦ yBar (t - L / 4)
    ¬ Function.Periodic χ L ∧ ¬ (∀ t : ℝ, χ (-t) = -χ t) := by
  intro φ L hspec hQ hp yBar χ
  have hL : 0 < L := (isLeastPosPeriod_posPeriodicProfile hk hB).pos
  have hperQ : Function.Periodic (linearizedPotential k φ) L :=
    periodic_linearizedPotential_pos hk hB
  have hθ_neg : floquetShift hL hQ hperQ hp hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) < 0 :=
    (teospec hk hB).2.2.2.2.1
  have hyBar_not_per : ¬ Function.Periodic yBar L := by
    intro hper
    have h0 := (floquetShift_eq_zero_iff_periodic hL hQ hperQ hp hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)).mpr hper
    linarith
  have hyBar_even : ∀ x : ℝ, yBar (-x) = yBar x := by
    have hyBar := normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1
    have hQ_even : ∀ x : ℝ, linearizedPotential k φ (-x) = linearizedPotential k φ x := fun x ↦ by
      rw [linearizedPotential_apply, linearizedPotential_apply]
      dsimp only [φ]
      rw [posPeriodicProfile_even hk hB x]
    have hneg := hyBar.neg_arg hQ_even
    have hy_diff := (isHillSol_iff _ _ |>.mp hyBar).1.differentiable (by decide)
    have hdy0 : deriv yBar 0 = 0 := by
      have hspec_fn : (fun x ↦ yBar (x + L)) =
          fun x ↦ yBar x + floquetShift hL hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar
            (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) * deriv φ x :=
        funext (floquetShift_spec hL hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar
          (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero))
      have hdφ_diff := (isHillSol_iff _ _ |>.mp hp).1.differentiable (by decide)
      have hdyL : deriv yBar L = floquetShift hL hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar
          (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) *
          deriv (deriv φ) 0 := by
        have hpeq := (normalizedFloquetSol_period_eq hL hQ hperQ hp hspec.2.1
          hspec.2.2.1 hspec.2.2.2.1).2
        change floquetShift hL hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar
          (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) =
          deriv yBar L / deriv (deriv φ) 0 at hpeq
        exact ((eq_div_iff hspec.2.2.2.2.ne').mp hpeq).symm
      have hd := congrFun (congrArg deriv hspec_fn) 0
      have hdL : deriv (fun x ↦ yBar (x + L)) 0 = deriv yBar L := by
        rw [deriv_comp_add_const, zero_add]
      have hdR : deriv (fun x ↦ yBar x +
          floquetShift hL hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar
            (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) * deriv φ x) 0 =
          deriv yBar 0 +
            floquetShift hL hQ hperQ hp hspec.2.1 hspec.2.2.1 hyBar
              (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) *
              deriv (deriv φ) 0 :=
        ((hy_diff 0).hasDerivAt.add ((hdφ_diff 0).hasDerivAt.const_mul _)).deriv
      rw [hdL, hdR, hdyL] at hd
      linarith
    have hd_neg0 : deriv (fun x ↦ yBar (-x)) 0 = deriv yBar 0 := by
      have hd_c : deriv (fun x ↦ yBar (-x)) 0 = -deriv yBar 0 := by
        change deriv (yBar ∘ Neg.neg) 0 = -deriv yBar 0
        simpa using ((hy_diff (-0)).hasDerivAt.comp 0 (hasDerivAt_neg 0)).deriv
      rw [hd_c, hdy0, neg_zero]
    exact fun x ↦ congrFun (hneg.eq_of_init_eq hQ hyBar (by simp) hd_neg0) x
  refine ⟨fun hχ_per ↦ hyBar_not_per fun x ↦ ?_, fun hχ_odd ↦ hyBar_not_per fun s ↦ ?_⟩
  · have h := hχ_per (x + L / 4)
    dsimp only [χ] at h
    have h1 : x + L / 4 + L - L / 4 = x + L := by ring
    have h2 : x + L / 4 - L / 4 = x := by ring
    rwa [h1, h2] at h
  · have hanti : ∀ u : ℝ, yBar (u + L / 2) = -yBar u := fun u ↦ by
      have h := hχ_odd (u + L / 4)
      dsimp only [χ] at h
      have hl : -(u + L / 4) - L / 4 = -(u + L / 2) := by ring
      have hr : u + L / 4 - L / 4 = u := by ring
      rw [hl, hr, hyBar_even] at h
      exact h
    calc
      yBar (s + L) = yBar ((s + L / 2) + L / 2) := by ring_nf
      _ = -yBar (s + L / 2) := hanti (s + L / 2)
      _ = -(-yBar s) := by rw [hanti s]
      _ = yBar s := neg_neg _

/-- Erratum 3 concrete counterexample at `k = 2`, `B = -1 / 12 ∈ (-1 / 6, 0)`:
`χ(t) := yBar(t - L / 4)` is neither `L`-periodic nor odd. -/
theorem erratum3_pos_shifted_companion_not_periodic_not_odd :
    let hB : (-1 / 12 : ℝ) ∈ Set.Ioo (powerWaveMinEnergy 2) 0 := by
      rw [powerWaveMinEnergy_apply]; constructor <;> norm_num
    let φ := posPeriodicProfile 2 (-1 / 12)
    let L := posPeriodMap 2 (-1 / 12)
    let hspec := isHillSol_deriv_posPeriodicProfile (by norm_num) hB
    let hQ : Continuous (linearizedPotential 2 φ) :=
      continuous_linearizedPotential_pos (by norm_num) hB
    let hp : IsHillSol (linearizedPotential 2 φ) (deriv φ) := by
      rw [linearizedPotential_def]; exact hspec.1
    let yBar := normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1
    let χ : ℝ → ℝ := fun t ↦ yBar (t - L / 4)
    ¬ Function.Periodic χ L ∧ ¬ (∀ t : ℝ, χ (-t) = -χ t) := by
  have hB : (-1 / 12 : ℝ) ∈ Set.Ioo (powerWaveMinEnergy 2) 0 := by
    rw [powerWaveMinEnergy_apply]; constructor <;> norm_num
  exact pos_shifted_companion_not_periodic_not_odd (by norm_num) hB

/-- Unconditional `k = 2` companion integral identity for every `B ∈ (powerWaveMinEnergy 2, 0)`
(`= (-1/6, 0)`): `∫₀ᴸ yBar = (1 - 2 * φ 0) * θ * φ''(0) - L`. In particular, if `θ = 0` (assumed
for contradiction in lines 474–487 of `monot-per-map3-ip.tex`), then `∫₀ᴸ yBar = -L ≠ 0`,
explaining why `θ = 0` contradicts Lemma `\label{1range}` (`1 ∈ range(ℒ)`) at `k = 2`. -/
theorem pos_k2_companion_integral_eq {B : ℝ}
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy 2) 0) :
    let φ := posPeriodicProfile 2 B
    let L := posPeriodMap 2 B
    let hL : Fact (0 < L) := ⟨(isLeastPosPeriod_posPeriodicProfile (by norm_num) hB).pos⟩
    let hspec := isHillSol_deriv_posPeriodicProfile (by norm_num) hB
    let hQ : Continuous (linearizedPotential 2 φ) :=
      continuous_linearizedPotential_pos (by norm_num) hB
    let hperQ : Function.Periodic (linearizedPotential 2 φ) L :=
      periodic_linearizedPotential_pos (by norm_num) hB
    let hp : IsHillSol (linearizedPotential 2 φ) (deriv φ) := by
      rw [linearizedPotential_def]; exact hspec.1
    let yBar := normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1
    let θ := floquetShift hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
    ∫ x in (0 : ℝ)..L, yBar x = (1 - 2 * φ 0) * θ * deriv (deriv φ) 0 - L := by
  intro φ L hL hspec hQ hperQ hp yBar θ
  have hsol := isPowerWaveSol_posPeriodicProfile (by norm_num : (1 : ℝ) < 2) hB
  have hper := (isLeastPosPeriod_posPeriodicProfile (by norm_num : (1 : ℝ) < 2) hB).periodic
  have hy := normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1
  have hφ_cd := hsol.contDiff
  have hy_cd := (isHillSol_iff _ _ |>.mp hy).1
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by decide)
  have hdφ_diff : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := φ)).mp hφ_cd).2.2.differentiable
      one_ne_zero
  have hy_diff : Differentiable ℝ yBar := hy_cd.differentiable (by decide)
  have hdy_diff : Differentiable ℝ (deriv yBar) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := yBar)).mp hy_cd).2.2.differentiable
      one_ne_zero
  have hWx : ∀ x : ℝ, deriv φ x * deriv yBar x = 1 + (φ x - φ x ^ 2) * yBar x := fun x ↦ by
    have hx := hillWronskian_normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1 x
    rw [hillWronskian_apply] at hx
    have hdd : deriv (deriv φ) x = φ x - φ x ^ 2 := by
      have h2 := hsol.ode x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        Real.rpow_two] at h2
      linarith
    change deriv φ x * deriv yBar x - deriv (deriv φ) x * yBar x = 1 at hx
    rw [hdd] at hx
    linarith
  let H : ℝ → ℝ := fun x ↦ (1 - 2 * φ x) * deriv yBar x + 3 * deriv φ x * yBar x
  have hH_deriv : ∀ x : ℝ, HasDerivAt H (1 + yBar x) x := fun x ↦ by
    have hddφ_x : HasDerivAt (deriv φ) (φ x - φ x ^ 2) x := by
      have h2 := hsol.ode x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        Real.rpow_two] at h2
      have h := (hdφ_diff x).hasDerivAt
      rwa [show deriv (deriv φ) x = φ x - φ x ^ 2 by linarith] at h
    have hddy_x : HasDerivAt (deriv yBar) ((1 - 2 * φ x) * yBar x) x := by
      have h2 := (isHillSol_iff _ _ |>.mp hy).2 x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
      have hQx : linearizedPotential 2 φ x = 1 - 2 * φ x := by
        simp [linearizedPotential_apply, show (2 : ℝ) - 1 = 1 by norm_num]
      rw [hQx] at h2
      have h := (hdy_diff x).hasDerivAt
      rwa [show deriv (deriv yBar) x = (1 - 2 * φ x) * yBar x by linarith] at h
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub ((hφ_diff x).hasDerivAt.const_mul 2)).mul hddy_x
    have h2 := (hddφ_x.const_mul 3).mul (hy_diff x).hasDerivAt
    refine (h1.add h2).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    have hw := hWx x
    linarith [show (-2 * deriv φ x) * deriv yBar x + 3 * deriv φ x * deriv yBar x =
        deriv φ x * deriv yBar x by ring,
      show 4 * (φ x - φ x ^ 2) * yBar x + (1 - 2 * φ x) ^ 2 * yBar x = yBar x by ring]
  have hint_H : ∫ x in (0 : ℝ)..L, (1 + yBar x) = H L - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hH_deriv x)
      ((continuous_const.add hy_cd.continuous).intervalIntegrable 0 L)
  have hdyL : deriv yBar L = θ * deriv (deriv φ) 0 := by
    have hpeq := (normalizedFloquetSol_period_eq hL.out hQ hperQ hp hspec.2.1
      hspec.2.2.1 hspec.2.2.2.1).2
    change θ = deriv yBar L / deriv (deriv φ) 0 at hpeq
    exact ((eq_div_iff hspec.2.2.2.2.ne').mp hpeq).symm
  have hdy0 : deriv yBar 0 = 0 := by
    have hspec_fn : (fun x ↦ yBar (x + L)) = fun x ↦ yBar x + θ * deriv φ x :=
      funext (floquetShift_spec hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1 hy
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero))
    have hd := congrFun (congrArg deriv hspec_fn) 0
    have hdL : deriv (fun x ↦ yBar (x + L)) 0 = deriv yBar L := by
      rw [deriv_comp_add_const, zero_add]
    have hdR : deriv (fun x ↦ yBar x + θ * deriv φ x) 0 =
        deriv yBar 0 + θ * deriv (deriv φ) 0 :=
      ((hy_diff 0).hasDerivAt.add ((hdφ_diff 0).hasDerivAt.const_mul θ)).deriv
    rw [hdL, hdR, hdyL] at hd
    linarith
  have hφL : φ L = φ 0 := by simpa only [zero_add] using hper 0
  have hdφL : deriv φ L = 0 := by
    have hp_per := hspec.2.1 0
    rw [zero_add] at hp_per
    exact hp_per.trans hspec.2.2.2.1
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    rw [hdy0, hspec.2.2.2.1, mul_zero, mul_zero, zero_mul, add_zero]
  have hHL : H L = (1 - 2 * φ 0) * θ * deriv (deriv φ) 0 := by
    dsimp only [H]
    rw [hφL, hdyL, hdφL, mul_zero, zero_mul, add_zero]
    ring
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 L)
    (hy_cd.continuous.intervalIntegrable 0 L), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, hHL, hH0, sub_zero] at hint_H
  linarith

/-- Erratum 3 concrete `k = 2` companion integral (`B = -1 / 12 ∈ (-1 / 6, 0)`): at this level
`φ(0) = 1 / 2`, so `1 - 2 * φ(0) = 0` and unconditionally `∫₀ᴸ yBar = -L ≠ 0` (note `θ < 0`
keeps `yBar ∉ H²_per([0, L])`, whereas `θ = 0` would contradict `1 ∈ range(ℒ)`). -/
theorem erratum3_pos_k2_companion_integral_at_neg_twelfth :
    let hB : (-1 / 12 : ℝ) ∈ Set.Ioo (powerWaveMinEnergy 2) 0 := by
      rw [powerWaveMinEnergy_apply]; constructor <;> norm_num
    let φ := posPeriodicProfile 2 (-1 / 12)
    let L := posPeriodMap 2 (-1 / 12)
    let hspec := isHillSol_deriv_posPeriodicProfile (by norm_num) hB
    let hQ : Continuous (linearizedPotential 2 φ) :=
      continuous_linearizedPotential_pos (by norm_num) hB
    let hp : IsHillSol (linearizedPotential 2 φ) (deriv φ) := by
      rw [linearizedPotential_def]; exact hspec.1
    let yBar := normalizedFloquetSol hQ hp hspec.2.2.1 hspec.2.2.2.1
    φ 0 = 1 / 2 ∧ ∫ x in (0 : ℝ)..L, yBar x = -L ∧ ∫ x in (0 : ℝ)..L, yBar x ≠ 0 := by
  intro hB φ L hspec hQ hp yBar
  have hLpos : 0 < L := (isLeastPosPeriod_posPeriodicProfile (by norm_num : (1 : ℝ) < 2) hB).pos
  have hsol := isPowerWaveSol_posPeriodicProfile (by norm_num : (1 : ℝ) < 2) hB
  have hpos0 : 0 < φ 0 := posPeriodicProfile_pos (by norm_num) hB 0
  have hdd0 : 0 < φ 0 - φ 0 ^ 2 := by
    have h2 := hsol.ode 0
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      Real.rpow_two] at h2
    change -deriv (deriv φ) 0 + φ 0 - φ 0 ^ 2 = 0 at h2
    have hdd_pos : 0 < deriv (deriv φ) 0 := hspec.2.2.2.2
    linarith
  have hlt1 : φ 0 < 1 := by nlinarith
  have hE0 : powerWaveEnergy 2 (φ 0) (deriv φ 0) = -1 / 12 :=
    powerWaveEnergy_posPeriodicProfile (by norm_num) hB 0
  rw [powerWaveEnergy_apply, hspec.2.2.2.1, zero_pow two_ne_zero, zero_div, zero_sub,
    show (2 : ℝ) + 1 = 3 by norm_num, show (φ 0) ^ (3 : ℝ) = (φ 0) ^ 3 by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at hE0
  have hpoly : (2 * φ 0 - 1) * (2 * φ 0 ^ 2 - 2 * φ 0 - 1) = 0 := by linarith
  have hfac_neg : 2 * φ 0 ^ 2 - 2 * φ 0 - 1 < 0 := by nlinarith
  have hφ0 : φ 0 = 1 / 2 := by
    rcases mul_eq_zero.mp hpoly with h1 | h2
    · linarith
    · linarith
  have hint := pos_k2_companion_integral_eq hB
  dsimp only at hint
  have hint_eq : ∫ x in (0 : ℝ)..L, yBar x = -L := by
    change ∫ x in (0 : ℝ)..L, yBar x = (1 - 2 * φ 0) * _ * _ - L at hint
    rw [hφ0] at hint
    linarith
  refine ⟨hφ0, hint_eq, ?_⟩
  rw [hint_eq]
  exact neg_ne_zero.mpr hLpos.ne'

end Papers.arxiv_2212_07561
