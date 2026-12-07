module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v2),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_05675.MechKinkOne

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Analytical Dynamics of the `N = 1` Mech-Kink: Derrick Mode and General Solution

Formalization in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of the exact analytical time-dependent dynamics of the `N = 1` topological mech-kink from
Section III.A and Section II.D of Filip Blaschke and Ondřej Nicolas Karpíšek,
*"Mechanization of scalar field theory in 1+1 dimensions"* (`arXiv:2202.05675v2`):

1. **Rest Derrick vibrational mode (`x̄ = 0`, `P_K = 0`, `E_K ≥ m_K`)**: angular frequency
   `mechKinkDerrickFreq` (`ω_M = √12 / R_K`), identity `ω_M^2 = m_K / q_M = 12 / R_K^2`
   (`mechKinkDerrickFreq_sq_eq`), exact oscillating width `mechKinkRestOscWidth`, strict
   positivity (`mechKinkRestOscWidth_pos`), Euler–Lagrange satisfaction (`mechKinkRestOsc_is_eom`),
   conserved energy `E_K` (`mechKinkRestOsc_energy_eq`), and zero momentum
   (`mechKinkRestOsc_momentum_eq`).
2. **Repaired linearized width ODE**: along any `C^2` `N = 1` mech-kink trajectory of positive
   width `w(t) = x_1(t) - x_0(t) > 0`, energy conservation holds unconditionally
   (`mechEnergy_N1_conserved_of_eom`), and `w(t)` obeys the exact harmonic oscillator equation
   `w''(t) = 12 E_K / Δφ^2 - (12 / Δφ^2) w(t) (2 κ + P_K^2 / Δφ^2)`
   (`mechKinkWidth_linearized_ode`), together with a real-carrier counterexample showing the
   printed coefficient `κ` fails already on the static equilibrium mech-kink
   (`mechKinkWidth_printed_ode_ne_on_static`).
3. **Exact general `(E_K, P_K)` analytical solution and comoving quadrature**: general frequency
   `mechKinkGenFreq`, exact width `mechKinkGenWidth`, rest-frame reduction
   (`mechKinkGenWidth_eq_restOsc`), mass-shell moving-kink reduction
   (`mechKinkGenWidth_at_mass_shell`), center-of-mass quadrature `mechKinkGenCenter` and its
   equivalence with the inverse-`totalMass` integral (`mechKinkGenCenter_eq_totalMass_quadrature`),
   strict positivity (`mechKinkGenWidth_pos`), simultaneous satisfaction of `MechEulerLagrange`
   and the repaired linearized ODE (`mechKinkGenSol_is_eom`), energy `E_K`
   (`mechKinkGenSol_energy_eq`), and momentum `P_K` (`mechKinkGenSol_momentum_eq`).
4. **Non-conservation of total mass `M(t)`**: closed-form `N = 1` identity
   `M(t) = (v_R - v_L)^2 / w(t)` (`totalMass_N1_eq`) and explicit non-conservation
   `M(π / (2 ω_M)) ≠ M(0)` for any oscillating rest mech-kink with `E_K > m_K`
   (`mechKinkRestOsc_totalMass_not_conserved`).

## Source correspondence

- `master2.tex` (`arXiv:2202.05675v2`), Section III.A
  (lines 517–533, Eqs. (54)–(56)) and Section II.D (Eq. (30), lines 376–378).

## Formalization Notes

1. **Line 525 / Eq. (55) linearized width ODE (`arXiv:2202.05675v2`)**: The prose on line 525
   writes `"Furthermore, Eq.~\refer{eq:eomk2} can be linearized as"` (referring to the width EOM
   `\refer{eq:eomk1}`, Eq. (43)), and Eq. (55) (lines 526–528) prints
   `Δẍ_0 = 12 E_K / (Δφ_0)^2 - (12 / (Δφ_0)^2) Δx_0 (κ + P_K^2 / (Δφ_0)^2)` with `κ` instead of
   `2 κ`. Both `-κ` from the right-hand side of `eq:eomk1` and `-κ` from eliminating `(Δẋ_0)^2`
   via `E_K` contribute `-12 κ Δx_0 / (Δφ_0)^2`, giving `2 κ + P_K^2 / (Δφ_0)^2 =
   (P_K^2 + m_K^2) / (Δφ_0)^2` (matching the authors' own general solution in Eq. (56), lines
   530–533). At the static equilibrium `Δx_0 = R_K`, `E_K = m_K`, `P_K = 0`, the printed right-hand
   side evaluates to `6 / R_K ≠ 0 = Δẍ_0` (`mechKinkWidth_printed_ode_ne_on_static`).
2. **Line 523 numerical approximation (`arXiv:2202.05675v2`)**: For the `φ⁴` potential,
   `ω_M^2 = m_K / q_M = 8 / 5 = 1.6` (`mechKinkDerrickFreq_sq_phi4`), rather than `4.4`.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open MeasureTheory Topology

section HarmonicCore

private lemma hasDerivAt_harmonic_sub (c E_K B ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * (E_K - B * Real.sin (ω * s)))
      (-c * B * ω * Real.cos (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin
  exact (((hasDerivAt_const t E_K).sub (hsin.const_mul B)).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_harmonic_cos (c B ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -c * B * ω * Real.cos (ω * s))
      (c * B * ω ^ 2 * Real.sin (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hlin
  exact (hcos.const_mul (-c * B * ω)).congr_deriv (by ring)

private lemma harmonic_wdot_sq {Δφ S E_K B ω : ℝ} {w : ℝ → ℝ}
    (hΔφ : Δφ ≠ 0) (hS : S ≠ 0) (hB2 : B ^ 2 = E_K ^ 2 - S)
    (hω2 : ω ^ 2 = 12 * S / Δφ ^ 4)
    (hw_eq : ∀ s : ℝ, w s = (Δφ ^ 2 / S) * (E_K - B * Real.sin (ω * s))) (t : ℝ) :
    (-(Δφ ^ 2 / S) * B * ω * Real.cos (ω * t)) ^ 2 =
      -12 + (24 * E_K / Δφ ^ 2) * w t - (12 * S / Δφ ^ 4) * w t ^ 2 := by
  have hBsin : B * Real.sin (ω * t) = E_K - (S / Δφ ^ 2) * w t := by
    rw [hw_eq t]; field_simp [hΔφ, hS]; ring
  have htrig := Real.sin_sq_add_cos_sq (ω * t)
  have hcos : B ^ 2 * Real.cos (ω * t) ^ 2 =
      E_K ^ 2 - S - (E_K - (S / Δφ ^ 2) * w t) ^ 2 := by
    have hsc : B ^ 2 * Real.cos (ω * t) ^ 2 = B ^ 2 - (B * Real.sin (ω * t)) ^ 2 := by
      have h1 : Real.cos (ω * t) ^ 2 = 1 - Real.sin (ω * t) ^ 2 := by linarith [htrig]
      rw [h1]; ring
    rw [hsc, hB2, hBsin]
  calc (-(Δφ ^ 2 / S) * B * ω * Real.cos (ω * t)) ^ 2
      = (Δφ ^ 2 / S) ^ 2 * ω ^ 2 * (B ^ 2 * Real.cos (ω * t) ^ 2) := by ring
    _ = ((Δφ ^ 2) ^ 2 / S ^ 2) * (12 * S / Δφ ^ 4) *
          (E_K ^ 2 - S - (E_K - (S / Δφ ^ 2) * w t) ^ 2) := by rw [div_pow, hω2, hcos]
    _ = -12 + (24 * E_K / Δφ ^ 2) * w t - (12 * S / Δφ ^ 4) * w t ^ 2 := by
        field_simp [hΔφ, hS]; ring

private lemma harmonic_N1_eom_ode_energy (V Vcal : ℝ → ℝ) {vL vR E_K P_K S B ω : ℝ}
    {w xbar : ℝ → ℝ} (hΔφ : vR - vL ≠ 0) (hS_ne : S ≠ 0)
    (hS_eq : S = P_K ^ 2 + 2 * potentialSlopeAvg V Vcal vL vR * (vR - vL) ^ 2)
    (hB2 : B ^ 2 = E_K ^ 2 - S) (hω2 : ω ^ 2 = 12 * S / (vR - vL) ^ 4)
    (hw_eq : ∀ s : ℝ, w s = ((vR - vL) ^ 2 / S) * (E_K - B * Real.sin (ω * s)))
    (hw_pos : ∀ s : ℝ, 0 < w s)
    (hxbar_d : ∀ s : ℝ, HasDerivAt xbar ((P_K / (vR - vL) ^ 2) * w s) s) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let Δφ := vR - vL
    let x : ℝ → Fin 2 → ℝ := fun s i ↦ if i = 0 then xbar s - w s / 2 else xbar s + w s / 2
    MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![]) ∧
      (∀ t : ℝ, deriv (deriv w) t =
        12 * E_K / Δφ ^ 2 - (12 / Δφ ^ 2) * w t * (2 * κ + P_K ^ 2 / Δφ ^ 2)) ∧
      (∀ t : ℝ, mechEnergy V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = E_K) := by
  intro κ Δφ x
  let c := Δφ ^ 2 / S
  let wdot : ℝ → ℝ := fun s ↦ -c * B * ω * Real.cos (ω * s)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (wdot s) s := fun s ↦ by
    have hf : w = fun τ ↦ c * (E_K - B * Real.sin (ω * τ)) := funext hw_eq
    rw [hf]; exact hasDerivAt_harmonic_sub c E_K B ω s
  have hdw_eq : deriv w = wdot := funext fun s ↦ (hw_deriv s).deriv
  have hwdot_deriv : ∀ s : ℝ, HasDerivAt wdot (c * B * ω ^ 2 * Real.sin (ω * s)) s :=
    fun s ↦ hasDerivAt_harmonic_cos c B ω s
  have hw_diff : Differentiable ℝ w := fun s ↦ (hw_deriv s).differentiableAt
  have hxbar_diff : Differentiable ℝ xbar := fun s ↦ (hxbar_d s).differentiableAt
  have hx_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ x t i) := fun i ↦ by
    fin_cases i
    · exact hxbar_diff.sub (hw_diff.div_const 2)
    · exact hxbar_diff.add (hw_diff.div_const 2)
  have hx_lt : ∀ t : ℝ, x t 0 < x t 1 := fun t ↦ by
    have hp := hw_pos t; change xbar t - w t / 2 < xbar t + w t / 2; linarith
  have hwdd_eq : ∀ t : ℝ,
      deriv (deriv w) t = 12 * E_K / Δφ ^ 2 - (12 / Δφ ^ 2) * w t * (2 * κ + P_K ^ 2 / Δφ ^ 2) :=
    fun t ↦ by
      have hd2 : deriv (deriv w) t = c * B * ω ^ 2 * Real.sin (ω * t) := by
        rw [hdw_eq]; exact (hwdot_deriv t).deriv
      have hBsin : B * Real.sin (ω * t) = E_K - (S / Δφ ^ 2) * w t := by
        rw [hw_eq t]; dsimp only [Δφ] at hΔφ ⊢; field_simp [hΔφ, hS_ne]; ring
      rw [hd2]
      calc c * B * ω ^ 2 * Real.sin (ω * t)
          = c * ω ^ 2 * (B * Real.sin (ω * t)) := by ring
        _ = (Δφ ^ 2 / S) * (12 * S / Δφ ^ 4) * (E_K - (S / Δφ ^ 2) * w t) := by
            dsimp only [c, Δφ]; rw [hω2, hBsin]
        _ = 12 * E_K / Δφ ^ 2 - (12 / Δφ ^ 2) * w t * (S / Δφ ^ 2) := by
            dsimp only [Δφ] at hΔφ ⊢; field_simp [hΔφ, hS_ne]
        _ = 12 * E_K / Δφ ^ 2 - (12 / Δφ ^ 2) * w t * (2 * κ + P_K ^ 2 / Δφ ^ 2) := by
            rw [hS_eq]; dsimp only [Δφ, κ] at hΔφ ⊢; field_simp [hΔφ]; ring
  have hwdot2_at : ∀ t : ℝ, deriv w t ^ 2 =
      -12 + (24 * E_K / Δφ ^ 2) * w t - (12 * S / Δφ ^ 4) * w t ^ 2 := fun t ↦ by
    rw [hdw_eq]; exact harmonic_wdot_sq hΔφ hS_ne hB2 hω2 hw_eq t
  refine ⟨?_, hwdd_eq, fun t ↦ ?_⟩
  · refine (mechEulerLagrange_N1_iff V Vcal vL vR hx_diff hx_lt).mpr ?_
    dsimp only
    have hx_w : (fun s : ℝ ↦ x s 1 - x s 0) = w := by
      ext s; change (xbar s + w s / 2) - (xbar s - w s / 2) = w s; ring
    have hx_w_pt : ∀ s : ℝ, x s 1 - x s 0 = w s := congrFun hx_w
    have hx_cm : (fun s : ℝ ↦ (x s 0 + x s 1) / 2) = xbar := by
      ext s; change ((xbar s - w s / 2) + (xbar s + w s / 2)) / 2 = xbar s; ring
    simp_rw [hx_w, hx_w_pt, hx_cm]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hw_ne : w t ≠ 0 := (hw_pos t).ne'
      have h12w_ne : 12 * w t ≠ 0 := mul_ne_zero (by norm_num) hw_ne
      have hdw_d : HasDerivAt (deriv w) (deriv (deriv w) t) t := by
        rw [hdw_eq]; exact (hwdot_deriv t).congr_deriv (hwdot_deriv t).deriv.symm
      have hnum : HasDerivAt (fun s ↦ Δφ ^ 2 * deriv w s) (Δφ ^ 2 * deriv (deriv w) t) t :=
        hdw_d.const_mul (Δφ ^ 2)
      have hden : HasDerivAt (fun s ↦ 12 * w s) (12 * deriv w t) t :=
        (hw_deriv t).congr_deriv (congrFun hdw_eq t).symm |>.const_mul 12
      have hq : HasDerivAt (fun s ↦ ((vR - vL) ^ 2 * deriv w s) / (12 * w s))
          (((Δφ ^ 2 * deriv (deriv w) t) * (12 * w t) -
            (Δφ ^ 2 * deriv w t) * (12 * deriv w t)) / (12 * w t) ^ 2) t :=
        (hnum.div hden h12w_ne).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      refine hq.congr_deriv ?_
      change _ = -(Δφ ^ 2 / (24 * w t ^ 2)) *
        (deriv w t ^ 2 - 12 + 12 * deriv xbar t ^ 2) - κ
      rw [hwdd_eq t, (hxbar_d t).deriv]
      have hgoal : (Δφ ^ 2 * (12 * E_K / Δφ ^ 2 -
              12 / Δφ ^ 2 * w t * (2 * κ + P_K ^ 2 / Δφ ^ 2))) * (12 * w t) -
            Δφ ^ 2 * deriv w t * (12 * deriv w t) =
          (-(Δφ ^ 2 / (24 * w t ^ 2)) *
            (deriv w t ^ 2 - 12 + 12 * (P_K / Δφ ^ 2 * w t) ^ 2) - κ) * (12 * w t) ^ 2 := by
        rw [show Δφ ^ 2 * deriv w t * (12 * deriv w t) = 12 * Δφ ^ 2 * deriv w t ^ 2 by ring,
          hwdot2_at t, hS_eq]
        dsimp only [Δφ, κ] at hΔφ ⊢
        field_simp [hw_ne, hΔφ]; ring
      exact (div_eq_iff (pow_ne_zero 2 h12w_ne)).mpr hgoal
    · have hconst : (fun s : ℝ ↦ ((vR - vL) ^ 2 * deriv xbar s) / w s) = fun _ : ℝ ↦ P_K := by
        ext s
        have hw_ne : w s ≠ 0 := (hw_pos s).ne'
        rw [(hxbar_d s).deriv]; field_simp [hw_ne, hΔφ]
      rw [hconst]; exact hasDerivAt_const t P_K
  · have hx0_d : deriv (fun τ ↦ x τ 0) t = (P_K / Δφ ^ 2) * w t - deriv w t / 2 := by
      have hw_t : HasDerivAt w (deriv w t) t :=
        (hw_deriv t).congr_deriv (congrFun hdw_eq t).symm
      exact ((hxbar_d t).sub (hw_t.div_const 2)).deriv
    have hx1_d : deriv (fun τ ↦ x τ 1) t = (P_K / Δφ ^ 2) * w t + deriv w t / 2 := by
      have hw_t : HasDerivAt w (deriv w t) t :=
        (hw_deriv t).congr_deriv (congrFun hdw_eq t).symm
      exact ((hxbar_d t).add (hw_t.div_const 2)).deriv
    have hw_at : x t 1 - x t 0 = w t := by
      change (xbar t + w t / 2) - (xbar t - w t / 2) = w t; ring
    have hw_ne : w t ≠ 0 := (hw_pos t).ne'
    rw [mechEnergy_N1_eq, hw_at, hx0_d, hx1_d,
      show ((P_K / Δφ ^ 2) * w t + deriv w t / 2) - ((P_K / Δφ ^ 2) * w t - deriv w t / 2) =
        deriv w t by ring,
      show (((P_K / Δφ ^ 2) * w t - deriv w t / 2) + ((P_K / Δφ ^ 2) * w t + deriv w t / 2)) / 2 =
        (P_K / Δφ ^ 2) * w t by ring,
      mechKinkOneEnergy_def, hwdot2_at t, hS_eq]
    dsimp only [Δφ, κ] at hΔφ ⊢
    field_simp [hw_ne, hΔφ]; ring

end HarmonicCore

/-! ### 1. Rest Derrick Vibrational Mode (`x̄ = 0`, `P_K = 0`, `E_K ≥ m_K`) -/

section RestDerrickMode

/-- Angular frequency `ω_M = √12 / R_K` of the `N = 1` mech-kink rest Derrick vibrational mode. -/
def mechKinkDerrickFreq (vL vR κ : ℝ) : ℝ :=
  Real.sqrt 12 / mechKinkStaticWidth vL vR κ

/-- Definitional unfolding lemma for `mechKinkDerrickFreq`. -/
theorem mechKinkDerrickFreq_def (vL vR κ : ℝ) :
    mechKinkDerrickFreq vL vR κ = Real.sqrt 12 / mechKinkStaticWidth vL vR κ := rfl

/-- Positivity of `mechKinkDerrickFreq` for `vL < vR` and `0 < κ`. -/
theorem mechKinkDerrickFreq_pos {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) :
    0 < mechKinkDerrickFreq vL vR κ := by
  rw [mechKinkDerrickFreq_def]
  exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (mechKinkStaticWidth_pos hv hκ)

/-- Squared Derrick angular frequency `ω_M^2 = m_K / q_M = 12 / R_K^2` for `vL < vR` and
`0 < κ`. -/
theorem mechKinkDerrickFreq_sq_eq {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) :
    mechKinkDerrickFreq vL vR κ ^ 2 =
      mechKinkStaticMass vL vR κ / mechKinkSecondMoment vL vR κ ∧
    mechKinkDerrickFreq vL vR κ ^ 2 =
      12 / mechKinkStaticWidth vL vR κ ^ 2 := by
  have hsq : mechKinkDerrickFreq vL vR κ ^ 2 = 12 / mechKinkStaticWidth vL vR κ ^ 2 := by
    rw [mechKinkDerrickFreq_def, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  exact ⟨hsq.trans (mechKinkDerrickFreqSq_eq hv hκ).symm, hsq⟩

/-- For the `φ⁴` double-well model (`v_L = -1`, `v_R = 1`, `κ = 4 / 15`), the squared Derrick
mode frequency `ω_M^2` equals `8 / 5`. -/
theorem mechKinkDerrickFreq_sq_phi4 :
    mechKinkDerrickFreq (-1) 1 (4 / 15) ^ 2 = 8 / 5 := by
  rw [(mechKinkDerrickFreq_sq_eq (by norm_num) (by norm_num)).1]
  exact mechKinkDerrickFreqSq_phi4

/-- Exact width trajectory
`w(t) = E_K / (2 κ) - √(E_K^2 - m_K^2) / (2 κ) * sin(ω_M t)`
of the rest-frame (`x̄ = 0`, `P_K = 0`) oscillating `N = 1` mech-kink at energy `E_K ≥ m_K`. -/
def mechKinkRestOscWidth (vL vR κ E_K t : ℝ) : ℝ :=
  E_K / (2 * κ) -
    Real.sqrt (E_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2) / (2 * κ) *
      Real.sin (mechKinkDerrickFreq vL vR κ * t)

/-- Definitional unfolding lemma for `mechKinkRestOscWidth`. -/
theorem mechKinkRestOscWidth_def (vL vR κ E_K t : ℝ) :
    mechKinkRestOscWidth vL vR κ E_K t =
      E_K / (2 * κ) -
        Real.sqrt (E_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2) / (2 * κ) *
          Real.sin (mechKinkDerrickFreq vL vR κ * t) := rfl

/-- At the static threshold `E_K = m_K`, `mechKinkRestOscWidth` reduces identically to the static
equilibrium width `R_K`. -/
theorem mechKinkRestOscWidth_at_static {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) (t : ℝ) :
    mechKinkRestOscWidth vL vR κ (mechKinkStaticMass vL vR κ) t =
      mechKinkStaticWidth vL vR κ := by
  rw [mechKinkRestOscWidth_def, sub_self, Real.sqrt_zero, zero_div, zero_mul, sub_zero]
  have hR_ne : mechKinkStaticWidth vL vR κ ≠ 0 := (mechKinkStaticWidth_pos hv hκ).ne'
  have hκ_ne : 2 * κ ≠ 0 := by linarith
  have hm : mechKinkStaticMass vL vR κ = 2 * κ * mechKinkStaticWidth vL vR κ :=
    (div_eq_iff hR_ne).mp (mechKinkStaticMass_div_width hv.ne hκ)
  rw [hm, mul_div_cancel_left₀ _ hκ_ne]

/-- Strict positivity of `mechKinkRestOscWidth` at every time `t` whenever `vL < vR`, `0 < κ`,
and `m_K ≤ E_K`. -/
theorem mechKinkRestOscWidth_pos {vL vR κ E_K : ℝ} (hv : vL < vR) (hκ : 0 < κ)
    (hE : mechKinkStaticMass vL vR κ ≤ E_K) (t : ℝ) :
    0 < mechKinkRestOscWidth vL vR κ E_K t := by
  let m_K := mechKinkStaticMass vL vR κ
  let A := Real.sqrt (E_K ^ 2 - m_K ^ 2)
  have hm_pos : 0 < m_K := mechKinkStaticMass_pos hv hκ
  have hE_pos : 0 < E_K := lt_of_lt_of_le hm_pos hE
  have hA_sq : A ^ 2 = E_K ^ 2 - m_K ^ 2 := Real.sq_sqrt (by nlinarith)
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hA_lt : A < E_K := by nlinarith [sq_pos_of_pos hm_pos]
  have hsin_le : Real.sin (mechKinkDerrickFreq vL vR κ * t) ≤ 1 := Real.sin_le_one _
  have hnum_pos : 0 < E_K - A * Real.sin (mechKinkDerrickFreq vL vR κ * t) := by nlinarith
  have hrew : mechKinkRestOscWidth vL vR κ E_K t =
      (E_K - A * Real.sin (mechKinkDerrickFreq vL vR κ * t)) / (2 * κ) := by
    rw [mechKinkRestOscWidth_def]; dsimp only [A, m_K]; ring
  rw [hrew]
  exact div_pos hnum_pos (by linarith)

private lemma mechKinkRestOsc_core (V Vcal : ℝ → ℝ) {vL vR E_K : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR)
    (hE : mechKinkStaticMass vL vR (potentialSlopeAvg V Vcal vL vR) ≤ E_K) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let w : ℝ → ℝ := fun t ↦ mechKinkRestOscWidth vL vR κ E_K t
    let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then -w t / 2 else w t / 2
    MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![]) ∧
      ∀ t : ℝ, mechEnergy V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = E_K := by
  intro κ w x
  let m_K := mechKinkStaticMass vL vR κ
  let A := Real.sqrt (E_K ^ 2 - m_K ^ 2)
  let ω_M := mechKinkDerrickFreq vL vR κ
  have hΔφ : vR - vL ≠ 0 := sub_ne_zero.mpr hv.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hm_pos : 0 < m_K := mechKinkStaticMass_pos hv hκ
  have hm2 : m_K ^ 2 = 2 * κ * (vR - vL) ^ 2 := by
    dsimp only [m_K]; rw [mechKinkStaticMass_def, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hS_ne : (0 : ℝ) ^ 2 + 2 * κ * (vR - vL) ^ 2 ≠ 0 := by rw [← hm2]; positivity
  have hB2 : A ^ 2 = E_K ^ 2 - ((0 : ℝ) ^ 2 + 2 * κ * (vR - vL) ^ 2) := by
    dsimp only [A]; rw [Real.sq_sqrt (by nlinarith), hm2]; ring
  have hω2 : ω_M ^ 2 = 12 * ((0 : ℝ) ^ 2 + 2 * κ * (vR - vL) ^ 2) / (vR - vL) ^ 4 := by
    dsimp only [ω_M]
    rw [(mechKinkDerrickFreq_sq_eq hv hκ).2, mechKinkStaticWidth_def, div_pow,
      Real.sq_sqrt (by linarith)]
    field_simp [hΔφ, hκ_ne]; ring
  have hw_eq : ∀ s : ℝ, w s =
      ((vR - vL) ^ 2 / ((0 : ℝ) ^ 2 + 2 * κ * (vR - vL) ^ 2)) *
        (E_K - A * Real.sin (ω_M * s)) := fun s ↦ by
    dsimp only [w, A, m_K, ω_M]; rw [mechKinkRestOscWidth_def]; field_simp [hΔφ, hκ_ne]; ring
  have hxbar_d : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((0 / (vR - vL) ^ 2) * w s) s :=
    fun s ↦ (hasDerivAt_const s (0 : ℝ)).congr_deriv (by ring)
  have hcore := harmonic_N1_eom_ode_energy V Vcal hΔφ hS_ne rfl hB2 hω2 hw_eq
    (fun s ↦ mechKinkRestOscWidth_pos hv hκ hE s) hxbar_d
  have hx_eq : x = fun s i ↦ if i = 0 then (0 : ℝ) - w s / 2 else (0 : ℝ) + w s / 2 := by
    ext s i; fin_cases i <;> simp [x]; ring
  rw [hx_eq]
  exact ⟨hcore.1, hcore.2.2⟩

/-- **Rest-frame Derrick vibrational mode solves `MechEulerLagrange`**:
for `vL < vR`, `0 < κ`, and `m_K ≤ E_K`, the symmetric joint trajectory
`x_0(t) = -w(t) / 2`, `x_1(t) = w(t) / 2` with `w = mechKinkRestOscWidth` satisfies
`MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])`. -/
theorem mechKinkRestOsc_is_eom (V Vcal : ℝ → ℝ) {vL vR E_K : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR)
    (hE : mechKinkStaticMass vL vR (potentialSlopeAvg V Vcal vL vR) ≤ E_K) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let w : ℝ → ℝ := fun t ↦ mechKinkRestOscWidth vL vR κ E_K t
    let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then -w t / 2 else w t / 2
    MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![]) :=
  (mechKinkRestOsc_core V Vcal hv hκ hE).1

/-- **Energy of the rest-frame Derrick vibrational mode**:
for `vL < vR`, `0 < κ`, and `m_K ≤ E_K`, the mechanized energy of the oscillating rest mech-kink
equals `E_K` at every time `t`. -/
theorem mechKinkRestOsc_energy_eq (V Vcal : ℝ → ℝ) {vL vR E_K : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR)
    (hE : mechKinkStaticMass vL vR (potentialSlopeAvg V Vcal vL vR) ≤ E_K) (t : ℝ) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let w : ℝ → ℝ := fun s ↦ mechKinkRestOscWidth vL vR κ E_K s
    let x : ℝ → Fin 2 → ℝ := fun s i ↦ if i = 0 then -w s / 2 else w s / 2
    mechEnergy V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = E_K :=
  (mechKinkRestOsc_core V Vcal hv hκ hE).2 t

/-- **Zero canonical momentum of the rest-frame Derrick vibrational mode**:
because `x_0(t) = -w(t) / 2` and `x_1(t) = w(t) / 2` remain reflection-symmetric about the
origin, `mechMomentum` vanishes identically at every time `t`. -/
theorem mechKinkRestOsc_momentum_eq (vL vR κ E_K t : ℝ) :
    let w : ℝ → ℝ := fun s ↦ mechKinkRestOscWidth vL vR κ E_K s
    let x : ℝ → Fin 2 → ℝ := fun s i ↦ if i = 0 then -w s / 2 else w s / 2
    mechMomentum vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = 0 := by
  intro w x
  let A := Real.sqrt (E_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2)
  let ω_M := mechKinkDerrickFreq vL vR κ
  have hw_deriv : HasDerivAt w (-(1 / (2 * κ)) * A * ω_M * Real.cos (ω_M * t)) t := by
    have hfun : w = fun s : ℝ ↦ (1 / (2 * κ)) * (E_K - A * Real.sin (ω_M * s)) := by
      ext s; dsimp only [w, A, ω_M]; rw [mechKinkRestOscWidth_def]; ring
    rw [hfun]; exact hasDerivAt_harmonic_sub (1 / (2 * κ)) E_K A ω_M t
  have hx0_d : deriv (fun τ ↦ x τ 0) t = -deriv w t / 2 := by
    rw [hw_deriv.deriv]; exact (hw_deriv.neg.div_const 2).deriv
  have hx1_d : deriv (fun τ ↦ x τ 1) t = deriv w t / 2 := by
    rw [hw_deriv.deriv]; exact (hw_deriv.div_const 2).deriv
  rw [mechMomentum_N1_eq, hx0_d, hx1_d,
    show (-deriv w t / 2 + deriv w t / 2) / 2 = 0 by ring,
    mechKinkOneMomentum_def, mul_zero]

end RestDerrickMode

/-! ### 2. Repaired Linearized Width ODE -/

section RepairedLinearizedODE

private lemma mechKinkWidth_instantaneous_ode (V Vcal : ℝ → ℝ) {vL vR : ℝ} (hv : vL ≠ vR)
    {x : ℝ → Fin 2 → ℝ}
    (hx_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ x t i))
    (hxdot_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ deriv (fun σ ↦ x σ i) t))
    (hx_lt : ∀ t : ℝ, x t 0 < x t 1)
    (heom : MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])) (s : ℝ) :
    let w : ℝ → ℝ := fun τ ↦ x τ 1 - x τ 0
    let Δφ : ℝ := vR - vL
    let κ : ℝ := potentialSlopeAvg V Vcal vL vR
    let Es : ℝ := mechEnergy V Vcal vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![]
    let Ps : ℝ := mechMomentum vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![]
    deriv (deriv w) s =
      12 * Es / Δφ ^ 2 - (12 / Δφ ^ 2) * w s * (2 * κ + Ps ^ 2 / Δφ ^ 2) := by
  intro w Δφ κ Es Ps
  let xbar : ℝ → ℝ := fun τ ↦ (x τ 0 + x τ 1) / 2
  have hw_pos : 0 < w s := sub_pos.mpr (hx_lt s)
  have hw_ne : w s ≠ 0 := hw_pos.ne'
  have h12w_ne : 12 * w s ≠ 0 := mul_ne_zero (by norm_num) hw_ne
  have hΔφ : Δφ ≠ 0 := sub_ne_zero.mpr hv.symm
  have hdw_eq : deriv w = fun τ ↦ deriv (fun σ ↦ x σ 1) τ - deriv (fun σ ↦ x σ 0) τ := by
    ext τ; exact ((hx_diff 1 τ).hasDerivAt.sub (hx_diff 0 τ).hasDerivAt).deriv
  have hdxbar_at : deriv xbar s =
      (deriv (fun σ ↦ x σ 0) s + deriv (fun σ ↦ x σ 1) s) / 2 :=
    (((hx_diff 0 s).hasDerivAt.add (hx_diff 1 s).hasDerivAt).div_const 2).deriv
  have hw_deriv : HasDerivAt w (deriv w s) s :=
    ((hx_diff 1 s).sub (hx_diff 0 s)).hasDerivAt
  have hdw_deriv : HasDerivAt (deriv w) (deriv (deriv w) s) s := by
    have hd : DifferentiableAt ℝ (deriv w) s := by
      rw [hdw_eq]; exact (hxdot_diff 1 s).sub (hxdot_diff 0 s)
    exact hd.hasDerivAt
  have heom_w := ((mechEulerLagrange_N1_iff V Vcal vL vR hx_diff hx_lt).mp heom).1 s
  have hquot : HasDerivAt (fun τ ↦ (Δφ ^ 2 * deriv w τ) / (12 * w τ))
      (((Δφ ^ 2 * deriv (deriv w) s) * (12 * w s) -
          (Δφ ^ 2 * deriv w s) * (12 * deriv w s)) / (12 * w s) ^ 2) s :=
    (hdw_deriv.const_mul (Δφ ^ 2)).div (hw_deriv.const_mul 12) h12w_ne
  have heq_deriv :
      ((Δφ ^ 2 * deriv (deriv w) s) * (12 * w s) -
          (Δφ ^ 2 * deriv w s) * (12 * deriv w s)) / (12 * w s) ^ 2 =
        -(Δφ ^ 2 / (24 * w s ^ 2)) *
          (deriv w s ^ 2 - 12 + 12 * deriv xbar s ^ 2) - κ :=
    hquot.unique heom_w
  have hEs : Es = (Δφ ^ 2 / (24 * w s)) *
      (deriv w s ^ 2 + 12 + 12 * deriv xbar s ^ 2) + κ * w s := by
    dsimp only [Es, Δφ, κ, w]
    rw [mechEnergy_N1_eq, ← show deriv w s =
        deriv (fun τ ↦ x τ 1) s - deriv (fun τ ↦ x τ 0) s from congrFun hdw_eq s,
      ← hdxbar_at, mechKinkOneEnergy_def]
  have hPs : Ps = (Δφ ^ 2 / w s) * deriv xbar s := by
    dsimp only [Ps, Δφ, w]
    rw [mechMomentum_N1_eq, ← hdxbar_at, mechKinkOneMomentum_def]
  have hxbar_val : deriv xbar s = Ps * w s / Δφ ^ 2 := by
    rw [hPs]; field_simp [hw_ne, hΔφ]
  set ws : ℝ := w s
  set dws : ℝ := deriv w s
  set ddws : ℝ := deriv (deriv w) s
  set dxb : ℝ := deriv xbar s
  set dphi : ℝ := Δφ
  set kap : ℝ := κ
  have hws_ne : ws ≠ 0 := hw_ne
  have h12ws_ne : 12 * ws ≠ 0 := h12w_ne
  have hdphi_ne : dphi ≠ 0 := hΔφ
  have hrel1 : 12 * dphi ^ 2 * (ws * ddws - dws ^ 2) =
      -6 * dphi ^ 2 * (dws ^ 2 - 12 + 12 * dxb ^ 2) - 144 * kap * ws ^ 2 := by
    have h := (div_eq_iff (pow_ne_zero 2 h12ws_ne)).mp heq_deriv
    have h1 : (-(dphi ^ 2 / (24 * ws ^ 2)) * (dws ^ 2 - 12 + 12 * dxb ^ 2) - kap) *
        (12 * ws) ^ 2 =
        -6 * dphi ^ 2 * (dws ^ 2 - 12 + 12 * dxb ^ 2) - 144 * kap * ws ^ 2 := by
      dsimp only [ws, dphi, kap, w, Δφ] at hws_ne ⊢
      field_simp [hws_ne]; ring
    rw [h1] at h
    linear_combination h
  have hrel2 : ws * ddws =
      (1 / 2 : ℝ) * (dws ^ 2 + 12 - 12 * dxb ^ 2) - (12 * kap / dphi ^ 2) * ws ^ 2 := by
    have hclear : 12 * dphi ^ 2 * (ws * ddws) =
        12 * dphi ^ 2 *
          ((1 / 2 : ℝ) * (dws ^ 2 + 12 - 12 * dxb ^ 2) - (12 * kap / dphi ^ 2) * ws ^ 2) := by
      have hdiv : 12 * dphi ^ 2 * ((12 * kap / dphi ^ 2) * ws ^ 2) = 144 * kap * ws ^ 2 := by
        dsimp only [dphi, Δφ] at hdphi_ne ⊢
        field_simp [hdphi_ne]; ring
      linear_combination hrel1 + hdiv
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hdphi_ne)) hclear
  have hrel3 : (1 / 2 : ℝ) * (dws ^ 2 + 12 + 12 * dxb ^ 2) =
      (12 * ws / dphi ^ 2) * (Es - kap * ws) := by
    rw [hEs]; field_simp [hws_ne, hdphi_ne]; ring
  have hprod : ws * ddws =
      ws * (12 * Es / dphi ^ 2 - (12 / dphi ^ 2) * ws * (2 * kap + Ps ^ 2 / dphi ^ 2)) := by
    have hsub : (1 / 2 : ℝ) * (dws ^ 2 + 12 - 12 * dxb ^ 2) =
        (12 * ws / dphi ^ 2) * (Es - kap * ws) - 12 * dxb ^ 2 := by linarith [hrel3]
    have hdxb : dxb = Ps * ws / dphi ^ 2 := hxbar_val
    rw [hrel2, hsub, hdxb]; field_simp [hdphi_ne]; ring
  exact mul_left_cancel₀ hws_ne hprod

/-- **Unconditional `N = 1` energy conservation**: along any twice-differentiable `N = 1`
trajectory of `MechEulerLagrange` with `x t 0 < x t 1` (requiring no regularity assumptions on
`V` because `κ` is constant for fixed boundary vacua), `mechEnergy` is conserved for all `t`. -/
theorem mechEnergy_N1_conserved_of_eom (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : ℝ → Fin 2 → ℝ}
    (hx_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ x t i))
    (hxdot_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ deriv (fun σ ↦ x σ i) t))
    (hx_lt : ∀ t : ℝ, x t 0 < x t 1)
    (heom : MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])) (t : ℝ) :
    mechEnergy V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] =
      mechEnergy V Vcal vL vR (x 0) (fun j ↦ deriv (fun τ ↦ x τ j) 0) ![] ![] := by
  let w : ℝ → ℝ := fun s ↦ x s 1 - x s 0
  let xbar : ℝ → ℝ := fun s ↦ (x s 0 + x s 1) / 2
  let Δφ : ℝ := vR - vL
  let κ : ℝ := potentialSlopeAvg V Vcal vL vR
  let E : ℝ → ℝ := fun s ↦
    mechEnergy V Vcal vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![]
  have hdw_eq : deriv w = fun s ↦ deriv (fun σ ↦ x σ 1) s - deriv (fun σ ↦ x σ 0) s := by
    ext s; exact ((hx_diff 1 s).hasDerivAt.sub (hx_diff 0 s).hasDerivAt).deriv
  have hdxbar_eq : deriv xbar =
      fun s ↦ (deriv (fun σ ↦ x σ 0) s + deriv (fun σ ↦ x σ 1) s) / 2 := by
    ext s; exact (((hx_diff 0 s).hasDerivAt.add (hx_diff 1 s).hasDerivAt).div_const 2).deriv
  by_cases hv : vL = vR
  · have hΔφ0 : Δφ = 0 := by dsimp only [Δφ]; rw [hv, sub_self]
    have heom0 := ((mechEulerLagrange_N1_iff V Vcal vL vR hx_diff hx_lt).mp heom).1 0
    dsimp only at heom0
    have hzero_fun : (fun s : ℝ ↦ ((vR - vL) ^ 2 * deriv w s) / (12 * w s)) = fun _ ↦ 0 := by
      ext s; change (Δφ ^ 2 * deriv w s) / (12 * w s) = 0; rw [hΔφ0]; simp
    have hw_eq_x : (fun s : ℝ ↦ x s 1 - x s 0) = w := rfl
    simp_rw [hw_eq_x] at heom0
    rw [hzero_fun] at heom0
    have hκ0_eq := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique heom0
    have hκ0 : κ = 0 := by
      change 0 = -(Δφ ^ 2 / (24 * w 0 ^ 2)) *
        (deriv w 0 ^ 2 - 12 + 12 * deriv xbar 0 ^ 2) - κ at hκ0_eq
      rw [hΔφ0] at hκ0_eq; simp at hκ0_eq; linarith
    have hE0 : ∀ s : ℝ, E s = 0 := fun s ↦ by
      dsimp only [E]; rw [mechEnergy_N1_eq, mechKinkOneEnergy_def]
      change (Δφ ^ 2 / (24 * (x s 1 - x s 0))) * _ + κ * (x s 1 - x s 0) = 0
      rw [hΔφ0, hκ0]; simp
    change E t = E 0; rw [hE0 t, hE0 0]
  · have hΔφ : Δφ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    let P₀ : ℝ := mechKinkOneMomentum Δφ (w 0) (deriv xbar 0)
    have hP_cons : ∀ s : ℝ, deriv xbar s = (P₀ / Δφ ^ 2) * w s := fun s ↦ by
      have hm := mechKinkOneMomentum_conserved V Vcal vL vR hx_diff hx_lt heom s
      change mechKinkOneMomentum Δφ (w s) (deriv xbar s) = P₀ at hm
      rw [mechKinkOneMomentum_def] at hm
      have hw_ne : w s ≠ 0 := (sub_pos.mpr (hx_lt s)).ne'
      rw [← hm]; field_simp [hw_ne, hΔφ]
    let c_lin : ℝ := κ + P₀ ^ 2 / (2 * Δφ ^ 2)
    have hE_form : ∀ s : ℝ,
        E s = (Δφ ^ 2 / 24) * ((deriv w s ^ 2 + 12) / w s) + c_lin * w s := fun s ↦ by
      have hw_ne : w s ≠ 0 := (sub_pos.mpr (hx_lt s)).ne'
      dsimp only [E]
      rw [mechEnergy_N1_eq, ← show deriv w s =
          deriv (fun τ ↦ x τ 1) s - deriv (fun τ ↦ x τ 0) s from congrFun hdw_eq s,
        ← show deriv xbar s =
          (deriv (fun τ ↦ x τ 0) s + deriv (fun τ ↦ x τ 1) s) / 2 from congrFun hdxbar_eq s,
        mechKinkOneEnergy_def, hP_cons s]
      dsimp only [Δφ, κ, w, c_lin] at hw_ne hΔφ ⊢
      field_simp [hw_ne, hΔφ]; ring
    have hE_deriv : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
      have hw_ne : w s ≠ 0 := (sub_pos.mpr (hx_lt s)).ne'
      have hw_d : HasDerivAt w (deriv w s) s := ((hx_diff 1 s).sub (hx_diff 0 s)).hasDerivAt
      have hdw_d : HasDerivAt (deriv w) (deriv (deriv w) s) s := by
        have hd : DifferentiableAt ℝ (deriv w) s := by
          rw [hdw_eq]; exact (hxdot_diff 1 s).sub (hxdot_diff 0 s)
        exact hd.hasDerivAt
      have hnum_d : HasDerivAt (fun τ ↦ deriv w τ ^ 2 + 12)
          (2 * deriv w s * deriv (deriv w) s) s := by
        simpa using (hdw_d.pow 2).add_const 12
      have hq_d : HasDerivAt
          (fun τ ↦ (Δφ ^ 2 / 24) * ((deriv w τ ^ 2 + 12) / w τ) + c_lin * w τ)
          ((Δφ ^ 2 / 24) *
            ((2 * deriv w s * deriv (deriv w) s * w s - (deriv w s ^ 2 + 12) * deriv w s) /
              w s ^ 2) + c_lin * deriv w s) s :=
        (((hnum_d.div hw_d hw_ne).const_mul (Δφ ^ 2 / 24)).add
          (hw_d.const_mul c_lin)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hode := mechKinkWidth_instantaneous_ode V Vcal hv hx_diff hxdot_diff hx_lt heom s
      have hPs_eq : mechMomentum vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![] = P₀ := by
        rw [mechMomentum_N1_eq, ← show deriv xbar s =
            (deriv (fun τ ↦ x τ 0) s + deriv (fun τ ↦ x τ 1) s) / 2 from congrFun hdxbar_eq s,
          hP_cons s, mechKinkOneMomentum_def]
        dsimp only [Δφ, w] at hw_ne hΔφ ⊢; field_simp [hw_ne, hΔφ]
      change deriv (deriv w) s =
        12 * E s / Δφ ^ 2 - (12 / Δφ ^ 2) * w s *
          (2 * κ + (mechMomentum vL vR (x s)
            (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![]) ^ 2 / Δφ ^ 2) at hode
      rw [hPs_eq, hE_form s] at hode
      refine (hq_d.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ hE_form τ)).congr_deriv ?_
      rw [hode]
      set ws : ℝ := w s
      set dws : ℝ := deriv w s
      set dphi : ℝ := Δφ
      set kap : ℝ := κ
      have hws_ne : ws ≠ 0 := hw_ne
      have hdphi_ne : dphi ≠ 0 := hΔφ
      change (dphi ^ 2 / 24) *
          ((2 * dws *
              (12 * ((dphi ^ 2 / 24) * ((dws ^ 2 + 12) / ws) +
                (kap + P₀ ^ 2 / (2 * dphi ^ 2)) * ws) / dphi ^ 2 -
                (12 / dphi ^ 2) * ws * (2 * kap + P₀ ^ 2 / dphi ^ 2)) * ws -
            (dws ^ 2 + 12) * dws) / ws ^ 2) +
          (kap + P₀ ^ 2 / (2 * dphi ^ 2)) * dws = 0
      field_simp [hws_ne, hdphi_ne]; ring
    exact is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
      (fun s ↦ (hE_deriv s).deriv) t 0

/-- **Repaired linearized width ODE for the `N = 1` mech-kink**:
along any twice-differentiable `N = 1` solution of `MechEulerLagrange` with `vL ≠ vR` and
positive width `w(t) = x_1(t) - x_0(t) > 0`, the conserved energy `E_K` and conserved canonical
momentum `P_K` linearize the width dynamics into the exact harmonic oscillator ODE
`w''(t) = 12 E_K / Δφ^2 - (12 / Δφ^2) w(t) (2 κ + P_K^2 / Δφ^2)`. -/
theorem mechKinkWidth_linearized_ode (V Vcal : ℝ → ℝ) {vL vR : ℝ} (hv : vL ≠ vR)
    {x : ℝ → Fin 2 → ℝ}
    (hx_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ x t i))
    (hxdot_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ deriv (fun σ ↦ x σ i) t))
    (hx_lt : ∀ t : ℝ, x t 0 < x t 1)
    (heom : MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])) (t : ℝ) :
    let w : ℝ → ℝ := fun s ↦ x s 1 - x s 0
    let Δφ : ℝ := vR - vL
    let κ : ℝ := potentialSlopeAvg V Vcal vL vR
    let E_K : ℝ := mechEnergy V Vcal vL vR (x 0) (fun j ↦ deriv (fun τ ↦ x τ j) 0) ![] ![]
    let P_K : ℝ := mechMomentum vL vR (x 0) (fun j ↦ deriv (fun τ ↦ x τ j) 0) ![] ![]
    deriv (deriv w) t =
      12 * E_K / Δφ ^ 2 - (12 / Δφ ^ 2) * w t * (2 * κ + P_K ^ 2 / Δφ ^ 2) := by
  intro w Δφ κ E_K P_K
  have hinst := mechKinkWidth_instantaneous_ode V Vcal hv hx_diff hxdot_diff hx_lt heom t
  have hE := mechEnergy_N1_conserved_of_eom V Vcal vL vR hx_diff hxdot_diff hx_lt heom t
  have hx_ne : ∀ (s : ℝ) (a : Fin 1), segWidth (x s) a ≠ 0 := fun s a ↦ by
    rw [Subsingleton.elim a 0, segWidth_def]; exact sub_ne_zero.mpr (hx_lt s).ne'
  have hpd : ∀ s : ℝ,
      (fun b : Fin (1 - 1) ↦ deriv (fun _ : ℝ ↦ (![] : Fin (1 - 1) → ℝ) b) s) = ![] :=
    fun _ ↦ funext fun b ↦ Fin.elim0 b
  have hP := mechMomentum_conserved V Vcal vL vR hx_ne heom t
  simp_rw [hpd] at hP
  dsimp only [E_K, P_K]; rw [← hE, ← hP]; exact hinst

/-- Mass-form equivalence `2 κ + P_K^2 / Δφ^2 = (P_K^2 + m_K^2) / Δφ^2` for `vL ≠ vR` and
`0 ≤ κ`, matching the repaired linearized ODE coefficient with the denominator `P_K^2 + m_K^2`
of the exact general solution. -/
theorem mechKinkWidth_ode_coeff_eq_mass_sq {vL vR κ : ℝ} (hv : vL ≠ vR) (hκ : 0 ≤ κ)
    (P_K : ℝ) :
    2 * κ + P_K ^ 2 / (vR - vL) ^ 2 =
      (P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2) / (vR - vL) ^ 2 := by
  have hΔφ : vR - vL ≠ 0 := sub_ne_zero.mpr hv.symm
  rw [mechKinkStaticMass_def, mul_pow, Real.sq_sqrt (by linarith)]
  field_simp [hΔφ]; ring

/-- Real-carrier counterexample to the un-repaired coefficient `κ` (instead of `2 κ`): along the
exact static `N = 1` mech-kink (`w(t) = R_K`, `E_K = m_K`, `P_K = 0`), `w''(t) = 0`, whereas
`12 E_K / Δφ^2 - (12 / Δφ^2) w(t) (κ + P_K^2 / Δφ^2) = 6 / R_K ≠ 0`. -/
theorem mechKinkWidth_printed_ode_ne_on_static (V Vcal : ℝ → ℝ) {vL vR : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR) (x₀ t : ℝ) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let R_K := mechKinkStaticWidth vL vR κ
    let x : ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then x₀ - R_K / 2 else x₀ + R_K / 2
    let w : ℝ → ℝ := fun s ↦ x s 1 - x s 0
    let Δφ : ℝ := vR - vL
    let E_K : ℝ := mechEnergy V Vcal vL vR (x 0) (fun j ↦ deriv (fun τ ↦ x τ j) 0) ![] ![]
    let P_K : ℝ := mechMomentum vL vR (x 0) (fun j ↦ deriv (fun τ ↦ x τ j) 0) ![] ![]
    MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![]) ∧
      deriv (deriv w) t ≠
        12 * E_K / Δφ ^ 2 - (12 / Δφ ^ 2) * w t * (κ + P_K ^ 2 / Δφ ^ 2) := by
  intro κ R_K x w Δφ E_K P_K
  refine ⟨mechKinkStatic_is_eom V Vcal hv hκ x₀, ?_⟩
  have hw_eq : w = fun _ ↦ R_K := by
    ext s; change (x₀ + R_K / 2) - (x₀ - R_K / 2) = R_K; ring
  have hdw0 : deriv w = fun _ ↦ 0 := by rw [hw_eq]; ext s; exact deriv_const s R_K
  have hxd0 : (fun j : Fin 2 ↦ deriv (fun τ ↦ x τ j) 0) = fun _ ↦ 0 := by
    ext j; fin_cases j <;> exact deriv_const 0 _
  have hE_eq : E_K = mechKinkStaticMass vL vR κ := by
    dsimp only [E_K]; rw [hxd0]; exact mechKinkStatic_energy_eq V Vcal hv hκ (congrFun hw_eq 0)
  have hP_eq : P_K = 0 := by
    dsimp only [P_K]
    rw [hxd0, mechMomentum_N1_eq, show ((0 : ℝ) + 0) / 2 = 0 by norm_num,
      mechKinkOneMomentum_def, mul_zero]
  have hwt : w t = R_K := congrFun hw_eq t
  rw [hdw0, deriv_const, hwt, hE_eq, hP_eq]
  have hR_pos : 0 < R_K := mechKinkStaticWidth_pos hv hκ
  have hR_ne : R_K ≠ 0 := hR_pos.ne'
  have hmR : Δφ ^ 2 = mechKinkStaticMass vL vR κ * R_K :=
    (mechKinkStaticMass_mul_width vL vR hκ).symm
  have hκR : κ * R_K = mechKinkStaticMass vL vR κ / 2 := kappa_mul_mechKinkStaticWidth vL vR hκ
  have hm_ne : mechKinkStaticMass vL vR κ ≠ 0 := (mechKinkStaticMass_pos hv hκ).ne'
  have hrhs : 12 * mechKinkStaticMass vL vR κ / Δφ ^ 2 -
      12 / Δφ ^ 2 * R_K * (κ + 0 ^ 2 / Δφ ^ 2) = 6 / R_K := by
    rw [hmR]
    calc 12 * mechKinkStaticMass vL vR κ / (mechKinkStaticMass vL vR κ * R_K) -
          12 / (mechKinkStaticMass vL vR κ * R_K) * R_K *
            (κ + 0 ^ 2 / (mechKinkStaticMass vL vR κ * R_K))
        = 12 / R_K - 12 * (κ * R_K) / (mechKinkStaticMass vL vR κ * R_K) := by
          dsimp only [R_K] at hR_ne ⊢; field_simp [hm_ne, hR_ne]; ring
      _ = 12 / R_K - 12 * (mechKinkStaticMass vL vR κ / 2) /
            (mechKinkStaticMass vL vR κ * R_K) := by rw [hκR]
      _ = 6 / R_K := by dsimp only [R_K] at hR_ne ⊢; field_simp [hm_ne, hR_ne]; ring
  rw [hrhs]; exact (div_pos (by norm_num) hR_pos).ne

end RepairedLinearizedODE

/-! ### 3. Exact General Analytical `(E_K, P_K)` Solution and Center-of-Mass Quadrature -/

section GeneralAnalyticalSolution

/-- General angular frequency
`ω(P_K) = √12 √(P_K^2 + m_K^2) / (m_K R_K)`
of width oscillations of an `N = 1` mech-kink with canonical momentum `P_K`. -/
def mechKinkGenFreq (vL vR κ P_K : ℝ) : ℝ :=
  Real.sqrt 12 * Real.sqrt (P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2) /
    (mechKinkStaticMass vL vR κ * mechKinkStaticWidth vL vR κ)

/-- Definitional unfolding lemma for `mechKinkGenFreq`. -/
theorem mechKinkGenFreq_def (vL vR κ P_K : ℝ) :
    mechKinkGenFreq vL vR κ P_K =
      Real.sqrt 12 * Real.sqrt (P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2) /
        (mechKinkStaticMass vL vR κ * mechKinkStaticWidth vL vR κ) := rfl

/-- At `P_K = 0`, `mechKinkGenFreq` coincides with the rest Derrick frequency
`mechKinkDerrickFreq`. -/
theorem mechKinkGenFreq_zero {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) :
    mechKinkGenFreq vL vR κ 0 = mechKinkDerrickFreq vL vR κ := by
  have hm_pos : 0 < mechKinkStaticMass vL vR κ := mechKinkStaticMass_pos hv hκ
  rw [mechKinkGenFreq_def, mechKinkDerrickFreq_def, sq, zero_mul, zero_add,
    Real.sqrt_sq hm_pos.le]
  field_simp [hm_pos.ne']

/-- Exact general analytical width trajectory
`w(t) = R_K (m_K / (P_K^2 + m_K^2)) (E_K - √(E_K^2 - P_K^2 - m_K^2) sin(ω t))`
for an `N = 1` mech-kink of conserved energy `E_K` and conserved momentum `P_K`. -/
def mechKinkGenWidth (vL vR κ E_K P_K t : ℝ) : ℝ :=
  mechKinkStaticWidth vL vR κ *
    (mechKinkStaticMass vL vR κ / (P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2)) *
    (E_K - Real.sqrt (E_K ^ 2 - P_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2) *
      Real.sin (mechKinkGenFreq vL vR κ P_K * t))

/-- Definitional unfolding lemma for `mechKinkGenWidth`. -/
theorem mechKinkGenWidth_def (vL vR κ E_K P_K t : ℝ) :
    mechKinkGenWidth vL vR κ E_K P_K t =
      mechKinkStaticWidth vL vR κ *
        (mechKinkStaticMass vL vR κ / (P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2)) *
        (E_K - Real.sqrt (E_K ^ 2 - P_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2) *
          Real.sin (mechKinkGenFreq vL vR κ P_K * t)) := rfl

/-- At `P_K = 0`, `mechKinkGenWidth` reduces identically to `mechKinkRestOscWidth`. -/
theorem mechKinkGenWidth_eq_restOsc {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) (E_K t : ℝ) :
    mechKinkGenWidth vL vR κ E_K 0 t = mechKinkRestOscWidth vL vR κ E_K t := by
  have hm_ne : mechKinkStaticMass vL vR κ ≠ 0 := (mechKinkStaticMass_pos hv hκ).ne'
  have hR_ne : mechKinkStaticWidth vL vR κ ≠ 0 := (mechKinkStaticWidth_pos hv hκ).ne'
  have hκ_ne : 2 * κ ≠ 0 := by linarith
  have hm_div : mechKinkStaticMass vL vR κ = 2 * κ * mechKinkStaticWidth vL vR κ :=
    (div_eq_iff hR_ne).mp (mechKinkStaticMass_div_width hv.ne hκ)
  rw [mechKinkGenWidth_def, mechKinkRestOscWidth_def, mechKinkGenFreq_zero hv hκ]
  have hsub : E_K ^ 2 - 0 ^ 2 - mechKinkStaticMass vL vR κ ^ 2 =
      E_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2 := by ring
  have hpref : mechKinkStaticWidth vL vR κ *
      (mechKinkStaticMass vL vR κ / (0 ^ 2 + mechKinkStaticMass vL vR κ ^ 2)) =
      1 / (2 * κ) := by
    rw [show 0 ^ 2 + mechKinkStaticMass vL vR κ ^ 2 = mechKinkStaticMass vL vR κ ^ 2 by ring]
    calc mechKinkStaticWidth vL vR κ *
          (mechKinkStaticMass vL vR κ / mechKinkStaticMass vL vR κ ^ 2)
        = mechKinkStaticWidth vL vR κ / mechKinkStaticMass vL vR κ := by field_simp [hm_ne]
      _ = mechKinkStaticWidth vL vR κ / (2 * κ * mechKinkStaticWidth vL vR κ) := by rw [hm_div]
      _ = 1 / (2 * κ) := by field_simp [hR_ne, hκ_ne]
  rw [hsub, hpref]; ring

/-- On the relativistic mass shell `E_K^2 = P_K^2 + m_K^2` (`E_K > 0`), the oscillatory amplitude
vanishes and `mechKinkGenWidth` reduces to the constant Lorentz-contracted width
`R_K * (m_K / E_K)`. -/
theorem mechKinkGenWidth_at_mass_shell {vL vR κ E_K P_K : ℝ}
    (hshell : P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2 = E_K ^ 2) (hE : 0 < E_K) (t : ℝ) :
    mechKinkGenWidth vL vR κ E_K P_K t =
      mechKinkStaticWidth vL vR κ * (mechKinkStaticMass vL vR κ / E_K) := by
  have hsub : E_K ^ 2 - P_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2 = 0 := by linarith
  rw [mechKinkGenWidth_def, hshell, hsub, Real.sqrt_zero, zero_mul, sub_zero]
  field_simp [hE.ne']

/-- Center-of-mass trajectory `x̄(t) = x̄_0 + (P_K / (v_R - v_L)^2) ∫_0^t w(τ) dτ` obtained by
integrating the canonical momentum conservation law `P_K = ((v_R - v_L)^2 / w(t)) x̄̇(t)`. -/
def mechKinkGenCenter (vL vR κ E_K P_K xbar0 t : ℝ) : ℝ :=
  xbar0 + (P_K / (vR - vL) ^ 2) * ∫ τ in (0 : ℝ)..t, mechKinkGenWidth vL vR κ E_K P_K τ

/-- Definitional unfolding lemma for `mechKinkGenCenter`. -/
theorem mechKinkGenCenter_def (vL vR κ E_K P_K xbar0 t : ℝ) :
    mechKinkGenCenter vL vR κ E_K P_K xbar0 t =
      xbar0 + (P_K / (vR - vL) ^ 2) * ∫ τ in (0 : ℝ)..t, mechKinkGenWidth vL vR κ E_K P_K τ :=
  rfl

/-- Strict positivity of `mechKinkGenWidth` at every time `t` whenever `vL < vR`, `0 < κ`,
`P_K^2 + m_K^2 ≤ E_K^2`, and `0 < E_K`. -/
theorem mechKinkGenWidth_pos {vL vR κ E_K P_K : ℝ} (hv : vL < vR) (hκ : 0 < κ)
    (hEP : P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2 ≤ E_K ^ 2) (hE : 0 < E_K) (t : ℝ) :
    0 < mechKinkGenWidth vL vR κ E_K P_K t := by
  let m_K := mechKinkStaticMass vL vR κ
  let B := Real.sqrt (E_K ^ 2 - P_K ^ 2 - m_K ^ 2)
  have hm_pos : 0 < m_K := mechKinkStaticMass_pos hv hκ
  have hR_pos : 0 < mechKinkStaticWidth vL vR κ := mechKinkStaticWidth_pos hv hκ
  have hS_pos : 0 < P_K ^ 2 + m_K ^ 2 := by nlinarith [sq_nonneg P_K, sq_pos_of_pos hm_pos]
  have hB2 : B ^ 2 = E_K ^ 2 - P_K ^ 2 - m_K ^ 2 := Real.sq_sqrt (by linarith)
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hB_lt : B < E_K := by nlinarith
  have hsin_le : Real.sin (mechKinkGenFreq vL vR κ P_K * t) ≤ 1 := Real.sin_le_one _
  have hfac_pos : 0 < E_K - B * Real.sin (mechKinkGenFreq vL vR κ P_K * t) := by nlinarith
  rw [mechKinkGenWidth_def]
  exact mul_pos (mul_pos hR_pos (div_pos hm_pos hS_pos)) hfac_pos

private lemma mechKinkGenWidth_eq_Δφ_form {vL vR κ : ℝ} (hκ : 0 < κ) (E_K P_K t : ℝ) :
    mechKinkGenWidth vL vR κ E_K P_K t =
      ((vR - vL) ^ 2 / (P_K ^ 2 + 2 * κ * (vR - vL) ^ 2)) *
        (E_K - Real.sqrt (E_K ^ 2 - P_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2) *
          Real.sin (mechKinkGenFreq vL vR κ P_K * t)) := by
  have hmR : mechKinkStaticWidth vL vR κ * mechKinkStaticMass vL vR κ = (vR - vL) ^ 2 := by
    rw [mul_comm]; exact mechKinkStaticMass_mul_width vL vR hκ
  have hm2 : mechKinkStaticMass vL vR κ ^ 2 = 2 * κ * (vR - vL) ^ 2 := by
    rw [mechKinkStaticMass_def, mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [mechKinkGenWidth_def, hm2]
  have hfac : mechKinkStaticWidth vL vR κ *
      (mechKinkStaticMass vL vR κ / (P_K ^ 2 + 2 * κ * (vR - vL) ^ 2)) =
      (vR - vL) ^ 2 / (P_K ^ 2 + 2 * κ * (vR - vL) ^ 2) := by
    rw [← hmR]; ring
  rw [hfac]

private lemma hasDerivAt_mechKinkGenCenter (vL vR κ E_K P_K xbar0 t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ mechKinkGenCenter vL vR κ E_K P_K xbar0 s)
      ((P_K / (vR - vL) ^ 2) * mechKinkGenWidth vL vR κ E_K P_K t) t := by
  have hw_cont : Continuous (fun τ : ℝ ↦ mechKinkGenWidth vL vR κ E_K P_K τ) := by
    have hfun : (fun τ : ℝ ↦ mechKinkGenWidth vL vR κ E_K P_K τ) = fun τ : ℝ ↦
        mechKinkStaticWidth vL vR κ *
          (mechKinkStaticMass vL vR κ / (P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2)) *
          (E_K - Real.sqrt (E_K ^ 2 - P_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2) *
            Real.sin (mechKinkGenFreq vL vR κ P_K * τ)) :=
      funext fun τ ↦ mechKinkGenWidth_def vL vR κ E_K P_K τ
    rw [hfun]; fun_prop
  have hint : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, mechKinkGenWidth vL vR κ E_K P_K τ)
      (mechKinkGenWidth vL vR κ E_K P_K t) t :=
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 t)
      (hw_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hw_cont.continuousAt
  have hfun : (fun s : ℝ ↦ mechKinkGenCenter vL vR κ E_K P_K xbar0 s) =
      fun s : ℝ ↦ xbar0 + (P_K / (vR - vL) ^ 2) *
        ∫ τ in (0 : ℝ)..s, mechKinkGenWidth vL vR κ E_K P_K τ :=
    funext fun s ↦ mechKinkGenCenter_def vL vR κ E_K P_K xbar0 s
  rw [hfun]
  exact (hint.const_mul (P_K / (vR - vL) ^ 2)).const_add xbar0

private lemma mechKinkGenSol_core (V Vcal : ℝ → ℝ) {vL vR E_K P_K : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR)
    (hEP : P_K ^ 2 + mechKinkStaticMass vL vR (potentialSlopeAvg V Vcal vL vR) ^ 2 ≤ E_K ^ 2)
    (hE : 0 < E_K) (xbar0 : ℝ) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let Δφ := vR - vL
    let w : ℝ → ℝ := fun t ↦ mechKinkGenWidth vL vR κ E_K P_K t
    let xbar : ℝ → ℝ := fun t ↦ mechKinkGenCenter vL vR κ E_K P_K xbar0 t
    let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then xbar t - w t / 2 else xbar t + w t / 2
    MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![]) ∧
      (∀ t : ℝ, deriv (deriv w) t =
        12 * E_K / Δφ ^ 2 - (12 / Δφ ^ 2) * w t * (2 * κ + P_K ^ 2 / Δφ ^ 2)) ∧
      (∀ t : ℝ, mechEnergy V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = E_K) := by
  intro κ Δφ w xbar x
  let m_K := mechKinkStaticMass vL vR κ
  let B := Real.sqrt (E_K ^ 2 - P_K ^ 2 - m_K ^ 2)
  let ω := mechKinkGenFreq vL vR κ P_K
  have hΔφ : Δφ ≠ 0 := sub_ne_zero.mpr hv.ne'
  have hm_pos : 0 < m_K := mechKinkStaticMass_pos hv hκ
  have hm2 : m_K ^ 2 = 2 * κ * Δφ ^ 2 := by
    dsimp only [m_K, Δφ]; rw [mechKinkStaticMass_def, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hS_pos : 0 < P_K ^ 2 + 2 * κ * Δφ ^ 2 := by
    rw [← hm2]; nlinarith [sq_nonneg P_K, sq_pos_of_pos hm_pos]
  have hB2 : B ^ 2 = E_K ^ 2 - (P_K ^ 2 + 2 * κ * Δφ ^ 2) := by
    dsimp only [B, m_K]; rw [Real.sq_sqrt (by linarith), ← hm2]; ring
  have hω2 : ω ^ 2 = 12 * (P_K ^ 2 + 2 * κ * Δφ ^ 2) / Δφ ^ 4 := by
    dsimp only [ω, Δφ]
    rw [mechKinkGenFreq_def, mechKinkStaticMass_mul_width vL vR hκ, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    change 12 * √(P_K ^ 2 + m_K ^ 2) ^ 2 / ((vR - vL) ^ 2) ^ 2 = _
    rw [hm2, Real.sq_sqrt hS_pos.le]; ring
  exact harmonic_N1_eom_ode_energy V Vcal hΔφ hS_pos.ne' rfl hB2 hω2
    (fun s ↦ mechKinkGenWidth_eq_Δφ_form hκ E_K P_K s)
    (fun s ↦ mechKinkGenWidth_pos hv hκ hEP hE s)
    (fun s ↦ hasDerivAt_mechKinkGenCenter vL vR κ E_K P_K xbar0 s)

/-- **Exact general `(E_K, P_K)` analytical solution solves `MechEulerLagrange` and the repaired
linearized ODE**: for `vL < vR`, `0 < κ`, `P_K^2 + m_K^2 ≤ E_K^2`, and `0 < E_K`, the trajectory
`x_0(t) = x̄(t) - w(t) / 2`, `x_1(t) = x̄(t) + w(t) / 2` constructed from `mechKinkGenWidth` and
`mechKinkGenCenter` satisfies both `MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])` and the
repaired linearized width ODE at every time `t`. -/
theorem mechKinkGenSol_is_eom (V Vcal : ℝ → ℝ) {vL vR E_K P_K : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR)
    (hEP : P_K ^ 2 + mechKinkStaticMass vL vR (potentialSlopeAvg V Vcal vL vR) ^ 2 ≤ E_K ^ 2)
    (hE : 0 < E_K) (xbar0 : ℝ) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let Δφ := vR - vL
    let w : ℝ → ℝ := fun t ↦ mechKinkGenWidth vL vR κ E_K P_K t
    let xbar : ℝ → ℝ := fun t ↦ mechKinkGenCenter vL vR κ E_K P_K xbar0 t
    let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then xbar t - w t / 2 else xbar t + w t / 2
    MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![]) ∧
      ∀ t : ℝ, deriv (deriv w) t =
        12 * E_K / Δφ ^ 2 - (12 / Δφ ^ 2) * w t * (2 * κ + P_K ^ 2 / Δφ ^ 2) := by
  have hc := mechKinkGenSol_core V Vcal hv hκ hEP hE xbar0
  exact ⟨hc.1, hc.2.1⟩

/-- **Conserved energy `E_K` of the exact general analytical `N = 1` mech-kink solution**:
for `vL < vR`, `0 < κ`, `P_K^2 + m_K^2 ≤ E_K^2`, and `0 < E_K`, the mechanized energy along the
exact general trajectory equals `E_K` at every time `t`. -/
theorem mechKinkGenSol_energy_eq (V Vcal : ℝ → ℝ) {vL vR E_K P_K : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR)
    (hEP : P_K ^ 2 + mechKinkStaticMass vL vR (potentialSlopeAvg V Vcal vL vR) ^ 2 ≤ E_K ^ 2)
    (hE : 0 < E_K) (xbar0 t : ℝ) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let w : ℝ → ℝ := fun s ↦ mechKinkGenWidth vL vR κ E_K P_K s
    let xbar : ℝ → ℝ := fun s ↦ mechKinkGenCenter vL vR κ E_K P_K xbar0 s
    let x : ℝ → Fin 2 → ℝ := fun s i ↦ if i = 0 then xbar s - w s / 2 else xbar s + w s / 2
    mechEnergy V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = E_K :=
  (mechKinkGenSol_core V Vcal hv hκ hEP hE xbar0).2.2 t

/-- **Conserved canonical momentum `P_K` of the exact general analytical `N = 1` mech-kink
solution**: for `vL < vR`, `0 < κ`, `P_K^2 + m_K^2 ≤ E_K^2`, and `0 < E_K`, the canonical momentum
along the exact general trajectory equals `P_K` at every time `t`. -/
theorem mechKinkGenSol_momentum_eq {vL vR κ E_K P_K : ℝ} (hv : vL < vR) (hκ : 0 < κ)
    (hEP : P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2 ≤ E_K ^ 2) (hE : 0 < E_K)
    (xbar0 t : ℝ) :
    let w : ℝ → ℝ := fun s ↦ mechKinkGenWidth vL vR κ E_K P_K s
    let xbar : ℝ → ℝ := fun s ↦ mechKinkGenCenter vL vR κ E_K P_K xbar0 s
    let x : ℝ → Fin 2 → ℝ := fun s i ↦ if i = 0 then xbar s - w s / 2 else xbar s + w s / 2
    mechMomentum vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = P_K := by
  intro w xbar x
  let B := Real.sqrt (E_K ^ 2 - P_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2)
  let ω := mechKinkGenFreq vL vR κ P_K
  let c := (vR - vL) ^ 2 / (P_K ^ 2 + 2 * κ * (vR - vL) ^ 2)
  let wdot_t := -c * B * ω * Real.cos (ω * t)
  let xbardot_t := (P_K / (vR - vL) ^ 2) * w t
  have hw_deriv : HasDerivAt w wdot_t t := by
    have hfun : w = fun s : ℝ ↦ c * (E_K - B * Real.sin (ω * s)) :=
      funext fun s ↦ mechKinkGenWidth_eq_Δφ_form hκ E_K P_K s
    rw [hfun]; exact hasDerivAt_harmonic_sub c E_K B ω t
  have hxbar_deriv : HasDerivAt xbar xbardot_t t :=
    hasDerivAt_mechKinkGenCenter vL vR κ E_K P_K xbar0 t
  have hx0_d : deriv (fun τ ↦ x τ 0) t = xbardot_t - wdot_t / 2 :=
    (hxbar_deriv.sub (hw_deriv.div_const 2)).deriv
  have hx1_d : deriv (fun τ ↦ x τ 1) t = xbardot_t + wdot_t / 2 :=
    (hxbar_deriv.add (hw_deriv.div_const 2)).deriv
  have hw_at : x t 1 - x t 0 = w t := by
    change (xbar t + w t / 2) - (xbar t - w t / 2) = w t; ring
  have hw_ne : w t ≠ 0 := (mechKinkGenWidth_pos hv hκ hEP hE t).ne'
  have hΔφ : vR - vL ≠ 0 := sub_ne_zero.mpr hv.ne'
  rw [mechMomentum_N1_eq, hw_at, hx0_d, hx1_d,
    show ((xbardot_t - wdot_t / 2) + (xbardot_t + wdot_t / 2)) / 2 = xbardot_t by ring,
    mechKinkOneMomentum_def]
  dsimp only [xbardot_t]; field_simp [hw_ne, hΔφ]

end GeneralAnalyticalSolution

/-! ### 4. Total Mass `M(t)` Quadrature Link and Non-Conservation -/

section TotalMassNonConservation

/-- Closed-form expression `M = (v_R - v_L)^2 / (x_1 - x_0)` for the total discrete mass
`totalMass vL vR x ![]` of any non-degenerate `N = 1` mech-kink configuration. -/
theorem totalMass_N1_eq (vL vR : ℝ) {x : Fin 2 → ℝ} (hw : x 1 - x 0 ≠ 0) :
    totalMass vL vR x ![] = (vR - vL) ^ 2 / (x 1 - x 0) := by
  have hj0 : jointPhi 1 vL vR ![] (0 : Fin 1).castSucc = vL := jointPhi_zero 1 vL vR ![]
  have hj1 : jointPhi 1 vL vR ![] (0 : Fin 1).succ = vR := jointPhi_last (N := 1) le_rfl vL vR ![]
  rw [totalMass_def, Fin.sum_univ_one, segMass_def, segSlope_def, segJump_def, segWidth_def,
    hj0, hj1]
  change ((vR - vL) / (x 1 - x 0)) ^ 2 * (x 1 - x 0) = (vR - vL) ^ 2 / (x 1 - x 0)
  field_simp [hw]

/-- Equivalence of `mechKinkGenCenter` with the comoving momentum-shift quadrature
`x̄_0 + P_K ∫_0^t dτ / M(x̃(τ))` in terms of `totalMass` of the centered relative trajectory
`x̃_0(τ) = -w(τ) / 2`, `x̃_1(τ) = w(τ) / 2`. -/
theorem mechKinkGenCenter_eq_totalMass_quadrature {vL vR κ E_K P_K : ℝ}
    (hv : vL < vR) (hκ : 0 < κ)
    (hEP : P_K ^ 2 + mechKinkStaticMass vL vR κ ^ 2 ≤ E_K ^ 2) (hE : 0 < E_K)
    (xbar0 t : ℝ) :
    let w : ℝ → ℝ := fun τ ↦ mechKinkGenWidth vL vR κ E_K P_K τ
    let xtilde : ℝ → Fin 2 → ℝ := fun τ i ↦ if i = 0 then -w τ / 2 else w τ / 2
    mechKinkGenCenter vL vR κ E_K P_K xbar0 t =
      xbar0 + P_K * ∫ τ in (0 : ℝ)..t, (totalMass vL vR (xtilde τ) ![])⁻¹ := by
  intro w xtilde
  have hΔφ : vR - vL ≠ 0 := sub_ne_zero.mpr hv.ne'
  have hint_eq : (fun τ : ℝ ↦ (totalMass vL vR (xtilde τ) ![])⁻¹) =
      fun τ : ℝ ↦ (1 / (vR - vL) ^ 2) * w τ := by
    ext τ
    have hw_ne : w τ ≠ 0 := (mechKinkGenWidth_pos hv hκ hEP hE τ).ne'
    have hdiff : xtilde τ 1 - xtilde τ 0 = w τ := by change w τ / 2 - -w τ / 2 = w τ; ring
    rw [totalMass_N1_eq vL vR (by rw [hdiff]; exact hw_ne), hdiff]
    field_simp [hΔφ, hw_ne]
  rw [mechKinkGenCenter_def, hint_eq, intervalIntegral.integral_const_mul]; ring

/-- **Non-conservation of total mass `M(t)` along the oscillating `N = 1` mech-kink**:
for `vL < vR`, `0 < κ`, and `m_K < E_K`, the total discrete mass `M(t) = (v_R - v_L)^2 / w(t)`
oscillates in time; in particular `M(π / (2 ω_M)) ≠ M(0)`. -/
theorem mechKinkRestOsc_totalMass_not_conserved {vL vR κ E_K : ℝ}
    (hv : vL < vR) (hκ : 0 < κ) (hE : mechKinkStaticMass vL vR κ < E_K) :
    let ω_M := mechKinkDerrickFreq vL vR κ
    let w : ℝ → ℝ := fun t ↦ mechKinkRestOscWidth vL vR κ E_K t
    let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then -w t / 2 else w t / 2
    totalMass vL vR (x (Real.pi / (2 * ω_M))) ![] ≠ totalMass vL vR (x 0) ![] := by
  intro ω_M w x
  let t₁ : ℝ := Real.pi / (2 * ω_M)
  have hω_pos : 0 < ω_M := mechKinkDerrickFreq_pos hv hκ
  have hw0_pos : 0 < w 0 := mechKinkRestOscWidth_pos hv hκ hE.le 0
  have hwt_pos : 0 < w t₁ := mechKinkRestOscWidth_pos hv hκ hE.le t₁
  have hx0_diff : x 0 1 - x 0 0 = w 0 := by change w 0 / 2 - -w 0 / 2 = w 0; ring
  have hxt_diff : x t₁ 1 - x t₁ 0 = w t₁ := by change w t₁ / 2 - -w t₁ / 2 = w t₁; ring
  rw [totalMass_N1_eq vL vR (by rw [hxt_diff]; exact hwt_pos.ne'),
    totalMass_N1_eq vL vR (by rw [hx0_diff]; exact hw0_pos.ne'), hxt_diff, hx0_diff]
  have hw0_val : w 0 = E_K / (2 * κ) := by
    dsimp only [w]; rw [mechKinkRestOscWidth_def, mul_zero, Real.sin_zero, mul_zero, sub_zero]
  have harg : ω_M * t₁ = Real.pi / 2 := by dsimp only [t₁]; field_simp [hω_pos.ne']
  have hwt_val : w t₁ =
      E_K / (2 * κ) - Real.sqrt (E_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2) / (2 * κ) := by
    dsimp only [w]; rw [mechKinkRestOscWidth_def]
    change E_K / (2 * κ) -
        Real.sqrt (E_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2) / (2 * κ) * Real.sin (ω_M * t₁) = _
    rw [harg, Real.sin_pi_div_two, mul_one]
  have hm_pos : 0 < mechKinkStaticMass vL vR κ := mechKinkStaticMass_pos hv hκ
  have hamp_pos : 0 < Real.sqrt (E_K ^ 2 - mechKinkStaticMass vL vR κ ^ 2) / (2 * κ) :=
    div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by linarith)
  have hw_ne : w t₁ ≠ w 0 := by rw [hw0_val, hwt_val]; linarith
  have hΔφ_sq_ne : (vR - vL) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hv.ne')
  intro heq
  have hmul : (vR - vL) ^ 2 * w 0 = (vR - vL) ^ 2 * w t₁ := by
    have h1 := (div_eq_div_iff hwt_pos.ne' hw0_pos.ne').mp heq; linarith
  exact hw_ne (mul_left_cancel₀ hΔφ_sq_ne hmul).symm

end TotalMassNonConservation

end
end Papers.arxiv_2202_05675
