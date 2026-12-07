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

public import Papers.arxiv_2202_05675.Dynamics
public import Papers.arxiv_2202_05675.DynamicsEnergy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Conservation of the Mechanized Boost Generator `J^{01}`

This module formalizes the mechanized analog of the Lorentz boost generator `J^{01}` from
Section II.D (Eq. (24), line 352) of Filip Blaschke and Ondřej Nicolas Karpíšek,
*Mechanization of scalar field theory in 1+1 dimensions* (`arXiv:2202.05675v2`):

* `mechBoostGenerator`: `J_M^{01}(t) = -t P_M + ∫ z ℰ(φ_M) dz`.
* `mechBoostGenerator_N1_even`: exact closed-form evaluation for `N = 1` with symmetric vacua
  `vL = -v0`, `vR = v0` and an even potential `V`.
* `mechBoostGenerator_not_conserved`: explicit non-degenerate oscillating `φ⁴` mech-kink solution
  of `MechEulerLagrange` along which `J_M^{01}(t) ≠ J_M^{01}(0)`.

## Source correspondence

* `master2.tex` (`arXiv:2202.05675v2`), Section II.D (Eq. (24),
  line 352).
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open MeasureTheory Set

section BoostGenerator

/-- Mechanized analog of the Lorentz boost generator `J^{01} = -t P_M + ∫ z ℰ(φ_M) dz`. -/
def mechBoostGenerator {N : ℕ} (V : ℝ → ℝ) (vL vR : ℝ) (t : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) : ℝ :=
  -t * mechMomentum vL vR x xdot φ phidot +
    ∫ z : ℝ, z * scalarEnergyDensity V (mechField vL vR x φ z)
      (mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z)

theorem mechBoostGenerator_def {N : ℕ} (V : ℝ → ℝ) (vL vR : ℝ) (t : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechBoostGenerator V vL vR t x xdot φ phidot =
      -t * mechMomentum vL vR x xdot φ phidot +
        ∫ z : ℝ, z * scalarEnergyDensity V (mechField vL vR x φ z)
          (mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z) := rfl

/-- Exact evaluation of `mechBoostGenerator` for `N = 1` with symmetric vacuum boundary conditions
`vL = -v0`, `vR = v0` and an even continuous potential `V`. -/
theorem mechBoostGenerator_N1_even {V Vcal : ℝ → ℝ} (hV_cont : Continuous V)
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (hV_even : ∀ y : ℝ, V (-y) = V y)
    {v0 : ℝ} (hv0 : V (-v0) = 0) {x : Fin 2 → ℝ} (hx01 : x 0 < x 1)
    (xdot : Fin 2 → ℝ) (t : ℝ) :
    mechBoostGenerator V (-v0) v0 t x xdot ![] ![] =
      -t * mechMomentum (-v0) v0 x xdot ![] ![] +
        ((x 0 + x 1) / 2) * mechEnergy V Vcal (-v0) v0 x xdot ![] ![] +
        (1 / 12 : ℝ) * (x 1 - x 0) * mechMomentum (-v0) v0 x xdot ![] ![] *
          (xdot 1 - xdot 0) := by
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hx01
  have hvR : V v0 = 0 := by rw [← hV_even v0]; exact hv0
  obtain ⟨hE_int, hE_eq⟩ := integral_mechEnergyDensity (N := 1) le_rfl hV_cont hVcal hv0 hvR
    hx xdot ![] ![]
  let xbar : ℝ := (x 0 + x 1) / 2
  let k : ℝ := segSlope (-v0) v0 x ![] 0
  let kdot : ℝ := segSlopeDot (-v0) v0 x xdot ![] ![] 0
  let ΦA : ℝ := segVelTraceA (-v0) v0 x xdot ![] ![] 0
  let ΦB : ℝ := segVelTraceB (-v0) v0 x xdot ![] ![] 0
  let E_dens : ℝ → ℝ := fun z ↦
    scalarEnergyDensity V (mechField (-v0) v0 x ![] z)
      (mechFieldTimeDeriv (-v0) v0 x xdot ![] ![] z) (mechFieldDeriv (-v0) v0 x ![] z)
  let g_cen : ℝ → ℝ := fun z ↦
    (z - xbar) * ((1 / 2 : ℝ) * (kdot * (z - x 0) + ΦB) ^ 2 +
      (1 / 2 : ℝ) * k ^ 2 + V (k * (z - x 0) - v0))
  have hg_cont : Continuous g_cen :=
    ((continuous_id.sub continuous_const).mul
      (((continuous_const.mul ((by fun_prop : Continuous fun z ↦ kdot * (z - x 0) + ΦB).pow 2)).add
        continuous_const).add (hV_cont.comp (by fun_prop)))).congr fun z ↦ rfl
  have hcen_int : Integrable (fun z : ℝ ↦ (z - xbar) * E_dens z) ∧
      (∫ z : ℝ, (z - xbar) * E_dens z) = ∫ z in x 0..x 1, g_cen z := by
    let term : ℝ → ℝ := (Ioc (x 0) (x 1)).indicator g_cen
    have hterm_int : Integrable term :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hae : (fun z : ℝ ↦ (z - xbar) * E_dens z) =ᵐ[volume] term := by
      have hnull : volume ({x 0, x 1} : Set ℝ) = 0 :=
        (Set.toFinite ({x 0, x 1} : Set ℝ)).countable.measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
      have hz0 : z ≠ x 0 := fun h ↦ hz (by simp [h])
      have hz1 : z ≠ x 1 := fun h ↦ hz (by simp [h])
      rcases lt_or_gt_of_ne hz0 with hzlt | hzgt
      · have hnot : z ∉ Ioc (x 0) (x 1) := fun h ↦ absurd h.1 (not_lt_of_ge hzlt.le)
        simp only [term, indicator_of_notMem hnot, E_dens, scalarEnergyDensity_def]
        rw [mechField_eq_left_of_le_of_strictMono (N := 1) le_rfl (-v0) v0 x ![] hx hzlt.le,
          mechFieldTimeDeriv_eq_zero_of_lt hx.monotone hzlt,
          mechFieldDeriv_eq_zero_of_lt hx.monotone hzlt, hv0]
        ring
      · rcases lt_or_gt_of_ne hz1 with hz1lt | hz1gt
        · have hmem : z ∈ Ioc (x 0) (x 1) := ⟨hzgt, hz1lt.le⟩
          simp only [term, indicator_of_mem hmem, E_dens, scalarEnergyDensity_def, g_cen]
          have hseg := mechField_eq_on_segment_of_strictMono (N := 1) le_rfl (-v0) v0 x ![] hx 0
            hzgt.le hz1lt.le
          have hφ0 : jointPhi 1 (-v0) v0 ![] (0 : Fin 1).castSucc = -v0 :=
            jointPhi_zero 1 (-v0) v0 ![]
          rw [hseg, hφ0, mechFieldTimeDeriv_eq_on_Ioo hx.monotone 0 hzgt hz1lt,
            mechFieldDeriv_eq_on_Ioo hx.monotone 0 hzgt hz1lt]
          rfl
        · have hnot : z ∉ Ioc (x 0) (x 1) := fun h ↦ absurd h.2 (not_le_of_gt hz1gt)
          have hx1 : x ⟨1, Nat.lt_succ_self 1⟩ < z := hz1gt
          simp only [term, indicator_of_notMem hnot, E_dens, scalarEnergyDensity_def]
          rw [mechField_eq_right_of_le_of_strictMono (N := 1) le_rfl (-v0) v0 x ![] hx hx1.le,
            mechFieldTimeDeriv_eq_zero_of_gt hx.monotone hx1,
            mechFieldDeriv_eq_zero_of_gt hx.monotone hx1, hvR]
          ring
    refine ⟨hterm_int.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hx01.le]
  have hF_eq : (fun z : ℝ ↦ z * E_dens z) =
      (fun z ↦ xbar * E_dens z) + (fun z ↦ (z - xbar) * E_dens z) := by
    ext z; dsimp [E_dens]; ring
  have hint_full : (∫ z : ℝ, z * E_dens z) =
      xbar * mechEnergy V Vcal (-v0) v0 x xdot ![] ![] + ∫ z in x 0..x 1, g_cen z := by
    have hE_int' : Integrable E_dens volume := hE_int
    rw [← hE_eq]
    change ∫ z : ℝ, z * E_dens z = xbar * (∫ z : ℝ, E_dens z) + ∫ z in x 0..x 1, g_cen z
    have hadd := integral_add (hE_int'.const_mul xbar) hcen_int.1
    rw [hF_eq]
    exact hadd.trans (by rw [integral_const_mul, hcen_int.2])
  have hw0 : segWidth x 0 ≠ 0 := (segWidth_pos_of_strictMono hx 0).ne'
  have hw_eq : x 1 - x 0 = segWidth x 0 := (segWidth_def x 0).symm
  have hk_mul : k * (x 1 - x 0) = 2 * v0 := by
    dsimp [k]
    rw [hw_eq, div_mul_cancel₀ _ hw0]
    change jointPhi 1 (-v0) v0 ![] ⟨1, Nat.lt_succ_self 1⟩ - jointPhi 1 (-v0) v0 ![] 0 = 2 * v0
    rw [jointPhi_last (N := 1) le_rfl (-v0) v0 ![], jointPhi_zero]
    ring
  have hkdot_mul : kdot * (x 1 - x 0) = ΦA - ΦB := by
    dsimp [kdot, ΦA, ΦB]
    rw [hw_eq]
    exact segSlopeDot_mul_segWidth (-v0) v0 xdot ![] ![] hw0
  have hpot_zero : (∫ z in x 0..x 1, (z - xbar) * V (k * (z - x 0) - v0)) = 0 := by
    let h_pot : ℝ → ℝ := fun z ↦ (z - xbar) * V (k * (z - x 0) - v0)
    have hrefl := intervalIntegral.integral_comp_sub_left (a := x 0) (b := x 1) h_pot (x 0 + x 1)
    have hneg : (∫ z in x 0..x 1, h_pot (x 0 + x 1 - z)) = -∫ z in x 0..x 1, h_pot z := by
      have hfun : (fun z ↦ h_pot (x 0 + x 1 - z)) = fun z ↦ -(h_pot z) := by
        ext z
        dsimp [h_pot, xbar]
        have harg : k * (x 0 + x 1 - z - x 0) - v0 = -(k * (z - x 0) - v0) := by
          calc k * (x 0 + x 1 - z - x 0) - v0
              = k * (x 1 - x 0) - k * (z - x 0) - v0 := by ring
            _ = 2 * v0 - k * (z - x 0) - v0 := by rw [hk_mul]
            _ = -(k * (z - x 0) - v0) := by ring
        rw [harg, hV_even]
        ring
      rw [hfun, intervalIntegral.integral_neg]
    have hlin : (x 0 + x 1 - x 1) = x 0 := by ring
    have hrin : (x 0 + x 1 - x 0) = x 1 := by ring
    rw [hlin, hrin, hneg] at hrefl
    linarith
  have hquad : (∫ z in x 0..x 1,
      (z - xbar) * ((1 / 2 : ℝ) * (kdot * (z - x 0) + ΦB) ^ 2 + (1 / 2 : ℝ) * k ^ 2)) =
      (1 / 12 : ℝ) * (x 1 - x 0) * mechMomentum (-v0) v0 x xdot ![] ![] * (xdot 1 - xdot 0) := by
    let P : ℝ → ℝ := fun z ↦
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * kdot ^ 2 * (z - x 0) ^ 4 +
        (1 / 3 : ℝ) * (2 * kdot * ΦB - kdot ^ 2 * (xbar - x 0)) * (z - x 0) ^ 3 +
        (1 / 2 : ℝ) * (ΦB ^ 2 + k ^ 2 - 2 * kdot * ΦB * (xbar - x 0)) * (z - x 0) ^ 2 -
        (ΦB ^ 2 + k ^ 2) * (xbar - x 0) * (z - x 0))
    have hP : ∀ z ∈ uIcc (x 0) (x 1), HasDerivAt P
        ((z - xbar) * ((1 / 2 : ℝ) * (kdot * (z - x 0) + ΦB) ^ 2 + (1 / 2 : ℝ) * k ^ 2))
        z := fun z _ ↦ by
      have hz1 : HasDerivAt (fun τ : ℝ ↦ τ - x 0) 1 z := (hasDerivAt_id' z).sub_const _
      have h1 := (hz1.pow 4).const_mul ((1 / 4 : ℝ) * kdot ^ 2)
      have h2 := (hz1.pow 3).const_mul ((1 / 3 : ℝ) * (2 * kdot * ΦB - kdot ^ 2 * (xbar - x 0)))
      have h3 := (hz1.pow 2).const_mul
        ((1 / 2 : ℝ) * (ΦB ^ 2 + k ^ 2 - 2 * kdot * ΦB * (xbar - x 0)))
      have h4 := hz1.const_mul ((ΦB ^ 2 + k ^ 2) * (xbar - x 0))
      refine ((((h1.add h2).add h3).sub h4).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hP
      ((by fun_prop : Continuous fun z : ℝ ↦
        (z - xbar) * ((1 / 2 : ℝ) * (kdot * (z - x 0) + ΦB) ^ 2 +
          (1 / 2 : ℝ) * k ^ 2)).intervalIntegrable (x 0) (x 1))
    rw [hint]
    have hxbar_sub : xbar - x 0 = (x 1 - x 0) / 2 := by dsimp [xbar]; ring
    have hP_diff : P (x 1) - P (x 0) =
        (1 / 24 : ℝ) * (x 1 - x 0) ^ 3 * kdot * (kdot * (x 1 - x 0) + 2 * ΦB) := by
      dsimp [P]
      rw [hxbar_sub, sub_self]
      ring
    have hmom_val : mechMomentum (-v0) v0 x xdot ![] ![] =
        -(1 / 2 : ℝ) * (k * (x 1 - x 0)) * (ΦA + ΦB) := by
      rw [mechMomentum_def, Fin.sum_univ_one, mechSegMomentum_def, segAvgVel_def]
      dsimp [k, ΦA, ΦB]
      rw [hw_eq]
      field_simp [hw0]
    have hA_val : ΦA = -k * xdot 1 := by
      dsimp [ΦA, k]
      simp [jointPhiDot_def, jointPhi_def]
    have hB_val : ΦB = -k * xdot 0 := by
      dsimp [ΦB, k]
      simp [jointPhiDot_def, jointPhi_def]
    have hkdot_val : kdot * (x 1 - x 0) = -k * (xdot 1 - xdot 0) := by
      rw [hkdot_mul, hA_val, hB_val]
      ring
    rw [hP_diff, hmom_val]
    calc (1 / 24 : ℝ) * (x 1 - x 0) ^ 3 * kdot * (kdot * (x 1 - x 0) + 2 * ΦB)
        = (1 / 24 : ℝ) * (x 1 - x 0) ^ 2 * (kdot * (x 1 - x 0)) * (ΦA - ΦB + 2 * ΦB) := by
          linear_combination (1 / 24 : ℝ) * (x 1 - x 0) ^ 3 * kdot * hkdot_mul
      _ = (1 / 24 : ℝ) * (x 1 - x 0) ^ 2 * (kdot * (x 1 - x 0)) * (ΦA + ΦB) := by
          ring
      _ = (1 / 24 : ℝ) * (x 1 - x 0) ^ 2 * (-k * (xdot 1 - xdot 0)) * (ΦA + ΦB) := by
          rw [hkdot_val]
      _ = (1 / 12 : ℝ) * (x 1 - x 0) * (-(1 / 2 : ℝ) * (k * (x 1 - x 0)) * (ΦA + ΦB)) *
            (xdot 1 - xdot 0) := by
          ring
  have hg_split : (∫ z in x 0..x 1, g_cen z) =
      (∫ z in x 0..x 1,
        (z - xbar) * ((1 / 2 : ℝ) * (kdot * (z - x 0) + ΦB) ^ 2 + (1 / 2 : ℝ) * k ^ 2)) +
      ∫ z in x 0..x 1, (z - xbar) * V (k * (z - x 0) - v0) := by
    have h1 : Continuous fun z : ℝ ↦
        (z - xbar) * ((1 / 2 : ℝ) * (kdot * (z - x 0) + ΦB) ^ 2 + (1 / 2 : ℝ) * k ^ 2) := by
      fun_prop
    have h2 : Continuous fun z : ℝ ↦ (z - xbar) * V (k * (z - x 0) - v0) :=
      (continuous_id.sub continuous_const).mul (hV_cont.comp (by fun_prop))
    have hadd := intervalIntegral.integral_add
      (h1.intervalIntegrable (μ := volume) (x 0) (x 1))
      (h2.intervalIntegrable (μ := volume) (x 0) (x 1))
    refine (intervalIntegral.integral_congr fun z _ ↦ ?_).trans hadd
    dsimp [g_cen]
    ring
  rw [mechBoostGenerator_def, hint_full, hg_split, hquad, hpot_zero, add_zero]
  dsimp [xbar]
  ring

private lemma hasDerivAt_phi4_N1_w (B ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 + B * Real.cos (ω * s)) (-B * ω * Real.sin (ω * t)) t := by
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    exact (Real.hasDerivAt_cos (ω * t)).comp t hlin
  refine ((hasDerivAt_const t 2).add (hcos.const_mul B)).congr_deriv ?_
  ring

private lemma hasDerivAt_phi4_N1_wdot (B ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -B * ω * Real.sin (ω * s)) (-B * ω ^ 2 * Real.cos (ω * t)) t := by
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    exact (Real.hasDerivAt_sin (ω * t)).comp t hlin
  refine (hsin.const_mul (-B * ω)).congr_deriv ?_
  ring

private lemma hasDerivAt_phi4_N1_xbar (B ω : ℝ) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s + (B / (2 * ω)) * Real.sin (ω * s))
      ((2 + B * Real.cos (ω * t)) / 2) t := by
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    exact (Real.hasDerivAt_sin (ω * t)).comp t hlin
  refine ((hasDerivAt_id' t).add (hsin.const_mul (B / (2 * ω)))).congr_deriv ?_
  field_simp [hω]

/-- **Non-conservation of `J^{01}` under mechanized dynamics**:
there exists an exact smooth non-degenerate `N = 1` solution of `MechEulerLagrange` for the
`φ⁴` potential along which `J_M^{01}(t) ≠ J_M^{01}(0)`. -/
theorem mechBoostGenerator_not_conserved :
    ∃ (x : ℝ → Fin 2 → ℝ),
      (∀ (t : ℝ) (a : Fin 1), 0 < segWidth (x t) a) ∧
      MechEulerLagrange phi4Potential phi4Primitive (-1) 1 x (fun _ ↦ ![]) ∧
      ∃ t : ℝ,
        mechBoostGenerator phi4Potential (-1) 1 t (x t)
          (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] ≠
        mechBoostGenerator phi4Potential (-1) 1 0 (x 0)
          (fun j ↦ deriv (fun τ ↦ x τ j) 0) ![] ![] := by
  let ω : ℝ := Real.sqrt (23 / 5)
  let B : ℝ := Real.sqrt (32 / 23)
  have hω2 : ω ^ 2 = 23 / 5 := Real.sq_sqrt (by norm_num)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by norm_num)
  have hB2 : B ^ 2 = 32 / 23 := Real.sq_sqrt (by norm_num)
  have hB_lt : B < 2 := by
    have hsq : B ^ 2 < 2 ^ 2 := by rw [hB2]; norm_num
    nlinarith [Real.sqrt_nonneg (32 / 23)]
  let w : ℝ → ℝ := fun t ↦ 2 + B * Real.cos (ω * t)
  let wdot : ℝ → ℝ := fun t ↦ -B * ω * Real.sin (ω * t)
  let xbar : ℝ → ℝ := fun t ↦ t + (B / (2 * ω)) * Real.sin (ω * t)
  let x : ℝ → Fin 2 → ℝ := fun t i ↦
    if i = 0 then xbar t - w t / 2 else xbar t + w t / 2
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦ by
    have hcos : -1 ≤ Real.cos (ω * t) := Real.neg_one_le_cos (ω * t)
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have hmul : -B ≤ B * Real.cos (ω * t) := by nlinarith
    dsimp [w]
    linarith
  have hx_pos : ∀ (t : ℝ) (a : Fin 1), 0 < segWidth (x t) a := fun t a ↦ by
    fin_cases a
    rw [segWidth_def]
    change 0 < x t 1 - x t 0
    have hdiff : x t 1 - x t 0 = w t := by simp [x]
    rw [hdiff]
    exact hw_pos t
  have hx_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ x τ 0) (w t / 2 - wdot t / 2) t ∧
      HasDerivAt (fun τ ↦ x τ 1) (w t / 2 + wdot t / 2) t := fun t ↦ by
    have hx0 : (fun τ ↦ x τ 0) = fun τ ↦ xbar τ - w τ / 2 := by ext τ; simp [x]
    have hx1 : (fun τ ↦ x τ 1) = fun τ ↦ xbar τ + w τ / 2 := by ext τ; simp [x]
    rw [hx0, hx1]
    exact ⟨(hasDerivAt_phi4_N1_xbar B ω hω_pos.ne' t).sub
        ((hasDerivAt_phi4_N1_w B ω t).div_const 2),
      (hasDerivAt_phi4_N1_xbar B ω hω_pos.ne' t).add
        ((hasDerivAt_phi4_N1_w B ω t).div_const 2)⟩
  have hxdot : ∀ t : ℝ,
      deriv (fun τ ↦ x τ 0) t = w t / 2 - wdot t / 2 ∧
      deriv (fun τ ↦ x τ 1) t = w t / 2 + wdot t / 2 := fun t ↦
    ⟨(hx_deriv t).1.deriv, (hx_deriv t).2.deriv⟩
  have hκ : potentialSlopeAvg phi4Potential phi4Primitive (-1) 1 = (4 / 15 : ℝ) := by
    rw [potentialSlopeAvg_of_ne phi4Potential phi4Primitive (by norm_num)]
    have h1 : phi4Primitive 1 = 4 / 15 := by
      rw [phi4Primitive_def]
      norm_num
    have h2 : phi4Primitive (-1) = -4 / 15 := by
      rw [phi4Primitive_def]
      norm_num
    rw [h1, h2]
    norm_num
  have hmom_val : ∀ (s : ℝ) (i : Fin 2),
      mechJointMomentumX phi4Potential phi4Primitive (-1) 1 (x s)
        (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![] i =
      if i = 0 then 1 - wdot s / (3 * w s) else 1 + wdot s / (3 * w s) := fun s i ↦ by
    rw [mechJointMomentumX_eq_sum, Fin.sum_univ_one]
    have hsw : segWidth (x s) 0 = w s := by
      rw [segWidth_def]
      change x s 1 - x s 0 = w s
      simp [x]
    have hsw0 : w s ≠ 0 := (hw_pos s).ne'
    have hslope : segSlope (-1) 1 (x s) ![] 0 = 2 / w s := by
      rw [segSlope_def, segJump_def, hsw]
      change (jointPhi 1 (-1) 1 ![] ⟨1, Nat.lt_succ_self 1⟩ -
        jointPhi 1 (-1) 1 ![] 0) / w s = 2 / w s
      rw [jointPhi_last (N := 1) le_rfl (-1) 1 ![], jointPhi_zero]
      ring
    have hA : segVelTraceA (-1) 1 (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![] 0 =
        -(2 / w s) * (w s / 2 + wdot s / 2) := by
      rw [segVelTraceA_def, hslope, jointPhiDot_def, jointPhi_def]
      simp [(hxdot s).2]
    have hB : segVelTraceB (-1) 1 (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![] 0 =
        -(2 / w s) * (w s / 2 - wdot s / 2) := by
      rw [segVelTraceB_def, hslope, jointPhiDot_def, jointPhi_def]
      simp [(hxdot s).1]
    rw [hsw, hslope, hA, hB]
    fin_cases i <;> simp <;> field_simp [hsw0] <;> ring
  have hforce_val : ∀ (s : ℝ) (i : Fin 2),
      mechJointForceX phi4Potential phi4Primitive (-1) 1 (x s)
        (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![] i =
      (if i = 0 then -1 else 1) * (4 / w s ^ 2 - 46 / (15 * w s)) := fun s i ↦ by
    rw [mechJointForceX_eq_derivW phi4Potential phi4Primitive (-1) 1
      (fun a ↦ (hx_pos s a).ne'), Fin.sum_univ_one]
    have hsw : segWidth (x s) 0 = w s := by
      rw [segWidth_def]
      change x s 1 - x s 0 = w s
      simp [x]
    have hsw0 : w s ≠ 0 := (hw_pos s).ne'
    have hj0 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).castSucc = -1 := jointPhi_zero 1 (-1) 1 ![]
    have hj1 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).succ = 1 :=
      jointPhi_last (N := 1) le_rfl (-1) 1 ![]
    have hpd0 : jointPhiDot 1 ![] (0 : Fin 1).castSucc = 0 := by
      rw [jointPhiDot_def, jointPhi_def]; simp
    have hpd1 : jointPhiDot 1 ![] (0 : Fin 1).succ = 0 := by
      rw [jointPhiDot_def, jointPhi_def]; simp
    rw [hsw, hj0, hj1, hpd0, hpd1]
    change ((if (0 : Fin 1).succ = i then 1 else 0) - if (0 : Fin 1).castSucc = i then 1 else 0) *
        segLagDerivW phi4Potential phi4Primitive (deriv (fun τ ↦ x τ 1) s)
          (deriv (fun τ ↦ x τ 0) s) 0 0 (-1) 1 (w s) =
      (if i = 0 then -1 else 1) * (4 / w s ^ 2 - 46 / (15 * w s))
    rw [(hxdot s).1, (hxdot s).2]
    have hwdot2 : wdot s ^ 2 = -12 + (92 / 5 : ℝ) * w s - (23 / 5 : ℝ) * w s ^ 2 := by
      dsimp [wdot, w]
      have htrig := Real.sin_sq_add_cos_sq (ω * s)
      have hBω : B ^ 2 * ω ^ 2 = 32 / 5 := by rw [hB2, hω2]; norm_num
      calc (-B * ω * Real.sin (ω * s)) ^ 2
          = B ^ 2 * ω ^ 2 * (1 - Real.cos (ω * s) ^ 2) := by
            linear_combination B ^ 2 * ω ^ 2 * htrig
        _ = (32 / 5 : ℝ) * (1 - Real.cos (ω * s) ^ 2) := by rw [hBω]
        _ = -12 + (92 / 5 : ℝ) * (2 + B * Real.cos (ω * s)) -
              (23 / 5 : ℝ) * (2 + B * Real.cos (ω * s)) ^ 2 := by
            linear_combination (23 / 5 : ℝ) * Real.cos (ω * s) ^ 2 * hB2
    have halg : segLagDerivW phi4Potential phi4Primitive (w s / 2 + wdot s / 2)
        (w s / 2 - wdot s / 2) 0 0 (-1) 1 (w s) = 4 / w s ^ 2 - 46 / (15 * w s) := by
      rw [segLagDerivW_def, hκ]
      field_simp [hsw0]
      ring_nf
      rw [hwdot2]
      ring
    rw [halg]
    fin_cases i <;> simp
  have heom : MechEulerLagrange phi4Potential phi4Primitive (-1) 1 x (fun _ ↦ ![]) := by
    refine ⟨fun t i ↦ ?_, fun t b ↦ Fin.elim0 b⟩
    have hfun_m : (fun s ↦ mechJointMomentumX phi4Potential phi4Primitive (-1) 1 (x s)
          (fun j ↦ deriv (fun τ ↦ x τ j) s) ![] ![] i) =
        fun s ↦ if i = 0 then 1 - wdot s / (3 * w s) else 1 + wdot s / (3 * w s) := by
      ext s
      exact hmom_val s i
    have hpd_eq : ∀ s : ℝ, (fun b : Fin (1 - 1) ↦
        deriv (fun _ : ℝ ↦ (![] : Fin (1 - 1) → ℝ) b) s) = ![] :=
      fun _ ↦ funext fun b ↦ Fin.elim0 b
    simp_rw [hpd_eq]
    rw [hfun_m, hforce_val t i]
    have hw_ne : 3 * w t ≠ 0 := mul_ne_zero three_ne_zero (hw_pos t).ne'
    have hdiv : HasDerivAt (fun s ↦ wdot s / (3 * w s)) (4 / w t ^ 2 - 46 / (15 * w t)) t := by
      have hd := (hasDerivAt_phi4_N1_wdot B ω t).div ((hasDerivAt_phi4_N1_w B ω t).const_mul 3)
        hw_ne
      refine hd.congr_deriv ?_
      have hrel : -B * ω ^ 2 * Real.cos (ω * t) * (3 * w t) -
            wdot t * (3 * wdot t) = 12 * 3 - (138 / 5 : ℝ) * w t := by
        have hcos : B * Real.cos (ω * t) = w t - 2 := by dsimp [w]; ring
        have hwdot2 : wdot t ^ 2 = -12 + (92 / 5 : ℝ) * w t - (23 / 5 : ℝ) * w t ^ 2 := by
          dsimp [wdot, w]
          have htrig := Real.sin_sq_add_cos_sq (ω * t)
          have hBω : B ^ 2 * ω ^ 2 = 32 / 5 := by rw [hB2, hω2]; norm_num
          calc (-B * ω * Real.sin (ω * t)) ^ 2
              = B ^ 2 * ω ^ 2 * (1 - Real.cos (ω * t) ^ 2) := by
                linear_combination B ^ 2 * ω ^ 2 * htrig
            _ = (32 / 5 : ℝ) * (1 - Real.cos (ω * t) ^ 2) := by rw [hBω]
            _ = -12 + (92 / 5 : ℝ) * (2 + B * Real.cos (ω * t)) -
                  (23 / 5 : ℝ) * (2 + B * Real.cos (ω * t)) ^ 2 := by
                linear_combination (23 / 5 : ℝ) * Real.cos (ω * t) ^ 2 * hB2
        calc (-B * ω ^ 2 * Real.cos (ω * t)) * (3 * w t) - wdot t * (3 * wdot t)
            = -3 * (ω ^ 2 * (B * Real.cos (ω * t))) * w t - 3 * wdot t ^ 2 := by ring
          _ = -3 * ((23 / 5) * (w t - 2)) * w t -
                3 * (-12 + (92 / 5 : ℝ) * w t - (23 / 5 : ℝ) * w t ^ 2) := by
              rw [hω2, hcos, hwdot2]
          _ = 12 * 3 - (138 / 5 : ℝ) * w t := by ring
      have hw0 : w t ≠ 0 := (hw_pos t).ne'
      calc (-B * ω ^ 2 * Real.cos (ω * t) * (3 * w t) - wdot t * (3 * wdot t)) / (3 * w t) ^ 2
          = (12 * 3 - (138 / 5 : ℝ) * w t) / (3 * w t) ^ 2 := by rw [hrel]
        _ = 4 / w t ^ 2 - 46 / (15 * w t) := by field_simp [hw0]; ring
    fin_cases i
    · have h0 : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) = 0 := rfl
      simp only [h0, ↓reduceIte, neg_one_mul]
      exact hdiv.const_sub 1
    · have h1 : (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) ≠ 0 := by decide
      simp only [h1, ↓reduceIte, one_mul]
      exact hdiv.const_add 1
  refine ⟨x, hx_pos, heom, Real.pi / ω, ?_⟩
  have hphi4_even : ∀ y : ℝ, phi4Potential (-y) = phi4Potential y := fun y ↦ by
    rw [phi4Potential_def, phi4Potential_def]
    ring
  have hphi4_vac : phi4Potential (-1) = 0 := by
    rw [phi4Potential_def]
    norm_num
  have hphi4_cont : Continuous phi4Potential :=
    Continuous.congr (by fun_prop : Continuous fun y : ℝ ↦ (1 / 2 : ℝ) * (1 - y ^ 2) ^ 2)
      fun y ↦ (phi4Potential_def y).symm
  have hJ_at : ∀ t : ℝ,
      mechBoostGenerator phi4Potential (-1) 1 t (x t)
        (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] =
      -t * 2 + xbar t * (46 / 15) + (1 / 6 : ℝ) * w t * wdot t := fun t ↦ by
    have hx01 : x t 0 < x t 1 := by
      have h := hx_pos t 0
      rw [segWidth_def] at h
      exact sub_pos.mp h
    have hJ := mechBoostGenerator_N1_even hphi4_cont hasDerivAt_phi4Primitive hphi4_even hphi4_vac
      hx01 (fun j ↦ deriv (fun τ ↦ x τ j) t) t
    have hP : mechMomentum (-1) 1 (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = 2 := by
      have hm := sum_mechJointMomentumX_eq_mechMomentum phi4Potential phi4Primitive (-1) 1
        (fun a ↦ (hx_pos t a).ne') (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![]
      rw [← hm, Fin.sum_univ_two, hmom_val t 0, hmom_val t 1]
      simp
      ring
    have hE : mechEnergy phi4Potential phi4Primitive (-1) 1 (x t)
        (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = 46 / 15 := by
      rw [mechEnergy_def, mechKineticEnergy_eq_traceForm, mechGradientEnergy_def,
        mechPotentialEnergy_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      have hsw : segWidth (x t) 0 = w t := by
        rw [segWidth_def]; change x t 1 - x t 0 = w t; simp [x]
      have hsw0 : w t ≠ 0 := (hw_pos t).ne'
      have hslope : segSlope (-1) 1 (x t) ![] 0 = 2 / w t := by
        rw [segSlope_def, segJump_def, hsw]
        change (jointPhi 1 (-1) 1 ![] ⟨1, Nat.lt_succ_self 1⟩ -
          jointPhi 1 (-1) 1 ![] 0) / w t = 2 / w t
        rw [jointPhi_last (N := 1) le_rfl (-1) 1 ![], jointPhi_zero]
        ring
      have hA : segVelTraceA (-1) 1 (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] 0 =
          -(2 / w t) * (w t / 2 + wdot t / 2) := by
        rw [segVelTraceA_def, hslope, jointPhiDot_def, jointPhi_def]
        simp [(hxdot t).2]
      have hB : segVelTraceB (-1) 1 (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] 0 =
          -(2 / w t) * (w t / 2 - wdot t / 2) := by
        rw [segVelTraceB_def, hslope, jointPhiDot_def, jointPhi_def]
        simp [(hxdot t).1]
      have hj0 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).castSucc = -1 := jointPhi_zero 1 (-1) 1 ![]
      have hj1 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).succ = 1 :=
        jointPhi_last (N := 1) le_rfl (-1) 1 ![]
      rw [hsw, hslope, hA, hB, hj0, hj1, hκ]
      have hwdot2 : wdot t ^ 2 = -12 + (92 / 5 : ℝ) * w t - (23 / 5 : ℝ) * w t ^ 2 := by
        dsimp [wdot, w]
        have htrig := Real.sin_sq_add_cos_sq (ω * t)
        have hBω : B ^ 2 * ω ^ 2 = 32 / 5 := by rw [hB2, hω2]; norm_num
        calc (-B * ω * Real.sin (ω * t)) ^ 2
            = B ^ 2 * ω ^ 2 * (1 - Real.cos (ω * t) ^ 2) := by
              linear_combination B ^ 2 * ω ^ 2 * htrig
          _ = (32 / 5 : ℝ) * (1 - Real.cos (ω * t) ^ 2) := by rw [hBω]
          _ = -12 + (92 / 5 : ℝ) * (2 + B * Real.cos (ω * t)) -
                (23 / 5 : ℝ) * (2 + B * Real.cos (ω * t)) ^ 2 := by
              linear_combination (23 / 5 : ℝ) * Real.cos (ω * t) ^ 2 * hB2
      field_simp [hsw0]
      ring_nf
      rw [hwdot2]
      ring
    have hx_mid : (x t 0 + x t 1) / 2 = xbar t := by simp [x]
    have hx_w : x t 1 - x t 0 = w t := by simp [x]
    have hxd_diff : deriv (fun τ ↦ x τ 1) t - deriv (fun τ ↦ x τ 0) t = wdot t := by
      rw [(hxdot t).1, (hxdot t).2]
      ring
    rw [hJ, hP, hE, hx_mid, hx_w, hxd_diff]
    ring
  rw [hJ_at (Real.pi / ω), hJ_at 0]
  have hxbar0 : xbar 0 = 0 := by simp [xbar]
  have hwdot0 : wdot 0 = 0 := by simp [wdot]
  have hxbar_pi : xbar (Real.pi / ω) = Real.pi / ω := by
    dsimp [xbar]
    rw [mul_div_cancel₀ _ hω_pos.ne', Real.sin_pi, mul_zero, add_zero]
  have hwdot_pi : wdot (Real.pi / ω) = 0 := by
    dsimp [wdot]
    rw [mul_div_cancel₀ _ hω_pos.ne', Real.sin_pi, mul_zero]
  rw [hxbar0, hwdot0, hxbar_pi, hwdot_pi]
  have hpi : 0 < Real.pi / ω := div_pos Real.pi_pos hω_pos
  linarith

end BoostGenerator

end
end Papers.arxiv_2202_05675
