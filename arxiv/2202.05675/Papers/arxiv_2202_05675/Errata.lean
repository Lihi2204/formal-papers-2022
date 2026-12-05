module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v1),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05675.Dynamics
public import Papers.arxiv_2202_05675.DynamicsEOM
public import Papers.arxiv_2202_05675.FieldTheory
public import Papers.arxiv_2202_05675.MechKinkMulti
public import Papers.arxiv_2202_05675.MechKinkOne
public import Papers.arxiv_2202_05675.MechKinkOneExact
public import Papers.arxiv_2202_05675.MechKinkTwoExact
public import Papers.arxiv_2202_05675.MechLagrangian
public import Papers.arxiv_2202_05675.ModuliMetric
public import Papers.arxiv_2202_05675.ModuliMetricDet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Machine-Checked Discrepancy Witnesses and Counterexamples for Source Discrepancies

Formalization in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
explicit, self-contained counterexamples and discrepancy theorems on canonical carriers for
discrepancies 1–5 of the six items identified in Filip Blaschke and Ondřej Nicolas Karpíšek,
*"Mechanization of scalar field theory in 1+1 dimensions"* (`arXiv:2202.05675v1`) (with item 6
witnessed by `mechJointForcePhi_N3_kink_antikink` and `mechVacuumDoublePlateau_phi_zero` in
`MechOscillonAsymptotics.lean`):

1. **Coordinate `x_i` momentum-flux velocity homogeneity and EOM discrepancy**: defines
   `paperSegEomXFlux` for the printed quadratic-velocity term
   `(1 / 6) (Δx_a)^2 k̇_{a+1}^2 - (1 / 2) Δφ_a Φ_{a+1,a}`, proves that `segEomXFlux` is
   homogeneous of degree `1` in `(ẋ, φ̇)` whereas `paperSegEomXFlux` is not, and exhibits a smooth
   non-degenerate `N = 1` `φ⁴` trajectory solving `MechEulerLagrange` on which `segEomXFlux`
   satisfies the coordinate `x_i` balance while `paperSegEomXFlux` fails it.
2. **Moduli-space metric determinant degree and interior-flat positivity**: proves that
   `det(moduliMetricMatrix)` is homogeneous of degree `2N + 2` in field jumps (`6` for `N = 2`),
   compares `N = 1` (`det = 1 / 3`) against a concrete non-degenerate `N = 2` configuration
   (`vL = -1, vR = 1, x = ![0, 1, 2], φ = ![1 / 2]`, `det = 1 / 256 ≠ 9 / 4096`), and exhibits a
   concrete `N = 3` configuration (`x = ![0, 1, 2, 3], φ = ![0, 0]`) whose middle segment is flat
   (`Δφ_1 = 0`) while `det(moduliMetricMatrix) = 1 / 1728 > 0`.
3. **Total mass lower summation index `a = 0` vs `a = 1` and Galilean boost**: proves on the
   static `N = 1` `φ⁴` mech-kink `x = ![0, R_K]` that restricting `∑ segMass` to `1 ≤ a.1` yields
   `0 ≠ m_K` and violates `mechLagrangian_galileanBoost` for every `V ≠ 0`, whereas `totalMass`
   equals `m_K = √(32 / 15) > 0` and satisfies `mechLagrangian_galileanBoost`.
4. **Linearized `N = 1` width ODE factor `2 κ` vs `κ` and Derrick frequency `ω_M^2`**: proves that
   along every physical general `N = 1` `φ⁴` mech-kink solution (`mechKinkGenWidth`) — including
   the static kink `w(t) = R_K` — the repaired `2 κ` right-hand side equals `w''(t)` for all `t`
   while the printed `κ` right-hand side never equals `w''(t)`, and proves
   `mechKinkDerrickFreq_sq_phi4_bounds` (`m_K / q_M = 8 / 5 ≠ 22 / 5` while `3 < ω_D^2 < 3.2`).
5. **`N = 2` static interior slope-product factor `2`**: proves on the exact closed-form `φ⁴`
   `N = 2` static radical kinks (`phi4N2PhiPlus`, `phi4N2PhiMinus`) that `k_0 ≠ k_1`,
   `MechStaticEOM` holds, `k_0 * k_1 = 2 * V(φ_1)`, `k_0 * k_1 ≠ V(φ_1)`, and
   `k_0 - k_1 + V(φ_1) * (1 / k_0 - 1 / k_1) ≠ 0`.

## Main declarations

- `paperSegEomXFlux`, `segEomXFlux_linear_in_vel`, `paperSegEomXFlux_not_homogeneous_in_vel`,
  `erratum1_eomNx_flux_discrepancy`
- `erratum2_moduliMetric_det_homogeneity`, `erratum2a_moduliMetric_det_N1_vs_N2`,
  `erratum2b_moduliMetric_det_pos_of_interior_flat_N3`
- `erratum3_totalMass_index_and_galileanBoost`
- `erratum4a_mechKinkGenSol_ode_discrepancy_phi4`, `erratum4a_mechKinkStatic_ode_discrepancy_phi4`,
  `mechKinkDerrickFreq_sq_phi4_bounds`
- `erratum5_phi4N2Plus_static_slope_factor_two`, `erratum5_phi4N2Minus_static_slope_factor_two`

## Source correspondence

- `master2.tex` (`arXiv:2202.05675v1`):
  - Section II.D, Eq. (23) (lines 339–341) and Eq. (31) (, lines 384–385);
  - Section II.E, Eq. (40) (lines 427–429) and line 430;
  - Section III.A, line 523 and Eq. (55) (lines 526–528);
  - Section III.B, Eq. (59) (line 576), prose at line 579, Eqs. (60)–(62) (lines 582–588), and
    Eq. (65) (line 618).

## Formalization Notes

This module provides machine-checked counterexamples and repaired-statement comparisons for items
1–5 of the six discrepancies in `arXiv:2202.05675v1` documented in
`README.md#formalization-notes` (with item 6 formalized in `MechOscillonAsymptotics.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open MeasureTheory Set Topology

/-! ### 1. Discrepancy 1: Coordinate `x_i` Momentum-Flux Homogeneity and EOM Failure -/

section Erratum1MomentumFlux

/-- Printed coordinate `x_i` flux expression
`(1 / 6) (Δx_a)^2 k̇_{a+1}^2 - (1 / 2) Δφ_a Φ_{a+1,a}` with quadratic slope-velocity term. -/
def paperSegEomXFlux {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  (1 / 6 : ℝ) * (segWidth x a) ^ 2 * (segSlopeDot vL vR x xdot φ phidot a) ^ 2 -
    (1 / 2 : ℝ) * segJump vL vR φ a * segVelTraceA vL vR x xdot φ phidot a

theorem paperSegEomXFlux_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    paperSegEomXFlux vL vR x xdot φ phidot a =
      (1 / 6 : ℝ) * (segWidth x a) ^ 2 * (segSlopeDot vL vR x xdot φ phidot a) ^ 2 -
        (1 / 2 : ℝ) * segJump vL vR φ a * segVelTraceA vL vR x xdot φ phidot a := rfl

@[simp]
theorem paperSegEomXFlux_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    paperSegEomXFlux vL vR x xdot φ phidot a =
      (1 / 6 : ℝ) * (segWidth x a) ^ 2 * (segSlopeDot vL vR x xdot φ phidot a) ^ 2 -
        (1 / 2 : ℝ) * segJump vL vR φ a * segVelTraceA vL vR x xdot φ phidot a := rfl

private lemma jointPhiDot_mul_const (N : ℕ) (c : ℝ) (phidot : Fin (N - 1) → ℝ)
    (i : Fin (N + 1)) :
    jointPhiDot N (fun b ↦ c * phidot b) i = c * jointPhiDot N phidot i := by
  rw [jointPhiDot_def, jointPhiDot_def, jointPhi_def, jointPhi_def]; split_ifs <;> ring

/-- The repaired momentum flux `segEomXFlux` is homogeneous of degree `1` in joint velocities
`(xdot, phidot)`, matching linearity of canonical momentum `∂L_M / ∂ẋ_i` in velocities. -/
theorem segEomXFlux_linear_in_vel {N : ℕ} (vL vR c : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomXFlux vL vR x (fun i ↦ c * xdot i) φ (fun b ↦ c * phidot b) a =
      c * segEomXFlux vL vR x xdot φ phidot a := by
  have hj : segJumpDot N (fun b ↦ c * phidot b) a = c * segJumpDot N phidot a := by
    rw [segJumpDot_def, segJumpDot_def, jointPhiDot_mul_const, jointPhiDot_mul_const]; ring
  have hw : segWidthDot (fun i ↦ c * xdot i) a = c * segWidthDot xdot a := by
    rw [segWidthDot_def, segWidthDot_def]; ring
  have hk : segSlopeDot vL vR x (fun i ↦ c * xdot i) φ (fun b ↦ c * phidot b) a =
      c * segSlopeDot vL vR x xdot φ phidot a := by
    rw [segSlopeDot_def, segSlopeDot_def, hj, hw]; ring
  have hA : segVelTraceA vL vR x (fun i ↦ c * xdot i) φ (fun b ↦ c * phidot b) a =
      c * segVelTraceA vL vR x xdot φ phidot a := by
    rw [segVelTraceA_def, segVelTraceA_def, jointPhiDot_mul_const]; ring
  rw [segEomXFlux_def, segEomXFlux_def, hk, hA]; ring

/-- The printed flux `paperSegEomXFlux` is not homogeneous of degree `1` in joint velocities,
witnessed on `N = 1`, `vL = -1`, `vR = 1`, `x = ![0, 1]`, `xdot = ![0, 1]`. -/
theorem paperSegEomXFlux_not_homogeneous_in_vel :
    paperSegEomXFlux (-1) 1 ![0, 1] (fun i ↦ 2 * (![0, 1] : Fin 2 → ℝ) i) ![] ![] 0 ≠
      2 * paperSegEomXFlux (-1) 1 ![0, 1] ![0, 1] ![] ![] 0 := by
  have hj0 : jointPhiDot 1 ![] (0 : Fin 1).castSucc = 0 := jointPhiDot_zero 1 ![]
  have hj1 : jointPhiDot 1 ![] (0 : Fin 1).succ = 0 := jointPhiDot_last (N := 1) le_rfl ![]
  have hφ0 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).castSucc = -1 := jointPhi_zero 1 (-1) 1 ![]
  have hφ1 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).succ = 1 := jointPhi_last (N := 1) le_rfl (-1) 1 ![]
  have hjump : segJump (-1) 1 ![] (0 : Fin 1) = 2 := by rw [segJump_def, hφ1, hφ0]; norm_num
  have hw : segWidth (![0, 1] : Fin 2 → ℝ) 0 = 1 := by rw [segWidth_def]; norm_num
  have hslope : segSlope (-1) 1 (![0, 1] : Fin 2 → ℝ) ![] 0 = 2 := by
    rw [segSlope_def, hjump, hw]; norm_num
  simp only [paperSegEomXFlux_def, segSlopeDot_def, segJumpDot_def, segWidthDot_def,
    segVelTraceA_def, hj0, hj1, hjump, hw, hslope]
  norm_num

private lemma symm_N1_flux_and_paperFlux {w : ℝ → ℝ} {s wdot_s : ℝ} (hw_ne : w s ≠ 0)
    (hxd0 : deriv (fun τ ↦ -w τ / 2) s = -wdot_s / 2)
    (hxd1 : deriv (fun τ ↦ w τ / 2) s = wdot_s / 2) :
    let x : ℝ → Fin 2 → ℝ := fun τ i ↦ if i = 0 then -w τ / 2 else w τ / 2
    let xdot : Fin 2 → ℝ := fun j ↦ deriv (fun τ ↦ x τ j) s
    segEomXFlux (-1) 1 (x s) xdot ![] ![] 0 = -(1 / 3 : ℝ) * (wdot_s / w s) ∧
      paperSegEomXFlux (-1) 1 (x s) xdot ![] ![] 0 =
        (2 / 3 : ℝ) * (wdot_s / w s) ^ 2 + wdot_s / w s ∧
      mechSegMomentum (-1) 1 (x s) xdot ![] ![] 0 = 0 := by
  intro x xdot
  have hxc : xdot (0 : Fin 1).castSucc = -wdot_s / 2 := hxd0
  have hxs : xdot (0 : Fin 1).succ = wdot_s / 2 := hxd1
  have hw_seg : segWidth (x s) 0 = w s := by
    rw [segWidth_def]; change w s / 2 - -w s / 2 = w s; ring
  have hφ0 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).castSucc = -1 := jointPhi_zero 1 (-1) 1 ![]
  have hφ1 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).succ = 1 := jointPhi_last (N := 1) le_rfl (-1) 1 ![]
  have hj_seg : segJump (-1) 1 ![] (0 : Fin 1) = 2 := by rw [segJump_def, hφ1, hφ0]; norm_num
  have hk_seg : segSlope (-1) 1 (x s) ![] 0 = 2 / w s := by rw [segSlope_def, hj_seg, hw_seg]
  have hjdot0 : jointPhiDot 1 ![] (0 : Fin 1).castSucc = 0 := jointPhiDot_zero 1 ![]
  have hjdot1 : jointPhiDot 1 ![] (0 : Fin 1).succ = 0 := jointPhiDot_last (N := 1) le_rfl ![]
  have hVA : segVelTraceA (-1) 1 (x s) xdot ![] ![] 0 = -(wdot_s / w s) := by
    rw [segVelTraceA_def, hjdot1, hk_seg, hxs]; field_simp [hw_ne]; ring
  have hVB : segVelTraceB (-1) 1 (x s) xdot ![] ![] 0 = wdot_s / w s := by
    rw [segVelTraceB_def, hjdot0, hk_seg, hxc]; field_simp [hw_ne]; ring
  have hkdot : segSlopeDot (-1) 1 (x s) xdot ![] ![] 0 = -2 * wdot_s / w s ^ 2 := by
    rw [segSlopeDot_def, segJumpDot_def, segWidthDot_def, hjdot1, hjdot0, hk_seg, hw_seg, hxs, hxc]
    field_simp [hw_ne]; ring
  refine ⟨by rw [segEomXFlux_def, hw_seg, hk_seg, hkdot, hj_seg, hVA]; field_simp [hw_ne]; ring,
    by rw [paperSegEomXFlux_def, hw_seg, hkdot, hj_seg, hVA]; field_simp [hw_ne]; ring,
    by rw [mechSegMomentum_def, segAvgVel_def, hVA, hVB]; ring⟩

/-- **Coordinate `x_i` momentum-flux discrepancy on a smooth `N = 1` `φ⁴` solution**:
along the smooth rest-frame Derrick vibrational trajectory `x(t)` at energy `E_K = 2 > m_K` in
`φ⁴` theory (`vL = -1`, `vR = 1`), `MechEulerLagrange` holds, every segment width is strictly
positive, and at `t₁ = π / (2 ω_M)` the repaired flux `segEomXFlux` satisfies the coordinate `x_i`
balance while the printed quadratic-velocity flux `paperSegEomXFlux` violates it (`≠`). -/
theorem erratum1_eomNx_flux_discrepancy :
    let κ : ℝ := potentialSlopeAvg phi4Potential phi4Primitive (-1) 1
    let ω_M : ℝ := mechKinkDerrickFreq (-1) 1 κ
    let w : ℝ → ℝ := fun s ↦ mechKinkRestOscWidth (-1) 1 κ 2 s
    let x : ℝ → Fin 2 → ℝ := fun s i ↦ if i = 0 then -w s / 2 else w s / 2
    let xdot : ℝ → Fin 2 → ℝ := fun s j ↦ deriv (fun τ ↦ x τ j) s
    let t₁ : ℝ := Real.pi / (2 * ω_M)
    (∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ x s i)) ∧
      (∀ s : ℝ, 0 < segWidth (x s) 0) ∧
      MechEulerLagrange phi4Potential phi4Primitive (-1) 1 x (fun _ ↦ ![]) ∧
      deriv (fun s ↦ segEomXFlux (-1) 1 (x s) (xdot s) ![] ![] 0) t₁ +
          segEomXSource phi4Potential phi4Primitive (-1) 1 (x t₁) (xdot t₁) ![] ![] 0 =
        -deriv (fun s ↦ mechSegMomentum (-1) 1 (x s) (xdot s) ![] ![] 0) t₁ ∧
      deriv (fun s ↦ paperSegEomXFlux (-1) 1 (x s) (xdot s) ![] ![] 0) t₁ +
          segEomXSource phi4Potential phi4Primitive (-1) 1 (x t₁) (xdot t₁) ![] ![] 0 ≠
        -deriv (fun s ↦ mechSegMomentum (-1) 1 (x s) (xdot s) ![] ![] 0) t₁ := by
  intro κ ω_M w x xdot t₁
  have hκ_val : κ = 4 / 15 := kappa_phi4_eq
  have hκ_pos : 0 < κ := by rw [hκ_val]; norm_num
  have hv : (-1 : ℝ) < 1 := by norm_num
  have hm_val : mechKinkStaticMass (-1) 1 κ = Real.sqrt (32 / 15) := by
    rw [hκ_val]; exact mechKinkStaticMass_phi4
  have hm_lt : mechKinkStaticMass (-1) 1 κ < 2 := by
    rw [hm_val, show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hw_pos : ∀ s : ℝ, 0 < w s := fun s ↦ mechKinkRestOscWidth_pos hv hκ_pos hm_lt.le s
  have hseg_pos : ∀ s : ℝ, 0 < segWidth (x s) 0 := fun s ↦ by
    rw [segWidth_def]; change 0 < w s / 2 - -w s / 2; linarith [hw_pos s]
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w := by
    rw [show w = fun s ↦ 2 / (2 * κ) -
      Real.sqrt (2 ^ 2 - mechKinkStaticMass (-1) 1 κ ^ 2) / (2 * κ) * Real.sin (ω_M * s) from
      funext fun s ↦ mechKinkRestOscWidth_def (-1) 1 κ 2 s]
    fun_prop
  have hx_smooth : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ x s i) := fun i ↦ by
    fin_cases i
    · change ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ -w s / 2); fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ w s / 2); fun_prop
  have heom : MechEulerLagrange phi4Potential phi4Primitive (-1) 1 x (fun _ ↦ ![]) :=
    mechKinkRestOsc_is_eom phi4Potential phi4Primitive hv hκ_pos hm_lt.le
  let A : ℝ := Real.sqrt (2 ^ 2 - mechKinkStaticMass (-1) 1 κ ^ 2)
  let c : ℝ := 1 / (2 * κ)
  let wdot : ℝ → ℝ := fun s ↦ -c * A * ω_M * Real.cos (ω_M * s)
  have hw_d : ∀ s : ℝ, HasDerivAt w (wdot s) s := fun s ↦ by
    have hsin : HasDerivAt (fun τ ↦ Real.sin (ω_M * τ)) (Real.cos (ω_M * s) * ω_M) s :=
      (Real.hasDerivAt_sin (ω_M * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul ω_M)
    rw [show w = fun τ ↦ 2 * c - A * c * Real.sin (ω_M * τ) by
      ext τ; dsimp only [w, A, c]; rw [mechKinkRestOscWidth_def]; ring]
    exact ((hasDerivAt_const s (2 * c)).sub (hsin.const_mul (A * c))).congr_deriv (by ring)
  have hforms : ∀ s : ℝ,
      segEomXFlux (-1) 1 (x s) (xdot s) ![] ![] 0 = -(1 / 3 : ℝ) * (wdot s / w s) ∧
        paperSegEomXFlux (-1) 1 (x s) (xdot s) ![] ![] 0 =
          (2 / 3 : ℝ) * (wdot s / w s) ^ 2 + wdot s / w s ∧
        mechSegMomentum (-1) 1 (x s) (xdot s) ![] ![] 0 = 0 := fun s ↦
    symm_N1_flux_and_paperFlux (hw_pos s).ne'
      (((hw_d s).neg).div_const 2).deriv ((hw_d s).div_const 2).deriv
  have hP_zero : deriv (fun s ↦ mechSegMomentum (-1) 1 (x s) (xdot s) ![] ![] 0) t₁ = 0 := by
    rw [funext fun s ↦ (hforms s).2.2, deriv_const]
  have hx_ne : ∀ (s : ℝ) (a : Fin 1), segWidth (x s) a ≠ 0 := fun s a ↦ by
    rw [Subsingleton.elim a 0]; exact (hseg_pos s).ne'
  have hpd : ∀ s : ℝ,
      (fun c : Fin (1 - 1) ↦ deriv (fun _ : ℝ ↦ (![] : Fin (1 - 1) → ℝ) c) s) = ![] :=
    fun _ ↦ funext fun b ↦ Fin.elim0 b
  have hexp0 := ((mechEulerLagrangeX_iff_explicit (N := 1) le_rfl
    phi4Potential phi4Primitive (-1) 1 hx_ne (fun _ ↦ ![])).mp heom.1).1 t₁
  simp_rw [hpd] at hexp0
  change HasDerivAt (fun s ↦ segEomXFlux (-1) 1 (x s) (xdot s) ![] ![] 0)
    (-segEomXSource phi4Potential phi4Primitive (-1) 1 (x t₁) (xdot t₁) ![] ![] 0) t₁ at hexp0
  have hflux_sat :
      deriv (fun s ↦ segEomXFlux (-1) 1 (x s) (xdot s) ![] ![] 0) t₁ +
        segEomXSource phi4Potential phi4Primitive (-1) 1 (x t₁) (xdot t₁) ![] ![] 0 =
      -deriv (fun s ↦ mechSegMomentum (-1) 1 (x s) (xdot s) ![] ![] 0) t₁ := by
    rw [hexp0.deriv, hP_zero]; ring
  have hω_pos : 0 < ω_M := mechKinkDerrickFreq_pos hv hκ_pos
  have harg : ω_M * t₁ = Real.pi / 2 := by dsimp only [t₁]; field_simp [hω_pos.ne']
  have hwdot_t1 : wdot t₁ = 0 := by dsimp only [wdot]; rw [harg, Real.cos_pi_div_two]; ring
  have hwdot_d : HasDerivAt wdot (c * A * ω_M ^ 2) t₁ := by
    have hcos : HasDerivAt (fun τ ↦ Real.cos (ω_M * τ)) (-Real.sin (ω_M * t₁) * ω_M) t₁ :=
      (Real.hasDerivAt_cos (ω_M * t₁)).comp t₁ (by simpa using (hasDerivAt_id' t₁).const_mul ω_M)
    refine (hcos.const_mul (-c * A * ω_M)).congr_deriv ?_
    rw [harg, Real.sin_pi_div_two]; ring
  let q' : ℝ := (c * A * ω_M ^ 2) / w t₁
  have hq_d : HasDerivAt (fun s ↦ wdot s / w s) q' t₁ := by
    refine (hwdot_d.div (hw_d t₁) (hw_pos t₁).ne').congr_deriv ?_
    rw [hwdot_t1]; dsimp only [q']; field_simp [(hw_pos t₁).ne']; ring
  have hseg_d : HasDerivAt (fun s ↦ segEomXFlux (-1) 1 (x s) (xdot s) ![] ![] 0)
      (-(1 / 3 : ℝ) * q') t₁ := by
    rw [funext fun s ↦ (hforms s).1]; exact (hq_d.const_mul (-(1 / 3 : ℝ))).congr_deriv (by ring)
  have hpap_d : HasDerivAt (fun s ↦ paperSegEomXFlux (-1) 1 (x s) (xdot s) ![] ![] 0)
      q' t₁ := by
    rw [funext fun s ↦ (hforms s).2.1]
    refine (((hq_d.pow 2).const_mul (2 / 3 : ℝ)).add hq_d).congr_deriv ?_
    rw [hwdot_t1, zero_div]; ring
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by rw [hm_val, Real.sq_sqrt (by norm_num)]; norm_num)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hq'_pos : 0 < q' := div_pos (by positivity) (hw_pos t₁)
  refine ⟨hx_smooth, hseg_pos, heom, hflux_sat, ?_⟩
  rw [hpap_d.deriv, hP_zero]
  rw [hseg_d.deriv, hP_zero] at hflux_sat
  linarith

end Erratum1MomentumFlux

/-! ### 2. Discrepancy 2: Moduli-Space Metric Determinant Degree and Interior-Flat Positivity -/

section Erratum2ModuliMetricDet

/-- **Exact field-jump homogeneity degree `2N + 2` of `det(moduliMetricMatrix)`**:
for any `N ≥ 1`, scaling `(vL, vR, φ)` by `c : ℝ` multiplies `(moduliMetricMatrix ...).det` by
`c ^ (2 * N + 2)` (in particular `c ^ 6` for `N = 2`, rather than `c ^ 10` or `c ^ 12`). -/
theorem erratum2_moduliMetric_det_homogeneity {N : ℕ} (hN : 0 < N) (c vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    (moduliMetricMatrix (c * vL) (c * vR) x (fun b ↦ c * φ b)).det =
      c ^ (2 * N + 2) * (moduliMetricMatrix vL vR x φ).det := by
  have hj : ∀ i : Fin (N + 1),
      jointPhi N (c * vL) (c * vR) (fun b ↦ c * φ b) i = c * jointPhi N vL vR φ i := fun i ↦ by
    rw [jointPhi_def, jointPhi_def]; split_ifs <;> rfl
  have hslope : ∀ a : Fin N,
      segSlope (c * vL) (c * vR) x (fun b ↦ c * φ b) a = c * segSlope vL vR x φ a := fun a ↦ by
    rw [segSlope_def, segSlope_def, segJump_def, segJump_def, hj, hj]
    ring
  rw [moduliMetricMatrix_det_slope hN, moduliMetricMatrix_det_slope hN]
  simp_rw [hslope]
  have hprod :
      (∏ b : Fin (N - 1),
        (c * segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
          c * segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2) =
      c ^ (2 * (N - 1)) *
        ∏ b : Fin (N - 1),
          (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
            segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2 := by
    have hterm : ∀ b : Fin (N - 1),
        (c * segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
          c * segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2 =
        c ^ 2 * (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
          segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  rw [hprod]
  have hexp : c ^ 2 * c ^ 2 * c ^ (2 * (N - 1)) = c ^ (2 * N + 2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc (1 / 12 ^ N : ℝ) * (∏ a : Fin N, segWidth x a ^ 2) *
        (c * segSlope vL vR x φ ⟨0, hN⟩) ^ 2 *
        (c * segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) ^ 2 *
        (c ^ (2 * (N - 1)) * ∏ b : Fin (N - 1),
          (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
            segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2)
      = (c ^ 2 * c ^ 2 * c ^ (2 * (N - 1))) *
          ((1 / 12 ^ N : ℝ) * (∏ a : Fin N, segWidth x a ^ 2) *
            segSlope vL vR x φ ⟨0, hN⟩ ^ 2 *
            segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 *
            ∏ b : Fin (N - 1),
              (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
                segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2) := by ring
    _ = c ^ (2 * N + 2) * _ := by rw [hexp]

/-- **`N = 1` vs `N = 2` moduli-metric determinant comparison**:
(1) for `N = 1` (`vL = -1`, `vR = 1`, `x = ![0, 2]`), boundary jumps coincide (`(Δφ_0)^2^2 =
(Δφ_0)^4`), giving `det(moduliMetricMatrix (-1) 1 ![0, 2] ![]) = (1 / 12) (Δφ_0)^4 / (Δx_0)^2 =
1 / 3`;
(2) for `N = 2` (`vL = -1`, `vR = 1`, `x = ![0, 1, 2]`, `φ = ![1 / 2]`),
`det(moduliMetricMatrix (-1) 1 x φ) = 1 / 256`, which disagrees (`≠`) with the `(Δφ_0)^4 (Δφ_1)^4`
product expression `(1 / 12^2) * ((Δφ_0)^4 (Δφ_1)^4 (Δφ_0 Δx_1 - Δφ_1 Δx_0)^2) /
((Δx_0)^2 (Δx_1)^2) = 9 / 4096`. -/
theorem erratum2a_moduliMetric_det_N1_vs_N2 :
    let x₁ : Fin 2 → ℝ := ![0, 2]
    let x₂ : Fin 3 → ℝ := ![0, 1, 2]
    let φ₂ : Fin 1 → ℝ := ![1 / 2]
    (moduliMetricMatrix (-1) 1 x₁ ![]).det =
        (1 / 12 : ℝ) * (segJump (N := 1) (-1) 1 ![] 0) ^ 4 / (segWidth x₁ 0) ^ 2 ∧
      (moduliMetricMatrix (-1) 1 x₁ ![]).det = 1 / 3 ∧
      StrictMono x₂ ∧
      (moduliMetricMatrix (-1) 1 x₂ φ₂).det = 1 / 256 ∧
      (moduliMetricMatrix (-1) 1 x₂ φ₂).det ≠
        (1 / 12 ^ 2 : ℝ) *
          ((segJump (N := 2) (-1) 1 φ₂ 0) ^ 4 * (segJump (N := 2) (-1) 1 φ₂ 1) ^ 4 *
            (segJump (N := 2) (-1) 1 φ₂ 0 * segWidth x₂ 1 -
              segJump (N := 2) (-1) 1 φ₂ 1 * segWidth x₂ 0) ^ 2) /
          ((segWidth x₂ 0) ^ 2 * (segWidth x₂ 1) ^ 2) := by
  intro x₁ x₂ φ₂
  have hw1 : segWidth x₁ 0 = 2 := by rw [segWidth_def]; dsimp only [x₁]; norm_num
  have hφ0 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).castSucc = -1 := jointPhi_zero 1 (-1) 1 ![]
  have hφ1 : jointPhi 1 (-1) 1 ![] (0 : Fin 1).succ = 1 := jointPhi_last (N := 1) le_rfl (-1) 1 ![]
  have hj1 : segJump (N := 1) (-1) 1 ![] 0 = 2 := by rw [segJump_def, hφ1, hφ0]; norm_num
  have hdet1 : (moduliMetricMatrix (-1) 1 x₁ ![]).det = 1 / 3 := by
    rw [moduliMetricMatrix_det_N1 (-1) 1 (by rw [hw1]; norm_num) ![]]
    change (1 / 12 : ℝ) * (1 - -1) ^ 4 / (2 - 0) ^ 2 = 1 / 3; norm_num
  have hx2_mono : StrictMono x₂ := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
    fin_cases a <;> dsimp only [x₂] <;> norm_num
  have hw20 : segWidth x₂ 0 = 1 := by rw [segWidth_def]; dsimp only [x₂]; norm_num
  have hw21 : segWidth x₂ 1 = 1 := by rw [segWidth_def]; dsimp only [x₂]; norm_num
  have hj20 : segJump (N := 2) (-1) 1 φ₂ 0 = 3 / 2 := by
    have h0 : jointPhi 2 (-1) 1 φ₂ (0 : Fin 2).castSucc = -1 := jointPhi_zero 2 (-1) 1 φ₂
    have h1 : jointPhi 2 (-1) 1 φ₂ (0 : Fin 2).succ = 1 / 2 :=
      jointPhi_interior (N := 2) (-1) 1 φ₂ 0
    rw [segJump_def, h1, h0]; norm_num
  have hj21 : segJump (N := 2) (-1) 1 φ₂ 1 = 1 / 2 := by
    have h1 : jointPhi 2 (-1) 1 φ₂ (1 : Fin 2).castSucc = 1 / 2 :=
      jointPhi_interior (N := 2) (-1) 1 φ₂ 0
    have h2 : jointPhi 2 (-1) 1 φ₂ (1 : Fin 2).succ = 1 :=
      jointPhi_last (N := 2) (by omega) (-1) 1 φ₂
    rw [segJump_def, h2, h1]; norm_num
  have hdet2 : (moduliMetricMatrix (-1) 1 x₂ φ₂).det = 1 / 256 := by
    rw [moduliMetricMatrix_det_N2 (-1) 1 (by rw [hw20]; norm_num) (by rw [hw21]; norm_num) φ₂]
    change (1 / 144 : ℝ) * (1 / 2 - -1) ^ 2 * (1 - 1 / 2) ^ 2 *
      ((1 - 1 / 2) * (1 - 0) - (1 / 2 - -1) * (2 - 1)) ^ 2 /
      ((1 - 0) ^ 2 * (2 - 1) ^ 2) = 1 / 256
    norm_num
  refine ⟨by rw [hdet1, hj1, hw1]; norm_num, hdet1, hx2_mono, hdet2, ?_⟩
  rw [hdet2, hj20, hj21, hw20, hw21]; norm_num

/-- **Counterexample to interior-flat determinant vanishing**:
for `N = 3`, `vL = -1`, `vR = 1`, `x = ![0, 1, 2, 3]`, and `φ = ![0, 0]`, the interior middle
segment `a = 1` is flat (`segJump (-1) 1 φ 1 = 0`), yet `(moduliMetricMatrix (-1) 1 x φ).det =
1 / 1728 > 0` (`≠ 0`). -/
theorem erratum2b_moduliMetric_det_pos_of_interior_flat_N3 :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    let φ : Fin 2 → ℝ := ![0, 0]
    StrictMono x ∧
      segJump (N := 3) (-1) 1 φ 1 = 0 ∧
      (moduliMetricMatrix (-1) 1 x φ).det = 1 / 1728 ∧
      0 < (moduliMetricMatrix (-1) 1 x φ).det ∧
      (moduliMetricMatrix (-1) 1 x φ).det ≠ 0 := by
  intro x φ
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
    fin_cases a <;> dsimp only [x] <;> norm_num
  have hw0 : segWidth x 0 = 1 := by rw [segWidth_def]; dsimp only [x]; norm_num
  have hw1 : segWidth x 1 = 1 := by rw [segWidth_def]; dsimp only [x]; norm_num
  have hw2 : segWidth x 2 = 1 := by rw [segWidth_def]; dsimp only [x]; norm_num
  have hp0 : jointPhi 3 (-1) 1 φ 0 = -1 := jointPhi_zero 3 (-1) 1 φ
  have hp1 : jointPhi 3 (-1) 1 φ 1 = 0 := jointPhi_interior (N := 3) (-1) 1 φ 0
  have hp2 : jointPhi 3 (-1) 1 φ 2 = 0 := jointPhi_interior (N := 3) (-1) 1 φ 1
  have hp3 : jointPhi 3 (-1) 1 φ 3 = 1 := jointPhi_last (N := 3) (by omega) (-1) 1 φ
  have hj0 : segJump (N := 3) (-1) 1 φ 0 = 1 := by
    rw [segJump_def]; change jointPhi 3 (-1) 1 φ 1 - jointPhi 3 (-1) 1 φ 0 = 1
    rw [hp1, hp0]; norm_num
  have hj1 : segJump (N := 3) (-1) 1 φ 1 = 0 := by
    rw [segJump_def]; change jointPhi 3 (-1) 1 φ 2 - jointPhi 3 (-1) 1 φ 1 = 0
    rw [hp2, hp1]; norm_num
  have hj2 : segJump (N := 3) (-1) 1 φ 2 = 1 := by
    rw [segJump_def]; change jointPhi 3 (-1) 1 φ 3 - jointPhi 3 (-1) 1 φ 2 = 1
    rw [hp3, hp2]; norm_num
  have hk0 : segSlope (-1) 1 x φ 0 = 1 := by rw [segSlope_def, hj0, hw0]; norm_num
  have hk1 : segSlope (-1) 1 x φ 1 = 0 := by rw [segSlope_def, hj1, hw1]; norm_num
  have hk2 : segSlope (-1) 1 x φ 2 = 1 := by rw [segSlope_def, hj2, hw2]; norm_num
  have hdet : (moduliMetricMatrix (-1) 1 x φ).det = 1 / 1728 := by
    rw [moduliMetricMatrix_det_slope (N := 3) (by omega) (-1) 1 x φ,
      Fin.prod_univ_three, Fin.prod_univ_two]
    change (1 / 12 ^ 3 : ℝ) * (segWidth x 0 ^ 2 * segWidth x 1 ^ 2 * segWidth x 2 ^ 2) *
      segSlope (-1) 1 x φ 0 ^ 2 * segSlope (-1) 1 x φ 2 ^ 2 *
      ((segSlope (-1) 1 x φ 1 - segSlope (-1) 1 x φ 0) ^ 2 *
        (segSlope (-1) 1 x φ 2 - segSlope (-1) 1 x φ 1) ^ 2) = 1 / 1728
    rw [hw0, hw1, hw2, hk0, hk1, hk2]; norm_num
  exact ⟨hx_mono, hj1, hdet, by rw [hdet]; norm_num, by rw [hdet]; norm_num⟩

end Erratum2ModuliMetricDet

/-! ### 3. Discrepancy 3: `totalMass` Lower Summation Index `a = 1` vs `a = 0` -/

section Erratum3TotalMassIndex

/-- **Static `N = 1` `φ⁴` mech-kink counterexample for the `totalMass` lower summation index**:
on `x = ![0, R_K]` (`R_K = mechKinkStaticWidth (-1) 1 (4 / 15)`), summing `segMass` over `1 ≤ a.1`
yields `0 ≠ m_K` and violates the Galilean boost law for every `V ≠ 0`, whereas the full sum
`totalMass (-1) 1 x ![]` over `a : Fin 1` equals `m_K = √(32 / 15) > 0` and satisfies
`mechLagrangian_galileanBoost` for all `V : ℝ`. -/
theorem erratum3_totalMass_index_and_galileanBoost :
    let R_K : ℝ := mechKinkStaticWidth (-1) 1 (4 / 15)
    let x : Fin 2 → ℝ := ![0, R_K]
    0 < segWidth x 0 ∧
      (∑ a : Fin 1 with 1 ≤ a.1, segMass (-1) 1 x ![] a) = 0 ∧
      (∑ a : Fin 1 with 1 ≤ a.1, segMass (-1) 1 x ![] a) ≠
        mechKinkStaticMass (-1) 1 (4 / 15) ∧
      totalMass (-1) 1 x ![] = mechKinkStaticMass (-1) 1 (4 / 15) ∧
      totalMass (-1) 1 x ![] = Real.sqrt (32 / 15) ∧
      0 < totalMass (-1) 1 x ![] ∧
      (∀ V : ℝ,
        mechLagrangian phi4Potential phi4Primitive (-1) 1 x
            (fun i ↦ (0 : Fin 2 → ℝ) i - V) ![] ![] =
          mechLagrangian phi4Potential phi4Primitive (-1) 1 x 0 ![] ![] -
            mechMomentum (-1) 1 x 0 ![] ![] * V +
            (1 / 2 : ℝ) * totalMass (-1) 1 x ![] * V ^ 2) ∧
      (∀ {V : ℝ}, V ≠ 0 →
        mechLagrangian phi4Potential phi4Primitive (-1) 1 x
            (fun i ↦ (0 : Fin 2 → ℝ) i - V) ![] ![] ≠
          mechLagrangian phi4Potential phi4Primitive (-1) 1 x 0 ![] ![] -
            mechMomentum (-1) 1 x 0 ![] ![] * V +
            (1 / 2 : ℝ) * (∑ a : Fin 1 with 1 ≤ a.1, segMass (-1) 1 x ![] a) * V ^ 2) := by
  intro R_K x
  have hv : (-1 : ℝ) < 1 := by norm_num
  have hκ : (0 : ℝ) < 4 / 15 := by norm_num
  have hw_pos : 0 < segWidth x 0 := by
    rw [segWidth_def]; change 0 < R_K - 0; linarith [mechKinkStaticWidth_pos hv hκ]
  have hx_ne : ∀ a : Fin 1, segWidth x a ≠ 0 := fun a ↦ by
    rw [Subsingleton.elim a 0]; exact hw_pos.ne'
  have hsum_ge1 : (∑ a : Fin 1 with 1 ≤ a.1, segMass (-1) 1 x ![] a) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hlt : a.1 < 1 := a.isLt
    have hge : 1 ≤ a.1 := (Finset.mem_filter.mp ha).2
    omega
  have hm_pos : 0 < mechKinkStaticMass (-1) 1 (4 / 15) := mechKinkStaticMass_pos hv hκ
  have hM_eq : totalMass (-1) 1 x ![] = mechKinkStaticMass (-1) 1 (4 / 15) :=
    mechKinkStatic_totalMass_eq hv hκ (by change R_K - 0 = R_K; ring)
  have hM_pos : 0 < totalMass (-1) 1 x ![] := by rw [hM_eq]; exact hm_pos
  have hboost : ∀ V : ℝ,
      mechLagrangian phi4Potential phi4Primitive (-1) 1 x
          (fun i ↦ (0 : Fin 2 → ℝ) i - V) ![] ![] =
        mechLagrangian phi4Potential phi4Primitive (-1) 1 x 0 ![] ![] -
          mechMomentum (-1) 1 x 0 ![] ![] * V +
          (1 / 2 : ℝ) * totalMass (-1) 1 x ![] * V ^ 2 :=
    fun V ↦ mechLagrangian_galileanBoost phi4Potential phi4Primitive (-1) 1 hx_ne 0 ![] ![] V
  refine ⟨hw_pos, hsum_ge1, by rw [hsum_ge1]; exact hm_pos.ne,
    hM_eq, hM_eq.trans mechKinkStaticMass_phi4, hM_pos, hboost, fun {V} hV heq ↦ ?_⟩
  rw [hboost V, hsum_ge1] at heq
  nlinarith [sq_pos_of_ne_zero hV]

end Erratum3TotalMassIndex

/-! ### 4. Discrepancy 4: Linearized `N = 1` Width ODE (`2 κ` vs `κ`) and Derrick Frequency -/

section Erratum4LinearizedODEAndDerrickFreq

/-- **Discrepancy on every physical general `N = 1` `φ⁴` mech-kink solution**:
for any `(E_K, P_K)` in `φ⁴` theory satisfying `P_K^2 + m_K^2 ≤ E_K^2` and `0 < E_K`, the exact
general trajectory `(mechKinkGenWidth, mechKinkGenCenter)` solves `MechEulerLagrange` with energy
`E_K` and momentum `P_K`, satisfies the repaired `2 * κ` harmonic oscillator ODE at every `t : ℝ`,
and violates (`≠`) the printed single-`κ` ODE at every `t : ℝ`. -/
theorem erratum4a_mechKinkGenSol_ode_discrepancy_phi4 {E_K P_K : ℝ}
    (hEP : P_K ^ 2 +
      mechKinkStaticMass (-1) 1 (potentialSlopeAvg phi4Potential phi4Primitive (-1) 1) ^ 2 ≤
      E_K ^ 2)
    (hE : 0 < E_K) (xbar0 : ℝ) :
    let κ : ℝ := potentialSlopeAvg phi4Potential phi4Primitive (-1) 1
    let Δφ_0 : ℝ := (1 : ℝ) - (-1)
    let w : ℝ → ℝ := fun t ↦ mechKinkGenWidth (-1) 1 κ E_K P_K t
    let xbar : ℝ → ℝ := fun t ↦ mechKinkGenCenter (-1) 1 κ E_K P_K xbar0 t
    let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then xbar t - w t / 2 else xbar t + w t / 2
    MechEulerLagrange phi4Potential phi4Primitive (-1) 1 x (fun _ ↦ ![]) ∧
      (∀ t : ℝ, mechEnergy phi4Potential phi4Primitive (-1) 1 (x t)
        (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = E_K) ∧
      (∀ t : ℝ, mechMomentum (-1) 1 (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] = P_K) ∧
      (∀ t : ℝ, deriv (deriv w) t =
        12 * E_K / Δφ_0 ^ 2 - (12 / Δφ_0 ^ 2) * w t * (2 * κ + P_K ^ 2 / Δφ_0 ^ 2)) ∧
      (∀ t : ℝ, deriv (deriv w) t ≠
        12 * E_K / Δφ_0 ^ 2 - (12 / Δφ_0 ^ 2) * w t * (κ + P_K ^ 2 / Δφ_0 ^ 2)) := by
  intro κ Δφ_0 w xbar x
  have hv : (-1 : ℝ) < 1 := by norm_num
  have hκ_pos : 0 < κ := by dsimp only [κ]; rw [kappa_phi4_eq]; norm_num
  obtain ⟨heom, hode⟩ := mechKinkGenSol_is_eom phi4Potential phi4Primitive hv hκ_pos hEP hE xbar0
  refine ⟨heom,
    fun t ↦ mechKinkGenSol_energy_eq phi4Potential phi4Primitive hv hκ_pos hEP hE xbar0 t,
    fun t ↦ mechKinkGenSol_momentum_eq hv hκ_pos hEP hE xbar0 t, hode, fun t ht_bad ↦ ?_⟩
  have hwt_pos : 0 < w t := mechKinkGenWidth_pos hv hκ_pos hEP hE t
  have hdiff : (12 / Δφ_0 ^ 2) * w t * κ = 0 := by linarith [hode t]
  have h12_pos : 0 < 12 / Δφ_0 ^ 2 := by dsimp only [Δφ_0]; norm_num
  nlinarith [mul_pos (mul_pos h12_pos hwt_pos) hκ_pos]

/-- Static equilibrium specialization of `erratum4a_mechKinkGenSol_ode_discrepancy_phi4`
(`P_K = 0`, `E_K = m_K`, `w(t) = R_K`), where `w''(t) = 0` matches the repaired `2 * κ` RHS while
the printed `κ` RHS evaluates to `6 / R_K > 0`. -/
theorem erratum4a_mechKinkStatic_ode_discrepancy_phi4 (t : ℝ) :
    let κ : ℝ := potentialSlopeAvg phi4Potential phi4Primitive (-1) 1
    let m_K : ℝ := mechKinkStaticMass (-1) 1 κ
    let R_K : ℝ := mechKinkStaticWidth (-1) 1 κ
    let Δφ_0 : ℝ := (1 : ℝ) - (-1)
    let w : ℝ → ℝ := fun s ↦ mechKinkGenWidth (-1) 1 κ m_K 0 s
    w t = R_K ∧
      deriv (deriv w) t = 0 ∧
      12 * m_K / Δφ_0 ^ 2 - (12 / Δφ_0 ^ 2) * w t * (2 * κ + 0 ^ 2 / Δφ_0 ^ 2) = 0 ∧
      12 * m_K / Δφ_0 ^ 2 - (12 / Δφ_0 ^ 2) * w t * (κ + 0 ^ 2 / Δφ_0 ^ 2) = 6 / R_K ∧
      deriv (deriv w) t ≠
        12 * m_K / Δφ_0 ^ 2 - (12 / Δφ_0 ^ 2) * w t * (κ + 0 ^ 2 / Δφ_0 ^ 2) := by
  intro κ m_K R_K Δφ_0 w
  have hv : (-1 : ℝ) < 1 := by norm_num
  have hκ_pos : 0 < κ := by dsimp only [κ]; rw [kappa_phi4_eq]; norm_num
  have hm_pos : 0 < m_K := mechKinkStaticMass_pos hv hκ_pos
  have hR_pos : 0 < R_K := mechKinkStaticWidth_pos hv hκ_pos
  have hw_const : w = fun _ ↦ R_K := funext fun s ↦ by
    dsimp only [w, R_K, m_K]
    rw [mechKinkGenWidth_at_mass_shell (by ring : 0 ^ 2 + m_K ^ 2 = m_K ^ 2) hm_pos s,
      div_self hm_pos.ne', mul_one]
  have hwt : w t = R_K := congrFun hw_const t
  have hwdd : deriv (deriv w) t = 0 := by
    rw [hw_const, show deriv (fun _ : ℝ ↦ R_K) = fun _ ↦ 0 from funext fun s ↦ deriv_const s R_K,
      deriv_const]
  have hmR : m_K * R_K = Δφ_0 ^ 2 := mechKinkStaticMass_mul_width (-1) 1 hκ_pos
  have hκR : κ * R_K = m_K / 2 := kappa_mul_mechKinkStaticWidth (-1) 1 hκ_pos
  have hrep : 12 * m_K / Δφ_0 ^ 2 - (12 / Δφ_0 ^ 2) * w t * (2 * κ + 0 ^ 2 / Δφ_0 ^ 2) = 0 := by
    rw [hwt, ← hmR]
    calc 12 * m_K / (m_K * R_K) - 12 / (m_K * R_K) * R_K * (2 * κ + 0 ^ 2 / (m_K * R_K))
        = 12 / R_K - 24 * (κ * R_K) / (m_K * R_K) := by field_simp [hm_pos.ne', hR_pos.ne']; ring
      _ = 12 / R_K - 24 * (m_K / 2) / (m_K * R_K) := by rw [hκR]
      _ = 0 := by field_simp [hm_pos.ne', hR_pos.ne']; ring
  have hprt :
      12 * m_K / Δφ_0 ^ 2 - (12 / Δφ_0 ^ 2) * w t * (κ + 0 ^ 2 / Δφ_0 ^ 2) = 6 / R_K := by
    rw [hwt, ← hmR]
    calc 12 * m_K / (m_K * R_K) - 12 / (m_K * R_K) * R_K * (κ + 0 ^ 2 / (m_K * R_K))
        = 12 / R_K - 12 * (κ * R_K) / (m_K * R_K) := by field_simp [hm_pos.ne', hR_pos.ne']; ring
      _ = 12 / R_K - 12 * (m_K / 2) / (m_K * R_K) := by rw [hκR]
      _ = 6 / R_K := by field_simp [hm_pos.ne', hR_pos.ne']; ring
  exact ⟨hwt, hwdd, hrep, hprt, by rw [hwdd, hprt]; exact (div_pos (by norm_num) hR_pos).ne⟩

/-- **Exact `φ⁴` mechanized Derrick frequency squared `ω_M^2 = 8 / 5` vs continuum `ω_D^2`**:
in `φ⁴` theory (`vL = -1`, `vR = 1`, `κ = 4 / 15`), `ω_M^2 = m_K / q_M = 8 / 5 = 1.6 ≠ 22 / 5`
(`4.4`), whereas the continuum BPS Derrick frequency squared `M / Q = 12 / (π^2 - 6)` satisfies
`3 < 12 / (π^2 - 6) < 3.2`. -/
theorem mechKinkDerrickFreq_sq_phi4_bounds :
    mechKinkDerrickFreq (-1) 1 (4 / 15) ^ 2 =
        mechKinkStaticMass (-1) 1 (4 / 15) / mechKinkSecondMoment (-1) 1 (4 / 15) ∧
      mechKinkStaticMass (-1) 1 (4 / 15) / mechKinkSecondMoment (-1) 1 (4 / 15) = 8 / 5 ∧
      mechKinkStaticMass (-1) 1 (4 / 15) / mechKinkSecondMoment (-1) 1 (4 / 15) ≠ 22 / 5 ∧
      (∫ x : ℝ, ((1 / 2 : ℝ) * deriv bpsKink x ^ 2 + phi4Potential (bpsKink x))) /
          (∫ x : ℝ, x ^ 2 * deriv bpsKink x ^ 2) =
        12 / (Real.pi ^ 2 - 6) ∧
      (3 < 12 / (Real.pi ^ 2 - 6) ∧ 12 / (Real.pi ^ 2 - 6) < 3.2) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi2_lo : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
  have hden_pos : 0 < Real.pi ^ 2 - 6 := by linarith
  refine ⟨(mechKinkDerrickFreq_sq_eq (by norm_num) (by norm_num)).1,
    mechKinkDerrickFreqSq_phi4, by rw [mechKinkDerrickFreqSq_phi4]; norm_num, ?_,
    ⟨(lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith)⟩⟩
  rw [bpsKink_mass_eq, bpsKink_secondMoment_eq]
  field_simp [hden_pos.ne']; ring

end Erratum4LinearizedODEAndDerrickFreq

/-! ### 5. Discrepancy 5: Missing Factor of `2` in `N = 2` Static Slope Product -/

section Erratum5StaticSlopeProduct

private lemma phi4N2_static_slope_discrepancy_of {x : Fin 3 → ℝ} {φ : Fin 1 → ℝ}
    (hw0_pos : 0 < x 1 - x 0) (hw1_pos : 0 < x 2 - x 1)
    (hφL : -1 < φ 0) (hφR : φ 0 < 1)
    (heom : MechEulerLagrange phi4Potential phi4Primitive (-1) 1 (fun _ ↦ x) (fun _ ↦ φ))
    (hk_ne : segSlope (-1) 1 x φ 0 ≠ segSlope (-1) 1 x φ 1)
    (hk_prod : segSlope (-1) 1 x φ 0 * segSlope (-1) 1 x φ 1 = 2 * phi4Potential (φ 0)) :
    let k_0 : ℝ := segSlope (-1) 1 x φ 0
    let k_1 : ℝ := segSlope (-1) 1 x φ 1
    StrictMono x ∧
      k_0 ≠ k_1 ∧
      MechStaticEOM phi4Potential phi4Primitive (-1) 1 x φ ∧
      k_0 * k_1 = 2 * phi4Potential (φ 0) ∧
      (1 / 2 : ℝ) * (k_0 - k_1) + phi4Potential (φ 0) * (1 / k_0 - 1 / k_1) = 0 ∧
      k_0 * k_1 ≠ phi4Potential (φ 0) ∧
      k_0 - k_1 + phi4Potential (φ 0) * (1 / k_0 - 1 / k_1) ≠ 0 := by
  intro k_0 k_1
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
    fin_cases a
    · change x 0 < x 1; linarith
    · change x 1 < x 2; linarith
  have hp0 : jointPhi 2 (-1) 1 φ (0 : Fin 2).castSucc = -1 := jointPhi_zero 2 (-1) 1 φ
  have hp1 : jointPhi 2 (-1) 1 φ (0 : Fin 2).succ = φ 0 := jointPhi_interior (N := 2) (-1) 1 φ 0
  have hp1' : jointPhi 2 (-1) 1 φ (1 : Fin 2).castSucc = φ 0 := hp1
  have hp2 : jointPhi 2 (-1) 1 φ (1 : Fin 2).succ = 1 :=
    jointPhi_last (N := 2) (by omega) (-1) 1 φ
  have hk0_pos : 0 < k_0 := by
    dsimp only [k_0]; rw [segSlope_def, segJump_def, hp1, hp0, segWidth_def]
    exact div_pos (by linarith) hw0_pos
  have hk1_pos : 0 < k_1 := by
    dsimp only [k_1]; rw [segSlope_def, segJump_def, hp2, hp1', segWidth_def]
    exact div_pos (by linarith) hw1_pos
  have hbal : (1 / 2 : ℝ) * (k_0 - k_1) + phi4Potential (φ 0) * (1 / k_0 - 1 / k_1) = 0 :=
    (mechStatic_N2_slope_prod_iff hk0_pos.ne' hk1_pos.ne' hk_ne).mpr hk_prod
  have hV_pos : 0 < phi4Potential (φ 0) := by
    rw [phi4Potential_def]; have : 0 < 1 - φ 0 ^ 2 := by nlinarith
    positivity
  refine ⟨hx_mono, hk_ne,
    (mechEulerLagrange_const_iff_mechStaticEOM phi4Potential phi4Primitive (-1) 1 x φ).mp heom,
    hk_prod, hbal, by rw [hk_prod]; linarith, fun hbad ↦ ?_⟩
  exact hk_ne (sub_eq_zero.mp (by linarith [hbal, hbad]))

/-- **Discrepancy witness on the positive-branch `φ⁴` `N = 2` static radical kink**:
for `x_+ = ![0, phi4N2WidthA, phi4N2WidthA + phi4N2WidthB]` and `φ_+ = ![phi4N2PhiPlus]`,
the adjacent slopes satisfy `k_0 ≠ k_1`, `MechStaticEOM` holds, and `k_0 * k_1 =
2 * phi4Potential phi4N2PhiPlus` (equivalently `(1 / 2) * (k_0 - k_1) + V(φ_+) *
(1 / k_0 - 1 / k_1) = 0`), whereas both un-doubled relations `k_0 * k_1 = V(φ_+)` and
`k_0 - k_1 + V(φ_+) * (1 / k_0 - 1 / k_1) = 0` are false (`≠`). -/
theorem erratum5_phi4N2Plus_static_slope_factor_two :
    let x_plus : Fin 3 → ℝ := ![0, phi4N2WidthA, phi4N2WidthA + phi4N2WidthB]
    let φ_plus : Fin 1 → ℝ := ![phi4N2PhiPlus]
    let k_0 : ℝ := segSlope (-1) 1 x_plus φ_plus 0
    let k_1 : ℝ := segSlope (-1) 1 x_plus φ_plus 1
    StrictMono x_plus ∧
      k_0 ≠ k_1 ∧
      MechStaticEOM phi4Potential phi4Primitive (-1) 1 x_plus φ_plus ∧
      k_0 * k_1 = 2 * phi4Potential phi4N2PhiPlus ∧
      (1 / 2 : ℝ) * (k_0 - k_1) + phi4Potential phi4N2PhiPlus * (1 / k_0 - 1 / k_1) = 0 ∧
      k_0 * k_1 ≠ phi4Potential phi4N2PhiPlus ∧
      k_0 - k_1 + phi4Potential phi4N2PhiPlus * (1 / k_0 - 1 / k_1) ≠ 0 := by
  obtain ⟨heom, hk_ne, hk_prod⟩ := phi4N2Plus_is_static_eom
  exact phi4N2_static_slope_discrepancy_of
    (by change 0 < phi4N2WidthA - 0; linarith [phi4N2WidthA_pos])
    (by change 0 < (phi4N2WidthA + phi4N2WidthB) - phi4N2WidthA; linarith [phi4N2WidthB_pos])
    (by change -1 < phi4N2PhiPlus; linarith [phi4N2PhiPlus_pos])
    phi4N2PhiPlus_lt_one heom hk_ne hk_prod

/-- **Discrepancy witness on the negative-branch `φ⁴` `N = 2` static radical kink**:
the mirror-reflected exact solution `x_- = ![0, phi4N2WidthB, phi4N2WidthB + phi4N2WidthA]`,
`φ_- = ![phi4N2PhiMinus]` likewise satisfies `MechStaticEOM` and
`k_0 * k_1 = 2 * phi4Potential phi4N2PhiMinus`, refuting both un-doubled equations. -/
theorem erratum5_phi4N2Minus_static_slope_factor_two :
    let x_minus : Fin 3 → ℝ := ![0, phi4N2WidthB, phi4N2WidthB + phi4N2WidthA]
    let φ_minus : Fin 1 → ℝ := ![phi4N2PhiMinus]
    let k_0 : ℝ := segSlope (-1) 1 x_minus φ_minus 0
    let k_1 : ℝ := segSlope (-1) 1 x_minus φ_minus 1
    StrictMono x_minus ∧
      k_0 ≠ k_1 ∧
      MechStaticEOM phi4Potential phi4Primitive (-1) 1 x_minus φ_minus ∧
      k_0 * k_1 = 2 * phi4Potential phi4N2PhiMinus ∧
      (1 / 2 : ℝ) * (k_0 - k_1) + phi4Potential phi4N2PhiMinus * (1 / k_0 - 1 / k_1) = 0 ∧
      k_0 * k_1 ≠ phi4Potential phi4N2PhiMinus ∧
      k_0 - k_1 + phi4Potential phi4N2PhiMinus * (1 / k_0 - 1 / k_1) ≠ 0 := by
  obtain ⟨heom, hk_ne, hk_prod⟩ := phi4N2Minus_is_static_eom
  exact phi4N2_static_slope_discrepancy_of
    (by change 0 < phi4N2WidthB - 0; linarith [phi4N2WidthB_pos])
    (by change 0 < (phi4N2WidthB + phi4N2WidthA) - phi4N2WidthB; linarith [phi4N2WidthA_pos])
    neg_one_lt_phi4N2PhiMinus
    (by change phi4N2PhiMinus < 1; linarith [phi4N2PhiMinus_neg])
    heom hk_ne hk_prod

end Erratum5StaticSlopeProduct

end
end Papers.arxiv_2202_05675
