module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammed Olawale Fatoyinbo, David J. W.
   Simpson, "A synopsis of the non-invertible, two-dimensional, border-collision normal form
   with applications to power converters", arXiv:2210.14445 (v1),
   https://arxiv.org/abs/2210.14445, DOI: https://doi.org/10.1142/S0218127423300197. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2210_14445.Defs
public import Papers.arxiv_2210_14445.NormalFormNonlinear
public import Papers.arxiv_2210_14445.BifurcationRegimes

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boost Converter Stroboscopic Map, Jacobians, and Criticality Flip

This module formalizes Section 5 (`\ref{sec:powerConverters}`) of Fatoyinbo and Simpson
(`arXiv:2210.14445v1`), studying the current-mode controlled boost converter model of Deane:

1. **Exact ODE flows** (`\eqref{eq:closedODEs}`, `\eqref{eq:openODEs}`): differentiation and
   initial-value verification of `boostClosedFlow` and `boostOpenFlow`.
2. **Stroboscopic map composition and continuity** (`\eqref{eq:stroboscopicMap}`,
   `\eqref{eq:gL}`, `\eqref{eq:gR}`): composition of closed and open flows at the switching time
   `t_sw = (L / V_I) (I_ref - u)`, continuity of `boostStroboscopicMap` across the switching
   manifold `u = I_ref - V_I T / L`, and characterization of grazing period-2 `RR`-cycles.
3. **Analytical Jacobians, second-iterate map & non-invertibility** (`\eqref{eq:secondIterate}`):
   exact `2 × 2` Jacobians of `g_L`, `g_R`, `g_R ∘ g_R`, and `g_R ∘ g_L`,
   `det Dg_R < 0 < det Dg_L` whenever `V_I < exp(-T / (R C)) v_0`, local equality of `g^[2]` with
   `boostSecondIterate`, and sign-reversing `O(‖q‖^2)` conjugacy to `\eqref{eq:bcnf}`.
4. **General codimension-two criticality flip**: transition of the `LR`-cycle across
   `τ_R = (1 + δ_L)(1 + δ_R) / τ_L` (`criticality_flip_bcnf`).

## Source correspondence

- `NoninvertibleBCNF1.tex`: Section 5 (`\eqref{eq:closedODEs}`–`\eqref{eq:secondIterate}` and
  lines 960–979).
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Filter Matrix Real Topology Asymptotics

/-! ### 1. Exact ODE Flows (`\eqref{eq:closedODEs}`, `\eqref{eq:openODEs}`) -/

/-- At `t = 0`, the closed-switch flow `boostClosedFlow` returns the initial state `z`. -/
@[simp]
theorem boostClosedFlow_zero (P : BoostConverter) (z : ℝ × ℝ) :
    boostClosedFlow P 0 z = z := by
  rw [boostClosedFlow_def]; ext <;> simp

/-- First component of `boostClosedFlow` solves `u̇ = V_I / L` (`\eqref{eq:closedODEs}`). -/
theorem hasDerivAt_boostClosedFlow_fst (P : BoostConverter) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (boostClosedFlow P s z).1) (P.VI / P.L) t := by
  have hfn : (fun s ↦ (boostClosedFlow P s z).1) = fun s ↦ z.1 + (P.VI / P.L) * s := by
    ext s; rw [boostClosedFlow_def]
  rw [hfn]; simpa using ((hasDerivAt_id t).const_mul (P.VI / P.L)).const_add z.1

/-- Second component of `boostClosedFlow` solves `v̇ = -(1 / (R C)) v` (`\eqref{eq:closedODEs}`). -/
theorem hasDerivAt_boostClosedFlow_snd (P : BoostConverter) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (boostClosedFlow P s z).2)
      (-1 / (P.R * P.C) * (boostClosedFlow P t z).2) t := by
  have hfn : (fun s ↦ (boostClosedFlow P s z).2) =
      fun s ↦ Real.exp ((-1 / (P.R * P.C)) * s) * z.2 := by
    ext s; rw [boostClosedFlow_def]; ring_nf
  rw [hfn, boostClosedFlow_def]
  refine (((hasDerivAt_id t).const_mul (-1 / (P.R * P.C))).exp).mul_const z.2 |>.congr_deriv ?_
  simp only [id_eq, mul_one]; ring_nf

/-- At `t = 0`, the open-switch flow `boostOpenFlow` returns the initial state `z`. -/
@[simp]
theorem boostOpenFlow_zero (P : BoostConverter) (z : ℝ × ℝ) :
    boostOpenFlow P 0 z = z := by
  rw [boostOpenFlow_def]; ext <;> simp

/-- First component of `boostOpenFlow` solves `u̇ = V_I / L - (1 / L) v` (`\eqref{eq:openODEs}`). -/
theorem hasDerivAt_boostOpenFlow_fst (P : BoostConverter) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (boostOpenFlow P s z).1)
      (P.VI / P.L - 1 / P.L * (boostOpenFlow P t z).2) t := by
  set k := boostDamping P; set ω := boostFreq P
  set a := z.1 - P.VI / P.R; set b := P.VI - z.2
  have hω : ω ≠ 0 := (boostFreq_pos P).ne'
  have hL : P.L ≠ 0 := P.hL.ne'; have hC : P.C ≠ 0 := P.hC.ne'; have hR : P.R ≠ 0 := P.hR.ne'
  have hfn : (fun s ↦ (boostOpenFlow P s z).1) = fun s ↦
      Real.exp (-k * s) * (a * Real.cos (ω * s) +
        (1 / (ω * P.L)) * (b + k * P.L * a) * Real.sin (ω * s)) + P.VI / P.R := by
    ext s; rw [boostOpenFlow_def]
  rw [hfn]
  have hexp : HasDerivAt (fun s ↦ Real.exp (-k * s)) (Real.exp (-k * t) * (-k)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-k)).exp
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).cos
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).sin
  have hd := (hexp.mul ((hcos.const_mul a).add
    (hsin.const_mul ((1 / (ω * P.L)) * (b + k * P.L * a))))).add_const (P.VI / P.R)
  refine hd.congr_deriv ?_
  rw [boostOpenFlow_def]; dsimp only
  have hω2 : ω ^ 2 = 1 / (P.L * P.C) - k ^ 2 := boostFreq_sq P
  have hk : k = 1 / (2 * P.R * P.C) := boostDamping_def P
  have hsq : ω ^ 2 + k ^ 2 = 1 / (P.L * P.C) := by linarith
  have h1 : 1 / (ω * P.L * P.C) = (ω ^ 2 + k ^ 2) / ω := by rw [hsq]; field_simp
  calc
    Real.exp (-k * t) * (-k) * (a * Real.cos (ω * t) +
          1 / (ω * P.L) * (b + k * P.L * a) * Real.sin (ω * t)) +
        Real.exp (-k * t) * (a * (-Real.sin (ω * t) * ω) +
          1 / (ω * P.L) * (b + k * P.L * a) * (Real.cos (ω * t) * ω))
      = Real.exp (-k * t) * (b / P.L * Real.cos (ω * t) -
          (a * ((ω ^ 2 + k ^ 2) / ω) + b * k / (ω * P.L)) * Real.sin (ω * t)) := by
        field_simp; ring
    _ = P.VI / P.L - 1 / P.L * (Real.exp (-k * t) * ((1 / (ω * P.C)) * a * Real.sin (ω * t) +
          b * ((k / ω) * Real.sin (ω * t) - Real.cos (ω * t))) + P.VI) := by
        rw [← h1]; field_simp; ring

/-- Second component of `boostOpenFlow` solves `v̇ = (1 / C) u - (1 / (R C)) v`
(`\eqref{eq:openODEs}`). -/
theorem hasDerivAt_boostOpenFlow_snd (P : BoostConverter) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (boostOpenFlow P s z).2)
      (1 / P.C * (boostOpenFlow P t z).1 - 1 / (P.R * P.C) * (boostOpenFlow P t z).2) t := by
  set k := boostDamping P; set ω := boostFreq P
  set a := z.1 - P.VI / P.R; set b := P.VI - z.2
  have hω : ω ≠ 0 := (boostFreq_pos P).ne'
  have hL : P.L ≠ 0 := P.hL.ne'; have hC : P.C ≠ 0 := P.hC.ne'; have hR : P.R ≠ 0 := P.hR.ne'
  have hfn : (fun s ↦ (boostOpenFlow P s z).2) = fun s ↦
      Real.exp (-k * s) * ((1 / (ω * P.C)) * a * Real.sin (ω * s) +
        b * ((k / ω) * Real.sin (ω * s) - Real.cos (ω * s))) + P.VI := by
    ext s; rw [boostOpenFlow_def]
  rw [hfn]
  have hexp : HasDerivAt (fun s ↦ Real.exp (-k * s)) (Real.exp (-k * t) * (-k)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-k)).exp
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).cos
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).sin
  have hd := (hexp.mul ((hsin.const_mul ((1 / (ω * P.C)) * a)).add
    (((hsin.const_mul (k / ω)).sub hcos).const_mul b))).add_const P.VI
  refine hd.congr_deriv ?_
  rw [boostOpenFlow_def]; dsimp only
  have hω2 : ω ^ 2 = 1 / (P.L * P.C) - k ^ 2 := boostFreq_sq P
  have hk : k = 1 / (2 * P.R * P.C) := boostDamping_def P
  have hsq : ω ^ 2 + k ^ 2 = 1 / (P.L * P.C) := by linarith
  have hrc : 1 / (P.R * P.C) = 2 * k := by rw [hk]; field_simp
  have hconst : 1 / P.C * (P.VI / P.R) - 2 * k * P.VI = 0 := by rw [hk]; field_simp; ring
  have hterm : 1 / (ω * P.L * P.C) = (ω ^ 2 + k ^ 2) / ω := by rw [hsq]; field_simp
  rw [hrc]
  calc
    Real.exp (-k * t) * (-k) * (1 / (ω * P.C) * a * Real.sin (ω * t) +
          b * (k / ω * Real.sin (ω * t) - Real.cos (ω * t))) +
        Real.exp (-k * t) * (1 / (ω * P.C) * a * (Real.cos (ω * t) * ω) +
          b * (k / ω * (Real.cos (ω * t) * ω) - -Real.sin (ω * t) * ω))
      = Real.exp (-k * t) * ((a / P.C + 2 * k * b) * Real.cos (ω * t) +
          (b * ((ω ^ 2 + k ^ 2) / ω) - k * a / (ω * P.C) - 2 * k ^ 2 * b / ω) *
            Real.sin (ω * t)) := by
        field_simp; ring
    _ = 1 / P.C * (Real.exp (-k * t) * (a * Real.cos (ω * t) +
          1 / (ω * P.L) * (b + k * P.L * a) * Real.sin (ω * t)) + P.VI / P.R) -
        2 * k * (Real.exp (-k * t) * (1 / (ω * P.C) * a * Real.sin (ω * t) +
          b * (k / ω * Real.sin (ω * t) - Real.cos (ω * t))) + P.VI) := by
        rw [← hterm, hk]; field_simp; ring

/-! ### 2. Stroboscopic Map Composition & Continuity (`\eqref{eq:stroboscopicMap}`) -/

/-- Evolving `(u, v)` under `boostClosedFlow` for period `P.T` yields `boostMapLeft`
(`\eqref{eq:gL}`). -/
theorem boostClosedFlow_period (P : BoostConverter) (u v : ℝ) :
    boostClosedFlow P P.T (u, v) = boostMapLeft P u v := by
  rw [boostClosedFlow_def, boostMapLeft_def]
  ext
  · dsimp only; ring
  · dsimp only

/-- At `t_sw = boostSwitchTime P Iref u`, the inductor current reaches `Iref`. -/
@[simp]
theorem boostClosedFlow_switchTime_fst (P : BoostConverter) (Iref u v : ℝ) :
    (boostClosedFlow P (boostSwitchTime P Iref u) (u, v)).1 = Iref := by
  rw [boostClosedFlow_def, boostSwitchTime_def]; dsimp only
  have hVI : P.VI ≠ 0 := P.hVI.ne'; have hL : P.L ≠ 0 := P.hL.ne'
  field_simp; ring

/-- At `t_sw = boostSwitchTime P Iref u`, the capacitor voltage is `exp(-2 k t_sw) * v`. -/
@[simp]
theorem boostClosedFlow_switchTime_snd (P : BoostConverter) (Iref u v : ℝ) :
    (boostClosedFlow P (boostSwitchTime P Iref u) (u, v)).2 =
      Real.exp (-2 * boostDamping P * boostSwitchTime P Iref u) * v := by
  rw [boostClosedFlow_def, boostDamping_def]; dsimp only
  have hR : P.R ≠ 0 := P.hR.ne'; have hC : P.C ≠ 0 := P.hC.ne'
  congr 2; field_simp

/-- Composing the closed-switch flow up to `t_sw` with the open-switch flow for `T - t_sw`
produces `boostMapRight` (`\eqref{eq:gR}`). -/
theorem boostOpenFlow_comp_boostClosedFlow (P : BoostConverter) (Iref u v : ℝ) :
    boostOpenFlow P (P.T - boostSwitchTime P Iref u)
        (boostClosedFlow P (boostSwitchTime P Iref u) (u, v)) =
      boostMapRight P Iref u v := by
  rw [boostOpenFlow_def, boostClosedFlow_switchTime_fst, boostClosedFlow_switchTime_snd,
    boostMapRight_def]

/-- On the switching manifold `u = boostThreshold P Iref`, the switching time equals `P.T`. -/
@[simp]
theorem boostSwitchTime_at_threshold (P : BoostConverter) (Iref : ℝ) :
    boostSwitchTime P Iref (boostThreshold P Iref) = P.T := by
  rw [boostSwitchTime_def, boostThreshold_def]
  have hVI : P.VI ≠ 0 := P.hVI.ne'; have hL : P.L ≠ 0 := P.hL.ne'
  field_simp; ring

/-- Continuity condition across the switching manifold: `g_R` and `g_L` agree on
`u = boostThreshold P Iref`. -/
theorem boostMapRight_at_threshold (P : BoostConverter) (Iref v : ℝ) :
    boostMapRight P Iref (boostThreshold P Iref) v =
      boostMapLeft P (boostThreshold P Iref) v := by
  rw [boostMapRight_def, boostSwitchTime_at_threshold]; dsimp only
  rw [sub_self, boostMapLeft_def, boostThreshold_def]
  have hR : P.R ≠ 0 := P.hR.ne'; have hC : P.C ≠ 0 := P.hC.ne'
  have harg : -2 * boostDamping P * P.T = -P.T / (P.R * P.C) := by
    rw [boostDamping_def]; field_simp
  ext
  · dsimp only
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, one_mul, add_zero]
    ring
  · dsimp only
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, one_mul, zero_add,
      zero_sub, mul_neg]
    rw [harg]; ring

/-- The piecewise-smooth stroboscopic map `boostStroboscopicMap P Iref` is continuous on `ℝ × ℝ`. -/
theorem continuous_boostStroboscopicMap (P : BoostConverter) (Iref : ℝ) :
    Continuous (boostStroboscopicMap P Iref) := by
  rw [boostStroboscopicMap_def]
  have hL : Continuous fun z : ℝ × ℝ ↦ boostMapLeft P z.1 z.2 := by
    simp only [boostMapLeft_def]; fun_prop
  have hR : Continuous fun z : ℝ × ℝ ↦ boostMapRight P Iref z.1 z.2 := by
    simp only [boostMapRight_def, boostSwitchTime_def]; fun_prop
  refine Continuous.if_le hL hR continuous_fst continuous_const ?_
  intro z hz; rw [hz]; exact (boostMapRight_at_threshold P Iref z.2).symm

@[simp]
lemma boostStroboscopicMap_of_nonpos (P : BoostConverter) (Iref : ℝ) {z : ℝ × ℝ}
    (hz : z.1 ≤ boostThreshold P Iref) :
    boostStroboscopicMap P Iref z = boostMapLeft P z.1 z.2 := by
  simp [boostStroboscopicMap_def, hz]

@[simp]
lemma boostStroboscopicMap_of_pos (P : BoostConverter) (Iref : ℝ) {z : ℝ × ℝ}
    (hz : boostThreshold P Iref < z.1) :
    boostStroboscopicMap P Iref z = boostMapRight P Iref z.1 z.2 := by
  simp [boostStroboscopicMap_def, not_le.mpr hz]

/-- The switching threshold `u_th = I_ref - V_I T / L` satisfies `u_th < I_ref`. -/
theorem boostThreshold_lt_Iref (P : BoostConverter) (Iref : ℝ) :
    boostThreshold P Iref < Iref := by
  rw [boostThreshold_def]
  have hpos : 0 < P.VI * P.T / P.L := div_pos (mul_pos P.hVI P.hT) P.hL
  linarith

/-- `g_L` maps `(u_th, v_0)` onto `(I_ref, exp(-T / (R C)) v_0)`. -/
@[simp]
theorem boostMapLeft_at_threshold (P : BoostConverter) (Iref v0 : ℝ) :
    boostMapLeft P (boostThreshold P Iref) v0 =
      (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) := by
  rw [boostMapLeft_def, boostThreshold_def]
  ext
  · dsimp only; ring
  · rfl

/-- At `(u_th, v_0)`, `boostStroboscopicMap P Iref` evaluates to `(I_ref, exp(-T / (R C)) v_0)`.
-/
theorem boostStroboscopicMap_at_threshold (P : BoostConverter) (Iref v0 : ℝ) :
    boostStroboscopicMap P Iref (boostThreshold P Iref, v0) =
      (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) := by
  rw [boostStroboscopicMap_of_nonpos P Iref le_rfl, boostMapLeft_at_threshold]

/-- At `(I_ref, v_1)`, `boostStroboscopicMap P Iref` evaluates via the open-ended branch `g_R`. -/
theorem boostStroboscopicMap_at_Iref (P : BoostConverter) (Iref v1 : ℝ) :
    boostStroboscopicMap P Iref (Iref, v1) = boostMapRight P Iref Iref v1 :=
  boostStroboscopicMap_of_pos P Iref (boostThreshold_lt_Iref P Iref)

/-- A grazing boundary point `(u_th, v_0)` is a period-2 point (not a fixed point) of
`boostStroboscopicMap P Iref` iff `g_R(I_ref, exp(-T / (R C)) v_0) = (u_th, v_0)`. -/
theorem isPeriodicPt_boostStroboscopicMap_two_threshold_iff (P : BoostConverter)
    (Iref v0 : ℝ) :
    (Function.IsPeriodicPt (boostStroboscopicMap P Iref) 2 (boostThreshold P Iref, v0) ∧
      ¬ Function.IsFixedPt (boostStroboscopicMap P Iref) (boostThreshold P Iref, v0)) ↔
    boostMapRight P Iref Iref (Real.exp (-P.T / (P.R * P.C)) * v0) =
      (boostThreshold P Iref, v0) := by
  have hnotfix : ¬ Function.IsFixedPt (boostStroboscopicMap P Iref)
      (boostThreshold P Iref, v0) := by
    intro hfix
    have h1 := congrArg Prod.fst hfix
    rw [boostStroboscopicMap_at_threshold] at h1
    exact (boostThreshold_lt_Iref P Iref).ne' h1
  constructor
  · rintro ⟨hper, _⟩
    have h2 : (boostStroboscopicMap P Iref)^[2] (boostThreshold P Iref, v0) =
        (boostThreshold P Iref, v0) := hper
    rw [Function.iterate_succ_apply', Function.iterate_one,
      boostStroboscopicMap_at_threshold, boostStroboscopicMap_at_Iref] at h2
    exact h2
  · intro hgraz
    refine ⟨?_, hnotfix⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, boostStroboscopicMap_at_threshold, boostStroboscopicMap_at_Iref]
    exact hgraz

/-! ### 3. Analytical Jacobians & Non-Invertibility (`\eqref{eq:secondIterate}`) -/

/-- Continuous linear map on `ℝ × ℝ` represented by a `2 × 2` real matrix `M`. -/
def matrixToLinearMap2 (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma linearMap2_eq_iff (a11 a12 a21 a22 b11 b12 b21 b22 : ℝ) :
    ((a11 • ContinuousLinearMap.fst ℝ ℝ ℝ + a12 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (a21 • ContinuousLinearMap.fst ℝ ℝ ℝ + a22 • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
    ((b11 • ContinuousLinearMap.fst ℝ ℝ ℝ + b12 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (b21 • ContinuousLinearMap.fst ℝ ℝ ℝ + b22 • ContinuousLinearMap.snd ℝ ℝ ℝ)) ↔
    a11 = b11 ∧ a12 = b12 ∧ a21 = b21 ∧ a22 = b22 := by
  constructor
  · intro h
    have h10 := DFunLike.congr_fun h (1, 0)
    have h01 := DFunLike.congr_fun h (0, 1)
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, Prod.mk.injEq] at h10 h01
    exact ⟨h10.1, h01.1, h10.2, h01.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma matrixToLinearMap2_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixToLinearMap2 (A * B) = (matrixToLinearMap2 A).comp (matrixToLinearMap2 B) := by
  refine DFunLike.ext _ _ fun ⟨x, y⟩ ↦ ?_
  simp only [matrixToLinearMap2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

/-- Jacobian matrix `Dg_L = [[1, 0], [0, exp(-T / (R C))]]` of the left stroboscopic map. -/
def boostLeftJacobian (P : BoostConverter) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then 0 else Real.exp (-P.T / (P.R * P.C)))

@[simp]
lemma boostLeftJacobian_apply (P : BoostConverter) (i j : Fin 2) :
    boostLeftJacobian P i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then 0 else Real.exp (-P.T / (P.R * P.C))) := by
  delta boostLeftJacobian; rfl

/-- Right Jacobian matrix `Dg_R` evaluated at `(u_th, v_0)` on the switching manifold. -/
def boostRightJacobianAtThreshold (P : BoostConverter) (Iref v0 : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let v1 := Real.exp (-P.T / (P.R * P.C)) * v0
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 - v1 / P.VI else 0)
    else (if j = 0 then (P.L / (P.VI * P.C)) * Iref else Real.exp (-P.T / (P.R * P.C)))

@[simp]
lemma boostRightJacobianAtThreshold_apply (P : BoostConverter) (Iref v0 : ℝ) (i j : Fin 2) :
    boostRightJacobianAtThreshold P Iref v0 i j =
      let v1 := Real.exp (-P.T / (P.R * P.C)) * v0
      if i = 0 then (if j = 0 then 1 - v1 / P.VI else 0)
      else (if j = 0 then (P.L / (P.VI * P.C)) * Iref else Real.exp (-P.T / (P.R * P.C))) := by
  delta boostRightJacobianAtThreshold; rfl

/-- Fundamental matrix `exp(t A_open)` of the open-switch linear system (`\eqref{eq:openODEs}`). -/
def boostOpenFlowJacobian (P : BoostConverter) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let k := boostDamping P
  let ω := boostFreq P
  Matrix.of fun i j ↦
    Real.exp (-k * t) *
      if i = 0 then
        (if j = 0 then Real.cos (ω * t) + (k / ω) * Real.sin (ω * t)
         else (-1 / (ω * P.L)) * Real.sin (ω * t))
      else
        (if j = 0 then (1 / (ω * P.C)) * Real.sin (ω * t)
         else Real.cos (ω * t) - (k / ω) * Real.sin (ω * t))

@[simp]
lemma boostOpenFlowJacobian_apply (P : BoostConverter) (t : ℝ) (i j : Fin 2) :
    boostOpenFlowJacobian P t i j =
      let k := boostDamping P
      let ω := boostFreq P
      Real.exp (-k * t) *
        if i = 0 then
          (if j = 0 then Real.cos (ω * t) + (k / ω) * Real.sin (ω * t)
           else (-1 / (ω * P.L)) * Real.sin (ω * t))
        else
          (if j = 0 then (1 / (ω * P.C)) * Real.sin (ω * t)
           else Real.cos (ω * t) - (k / ω) * Real.sin (ω * t)) := by
  delta boostOpenFlowJacobian; rfl

/-- Right Jacobian matrix `Dg_R` evaluated at `(I_ref, v_1)` where `v_1 = exp(-T / (R C)) v_0`. -/
def boostRightJacobianAtIref (P : BoostConverter) (Iref v0 : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let v1 := Real.exp (-P.T / (P.R * P.C)) * v0
  boostOpenFlowJacobian P P.T *
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - v1 / P.VI else 0)
      else (if j = 0 then (P.L / (P.VI * P.C)) * Iref else 1)

/-- Fréchet derivative of `boostMapLeft P` at every `z : ℝ × ℝ`. -/
theorem hasFDerivAt_boostMapLeft (P : BoostConverter) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ boostMapLeft P w.1 w.2)
      (matrixToLinearMap2 (boostLeftJacobian P)) z := by
  have hf1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hf2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hfn : (fun w : ℝ × ℝ ↦ boostMapLeft P w.1 w.2) = fun w ↦
      (1 * w.1 + 0 * w.2 + P.VI * P.T / P.L,
       0 * w.1 + Real.exp (-P.T / (P.R * P.C)) * w.2) := by
    ext w <;> simp [boostMapLeft_def]
  rw [hfn]
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ 1 * w.1 + 0 * w.2 + P.VI * P.T / P.L)
      (boostLeftJacobian P 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       boostLeftJacobian P 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    simpa [boostLeftJacobian_apply] using
      ((hf1.const_mul (1 : ℝ)).add (hf2.const_mul (0 : ℝ))).add_const (P.VI * P.T / P.L)
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ 0 * w.1 + Real.exp (-P.T / (P.R * P.C)) * w.2)
      (boostLeftJacobian P 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       boostLeftJacobian P 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    simpa [boostLeftJacobian_apply] using hf2.const_mul (Real.exp (-P.T / (P.R * P.C)))
  exact h1.prodMk h2

/-- General Fréchet derivative of `boostMapRight P Iref` at any `(u, v) : ℝ × ℝ`. -/
private lemma hasFDerivAt_boostMapRight_general (P : BoostConverter) (Iref : ℝ)
    (z : ℝ × ℝ) :
    let k := boostDamping P; let ω := boostFreq P
    let tsw := boostSwitchTime P Iref z.1; let t := P.T - tsw
    let a := Iref - P.VI / P.R; let e2 := Real.exp (-2 * k * tsw)
    let b := P.VI - e2 * z.2; let ek := Real.exp (-k * t)
    let c := Real.cos (ω * t); let s := Real.sin (ω * t)
    let dt_du := P.L / P.VI; let db_du := -(2 * k * P.L / P.VI) * e2 * z.2; let db_dv := -e2
    let dg1_dt := ek * (-k * (a * c + (1 / (ω * P.L)) * (b + k * P.L * a) * s) +
      (-a * ω * s + (1 / (ω * P.L)) * (b + k * P.L * a) * (c * ω)))
    let dg1_db := ek * ((1 / (ω * P.L)) * s)
    let dg2_dt := ek * (-k * ((1 / (ω * P.C)) * a * s + b * ((k / ω) * s - c)) +
      ((1 / (ω * P.C)) * a * (c * ω) + b * ((k / ω) * (c * ω) + s * ω)))
    let dg2_db := ek * ((k / ω) * s - c)
    HasFDerivAt (fun w : ℝ × ℝ ↦ boostMapRight P Iref w.1 w.2)
      (((dg1_dt * dt_du + dg1_db * db_du) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (dg1_db * db_dv) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((dg2_dt * dt_du + dg2_db * db_du) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (dg2_db * db_dv) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  intro k ω tsw t a e2 b ek c s dt_du db_du db_dv dg1_dt dg1_db dg2_dt dg2_db
  have hfz1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hfz2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have htsw : HasFDerivAt (fun w : ℝ × ℝ ↦ boostSwitchTime P Iref w.1)
      ((-P.L / P.VI) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have hfn : (fun w : ℝ × ℝ ↦ boostSwitchTime P Iref w.1) =
        fun w ↦ (P.L / P.VI) * Iref + (-P.L / P.VI) * w.1 := by
      ext w; rw [boostSwitchTime_def]; ring
    rw [hfn]; exact (hfz1.const_mul (-P.L / P.VI)).const_add _
  have ht : HasFDerivAt (fun w : ℝ × ℝ ↦ P.T - boostSwitchTime P Iref w.1)
      (dt_du • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    refine ((hasFDerivAt_const P.T z).sub htsw).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; simp [dt_du]; ring
  have he2 : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.exp (-2 * k * boostSwitchTime P Iref w.1))
      ((e2 * (-2 * k * (-P.L / P.VI))) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have hd1 : HasDerivAt (fun x ↦ Real.exp (-2 * k * x)) (e2 * (-2 * k)) tsw := by
      simpa [e2] using ((hasDerivAt_id tsw).const_mul (-2 * k)).exp
    refine (hd1.comp_hasFDerivAt z htsw).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; simp [smul_apply, smul_eq_mul]; ring
  have hb : HasFDerivAt (fun w : ℝ × ℝ ↦
      P.VI - Real.exp (-2 * k * boostSwitchTime P Iref w.1) * w.2)
      (db_du • ContinuousLinearMap.fst ℝ ℝ ℝ + db_dv • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    refine ((hasFDerivAt_const P.VI z).sub (he2.mul hfz2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; simp [db_du, db_dv, e2]; ring
  have hexp_t : HasDerivAt (fun τ ↦ Real.exp (-k * τ)) (ek * (-k)) t := by
    simpa [ek] using ((hasDerivAt_id t).const_mul (-k)).exp
  have hcos_t : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-s * ω) t := by
    simpa [s] using ((hasDerivAt_id t).const_mul ω).cos
  have hsin_t : HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (c * ω) t := by
    simpa [c] using ((hasDerivAt_id t).const_mul ω).sin
  have hfp1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, b) :=
    hasFDerivAt_fst
  have hfp2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, b) :=
    hasFDerivAt_snd
  let g1 : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-k * p.1) * (a * Real.cos (ω * p.1) +
      (1 / (ω * P.L)) * (p.2 + k * P.L * a) * Real.sin (ω * p.1)) + P.VI / P.R
  have hg1 : HasFDerivAt g1
      (dg1_dt • ContinuousLinearMap.fst ℝ ℝ ℝ + dg1_db • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, b) := by
    have h4 := ((hexp_t.comp_hasFDerivAt (t, b) hfp1).mul
      (((hcos_t.comp_hasFDerivAt (t, b) hfp1).const_mul a).add
        (((hfp2.add_const (k * P.L * a)).const_mul (1 / (ω * P.L))).mul
          (hsin_t.comp_hasFDerivAt (t, b) hfp1)))).add_const (P.VI / P.R)
    refine h4.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dτ, dβ⟩ ↦ ?_
    simp only [dg1_dt, dg1_db, ek, c, s, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  let g2 : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-k * p.1) * ((1 / (ω * P.C)) * a * Real.sin (ω * p.1) +
      p.2 * ((k / ω) * Real.sin (ω * p.1) - Real.cos (ω * p.1))) + P.VI
  have hg2 : HasFDerivAt (𝕜 := ℝ) g2
      (dg2_dt • ContinuousLinearMap.fst ℝ ℝ ℝ + dg2_db • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, b) := by
    have h3b1 := (hsin_t.comp_hasFDerivAt (t, b) hfp1).const_mul (k / ω)
    have h3b2 := hcos_t.comp_hasFDerivAt (t, b) hfp1
    have h4 := ((hexp_t.comp_hasFDerivAt (t, b) hfp1).mul
      (((hsin_t.comp_hasFDerivAt (t, b) hfp1).const_mul ((1 / (ω * P.C)) * a)).add
        (hfp2.mul (h3b1.sub h3b2)))).add_const P.VI
    refine h4.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dτ, dβ⟩ ↦ ?_
    simp only [dg2_dt, dg2_db, ek, c, s, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Function.comp_apply, sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hprod := (hg1.comp z (ht.prodMk hb)).prodMk (hg2.comp z (ht.prodMk hb))
  have hfn : (fun w : ℝ × ℝ ↦ boostMapRight P Iref w.1 w.2) =
      fun w ↦ (g1 (P.T - boostSwitchTime P Iref w.1,
        P.VI - Real.exp (-2 * k * boostSwitchTime P Iref w.1) * w.2),
       g2 (P.T - boostSwitchTime P Iref w.1,
        P.VI - Real.exp (-2 * k * boostSwitchTime P Iref w.1) * w.2)) := by
    ext w <;> rw [boostMapRight_def]
  rw [hfn]
  refine hprod.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-- Fréchet derivative of `boostMapRight P Iref` at `(boostThreshold P Iref, v0)`. -/
theorem hasFDerivAt_boostMapRight_at_threshold (P : BoostConverter) (Iref v0 : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ boostMapRight P Iref w.1 w.2)
      (matrixToLinearMap2 (boostRightJacobianAtThreshold P Iref v0))
      (boostThreshold P Iref, v0) := by
  have hgen := hasFDerivAt_boostMapRight_general P Iref (boostThreshold P Iref, v0)
  dsimp only at hgen
  refine hgen.congr_fderiv ?_
  have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
  have hL : P.L ≠ 0 := P.hL.ne'; have hC : P.C ≠ 0 := P.hC.ne'
  have hR : P.R ≠ 0 := P.hR.ne'; have hVI : P.VI ≠ 0 := P.hVI.ne'
  have hk : boostDamping P = 1 / (2 * P.R * P.C) := boostDamping_def P
  have hearg : -2 * boostDamping P * P.T = -P.T / (P.R * P.C) := by rw [hk]; field_simp
  simp only [matrixToLinearMap2, boostRightJacobianAtThreshold_apply,
    boostSwitchTime_at_threshold, sub_self, mul_zero, Real.exp_zero, Real.cos_zero,
    Real.sin_zero, ↓reduceIte, one_ne_zero]
  rw [linearMap2_eq_iff, hearg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · ring
  · rw [hk]; field_simp; ring
  · ring

/-- Fréchet derivative of `boostMapRight P Iref` at `(Iref, exp(-T / (R C)) * v0)`. -/
theorem hasFDerivAt_boostMapRight_at_Iref (P : BoostConverter) (Iref v0 : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ boostMapRight P Iref w.1 w.2)
      (matrixToLinearMap2 (boostRightJacobianAtIref P Iref v0))
      (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) := by
  have hgen := hasFDerivAt_boostMapRight_general P Iref
    (Iref, Real.exp (-P.T / (P.R * P.C)) * v0)
  dsimp only at hgen
  refine hgen.congr_fderiv ?_
  have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
  have hL : P.L ≠ 0 := P.hL.ne'; have hC : P.C ≠ 0 := P.hC.ne'
  have hR : P.R ≠ 0 := P.hR.ne'; have hVI : P.VI ≠ 0 := P.hVI.ne'
  have hk : boostDamping P = 1 / (2 * P.R * P.C) := boostDamping_def P
  have hω2 : boostFreq P ^ 2 = 1 / (P.L * P.C) - boostDamping P ^ 2 := boostFreq_sq P
  have hpos : boostFreq P ^ 2 + boostDamping P ^ 2 ≠ 0 := by
    have hsq : boostFreq P ^ 2 + boostDamping P ^ 2 = 1 / (P.L * P.C) := by linarith
    rw [hsq]; exact one_div_ne_zero (mul_ne_zero hL hC)
  have hk_ne : boostDamping P ≠ 0 := by
    rw [hk]; exact one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hR) hC)
  have hR_eq : P.R = 1 / (2 * boostDamping P * P.C) := by
    calc P.R = 1 / (2 * (1 / (2 * P.R * P.C)) * P.C) := by field_simp
      _ = 1 / (2 * boostDamping P * P.C) := by rw [hk]
  have hC_eq : P.C = 1 / (P.L * (boostFreq P ^ 2 + boostDamping P ^ 2)) := by
    have hsq : boostFreq P ^ 2 + boostDamping P ^ 2 = 1 / (P.L * P.C) := by linarith
    calc P.C = 1 / (P.L * (1 / (P.L * P.C))) := by field_simp
      _ = 1 / (P.L * (boostFreq P ^ 2 + boostDamping P ^ 2)) := by rw [hsq]
  have htsw0 : boostSwitchTime P Iref Iref = 0 := by rw [boostSwitchTime_def]; ring
  simp only [matrixToLinearMap2, boostRightJacobianAtIref, boostOpenFlowJacobian_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, htsw0, sub_zero, mul_zero,
    Real.exp_zero, one_mul, ↓reduceIte, one_ne_zero]
  rw [linearMap2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR_eq, hC_eq]; field_simp; ring
  · field_simp; ring
  · rw [hR_eq, hC_eq]; field_simp; ring
  · field_simp; ring

/-- Determinant of `Dg_L` is `exp(-T / (R C))`. -/
@[simp]
theorem det_boostLeftJacobian (P : BoostConverter) :
    Matrix.det (boostLeftJacobian P) = Real.exp (-P.T / (P.R * P.C)) := by
  simp [Matrix.det_fin_two]

/-- `Dg_L` is everywhere orientation-preserving (`det Dg_L > 0`). -/
theorem det_boostLeftJacobian_pos (P : BoostConverter) :
    0 < Matrix.det (boostLeftJacobian P) := by
  rw [det_boostLeftJacobian]; exact Real.exp_pos _

/-- Determinant of `Dg_R` at `(u_th, v_0)` is `(1 - v_1 / V_I) exp(-T / (R C))`. -/
theorem det_boostRightJacobianAtThreshold (P : BoostConverter) (Iref v0 : ℝ) :
    Matrix.det (boostRightJacobianAtThreshold P Iref v0) =
      (1 - Real.exp (-P.T / (P.R * P.C)) * v0 / P.VI) * Real.exp (-P.T / (P.R * P.C)) := by
  simp [Matrix.det_fin_two]

/-- Non-invertibility / orientation reversal of `Dg_R` whenever `V_I < exp(-T / (R C)) v_0`:
`det Dg_R < 0 < det Dg_L`. -/
theorem det_boostRightJacobianAtThreshold_neg (P : BoostConverter) (Iref v0 : ℝ)
    (hv : P.VI < Real.exp (-P.T / (P.R * P.C)) * v0) :
    Matrix.det (boostRightJacobianAtThreshold P Iref v0) < 0 := by
  rw [det_boostRightJacobianAtThreshold]
  have h1 : 1 - Real.exp (-P.T / (P.R * P.C)) * v0 / P.VI < 0 := by
    have := (one_lt_div P.hVI).mpr hv; linarith
  exact mul_neg_of_neg_of_pos h1 (Real.exp_pos _)

/-- Determinant of `exp(t A_open)` equals `exp(-2 k t)`. -/
theorem det_boostOpenFlowJacobian (P : BoostConverter) (t : ℝ) :
    Matrix.det (boostOpenFlowJacobian P t) = Real.exp (-2 * boostDamping P * t) := by
  have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
  have hL : P.L ≠ 0 := P.hL.ne'; have hC : P.C ≠ 0 := P.hC.ne'
  have hω2 : boostFreq P ^ 2 = 1 / (P.L * P.C) - boostDamping P ^ 2 := boostFreq_sq P
  simp only [Matrix.det_fin_two, boostOpenFlowJacobian_apply, ↓reduceIte]
  have hsq : 1 / (P.L * P.C) = boostFreq P ^ 2 + boostDamping P ^ 2 := by linarith
  have hC_eq : P.C = 1 / (P.L * (boostFreq P ^ 2 + boostDamping P ^ 2)) := by
    have hpos : boostFreq P ^ 2 + boostDamping P ^ 2 ≠ 0 := by
      rw [← hsq]; exact one_div_ne_zero (mul_ne_zero hL hC)
    calc P.C = 1 / (P.L * (1 / (P.L * P.C))) := by field_simp
      _ = 1 / (P.L * (boostFreq P ^ 2 + boostDamping P ^ 2)) := by rw [hsq]
  calc
    Real.exp (-boostDamping P * t) *
        (Real.cos (boostFreq P * t) +
          boostDamping P / boostFreq P * Real.sin (boostFreq P * t)) *
      (Real.exp (-boostDamping P * t) *
        (Real.cos (boostFreq P * t) -
          boostDamping P / boostFreq P * Real.sin (boostFreq P * t))) -
      Real.exp (-boostDamping P * t) *
        (-1 / (boostFreq P * P.L) * Real.sin (boostFreq P * t)) *
        (Real.exp (-boostDamping P * t) *
          (1 / (boostFreq P * P.C) * Real.sin (boostFreq P * t)))
      = (Real.exp (-boostDamping P * t) * Real.exp (-boostDamping P * t)) *
          (Real.cos (boostFreq P * t) ^ 2 + Real.sin (boostFreq P * t) ^ 2) := by
        rw [hC_eq]; field_simp; ring
    _ = Real.exp (-2 * boostDamping P * t) := by
        rw [Real.cos_sq_add_sin_sq, mul_one, ← Real.exp_add]; congr 2; ring

/-- Determinant of `Dg_R` at `(I_ref, v_1)` is `(1 - v_1 / V_I) exp(-T / (R C))`. -/
theorem det_boostRightJacobianAtIref (P : BoostConverter) (Iref v0 : ℝ) :
    Matrix.det (boostRightJacobianAtIref P Iref v0) =
      (1 - Real.exp (-P.T / (P.R * P.C)) * v0 / P.VI) * Real.exp (-P.T / (P.R * P.C)) := by
  rw [boostRightJacobianAtIref, Matrix.det_mul, det_boostOpenFlowJacobian]
  have hR : P.R ≠ 0 := P.hR.ne'; have hC : P.C ≠ 0 := P.hC.ne'
  have harg : -2 * boostDamping P * P.T = -P.T / (P.R * P.C) := by
    rw [boostDamping_def]; field_simp
  rw [harg]; simp [Matrix.det_fin_two, mul_comm]

/-- Second-iterate Jacobian `D(g_R ∘ g_R)` at `(I_ref, v_1)` (`\eqref{eq:secondIterate}`). -/
def boostRRJacobian (P : BoostConverter) (Iref v0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  boostRightJacobianAtThreshold P Iref v0 * boostRightJacobianAtIref P Iref v0

/-- Second-iterate Jacobian `D(g_R ∘ g_R)` at the grazing boundary point `(u_th, v_0)`
(`\eqref{eq:secondIterate}`). -/
def boostRRJacobianAtThreshold (P : BoostConverter) (Iref v0 : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  boostRightJacobianAtIref P Iref v0 * boostRightJacobianAtThreshold P Iref v0

/-- Second-iterate Jacobian `D(g_R ∘ g_L)` at `(u_th, v_0)` (`\eqref{eq:secondIterate}`). -/
def boostRLJacobian (P : BoostConverter) (Iref v0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  boostRightJacobianAtIref P Iref v0 * boostLeftJacobian P

/-- Left BCNF trace `τ_L = tr D(g_R ∘ g_R)` at the grazing `RR`-cycle. -/
def tauLBoost (P : BoostConverter) (Iref v0 : ℝ) : ℝ :=
  Matrix.trace (boostRRJacobian P Iref v0)

/-- Left BCNF determinant `δ_L = det D(g_R ∘ g_R)` at the grazing `RR`-cycle. -/
def deltaLBoost (P : BoostConverter) (Iref v0 : ℝ) : ℝ :=
  Matrix.det (boostRRJacobian P Iref v0)

/-- Right BCNF trace `τ_R = tr D(g_R ∘ g_L)` at the grazing `RR`-cycle. -/
def tauRBoost (P : BoostConverter) (Iref v0 : ℝ) : ℝ :=
  Matrix.trace (boostRLJacobian P Iref v0)

/-- Right BCNF determinant `δ_R = det D(g_R ∘ g_L)` at the grazing `RR`-cycle. -/
def deltaRBoost (P : BoostConverter) (Iref v0 : ℝ) : ℝ :=
  Matrix.det (boostRLJacobian P Iref v0)

@[simp]
theorem trace_boostRRJacobianAtThreshold (P : BoostConverter) (Iref v0 : ℝ) :
    Matrix.trace (boostRRJacobianAtThreshold P Iref v0) = tauLBoost P Iref v0 := by
  rw [boostRRJacobianAtThreshold, tauLBoost, boostRRJacobian, Matrix.trace_mul_comm]

@[simp]
theorem det_boostRRJacobianAtThreshold (P : BoostConverter) (Iref v0 : ℝ) :
    Matrix.det (boostRRJacobianAtThreshold P Iref v0) = deltaLBoost P Iref v0 := by
  rw [boostRRJacobianAtThreshold, deltaLBoost, boostRRJacobian,
    Matrix.det_mul, Matrix.det_mul, mul_comm]

/-- `D(g_R ∘ g_R)(u_th, v_0)` and `D(g_R ∘ g_L)(u_th, v_0)` share identical second columns along
the switching manifold `u = u_th`. -/
theorem boostRRJacobianAtThreshold_col_one (P : BoostConverter) (Iref v0 : ℝ) (i : Fin 2) :
    boostRRJacobianAtThreshold P Iref v0 i 1 = boostRLJacobian P Iref v0 i 1 := by
  rw [boostRRJacobianAtThreshold, boostRLJacobian]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, boostRightJacobianAtThreshold_apply,
    boostLeftJacobian_apply, one_ne_zero, ↓reduceIte]

/-- Explicit `(1, 2)` entry `a_{12}` of `D(g_R ∘ g_R)` and `D(g_R ∘ g_L)` at `(u_th, v_0)`. -/
theorem boostRLJacobian_zero_one (P : BoostConverter) (Iref v0 : ℝ) :
    boostRLJacobian P Iref v0 0 1 =
      Real.exp (-boostDamping P * P.T) *
        (-1 / (boostFreq P * P.L) * Real.sin (boostFreq P * P.T)) *
        Real.exp (-P.T / (P.R * P.C)) := by
  simp only [boostRLJacobian, boostRightJacobianAtIref, boostOpenFlowJacobian_apply,
    boostLeftJacobian_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    one_ne_zero, ↓reduceIte]
  ring

/-- The shared off-diagonal coordinate coupling `a_{12}` is non-zero iff `sin(ω T) ≠ 0`. -/
theorem boostRLJacobian_zero_one_ne_zero_iff (P : BoostConverter) (Iref v0 : ℝ) :
    boostRLJacobian P Iref v0 0 1 ≠ 0 ↔ Real.sin (boostFreq P * P.T) ≠ 0 := by
  rw [boostRLJacobian_zero_one]
  have he2 : Real.exp (-P.T / (P.R * P.C)) ≠ 0 := Real.exp_ne_zero _
  have hc : (-1 : ℝ) / (boostFreq P * P.L) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (boostFreq_pos P).ne' P.hL.ne')
  simp [he2, hc]

/-- Chain rule for `g_R ∘ g_R` at the grazing orbit point `(I_ref, v_1)`. -/
theorem hasFDerivAt_boostMapRight_comp_right (P : BoostConverter) (Iref v0 : ℝ)
    (hgraz : boostMapRight P Iref Iref (Real.exp (-P.T / (P.R * P.C)) * v0) =
      (boostThreshold P Iref, v0)) :
    HasFDerivAt (fun w : ℝ × ℝ ↦
        boostMapRight P Iref (boostMapRight P Iref w.1 w.2).1 (boostMapRight P Iref w.1 w.2).2)
      (matrixToLinearMap2 (boostRRJacobian P Iref v0))
      (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) := by
  have h1 := hasFDerivAt_boostMapRight_at_threshold P Iref v0
  rw [← hgraz] at h1
  have h2 := hasFDerivAt_boostMapRight_at_Iref P Iref v0
  rw [boostRRJacobian, matrixToLinearMap2_mul]
  exact h1.comp (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) h2

/-- Chain rule for `g_R ∘ g_R` at the grazing boundary point `(u_th, v_0)`. -/
theorem hasFDerivAt_boostMapRight_comp_right_at_threshold (P : BoostConverter)
    (Iref v0 : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦
        boostMapRight P Iref (boostMapRight P Iref w.1 w.2).1
          (boostMapRight P Iref w.1 w.2).2)
      (matrixToLinearMap2 (boostRRJacobianAtThreshold P Iref v0))
      (boostThreshold P Iref, v0) := by
  have hRth : boostMapRight P Iref (boostThreshold P Iref) v0 =
      (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) := by
    rw [boostMapRight_at_threshold, boostMapLeft_at_threshold]
  have h1 := hasFDerivAt_boostMapRight_at_Iref P Iref v0
  rw [← hRth] at h1
  have h2 := hasFDerivAt_boostMapRight_at_threshold P Iref v0
  rw [boostRRJacobianAtThreshold, matrixToLinearMap2_mul]
  exact h1.comp (boostThreshold P Iref, v0) h2

/-- Chain rule for `g_R ∘ g_L` at the grazing boundary point `(u_th, v_0)`. -/
theorem hasFDerivAt_boostMapRight_comp_left (P : BoostConverter) (Iref v0 : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦
        boostMapRight P Iref (boostMapLeft P w.1 w.2).1 (boostMapLeft P w.1 w.2).2)
      (matrixToLinearMap2 (boostRLJacobian P Iref v0))
      (boostThreshold P Iref, v0) := by
  have hL : boostMapLeft P (boostThreshold P Iref) v0 =
      (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) :=
    boostMapLeft_at_threshold P Iref v0
  have h1 := hasFDerivAt_boostMapRight_at_Iref P Iref v0
  rw [← hL] at h1
  have h2 := hasFDerivAt_boostMapLeft P (boostThreshold P Iref, v0)
  rw [boostRLJacobian, matrixToLinearMap2_mul]
  exact h1.comp (boostThreshold P Iref, v0) h2

/-- Closed-form expression for `δ_L = det D(g_R ∘ g_R)`. -/
theorem deltaLBoost_eq (P : BoostConverter) (Iref v0 : ℝ) :
    deltaLBoost P Iref v0 =
      ((1 - Real.exp (-P.T / (P.R * P.C)) * v0 / P.VI) * Real.exp (-P.T / (P.R * P.C))) ^ 2 := by
  rw [deltaLBoost, boostRRJacobian, Matrix.det_mul, det_boostRightJacobianAtThreshold,
    det_boostRightJacobianAtIref, sq]

/-- `δ_L > 0` whenever `v_1 ≠ V_I`. -/
theorem deltaLBoost_pos (P : BoostConverter) (Iref v0 : ℝ)
    (hv : Real.exp (-P.T / (P.R * P.C)) * v0 ≠ P.VI) :
    0 < deltaLBoost P Iref v0 := by
  rw [deltaLBoost_eq]
  refine sq_pos_of_ne_zero (mul_ne_zero (fun h0 ↦ hv ?_) (Real.exp_ne_zero _))
  have hVI : P.VI ≠ 0 := P.hVI.ne'
  have : Real.exp (-P.T / (P.R * P.C)) * v0 / P.VI = 1 := by linarith
  exact (div_eq_one_iff_eq hVI).mp this

/-- Closed-form expression for `δ_R = det D(g_R ∘ g_L)`. -/
theorem deltaRBoost_eq (P : BoostConverter) (Iref v0 : ℝ) :
    deltaRBoost P Iref v0 =
      (1 - Real.exp (-P.T / (P.R * P.C)) * v0 / P.VI) * Real.exp (-P.T / (P.R * P.C)) ^ 2 := by
  rw [deltaRBoost, boostRLJacobian, Matrix.det_mul, det_boostRightJacobianAtIref,
    det_boostLeftJacobian]
  ring

/-- `δ_R < 0` whenever `V_I < exp(-T / (R C)) v_0`, placing `(δ_L, δ_R)` in `Q_4`. -/
theorem deltaRBoost_neg (P : BoostConverter) (Iref v0 : ℝ)
    (hv : P.VI < Real.exp (-P.T / (P.R * P.C)) * v0) :
    deltaRBoost P Iref v0 < 0 := by
  rw [deltaRBoost_eq]
  have h1 : 1 - Real.exp (-P.T / (P.R * P.C)) * v0 / P.VI < 0 := by
    have := (one_lt_div P.hVI).mpr hv; linarith
  exact mul_neg_of_neg_of_pos h1 (sq_pos_of_pos (Real.exp_pos _))

/-- Closed-form expression for `τ_L = tr D(g_R ∘ g_R)` at the grazing `RR`-cycle. -/
theorem tauLBoost_eq (P : BoostConverter) (Iref v0 : ℝ) :
    let k := boostDamping P
    let ω := boostFreq P
    let e1 := Real.exp (-k * P.T)
    let e2 := Real.exp (-P.T / (P.R * P.C))
    let cw := Real.cos (ω * P.T)
    let sw := Real.sin (ω * P.T) / ω
    let b11 := 1 - e2 * v0 / P.VI
    let b21 := (P.L / (P.VI * P.C)) * Iref
    tauLBoost P Iref v0 =
      e1 * (cw + k * sw) * b11 ^ 2 - e1 * (1 / P.L) * sw * (b21 * (b11 + 1)) -
        e1 * (k * sw - cw) * e2 := by
  intro k ω e1 e2 cw sw b11 b21
  have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
  dsimp only [b11, b21, e2, e1, cw, sw, k, ω]
  simp only [tauLBoost, boostRRJacobian, boostRightJacobianAtThreshold_apply,
    boostRightJacobianAtIref, boostOpenFlowJacobian_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  field_simp; ring

/-- Closed-form expression for `τ_R = tr D(g_R ∘ g_L)` at the grazing `RR`-cycle. -/
theorem tauRBoost_eq (P : BoostConverter) (Iref v0 : ℝ) :
    let k := boostDamping P
    let ω := boostFreq P
    let e1 := Real.exp (-k * P.T)
    let e2 := Real.exp (-P.T / (P.R * P.C))
    let cw := Real.cos (ω * P.T)
    let sw := Real.sin (ω * P.T) / ω
    let b11 := 1 - e2 * v0 / P.VI
    let b21 := (P.L / (P.VI * P.C)) * Iref
    tauRBoost P Iref v0 =
      e1 * (cw + k * sw) * b11 - e1 * (1 / P.L) * sw * b21 - e1 * (k * sw - cw) * e2 := by
  intro k ω e1 e2 cw sw b11 b21
  have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
  dsimp only [b11, b21, e2, e1, cw, sw, k, ω]
  simp only [tauRBoost, boostRLJacobian, boostLeftJacobian_apply,
    boostRightJacobianAtIref, boostOpenFlowJacobian_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  field_simp; ring

/-! ### 4. Second-Iterate BCB Map & Normalizing Conjugacy (`\eqref{eq:secondIterate}`) -/

/-- Piecewise second-iterate map `f` (`\eqref{eq:secondIterate}`) valid near `(u_th, v_0)`:
`g_R ∘ g_L` for `u ≤ u_th` and `g_R ∘ g_R` for `u > u_th` (continuous at `u = u_th`). -/
def boostSecondIterate (P : BoostConverter) (Iref : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z.1 ≤ boostThreshold P Iref then
    boostMapRight P Iref (boostMapLeft P z.1 z.2).1 (boostMapLeft P z.1 z.2).2
  else
    boostMapRight P Iref (boostMapRight P Iref z.1 z.2).1 (boostMapRight P Iref z.1 z.2).2

lemma boostSecondIterate_def (P : BoostConverter) (Iref : ℝ) (z : ℝ × ℝ) :
    boostSecondIterate P Iref z =
      if z.1 ≤ boostThreshold P Iref then
        boostMapRight P Iref (boostMapLeft P z.1 z.2).1 (boostMapLeft P z.1 z.2).2
      else
        boostMapRight P Iref (boostMapRight P Iref z.1 z.2).1
          (boostMapRight P Iref z.1 z.2).2 := by
  delta boostSecondIterate; rfl

/-- The second-iterate map `boostSecondIterate P Iref` is continuous across the switching
manifold `u = boostThreshold P Iref`. -/
theorem continuous_boostSecondIterate (P : BoostConverter) (Iref : ℝ) :
    Continuous (boostSecondIterate P Iref) := by
  rw [funext (boostSecondIterate_def P Iref)]
  have hL1 : Continuous fun z : ℝ × ℝ ↦ boostMapLeft P z.1 z.2 := by
    simp only [boostMapLeft_def]; fun_prop
  have hR1 : Continuous fun z : ℝ × ℝ ↦ boostMapRight P Iref z.1 z.2 := by
    simp only [boostMapRight_def, boostSwitchTime_def]; fun_prop
  have hL : Continuous fun z : ℝ × ℝ ↦
      boostMapRight P Iref (boostMapLeft P z.1 z.2).1 (boostMapLeft P z.1 z.2).2 :=
    hR1.comp hL1
  have hR : Continuous fun z : ℝ × ℝ ↦
      boostMapRight P Iref (boostMapRight P Iref z.1 z.2).1 (boostMapRight P Iref z.1 z.2).2 := by
    have hcomp : Continuous fun w : ℝ × ℝ ↦ boostMapRight P Iref w.1 w.2 := hR1
    exact hcomp.comp hR1
  refine Continuous.if_le hL hR continuous_fst continuous_const ?_
  intro z hz
  rw [hz, boostMapRight_at_threshold]

/-- In a parameter-state neighborhood of `(0, (u_th(I_ref), v_0))`, `(boostStroboscopicMap P
(I_ref + η))^[2]` agrees identically with `boostSecondIterate` (`\eqref{eq:secondIterate}`). -/
theorem eventuallyEq_iterate_two_boostStroboscopicMap_boostSecondIterate
    (P : BoostConverter) (Iref v0 : ℝ) :
    ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (boostThreshold P Iref, v0)),
      (boostStroboscopicMap P (Iref + q.1))^[2] q.2 =
        boostSecondIterate P (Iref + q.1) q.2 := by
  have hcontL : Continuous fun q : ℝ × (ℝ × ℝ) ↦
      (boostMapLeft P q.2.1 q.2.2).1 - boostThreshold P (Iref + q.1) := by
    simp only [boostMapLeft_def, boostThreshold_def]; fun_prop
  have hcontR : Continuous fun q : ℝ × (ℝ × ℝ) ↦
      (boostMapRight P (Iref + q.1) q.2.1 q.2.2).1 - boostThreshold P (Iref + q.1) := by
    simp only [boostMapRight_def, boostSwitchTime_def, boostThreshold_def]; fun_prop
  have hvalL : (boostMapLeft P (boostThreshold P Iref) v0).1 -
      boostThreshold P (Iref + 0) = P.VI * P.T / P.L := by
    rw [boostMapLeft_at_threshold, add_zero, boostThreshold_def]; ring
  have hvalR : (boostMapRight P (Iref + 0) (boostThreshold P Iref) v0).1 -
      boostThreshold P (Iref + 0) = P.VI * P.T / P.L := by
    rw [add_zero, boostMapRight_at_threshold, boostMapLeft_at_threshold, boostThreshold_def]
    ring
  have hpos : 0 < P.VI * P.T / P.L := div_pos (mul_pos P.hVI P.hT) P.hL
  have hevL : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (boostThreshold P Iref, v0)),
      boostThreshold P (Iref + q.1) < (boostMapLeft P q.2.1 q.2.2).1 := by
    have ht : Tendsto (fun q : ℝ × (ℝ × ℝ) ↦
        (boostMapLeft P q.2.1 q.2.2).1 - boostThreshold P (Iref + q.1))
        (𝓝 (0, (boostThreshold P Iref, v0)))
        (𝓝 ((boostMapLeft P (boostThreshold P Iref) v0).1 - boostThreshold P (Iref + 0))) :=
      (hcontL.continuousAt (x := (0, (boostThreshold P Iref, v0)))).tendsto
    rw [hvalL] at ht
    exact (ht.eventually (lt_mem_nhds hpos)).mono fun q hq ↦ sub_pos.mp hq
  have hevR : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (boostThreshold P Iref, v0)),
      boostThreshold P (Iref + q.1) < (boostMapRight P (Iref + q.1) q.2.1 q.2.2).1 := by
    have ht : Tendsto (fun q : ℝ × (ℝ × ℝ) ↦
        (boostMapRight P (Iref + q.1) q.2.1 q.2.2).1 - boostThreshold P (Iref + q.1))
        (𝓝 (0, (boostThreshold P Iref, v0)))
        (𝓝 ((boostMapRight P (Iref + 0) (boostThreshold P Iref) v0).1 -
          boostThreshold P (Iref + 0))) :=
      (hcontR.continuousAt (x := (0, (boostThreshold P Iref, v0)))).tendsto
    rw [hvalR] at ht
    exact (ht.eventually (lt_mem_nhds hpos)).mono fun q hq ↦ sub_pos.mp hq
  refine (hevL.and hevR).mono fun q ⟨hqL, hqR⟩ ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, boostSecondIterate_def]
  by_cases hle : q.2.1 ≤ boostThreshold P (Iref + q.1)
  · simp only [hle, ↓reduceIte, boostStroboscopicMap_of_nonpos P (Iref + q.1) hle,
      boostStroboscopicMap_of_pos P (Iref + q.1) hqL]
  · have hgt : boostThreshold P (Iref + q.1) < q.2.1 := lt_of_not_ge hle
    simp only [hle, ↓reduceIte, boostStroboscopicMap_of_pos P (Iref + q.1) hgt,
      boostStroboscopicMap_of_pos P (Iref + q.1) hqR]

/-- Sign-reversing affine shift `(u, v) ↦ (u_th(I_ref + η) - u, v_0 - v)` centering the
switching manifold at `w.1 = 0` and mapping `g_R ∘ g_R` to `w.1 ≤ 0` and `g_R ∘ g_L` to
`w.1 ≥ 0`, placing `(δ_L, δ_R)` in `Q_4` (`\S 5`, lines 926–931). -/
def boostGrazingShift (P : BoostConverter) (Iref v0 η : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (boostThreshold P (Iref + η) - z.1, v0 - z.2)

lemma boostGrazingShift_def (P : BoostConverter) (Iref v0 η : ℝ) (z : ℝ × ℝ) :
    boostGrazingShift P Iref v0 η z = (boostThreshold P (Iref + η) - z.1, v0 - z.2) := by
  delta boostGrazingShift; rfl

@[simp]
theorem boostGrazingShift_involutive (P : BoostConverter) (Iref v0 η : ℝ) (z : ℝ × ℝ) :
    boostGrazingShift P Iref v0 η (boostGrazingShift P Iref v0 η z) = z := by
  rw [boostGrazingShift_def, boostGrazingShift_def]
  ext <;> dsimp only <;> ring

/-- Shifted left piece (`w.1 ≤ 0`) corresponding to `g_R ∘ g_R` in `\eqref{eq:fGeneral}`. -/
def boostShiftedLeftPiece (P : BoostConverter) (Iref v0 η : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  let z := boostGrazingShift P Iref v0 η w
  let gz := boostMapRight P (Iref + η) z.1 z.2
  boostGrazingShift P Iref v0 η (boostMapRight P (Iref + η) gz.1 gz.2)

lemma boostShiftedLeftPiece_def (P : BoostConverter) (Iref v0 η : ℝ) (w : ℝ × ℝ) :
    boostShiftedLeftPiece P Iref v0 η w =
      let z := boostGrazingShift P Iref v0 η w
      let gz := boostMapRight P (Iref + η) z.1 z.2
      boostGrazingShift P Iref v0 η (boostMapRight P (Iref + η) gz.1 gz.2) := by
  delta boostShiftedLeftPiece; rfl

/-- Shifted right piece (`w.1 ≥ 0`) corresponding to `g_R ∘ g_L` in `\eqref{eq:fGeneral}`. -/
def boostShiftedRightPiece (P : BoostConverter) (Iref v0 η : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  let z := boostGrazingShift P Iref v0 η w
  let gz := boostMapLeft P z.1 z.2
  boostGrazingShift P Iref v0 η (boostMapRight P (Iref + η) gz.1 gz.2)

lemma boostShiftedRightPiece_def (P : BoostConverter) (Iref v0 η : ℝ) (w : ℝ × ℝ) :
    boostShiftedRightPiece P Iref v0 η w =
      let z := boostGrazingShift P Iref v0 η w
      let gz := boostMapLeft P z.1 z.2
      boostGrazingShift P Iref v0 η (boostMapRight P (Iref + η) gz.1 gz.2) := by
  delta boostShiftedRightPiece; rfl

/-- Conjugating `boostSecondIterate` by the sign-reversing shift `boostGrazingShift` swaps
`g_R ∘ g_R` to the left half-plane `w.1 ≤ 0` and `g_R ∘ g_L` to the right half-plane `w.1 > 0`.
-/
theorem boostGrazingShift_conj_boostSecondIterate (P : BoostConverter) (Iref v0 η : ℝ)
    (w : ℝ × ℝ) :
    boostGrazingShift P Iref v0 η
        (boostSecondIterate P (Iref + η) (boostGrazingShift P Iref v0 η w)) =
      if w.1 ≤ 0 then boostShiftedLeftPiece P Iref v0 η w
      else boostShiftedRightPiece P Iref v0 η w := by
  rw [boostSecondIterate_def, boostShiftedLeftPiece_def, boostShiftedRightPiece_def]
  have hfst : (boostGrazingShift P Iref v0 η w).1 ≤ boostThreshold P (Iref + η) ↔ 0 ≤ w.1 := by
    rw [boostGrazingShift_def]; dsimp only; constructor <;> intro h <;> linarith
  by_cases hw : w.1 ≤ 0
  · simp only [hw, ↓reduceIte]
    rcases lt_or_eq_of_le hw with hlt | heq
    · have hnot : ¬ (boostGrazingShift P Iref v0 η w).1 ≤ boostThreshold P (Iref + η) := by
        rw [hfst]; linarith
      simp only [hnot, ↓reduceIte]
    · have hzw : (boostGrazingShift P Iref v0 η w).1 = boostThreshold P (Iref + η) := by
        rw [boostGrazingShift_def, heq]; dsimp only; ring
      have hle : (boostGrazingShift P Iref v0 η w).1 ≤ boostThreshold P (Iref + η) :=
        le_of_eq hzw
      simp only [hle, ↓reduceIte]
      rw [hzw, ← boostMapRight_at_threshold, ← hzw]
  · have hpos : 0 ≤ w.1 := le_of_not_ge hw
    simp only [hw, ↓reduceIte, hfst.mpr hpos]

private lemma contDiff_boostMapRight (P : BoostConverter) :
    ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ boostMapRight P q.1 q.2.1 q.2.2) := by
  have hI' : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ q.1) := contDiff_fst
  have hu : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  have htsw : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ boostSwitchTime P q.1 q.2.1) := by
    simp only [boostSwitchTime_def]; exact contDiff_const.mul (hI'.sub hu)
  have ht : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ P.T - boostSwitchTime P q.1 q.2.1) :=
    contDiff_const.sub htsw
  have ha : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ q.1 - P.VI / P.R) :=
    hI'.sub contDiff_const
  have he2 : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦
      Real.exp (-2 * boostDamping P * boostSwitchTime P q.1 q.2.1)) :=
    (contDiff_const.mul htsw).exp
  have hb : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦
      P.VI - Real.exp (-2 * boostDamping P * boostSwitchTime P q.1 q.2.1) * q.2.2) :=
    contDiff_const.sub (he2.mul hv)
  have hek : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦
      Real.exp (-boostDamping P * (P.T - boostSwitchTime P q.1 q.2.1))) :=
    (contDiff_const.mul ht).exp
  have hcw : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦
      Real.cos (boostFreq P * (P.T - boostSwitchTime P q.1 q.2.1))) :=
    Real.contDiff_cos.comp (contDiff_const.mul ht)
  have hsw : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦
      Real.sin (boostFreq P * (P.T - boostSwitchTime P q.1 q.2.1))) :=
    Real.contDiff_sin.comp (contDiff_const.mul ht)
  have h1 : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦
      Real.exp (-boostDamping P * (P.T - boostSwitchTime P q.1 q.2.1)) *
        ((q.1 - P.VI / P.R) * Real.cos (boostFreq P * (P.T - boostSwitchTime P q.1 q.2.1)) +
          (1 / (boostFreq P * P.L)) *
            ((P.VI - Real.exp (-2 * boostDamping P * boostSwitchTime P q.1 q.2.1) * q.2.2) +
              boostDamping P * P.L * (q.1 - P.VI / P.R)) *
            Real.sin (boostFreq P * (P.T - boostSwitchTime P q.1 q.2.1))) + P.VI / P.R) :=
    (hek.mul ((ha.mul hcw).add
      ((contDiff_const.mul (hb.add (contDiff_const.mul ha))).mul hsw))).add contDiff_const
  have h2 : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦
      Real.exp (-boostDamping P * (P.T - boostSwitchTime P q.1 q.2.1)) *
        ((1 / (boostFreq P * P.C)) * (q.1 - P.VI / P.R) *
            Real.sin (boostFreq P * (P.T - boostSwitchTime P q.1 q.2.1)) +
          (P.VI - Real.exp (-2 * boostDamping P * boostSwitchTime P q.1 q.2.1) * q.2.2) *
            ((boostDamping P / boostFreq P) *
              Real.sin (boostFreq P * (P.T - boostSwitchTime P q.1 q.2.1)) -
              Real.cos (boostFreq P * (P.T - boostSwitchTime P q.1 q.2.1)))) + P.VI) :=
    (hek.mul (((contDiff_const.mul ha).mul hsw).add
      (hb.mul ((contDiff_const.mul hsw).sub hcw)))).add contDiff_const
  simpa only [boostMapRight_def] using h1.prodMk h2

private lemma contDiff_boostGrazingShift_pair (P : BoostConverter) (Iref v0 : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, boostGrazingShift P Iref v0 q.1 q.2)) := by
  have h1 : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ boostThreshold P (Iref + q.1) - q.2.1) := by
    simp only [boostThreshold_def]
    exact (((contDiff_const.add contDiff_fst).sub contDiff_const).sub
      (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ v0 - q.2.2) :=
    contDiff_const.sub (contDiff_snd.comp contDiff_snd)
  simpa only [boostGrazingShift_def] using contDiff_fst.prodMk (h1.prodMk h2)

/-- The shifted left piece `boostShiftedLeftPiece` (`g_R ∘ g_R`) is `C^2` everywhere on
`ℝ × (ℝ × ℝ)`. -/
theorem contDiff_boostShiftedLeftPiece (P : BoostConverter) (Iref v0 : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ boostShiftedLeftPiece P Iref v0 q.1 q.2) := by
  let Φ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q ↦ (q.1, boostGrazingShift P Iref v0 q.1 q.2)
  let gR : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun q ↦ (q.1, boostMapRight P (Iref + q.1) q.2.1 q.2.2)
  have hΦ : ContDiff ℝ 2 Φ := contDiff_boostGrazingShift_pair P Iref v0
  have hgR : ContDiff ℝ 2 gR :=
    contDiff_fst.prodMk
      ((contDiff_boostMapRight P).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd))
  exact contDiff_snd.comp (hΦ.comp (hgR.comp (hgR.comp hΦ)))

/-- The shifted right piece `boostShiftedRightPiece` (`g_R ∘ g_L`) is `C^2` everywhere on
`ℝ × (ℝ × ℝ)`. -/
theorem contDiff_boostShiftedRightPiece (P : BoostConverter) (Iref v0 : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ boostShiftedRightPiece P Iref v0 q.1 q.2) := by
  let Φ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q ↦ (q.1, boostGrazingShift P Iref v0 q.1 q.2)
  let gR : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun q ↦ (q.1, boostMapRight P (Iref + q.1) q.2.1 q.2.2)
  let gL : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun q ↦ (q.1, boostMapLeft P q.2.1 q.2.2)
  have hΦ : ContDiff ℝ 2 Φ := contDiff_boostGrazingShift_pair P Iref v0
  have hgR : ContDiff ℝ 2 gR :=
    contDiff_fst.prodMk
      ((contDiff_boostMapRight P).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd))
  have hgL : ContDiff ℝ 2 gL := by
    have h1 : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1 + P.VI * P.T / P.L) :=
      (contDiff_fst.comp contDiff_snd).add contDiff_const
    have h2 : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ Real.exp (-P.T / (P.R * P.C)) * q.2.2) :=
      contDiff_const.mul (contDiff_snd.comp contDiff_snd)
    simpa only [gL, boostMapLeft_def] using contDiff_fst.prodMk (h1.prodMk h2)
  exact contDiff_snd.comp (hΦ.comp (hgR.comp (hgL.comp hΦ)))

/-- Continuity of the piecewise shifted second-iterate map across `w.1 = 0`. -/
theorem continuous_boostShiftedMap (P : BoostConverter) (Iref v0 : ℝ) :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      if q.2.1 ≤ 0 then boostShiftedLeftPiece P Iref v0 q.1 q.2
      else boostShiftedRightPiece P Iref v0 q.1 q.2) := by
  have hL : Continuous fun q : ℝ × (ℝ × ℝ) ↦ boostShiftedLeftPiece P Iref v0 q.1 q.2 :=
    (contDiff_boostShiftedLeftPiece P Iref v0).continuous
  have hR : Continuous fun q : ℝ × (ℝ × ℝ) ↦ boostShiftedRightPiece P Iref v0 q.1 q.2 :=
    (contDiff_boostShiftedRightPiece P Iref v0).continuous
  refine Continuous.if_le hL hR (continuous_fst.comp continuous_snd) continuous_const ?_
  intro q hq
  rw [boostShiftedLeftPiece_def, boostShiftedRightPiece_def]
  have hzw : (boostGrazingShift P Iref v0 q.1 q.2).1 = boostThreshold P (Iref + q.1) := by
    rw [boostGrazingShift_def]; dsimp only; linarith
  dsimp only
  rw [hzw, boostMapRight_at_threshold]

/-- Spatial Fréchet derivative of `boostShiftedLeftPiece P Iref v0 0` at `(0, 0)` equals
`boostRRJacobianAtThreshold P Iref v0`. -/
theorem hasFDerivAt_boostShiftedLeftPiece_zero (P : BoostConverter) (Iref v0 : ℝ) :
    HasFDerivAt (boostShiftedLeftPiece P Iref v0 0)
      (matrixToLinearMap2 (boostRRJacobianAtThreshold P Iref v0)) (0, 0) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := boostGrazingShift P Iref v0 0
  let G : ℝ × ℝ → ℝ × ℝ := fun z ↦
    boostMapRight P Iref (boostMapRight P Iref z.1 z.2).1 (boostMapRight P Iref z.1 z.2).2
  have hΦ : ∀ z : ℝ × ℝ, HasFDerivAt Φ (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
    intro z
    have hfn : Φ = fun w ↦ (boostThreshold P Iref, v0) + (-w) := by
      ext w <;> simp [Φ, boostGrazingShift_def, sub_eq_add_neg]
    rw [hfn]
    exact (hasFDerivAt_id (𝕜 := ℝ) z).neg.const_add (boostThreshold P Iref, v0)
  have hΦ0 : Φ (0, 0) = (boostThreshold P Iref, v0) := by
    simp [Φ, boostGrazingShift_def]
  have hG : HasFDerivAt G (matrixToLinearMap2 (boostRRJacobianAtThreshold P Iref v0))
      (Φ (0, 0)) := by
    rw [hΦ0]
    exact hasFDerivAt_boostMapRight_comp_right_at_threshold P Iref v0
  have hcomp := (hΦ (G (Φ (0, 0)))).comp (0, 0) (hG.comp (0, 0) (hΦ (0, 0)))
  have hcomp' : HasFDerivAt (boostShiftedLeftPiece P Iref v0 0)
      ((-ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∘SL
        matrixToLinearMap2 (boostRRJacobianAtThreshold P Iref v0) ∘SL
        (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) (0, 0) :=
    hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp [Φ, G, boostShiftedLeftPiece_def])
  refine hcomp'.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp

/-- Spatial Fréchet derivative of `boostShiftedRightPiece P Iref v0 0` at `(0, 0)` equals
`boostRLJacobian P Iref v0`. -/
theorem hasFDerivAt_boostShiftedRightPiece_zero (P : BoostConverter) (Iref v0 : ℝ) :
    HasFDerivAt (boostShiftedRightPiece P Iref v0 0)
      (matrixToLinearMap2 (boostRLJacobian P Iref v0)) (0, 0) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := boostGrazingShift P Iref v0 0
  let G : ℝ × ℝ → ℝ × ℝ := fun z ↦
    boostMapRight P Iref (boostMapLeft P z.1 z.2).1 (boostMapLeft P z.1 z.2).2
  have hΦ : ∀ z : ℝ × ℝ, HasFDerivAt Φ (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
    intro z
    have hfn : Φ = fun w ↦ (boostThreshold P Iref, v0) + (-w) := by
      ext w <;> simp [Φ, boostGrazingShift_def, sub_eq_add_neg]
    rw [hfn]
    exact (hasFDerivAt_id (𝕜 := ℝ) z).neg.const_add (boostThreshold P Iref, v0)
  have hΦ0 : Φ (0, 0) = (boostThreshold P Iref, v0) := by
    simp [Φ, boostGrazingShift_def]
  have hG : HasFDerivAt G (matrixToLinearMap2 (boostRLJacobian P Iref v0)) (Φ (0, 0)) := by
    rw [hΦ0]
    exact hasFDerivAt_boostMapRight_comp_left P Iref v0
  have hcomp := (hΦ (G (Φ (0, 0)))).comp (0, 0) (hG.comp (0, 0) (hΦ (0, 0)))
  have hcomp' : HasFDerivAt (boostShiftedRightPiece P Iref v0 0)
      ((-ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∘SL
        matrixToLinearMap2 (boostRLJacobian P Iref v0) ∘SL
        (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) (0, 0) :=
    hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp [Φ, G, boostShiftedRightPiece_def])
  refine hcomp'.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp

/-- The linear normal-form parameters extracted from the shifted second-iterate boost map
recover `(τ_L, δ_L, τ_R, δ_R)` and `a_{12} = (D(g_R ∘ g_L))_{12}`. -/
theorem boostShiftedLinearPart_eq (P : BoostConverter) (Iref v0 : ℝ) :
    let p := piecewiseC2LinearPart (boostShiftedLeftPiece P Iref v0)
      (boostShiftedRightPiece P Iref v0)
    derivedTraceLeft p = tauLBoost P Iref v0 ∧
    derivedDetLeft p = deltaLBoost P Iref v0 ∧
    derivedTraceRight p = tauRBoost P Iref v0 ∧
    derivedDetRight p = deltaRBoost P Iref v0 ∧
    p.a12 = boostRLJacobian P Iref v0 0 1 := by
  intro p
  let FL : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ boostShiftedLeftPiece P Iref v0 q.1 q.2
  let FR : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ boostShiftedRightPiece P Iref v0 q.1 q.2
  have hdiffL : DifferentiableAt ℝ FL (0, (0, 0)) :=
    (contDiff_boostShiftedLeftPiece P Iref v0).contDiffAt.differentiableAt (by norm_num)
  have hdiffR : DifferentiableAt ℝ FR (0, (0, 0)) :=
    (contDiff_boostShiftedRightPiece P Iref v0).contDiffAt.differentiableAt (by norm_num)
  let ι : (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun w ↦ (0, w)
  have hι : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (0, 0) :=
    (hasFDerivAt_const (0 : ℝ) (0, 0)).prodMk (hasFDerivAt_id (0, 0))
  have hcompL : (fderiv ℝ FL (0, (0, 0))).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) =
      matrixToLinearMap2 (boostRRJacobianAtThreshold P Iref v0) :=
    (hdiffL.hasFDerivAt.comp (0, 0) hι).unique (hasFDerivAt_boostShiftedLeftPiece_zero P Iref v0)
  have hcompR : (fderiv ℝ FR (0, (0, 0))).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) =
      matrixToLinearMap2 (boostRLJacobian P Iref v0) :=
    (hdiffR.hasFDerivAt.comp (0, 0) hι).unique
      (hasFDerivAt_boostShiftedRightPiece_zero P Iref v0)
  have hL10 := DFunLike.congr_fun hcompL (1, 0)
  have hL01 := DFunLike.congr_fun hcompL (0, 1)
  have hR10 := DFunLike.congr_fun hcompR (1, 0)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, matrixToLinearMap2,
    ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    at hL10 hL01 hR10
  have hp_aL11 : p.aL11 = boostRRJacobianAtThreshold P Iref v0 0 0 := by
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; dsimp only; rw [hL10]
  have hp_aL21 : p.aL21 = boostRRJacobianAtThreshold P Iref v0 1 0 := by
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; dsimp only; rw [hL10]
  have hp_aR11 : p.aR11 = boostRLJacobian P Iref v0 0 0 := by
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; dsimp only; rw [hR10]
  have hp_aR21 : p.aR21 = boostRLJacobian P Iref v0 1 0 := by
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; dsimp only; rw [hR10]
  have hp_a12L : p.a12 = boostRRJacobianAtThreshold P Iref v0 0 1 := by
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; dsimp only; rw [hL01]
  have hp_a22L : p.a22 = boostRRJacobianAtThreshold P Iref v0 1 1 := by
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; dsimp only; rw [hL01]
  have hp_a12R : p.a12 = boostRLJacobian P Iref v0 0 1 :=
    hp_a12L.trans (boostRRJacobianAtThreshold_col_one P Iref v0 0)
  have hp_a22R : p.a22 = boostRLJacobian P Iref v0 1 1 :=
    hp_a22L.trans (boostRRJacobianAtThreshold_col_one P Iref v0 1)
  refine ⟨?_, ?_, ?_, ?_, hp_a12R⟩
  · rw [derivedTraceLeft_def, hp_aL11, hp_a22L, ← trace_boostRRJacobianAtThreshold P Iref v0]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · rw [derivedDetLeft_def, hp_aL11, hp_aL21, hp_a12L, hp_a22L,
      ← det_boostRRJacobianAtThreshold P Iref v0, Matrix.det_fin_two]
  · rw [derivedTraceRight_def, hp_aR11, hp_a22R]
    simp [tauRBoost, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · rw [derivedDetRight_def, hp_aR11, hp_aR21, hp_a12R, hp_a22R]
    simp [deltaRBoost, Matrix.det_fin_two]

/-- When `sin(ω T) ≠ 0`, the shared off-diagonal coupling `a_{12}` of the shifted second-iterate
boost map is non-zero, so the normalizing coordinate change is invertible. -/
theorem boostShifted_a12_ne_zero (P : BoostConverter) (Iref v0 : ℝ)
    (hsin : Real.sin (boostFreq P * P.T) ≠ 0) :
    (piecewiseC2LinearPart (boostShiftedLeftPiece P Iref v0)
      (boostShiftedRightPiece P Iref v0)).a12 ≠ 0 := by
  have ha := (boostShiftedLinearPart_eq P Iref v0).2.2.2.2
  rw [ha, boostRLJacobian_zero_one_ne_zero_iff]
  exact hsin

/-- At any grazing `RR`-cycle, the sign-reversing shift of `boostSecondIterate` satisfies
`IsGeneralBCBMap` (`\eqref{eq:fGeneral}`) for the piecewise-`C^2` linear params `p`. -/
theorem isGeneralBCBMap_boostSecondIterate (P : BoostConverter) (Iref v0 : ℝ)
    (hgraz : boostMapRight P Iref Iref (Real.exp (-P.T / (P.R * P.C)) * v0) =
      (boostThreshold P Iref, v0)) :
    IsGeneralBCBMap
      (piecewiseC2LinearPart (boostShiftedLeftPiece P Iref v0)
        (boostShiftedRightPiece P Iref v0))
      (fun η w ↦ boostGrazingShift P Iref v0 η
        (boostSecondIterate P (Iref + η) (boostGrazingShift P Iref v0 η w))) := by
  have h0L : boostShiftedLeftPiece P Iref v0 0 (0, 0) = (0, 0) := by
    rw [boostShiftedLeftPiece_def]
    have h0 : boostGrazingShift P Iref v0 0 (0, 0) = (boostThreshold P Iref, v0) := by
      simp [boostGrazingShift_def]
    have h1 : boostMapRight P (Iref + 0) (boostThreshold P Iref) v0 =
        (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) := by
      rw [add_zero, boostMapRight_at_threshold, boostMapLeft_at_threshold]
    dsimp only
    rw [h0, h1, add_zero, hgraz]
    simp [boostGrazingShift_def]
  have h0R : boostShiftedRightPiece P Iref v0 0 (0, 0) = (0, 0) := by
    rw [boostShiftedRightPiece_def]
    have h0 : boostGrazingShift P Iref v0 0 (0, 0) = (boostThreshold P Iref, v0) := by
      simp [boostGrazingShift_def]
    have h1 : boostMapLeft P (boostThreshold P Iref) v0 =
        (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) :=
      boostMapLeft_at_threshold P Iref v0
    dsimp only
    rw [h0, h1, add_zero, hgraz]
    simp [boostGrazingShift_def]
  have hpw := isGeneralBCBMap_of_piecewiseC2 h0L h0R
    (contDiff_boostShiftedLeftPiece P Iref v0).contDiffAt
    (contDiff_boostShiftedRightPiece P Iref v0).contDiffAt
    (Filter.Eventually.of_forall fun q ↦ (continuous_boostShiftedMap P Iref v0).continuousAt)
  have hfn : (fun η w ↦ boostGrazingShift P Iref v0 η
      (boostSecondIterate P (Iref + η) (boostGrazingShift P Iref v0 η w))) =
      fun η w ↦ if w.1 ≤ 0 then boostShiftedLeftPiece P Iref v0 η w
        else boostShiftedRightPiece P Iref v0 η w := by
    funext η w; exact boostGrazingShift_conj_boostSecondIterate P Iref v0 η w
  rw [hfn]
  exact hpw.2.2

/-- **Second-Iterate Normal Form Conjugacy Theorem (`\eqref{eq:secondIterate}` →
`\eqref{eq:bcnf}`)**: At any grazing `RR`-cycle with `sin(ω T) ≠ 0`, composing the sign-reversing
shift `boostGrazingShift` with `normalizingCoordChangeEquiv` conjugates
`(boostStroboscopicMap P (I_ref + η))^[2]` to `bcnfMap` up to `O(‖(η, (x, y))‖^2)` near
`(0, (0, 0))`. -/
theorem normalizingCoordChange_conj_boostStroboscopic_iterate_two
    (P : BoostConverter) (Iref v0 : ℝ)
    (hgraz : boostMapRight P Iref Iref (Real.exp (-P.T / (P.R * P.C)) * v0) =
      (boostThreshold P Iref, v0))
    (hsin : Real.sin (boostFreq P * P.T) ≠ 0) :
    let p := piecewiseC2LinearPart (boostShiftedLeftPiece P Iref v0)
      (boostShiftedRightPiece P Iref v0)
    let ha12 := boostShifted_a12_ne_zero P Iref v0 hsin
    (fun q : ℝ × (ℝ × ℝ) ↦
      normalizingCoordChange p q.1
        (boostGrazingShift P Iref v0 q.1
          ((boostStroboscopicMap P (Iref + q.1))^[2]
            (boostGrazingShift P Iref v0 q.1
              ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2)))) -
        bcnfMap (tauLBoost P Iref v0) (deltaLBoost P Iref v0)
          (tauRBoost P Iref v0) (deltaRBoost P Iref v0)
          (transversalityCoeff p * q.1) q.2)
      =O[𝓝 (0, (0, 0))] fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
  intro p ha12
  have hconj := normalizingCoordChange_conj_isGeneralBCBMap ha12
    (isGeneralBCBMap_boostSecondIterate P Iref v0 hgraz)
  have hlin := boostShiftedLinearPart_eq P Iref v0
  dsimp only [p] at hconj hlin
  rw [hlin.1, hlin.2.1, hlin.2.2.1, hlin.2.2.2.1] at hconj
  let S : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q ↦
    (q.1, boostGrazingShift P Iref v0 q.1 ((normalizingCoordChangeEquiv p ha12 q.1).symm q.2))
  have hS_cont : Continuous S := by
    simp only [S, boostGrazingShift_def, normalizingCoordChangeEquiv_symm_apply,
      normalizingCoordChangeInv_def, boostThreshold_def]
    fun_prop
  have hS_zero : S (0, (0, 0)) = (0, (boostThreshold P Iref, v0)) := by
    simp [S, boostGrazingShift_def, normalizingCoordChangeInv_def]
  have hten : Tendsto S (𝓝 (0, (0, 0))) (𝓝 (0, (boostThreshold P Iref, v0))) := by
    have h := hS_cont.tendsto (0, (0, 0))
    rwa [hS_zero] at h
  have hev_it := hten.eventually
    (eventuallyEq_iterate_two_boostStroboscopicMap_boostSecondIterate P Iref v0)
  refine hconj.congr' (hev_it.mono fun q hq ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only [S, p] at hq ⊢
  rw [hq]

/-! ### 5. Codimension-2 Criticality Flip (`\ref{sec:powerConverters}`, lines 960–979) -/

/-- For `τ_L < 0` and `-1 < δ_L δ_R < 1` with `-(1 + δ_L δ_R) < τ_L τ_R - δ_L - δ_R`, the
`LR`-cycle matrix `A_R A_L` is Schur-stable iff `τ_R > (1 + δ_L)(1 + δ_R) / τ_L`. -/
theorem lrCycleMatrix_isSchur_iff {τL δL τR δR : ℝ} (hτL : τL < 0)
    (hdet1 : -1 < δL * δR) (hdet2 : δL * δR < 1)
    (hlow : -(1 + δL * δR) < τL * τR - δL - δR) :
    IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ↔
      (1 + δL) * (1 + δR) / τL < τR := by
  rw [isSchurMatrix2_iff_trace_det, trace_rightPiece_mul_leftPiece,
    det_rightPiece_mul_leftPiece, abs_lt, abs_lt, div_lt_iff_of_neg hτL]
  have hexp : (1 + δL) * (1 + δR) = 1 + δL + δR + δL * δR := by ring
  constructor
  · rintro ⟨_, _, hup⟩; linarith
  · intro hcrit; exact ⟨⟨hdet1, hdet2⟩, ⟨hlow, by linarith⟩⟩

/-- General codimension-two criticality flip across `τ_R = (1 + δ_L)(1 + δ_R) / τ_L` (with
`τ_L < 0`, `-1 < δ_L δ_R < 1`, `1 + δ_L + τ_L > 0`, and `1 + δ_R + τ_R < 0`):
1. On the boundary `τ_R = (1 + δ_L)(1 + δ_R) / τ_L`, `A_R A_L` has eigenvalue `+1`.
2. In the supercritical-like regime `τ_R > (1 + δ_L)(1 + δ_R) / τ_L`, an admissible Schur-stable
   `LR`-cycle exists for every `μ > 0`.
3. Beyond the boundary (`τ_R < (1 + δ_L)(1 + δ_R) / τ_L`), `A_R A_L` is no longer Schur-stable and
   an unstable admissible `LR`-cycle exists for every `μ < 0` instead. -/
theorem criticality_flip_bcnf {τL δL τR δR : ℝ} (hτL : τL < 0)
    (hdet1 : -1 < δL * δR) (hdet2 : δL * δR < 1)
    (hlow : -(1 + δL * δR) < τL * τR - δL - δR)
    (hposL : 0 < 1 + δL + τL) (hnegR : 1 + δR + τR < 0) :
    (((rightPieceMatrix τR δR * leftPieceMatrix τL δL).map (algebraMap ℝ ℂ)).charpoly.IsRoot 1 ↔
      τR = (1 + δL) * (1 + δR) / τL) ∧
    ((1 + δL) * (1 + δR) / τL < τR →
      IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ∧
      ∀ μ : ℝ, 0 < μ → ∃ xL xR : ℝ, xL < 0 ∧ 0 < xR ∧
        bcnfMap τL δL τR δR μ (xL, -δR * xR) = (xR, -δL * xL) ∧
        bcnfMap τL δL τR δR μ (xR, -δL * xL) = (xL, -δR * xR)) ∧
    (τR < (1 + δL) * (1 + δR) / τL →
      ¬ IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ∧
      ∀ μ : ℝ, μ < 0 → ∃ xL xR : ℝ, xL < 0 ∧ 0 < xR ∧
        bcnfMap τL δL τR δR μ (xL, -δR * xR) = (xR, -δL * xL) ∧
        bcnfMap τL δL τR δR μ (xR, -δL * xL) = (xL, -δR * xR)) := by
  refine ⟨lrCycle_eigenvalue_one_iff hτL.ne, ?_, ?_⟩
  · intro hsup
    refine ⟨(lrCycleMatrix_isSchur_iff hτL hdet1 hdet2 hlow).mpr hsup, fun μ hμ ↦ ?_⟩
    have hΔ : 0 < (1 + δL) * (1 + δR) - τL * τR := by
      have := (div_lt_iff_of_neg hτL).mp hsup; linarith
    have hΔne1 : (1 + δR) * (1 + δL) - τL * τR ≠ 0 := fun h ↦ hΔ.ne' (by linear_combination h)
    have hΔne2 : (1 + δL) * (1 + δR) - τR * τL ≠ 0 := fun h ↦ hΔ.ne' (by linear_combination h)
    let Δ := (1 + δL) * (1 + δR) - τL * τR
    refine ⟨(1 + δR + τR) / Δ * μ, (1 + δL + τL) / Δ * μ,
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnegR hΔ) hμ,
      mul_pos (div_pos hposL hΔ) hμ, ?_, ?_⟩
    · rw [bcnfMap_of_nonpos τL δL τR δR μ
        (le_of_lt (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnegR hΔ) hμ))]
      ext; · dsimp only [Δ]; field_simp; ring
      · dsimp only
    · rw [bcnfMap_of_pos τL δL τR δR μ (mul_pos (div_pos hposL hΔ) hμ)]
      ext; · dsimp only [Δ]; field_simp; ring
      · dsimp only
  · intro hsub
    refine ⟨fun hs ↦ not_lt_of_gt hsub ((lrCycleMatrix_isSchur_iff hτL hdet1 hdet2 hlow).mp hs),
      fun μ hμ ↦ ?_⟩
    have hΔ : (1 + δL) * (1 + δR) - τL * τR < 0 := by
      have := (lt_div_iff_of_neg hτL).mp hsub; linarith
    have hΔne1 : (1 + δR) * (1 + δL) - τL * τR ≠ 0 := fun h ↦ hΔ.ne (by linear_combination h)
    have hΔne2 : (1 + δL) * (1 + δR) - τR * τL ≠ 0 := fun h ↦ hΔ.ne (by linear_combination h)
    let Δ := (1 + δL) * (1 + δR) - τL * τR
    refine ⟨(1 + δR + τR) / Δ * μ, (1 + δL + τL) / Δ * μ,
      mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg hnegR hΔ) hμ,
      mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hposL hΔ) hμ, ?_, ?_⟩
    · rw [bcnfMap_of_nonpos τL δL τR δR μ
        (le_of_lt (mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg hnegR hΔ) hμ))]
      ext; · dsimp only [Δ]; field_simp; ring
      · dsimp only
    · rw [bcnfMap_of_pos τL δL τR δR μ
        (mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hposL hΔ) hμ)]
      ext; · dsimp only [Δ]; field_simp; ring
      · dsimp only

end Papers.arxiv_2210_14445
