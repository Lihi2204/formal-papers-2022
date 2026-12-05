module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Cook, Suzanne Lenhart, William
   Hager, Guoxun Chen, "Optimally Controlling Nutrition and Propulsion Force in a Long Distance
   Running Race", arXiv:2208.10927, https://arxiv.org/abs/2208.10927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DirectTranscription
public import Papers.arxiv_2208_10927.FuelAndBenchmarks

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Forward Euler Discretization, BV Regularization, and Discrete Marathon Witnesses

Uniform-grid Forward Euler direct transcription (`\label{discJ}`, `\label{discV}`–`\label{discN}`)
via `Dynamics.discreteControlledRollout` and `Dynamics.discreteRKSum`, continuous piecewise-linear
Euler bridge via `Dynamics.isPiecewiseAdmissibleProcess_piecewiseLinearCurve_zoh`, CFL positivity
and energy conservation, bounded-variation (BV) total-variation regularization via complementary
slack splitting (`ζ, ι`), and discrete Kipchoge marathon benchmark witnesses from Cook, Lenhart,
Hager, and Chen (`arXiv:2208.10927`).

## Main declarations

* `runnerEulerUpdate`, `runnerEulerRollout`, `runnerEulerRollout_velocity_succ`,
  `runnerEulerRollout_fat_succ`, `runnerEulerRollout_glycogen_succ`,
  `runnerEulerRollout_nutrition_succ`.
* `runnerDiscreteDistance`, `runnerDiscreteDistance_eq_discreteRKSum`,
  `runnerEulerRollout_cfl_bounds`, `runnerEulerRollout_totalEnergy_succ`,
  `runnerEulerRollout_piecewiseAdmissible_zoh`.
* `discreteControlTV`, `IsBVSlackDecomp`, `bvPosSlack`, `bvNegSlack`,
  `discreteControlTV_le_sum_slacks`, `isBVSlackDecomp_pos_neg`,
  `sum_slacks_eq_discreteControlTV_iff`, `runnerPenalizedDiscreteCost`,
  `runnerPenalizedDiscreteCost_ge_tvCost`, `runnerPenalizedDiscreteCost_pos_neg_eq`.
* `kipchogeFourGelSource`, `kipchoge_discrete_cfl_admissible`,
  `kipchoge_discrete_steady_pace_distance`.

## Source correspondence

* `SIAPRunningCookResubmit7_7.tex` (`arXiv:2208.10927`):
  * Section 5 (`\label{discJ}`, `\label{discV}`–`\label{discN}`): `runnerEulerRollout`,
    `runnerDiscreteDistance`, `runnerEulerRollout_cfl_bounds`.
  * Section 5 (BV penalty, lines 1164–1175): `discreteControlTV`, `IsBVSlackDecomp`,
    `bvPosSlack`, `bvNegSlack`, `sum_slacks_eq_discreteControlTV_iff`,
    `runnerPenalizedDiscreteCost`.
  * Section 4.4 & Section 6:
    `kipchogeFourGelSource`, `kipchoge_discrete_cfl_admissible`,
    `kipchoge_discrete_steady_pace_distance`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2208_10927

/-! ### Forward Euler rollout and direct transcription bridge -/

section ForwardEuler

/-- One Forward Euler step (`\label{discV}`–`\label{discN}`) on state `(V, E_F, E_G, N)` in
`Fin 4 → ℝ` under control pair `(f_k, s_k) : ℝ × ℝ` and mesh width `h`. -/
noncomputable def runnerEulerUpdate (τ a c₃ c₄ d : ℝ) (glyc : ℝ → ℝ) (h : ℝ) (u : ℝ × ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 + h * (u.1 - x 0 / τ),
    x 1 + h * (-a * u.1 * x 0 * (1 - glyc (x 0))),
    x 2 + h * (c₃ * nutritionUptake c₄ (x 3) - a * u.1 * x 0 * glyc (x 0)),
    x 3 + h * (u.2 - d * x 3 - nutritionUptake c₄ (x 3))]

theorem runnerEulerUpdate_def (τ a c₃ c₄ d : ℝ) (glyc : ℝ → ℝ) (h : ℝ) (u : ℝ × ℝ)
    (x : Fin 4 → ℝ) :
    runnerEulerUpdate τ a c₃ c₄ d glyc h u x =
      ![x 0 + h * (u.1 - x 0 / τ),
        x 1 + h * (-a * u.1 * x 0 * (1 - glyc (x 0))),
        x 2 + h * (c₃ * nutritionUptake c₄ (x 3) - a * u.1 * x 0 * glyc (x 0)),
        x 3 + h * (u.2 - d * x 3 - nutritionUptake c₄ (x 3))] := rfl

@[simp, grind =]
theorem runnerEulerUpdate_zero (τ a c₃ c₄ d : ℝ) (glyc : ℝ → ℝ) (h : ℝ) (u : ℝ × ℝ)
    (x : Fin 4 → ℝ) :
    runnerEulerUpdate τ a c₃ c₄ d glyc h u x 0 = x 0 + h * (u.1 - x 0 / τ) := rfl

@[simp, grind =]
theorem runnerEulerUpdate_one (τ a c₃ c₄ d : ℝ) (glyc : ℝ → ℝ) (h : ℝ) (u : ℝ × ℝ)
    (x : Fin 4 → ℝ) :
    runnerEulerUpdate τ a c₃ c₄ d glyc h u x 1 =
      x 1 + h * (-a * u.1 * x 0 * (1 - glyc (x 0))) := rfl

@[simp, grind =]
theorem runnerEulerUpdate_two (τ a c₃ c₄ d : ℝ) (glyc : ℝ → ℝ) (h : ℝ) (u : ℝ × ℝ)
    (x : Fin 4 → ℝ) :
    runnerEulerUpdate τ a c₃ c₄ d glyc h u x 2 =
      x 2 + h * (c₃ * nutritionUptake c₄ (x 3) - a * u.1 * x 0 * glyc (x 0)) := rfl

@[simp, grind =]
theorem runnerEulerUpdate_three (τ a c₃ c₄ d : ℝ) (glyc : ℝ → ℝ) (h : ℝ) (u : ℝ × ℝ)
    (x : Fin 4 → ℝ) :
    runnerEulerUpdate τ a c₃ c₄ d glyc h u x 3 =
      x 3 + h * (u.2 - d * x 3 - nutritionUptake c₄ (x 3)) := rfl

/-- Uniform-grid Forward Euler discrete rollout on `[0, T]` with `M` steps (`h = T / M`)
instantiated from `Dynamics.discreteControlledRollout`. -/
noncomputable def runnerEulerRollout (τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T : ℝ) (M : ℕ)
    (glyc : ℝ → ℝ) (f s : ℕ → ℝ) : ℕ → (Fin 4 → ℝ) :=
  Dynamics.discreteControlledRollout (runnerEulerUpdate τ a c₃ c₄ d glyc)
    (Dynamics.timeGridStep 0 T M) ![V₀, E_F0, E_G0, N₀] (fun k ↦ (f k, s k))

@[simp]
theorem runnerEulerRollout_zero (τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T : ℝ) (M : ℕ)
    (glyc : ℝ → ℝ) (f s : ℕ → ℝ) :
    runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s 0 = ![V₀, E_F0, E_G0, N₀] := rfl

/-- Forward Euler velocity difference equation. -/
theorem runnerEulerRollout_velocity_succ (τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T : ℝ) (M : ℕ)
    (glyc : ℝ → ℝ) (f s : ℕ → ℝ) (k : ℕ) :
    runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s (k + 1) 0 =
      runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 0 +
        Dynamics.timeGridStep 0 T M *
          (f k - runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 0 / τ) := rfl

/-- Forward Euler fat energy difference equation. -/
theorem runnerEulerRollout_fat_succ (τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T : ℝ) (M : ℕ)
    (glyc : ℝ → ℝ) (f s : ℕ → ℝ) (k : ℕ) :
    runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s (k + 1) 1 =
      runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 1 +
        Dynamics.timeGridStep 0 T M *
          (-a * f k * runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 0 *
            (1 - glyc (runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 0))) := rfl

/-- Forward Euler glycogen energy difference equation. -/
theorem runnerEulerRollout_glycogen_succ (τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T : ℝ) (M : ℕ)
    (glyc : ℝ → ℝ) (f s : ℕ → ℝ) (k : ℕ) :
    runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s (k + 1) 2 =
      runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 2 +
        Dynamics.timeGridStep 0 T M *
          (c₃ * nutritionUptake c₄
              (runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 3) -
            a * f k * runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 0 *
              glyc (runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 0)) := rfl

/-- Forward Euler nutrition difference equation. -/
theorem runnerEulerRollout_nutrition_succ (τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T : ℝ) (M : ℕ)
    (glyc : ℝ → ℝ) (f s : ℕ → ℝ) (k : ℕ) :
    runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s (k + 1) 3 =
      runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 3 +
        Dynamics.timeGridStep 0 T M *
          (s k - d * runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 3 -
            nutritionUptake c₄
              (runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 3)) := rfl

/-- Discrete left-rectangular distance objective `h * ∑_{k=0}^{M-1} V_k`. -/
noncomputable def runnerDiscreteDistance (T : ℝ) (M : ℕ) (V : ℕ → ℝ) : ℝ :=
  Dynamics.timeGridStep 0 T M * ∑ k ∈ Finset.range M, V k

theorem runnerDiscreteDistance_def (T : ℝ) (M : ℕ) (V : ℕ → ℝ) :
    runnerDiscreteDistance T M V = Dynamics.timeGridStep 0 T M * ∑ k ∈ Finset.range M, V k := rfl

@[simp, grind =]
theorem runnerDiscreteDistance_apply (T : ℝ) (M : ℕ) (V : ℕ → ℝ) :
    runnerDiscreteDistance T M V = Dynamics.timeGridStep 0 T M * ∑ k ∈ Finset.range M, V k := rfl

/-- Exact identification of `runnerDiscreteDistance` with `Dynamics.discreteRKSum`. -/
theorem runnerDiscreteDistance_eq_discreteRKSum (T : ℝ) (M : ℕ) (V : ℕ → ℝ) :
    runnerDiscreteDistance T M V =
      Dynamics.discreteRKSum (fun _ x (_ : ℝ) ↦ x) 0 T M V (fun _ ↦ (0 : ℝ)) := rfl

/-- Exact discrete total metabolic energy balance: at every Euler step `k`, `glyc` cancels out of
`E_{F,k+1} + E_{G,k+1}`. -/
theorem runnerEulerRollout_totalEnergy_succ (τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T : ℝ) (M : ℕ)
    (glyc : ℝ → ℝ) (f s : ℕ → ℝ) (k : ℕ) :
    let z := runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s
    z (k + 1) 1 + z (k + 1) 2 =
      (z k 1 + z k 2) + Dynamics.timeGridStep 0 T M *
        (c₃ * nutritionUptake c₄ (z k 3) - a * f k * z k 0) := by
  intro z
  dsimp only [z]
  rw [runnerEulerRollout_fat_succ, runnerEulerRollout_glycogen_succ]
  ring

/-- CFL nonnegativity and boundedness invariant for Forward Euler: when `0 < τ`,
`0 ≤ h := timeGridStep 0 T M`, `h ≤ τ`, `h * (d + c₄) ≤ 1`, `0 ≤ V₀, N₀`, `f k ∈ [0, f_max]`, and
`0 ≤ s k`, every discrete state satisfies `0 ≤ V_k ≤ max V₀ (f_max * τ)` and `0 ≤ N_k`. -/
theorem runnerEulerRollout_cfl_bounds
    {τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ f_max T : ℝ} {M : ℕ} {glyc : ℝ → ℝ} {f s : ℕ → ℝ}
    (hτ : 0 < τ) (hT : 0 ≤ T) (hCFL_V : Dynamics.timeGridStep 0 T M ≤ τ)
    (hCFL_N : Dynamics.timeGridStep 0 T M * (d + c₄) ≤ 1)
    (hV₀ : 0 ≤ V₀) (hN₀ : 0 ≤ N₀)
    (hf : ∀ k, f k ∈ Icc 0 f_max) (hs : ∀ k, 0 ≤ s k) :
    let z := runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s
    ∀ k, 0 ≤ z k 0 ∧ z k 0 ≤ max V₀ (f_max * τ) ∧ 0 ≤ z k 3 := by
  intro z k
  have hh_nn : 0 ≤ Dynamics.timeGridStep 0 T M := Dynamics.timeGridStep_nonneg hT M
  set h := Dynamics.timeGridStep 0 T M
  have h1V : 0 ≤ 1 - h / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hCFL_V)
  have h1N : 0 ≤ 1 - h * (d + c₄) := sub_nonneg.mpr hCFL_N
  induction k with
  | zero => exact ⟨hV₀, le_max_left _ _, hN₀⟩
  | succ k ih =>
      rcases ih with ⟨hVk_nn, hVk_le, hNk_nn⟩
      have hV_step : z (k + 1) 0 = (1 - h / τ) * z k 0 + h * f k := by
        dsimp only [z]; rw [runnerEulerRollout_velocity_succ]; ring
      have hN_step : z (k + 1) 3 = (1 - h * (d + c₄)) * z k 3 + h * s k := by
        dsimp only [z]; rw [runnerEulerRollout_nutrition_succ, nutritionUptake_apply]; ring
      have hV_succ_nn : 0 ≤ z (k + 1) 0 := by
        rw [hV_step]; exact add_nonneg (mul_nonneg h1V hVk_nn) (mul_nonneg hh_nn (hf k).1)
      have hN_succ_nn : 0 ≤ z (k + 1) 3 := by
        rw [hN_step]; exact add_nonneg (mul_nonneg h1N hNk_nn) (mul_nonneg hh_nn (hs k))
      have hV_succ_le : z (k + 1) 0 ≤ max V₀ (f_max * τ) := by
        rw [hV_step]
        set B := max V₀ (f_max * τ)
        have hfB : f_max * τ ≤ B := le_max_right _ _
        have h1 : (1 - h / τ) * z k 0 ≤ (1 - h / τ) * B := mul_le_mul_of_nonneg_left hVk_le h1V
        have h2 : h * f k ≤ (h / τ) * B := by
          calc h * f k ≤ h * f_max := mul_le_mul_of_nonneg_left (hf k).2 hh_nn
            _ = (h / τ) * (f_max * τ) := by field_simp [hτ.ne']
            _ ≤ (h / τ) * B := mul_le_mul_of_nonneg_left hfB (div_nonneg hh_nn hτ.le)
        linarith
      exact ⟨hV_succ_nn, hV_succ_le, hN_succ_nn⟩

/-- Continuous piecewise-linear Euler direct-transcription bridge (`Dynamics.piecewiseLinearCurve`):
lifting `runnerEulerRollout` into `EuclideanSpace ℝ (Fin 4)` yields an exact
`Dynamics.IsPiecewiseAdmissibleProcess` on `[0, T]` (`0 < T`, `0 < M`) for the zero-order-hold
runner ODE dynamics, preserving the exact discrete distance objective `runnerDiscreteDistance`. -/
theorem runnerEulerRollout_piecewiseAdmissible_zoh
    {τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ f_max T : ℝ} {M : ℕ}
    (hT : 0 < T) (hM : 0 < M)
    {glyc : ℝ → ℝ} {f s : ℕ → ℝ}
    (hf : ∀ k < M, f k ∈ Icc 0 f_max) (hs : ∀ k < M, 0 ≤ s k) :
    let e := (EuclideanSpace.equiv (Fin 4) ℝ).symm
    let z : ℕ → EuclideanSpace ℝ (Fin 4) := fun k ↦
      e (runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k)
    let u : ℕ → ℝ × ℝ := fun k ↦ (f k, s k)
    let F : EuclideanSpace ℝ (Fin 4) → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun x p ↦
      e ![p.1 - x 0 / τ,
          -a * p.1 * x 0 * (1 - glyc (x 0)),
          c₃ * nutritionUptake c₄ (x 3) - a * p.1 * x 0 * glyc (x 0),
          p.2 - d * x 3 - nutritionUptake c₄ (x 3)]
    Dynamics.IsPiecewiseAdmissibleProcess
      (fun t _ v ↦ F (Dynamics.clampedPiecewiseConstFun 0 T M z t) v)
      (fun t _ _ ↦ -(Dynamics.clampedPiecewiseConstFun 0 T M z t 0))
      (Icc 0 f_max ×ˢ Ici 0) 0 T (e ![V₀, E_F0, E_G0, N₀])
      (Dynamics.piecewiseLinearCurve 0 T M z)
      (Dynamics.clampedPiecewiseConstFun 0 T M u) ∧
    Dynamics.bolzaCost (fun t _ _ ↦ -(Dynamics.clampedPiecewiseConstFun 0 T M z t 0))
      (fun _ ↦ (0 : ℝ)) 0 T (Dynamics.piecewiseLinearCurve 0 T M z)
      (Dynamics.clampedPiecewiseConstFun 0 T M u) =
      -runnerDiscreteDistance T M
        (fun k ↦ runnerEulerRollout τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k 0) := by
  intro e z u F
  have he_app : ∀ (x : Fin 4 → ℝ) (i : Fin 4), e x i = x i := fun _ _ ↦ rfl
  have hu_mem : ∀ k < M, u k ∈ (Icc 0 f_max ×ˢ Ici 0) := fun k hk ↦ ⟨hf k hk, hs k hk⟩
  have heuler : ∀ k < M, z (k + 1) = z k + Dynamics.timeGridStep 0 T M • F (z k) (u k) := by
    intro k _
    ext i
    simp only [z, u, F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_app]
    fin_cases i
    · exact runnerEulerRollout_velocity_succ τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k
    · exact runnerEulerRollout_fat_succ τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k
    · exact runnerEulerRollout_glycogen_succ τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k
    · exact runnerEulerRollout_nutrition_succ τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T M glyc f s k
  refine ⟨Dynamics.isPiecewiseAdmissibleProcess_piecewiseLinearCurve_zoh
    (L := fun x _ ↦ -(x 0)) hT hM rfl hu_mem heuler, ?_⟩
  rw [Dynamics.bolzaCost_apply, add_zero]
  have hcomp := Dynamics.integral_comp_clampedPiecewiseConstFun 0 T hM z (fun x ↦ -(x 0))
  simp only [smul_eq_mul] at hcomp
  rw [hcomp, Finset.sum_neg_distrib, runnerDiscreteDistance_apply]
  simp only [z, he_app]; ring

end ForwardEuler

/-! ### Bounded variation (BV) regularization and complementary slack decomposition -/

section BVRegularization

/-- Discrete bounded-variation penalty `∑ i ∈ range (M - 1), |f (i + 1) - f i|` on `M` mesh
points (matching Section 5). -/
def discreteControlTV (M : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (M - 1), |f (i + 1) - f i|

theorem discreteControlTV_def (M : ℕ) (f : ℕ → ℝ) :
    discreteControlTV M f = ∑ i ∈ Finset.range (M - 1), |f (i + 1) - f i| := rfl

@[grind =]
theorem discreteControlTV_apply (M : ℕ) (f : ℕ → ℝ) :
    discreteControlTV M f = ∑ i ∈ Finset.range (M - 1), |f (i + 1) - f i| := rfl

/-- A constant force sequence has zero discrete total variation. -/
@[simp]
theorem discreteControlTV_const (M : ℕ) (c : ℝ) :
    discreteControlTV M (fun _ ↦ c) = 0 := by
  simp [discreteControlTV_apply]

/-- Nonnegativity of `discreteControlTV`. -/
theorem discreteControlTV_nonneg (M : ℕ) (f : ℕ → ℝ) : 0 ≤ discreteControlTV M f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Feasibility predicate for the smooth slack splitting `f (i + 1) - f i = ζ i - ι i` with
`ζ i ≥ 0` and `ι i ≥ 0` for `i < M - 1` (Section 5, lines 1166–1175). -/
def IsBVSlackDecomp (M : ℕ) (f ζ ι : ℕ → ℝ) : Prop :=
  ∀ i < M - 1, 0 ≤ ζ i ∧ 0 ≤ ι i ∧ f (i + 1) - f i = ζ i - ι i

theorem isBVSlackDecomp_def (M : ℕ) (f ζ ι : ℕ → ℝ) :
    IsBVSlackDecomp M f ζ ι =
      (∀ i < M - 1, 0 ≤ ζ i ∧ 0 ≤ ι i ∧ f (i + 1) - f i = ζ i - ι i) := rfl

@[simp, grind =]
theorem isBVSlackDecomp_iff (M : ℕ) (f ζ ι : ℕ → ℝ) :
    IsBVSlackDecomp M f ζ ι ↔
      ∀ i < M - 1, 0 ≤ ζ i ∧ 0 ≤ ι i ∧ f (i + 1) - f i = ζ i - ι i := Iff.rfl

/-- Canonical positive slack `ζ i = max (f (i + 1) - f i) 0`. -/
def bvPosSlack (f : ℕ → ℝ) (i : ℕ) : ℝ := max (f (i + 1) - f i) 0

/-- Canonical negative slack `ι i = max (-(f (i + 1) - f i)) 0`. -/
def bvNegSlack (f : ℕ → ℝ) (i : ℕ) : ℝ := max (-(f (i + 1) - f i)) 0

/-- Every nonnegative difference splitting `d = ζ - ι` satisfies `|d| ≤ ζ + ι`, with equality
iff `ζ = 0 ∨ ι = 0`. -/
private lemma abs_sub_le_add_of_nonneg {ζ ι : ℝ} (hζ : 0 ≤ ζ) (hι : 0 ≤ ι) :
    |ζ - ι| ≤ ζ + ι := by
  rcases le_total ζ ι with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith

/-- Exact complementarity characterization: for `0 ≤ ζ` and `0 ≤ ι`, `ζ + ι = |ζ - ι|` iff
`ζ = 0 ∨ ι = 0`. -/
private lemma add_eq_abs_sub_iff_complementarity {ζ ι : ℝ} (hζ : 0 ≤ ζ) (hι : 0 ≤ ι) :
    ζ + ι = |ζ - ι| ↔ ζ = 0 ∨ ι = 0 := by
  rcases le_total ζ ι with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · intro heq; left; linarith
    · rintro (rfl | rfl) <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · intro heq; right; linarith
    · rintro (rfl | rfl) <;> linarith

/-- Any feasible slack decomposition `(ζ, ι)` upper-bounds `discreteControlTV M f`. -/
theorem discreteControlTV_le_sum_slacks {M : ℕ} {f ζ ι : ℕ → ℝ}
    (h : IsBVSlackDecomp M f ζ ι) :
    discreteControlTV M f ≤ ∑ i ∈ Finset.range (M - 1), (ζ i + ι i) := by
  refine Finset.sum_le_sum fun i hi ↦ ?_
  obtain ⟨hζ, hι, heq⟩ := h i (Finset.mem_range.mp hi)
  rw [heq]
  exact abs_sub_le_add_of_nonneg hζ hι

/-- The canonical split `(bvPosSlack f, bvNegSlack f)` satisfies `IsBVSlackDecomp`, exact
complementarity `ζ i = 0 ∨ ι i = 0`, and exact equality `∑ (ζ i + ι i) = discreteControlTV M f`.
-/
theorem isBVSlackDecomp_pos_neg (M : ℕ) (f : ℕ → ℝ) :
    IsBVSlackDecomp M f (bvPosSlack f) (bvNegSlack f) ∧
      (∀ i, bvPosSlack f i = 0 ∨ bvNegSlack f i = 0) ∧
      (∑ i ∈ Finset.range (M - 1), (bvPosSlack f i + bvNegSlack f i)) =
        discreteControlTV M f := by
  refine ⟨fun i _ ↦ ⟨le_max_right _ _, le_max_right _ _, ?_⟩, fun i ↦ ?_, ?_⟩
  · dsimp only [bvPosSlack, bvNegSlack]
    rcases le_total 0 (f (i + 1) - f i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · dsimp only [bvPosSlack, bvNegSlack]
    rcases le_total 0 (f (i + 1) - f i) with h | h
    · right; exact max_eq_right (neg_nonpos.mpr h)
    · left; exact max_eq_right h
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [bvPosSlack, bvNegSlack]
    rcases le_total 0 (f (i + 1) - f i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

/-- Equality `∑ (ζ i + ι i) = discreteControlTV M f` holds for a feasible slack decomposition
iff complementarity `ζ i = 0 ∨ ι i = 0` holds at every step `i < M - 1`. -/
theorem sum_slacks_eq_discreteControlTV_iff {M : ℕ} {f ζ ι : ℕ → ℝ}
    (h : IsBVSlackDecomp M f ζ ι) :
    (∑ i ∈ Finset.range (M - 1), (ζ i + ι i)) = discreteControlTV M f ↔
      ∀ i < M - 1, ζ i = 0 ∨ ι i = 0 := by
  have hle : ∀ i ∈ Finset.range (M - 1), |f (i + 1) - f i| ≤ ζ i + ι i := fun i hi ↦ by
    obtain ⟨hζ, hι, heq⟩ := h i (Finset.mem_range.mp hi)
    rw [heq]; exact abs_sub_le_add_of_nonneg hζ hι
  rw [eq_comm, discreteControlTV_apply, Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h_eq i hi ↦ ?_, fun hcomp i hi ↦ ?_⟩
  · obtain ⟨hζ, hι, heq⟩ := h i hi
    have he := (h_eq i (Finset.mem_range.mpr hi)).symm
    rw [heq] at he
    exact (add_eq_abs_sub_iff_complementarity hζ hι).mp he
  · obtain ⟨hζ, hι, heq⟩ := h i (Finset.mem_range.mp hi)
    rw [heq]
    exact ((add_eq_abs_sub_iff_complementarity hζ hι).mpr (hcomp i (Finset.mem_range.mp hi))).symm

/-- BV-penalized discrete cost functional `J = -δ ∑ V_k + p ∑ (ζ_i + ι_i)` (Section 5,
line 1174). -/
noncomputable def runnerPenalizedDiscreteCost (T p : ℝ) (M : ℕ) (V ζ ι : ℕ → ℝ) : ℝ :=
  -runnerDiscreteDistance T M V + p * ∑ i ∈ Finset.range (M - 1), (ζ i + ι i)

theorem runnerPenalizedDiscreteCost_def (T p : ℝ) (M : ℕ) (V ζ ι : ℕ → ℝ) :
    runnerPenalizedDiscreteCost T p M V ζ ι =
      -runnerDiscreteDistance T M V + p * ∑ i ∈ Finset.range (M - 1), (ζ i + ι i) := rfl

@[simp, grind =]
theorem runnerPenalizedDiscreteCost_apply (T p : ℝ) (M : ℕ) (V ζ ι : ℕ → ℝ) :
    runnerPenalizedDiscreteCost T p M V ζ ι =
      -runnerDiscreteDistance T M V + p * ∑ i ∈ Finset.range (M - 1), (ζ i + ι i) := rfl

/-- For `0 ≤ p`, the slack-penalized discrete objective upper-bounds the exact TV-penalized
objective `-runnerDiscreteDistance T M V + p * discreteControlTV M f`, attaining equality along
every complementary slack pair (and in particular at `(bvPosSlack f, bvNegSlack f)`). -/
theorem runnerPenalizedDiscreteCost_ge_tvCost {T p : ℝ} (hp : 0 ≤ p) {M : ℕ}
    {V f ζ ι : ℕ → ℝ} (h : IsBVSlackDecomp M f ζ ι) :
    -runnerDiscreteDistance T M V + p * discreteControlTV M f ≤
      runnerPenalizedDiscreteCost T p M V ζ ι := by
  rw [runnerPenalizedDiscreteCost_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (discreteControlTV_le_sum_slacks h) hp) _

/-- Exact equality between the slack-penalized discrete objective at
`(bvPosSlack f, bvNegSlack f)` and the total-variation-penalized discrete cost. -/
theorem runnerPenalizedDiscreteCost_pos_neg_eq (T p : ℝ) (M : ℕ) (V f : ℕ → ℝ) :
    runnerPenalizedDiscreteCost T p M V (bvPosSlack f) (bvNegSlack f) =
      -runnerDiscreteDistance T M V + p * discreteControlTV M f := by
  rw [runnerPenalizedDiscreteCost_apply, (isBVSlackDecomp_pos_neg M f).2.2]

end BVRegularization

/-! ### Concrete Kipchoge discrete witnesses and nutrition gel pulses -/

section DiscreteWitnesses

/-- Discrete four-gel pulse schedule feeding `gelRate` at step indices `k₁, k₂, k₃, k₄`. -/
def kipchogeFourGelSource (k₁ k₂ k₃ k₄ : ℕ) (gelRate : ℝ) (k : ℕ) : ℝ :=
  if k = k₁ ∨ k = k₂ ∨ k = k₃ ∨ k = k₄ then gelRate else 0

/-- **CFL-stable discrete Kipchoge witness (`M = 7200`, 1-second mesh `h = 1/60 = τ`).**
With constant force `f_k = 200 ≤ 36000` and four 200-calorie (`836` kJ) 1-second gel pulses,
every discrete state `V_k, N_k` stays nonnegative and both glycogen `E_{G,k}` and fat `E_{F,k}`
stay strictly positive across all `k ≤ 7200` Euler steps. -/
theorem kipchoge_discrete_cfl_admissible :
    let h := Dynamics.timeGridStep 0 kipchogeHorizon 7200
    let s := kipchogeFourGelSource 1200 2760 4260 5820 (60 * 836)
    let z := runnerEulerRollout kipchogeTau kipchogeUnitConv kipchogeMassConv
      kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitFat kipchogeInitGlycogen 0
      kipchogeHorizon 7200 (glycGood kipchogeVVO2Max) (fun _ ↦ 200) s
    h = 1 / 60 ∧
    ∀ k ≤ 7200,
      0 ≤ z k 0 ∧ z k 0 ≤ 200 * kipchogeTau ∧ 0 ≤ z k 3 ∧ 0 < z k 2 ∧ 0 < z k 1 := by
  intro h s z
  have hh : h = 1 / 60 := by
    simp [h, Dynamics.timeGridStep_apply, kipchogeHorizon_def]; norm_num
  have hh_raw : Dynamics.timeGridStep 0 kipchogeHorizon 7200 = 1 / 60 := hh
  have hCFL_V : h ≤ kipchogeTau := by rw [hh, kipchogeTau_def]
  have hCFL_N : h * (kipchogeLossRate + kipchogeUptakeRate) ≤ 1 := by
    rw [hh, kipchogeLossRate_def, kipchogeUptakeRate_def]; norm_num
  have hbounds := runnerEulerRollout_cfl_bounds (M := 7200)
    (τ := kipchogeTau) (a := kipchogeUnitConv) (c₃ := kipchogeMassConv)
    (c₄ := kipchogeUptakeRate) (d := kipchogeLossRate)
    (V₀ := 0) (E_F0 := kipchogeInitFat) (E_G0 := kipchogeInitGlycogen) (N₀ := 0)
    (f_max := 200) (T := kipchogeHorizon) (glyc := glycGood kipchogeVVO2Max)
    (f := fun _ ↦ 200) (s := s)
    (by norm_num [kipchogeTau_def]) (by norm_num [kipchogeHorizon_def]) hCFL_V hCFL_N
    le_rfl le_rfl (fun _ ↦ ⟨by norm_num, le_rfl⟩)
    (fun k ↦ by dsimp [s, kipchogeFourGelSource]; split_ifs <;> norm_num)
  have hV_top : ∀ k, z k 0 ≤ 200 * kipchogeTau := fun k ↦ by
    have hb := (hbounds k).2.1
    rwa [max_eq_right (by norm_num [kipchogeTau_def] : (0 : ℝ) ≤ 200 * kipchogeTau)] at hb
  have h_energy_step : ∀ k,
      z (k + 1) 2 ≥ z k 2 - (1 / 72 : ℝ) ∧ z (k + 1) 1 ≥ z k 1 - (1 / 72 : ℝ) := by
    intro k
    have hVk_nn := (hbounds k).1
    have hVk_le : z k 0 ≤ 200 / 60 := by
      have hv := hV_top k; rw [kipchogeTau_def] at hv; linarith
    have hNk_nn := (hbounds k).2.2
    have hg_mem := glycVLa_mem_Ico zero_lt_one kipchogeVVO2Max (z k 0)
    have hwork_le : kipchogeUnitConv * 200 * z k 0 ≤ 2 / 3 := by
      rw [kipchogeUnitConv_def]; linarith
    have hwork_nn : 0 ≤ kipchogeUnitConv * 200 * z k 0 := by
      rw [kipchogeUnitConv_def]; positivity
    constructor
    · dsimp only [z]; rw [runnerEulerRollout_glycogen_succ, hh_raw, nutritionUptake_apply]
      have hup_nn : 0 ≤ kipchogeMassConv * (kipchogeUptakeRate * z k 3) := by
        rw [kipchogeMassConv_def, kipchogeUptakeRate_def]; positivity
      have hburn : kipchogeUnitConv * 200 * z k 0 * glycGood kipchogeVVO2Max (z k 0) ≤ 2 / 3 := by
        rw [glycGood_apply]
        exact (mul_le_of_le_one_right hwork_nn hg_mem.2.le).trans hwork_le
      nlinarith
    · dsimp only [z]; rw [runnerEulerRollout_fat_succ, hh_raw]
      have hburn : kipchogeUnitConv * 200 * z k 0 *
          (1 - glycGood kipchogeVVO2Max (z k 0)) ≤ 2 / 3 := by
        rw [glycGood_apply]
        exact (mul_le_of_le_one_right hwork_nn (by linarith [hg_mem.1])).trans hwork_le
      nlinarith
  have h_energy_lb : ∀ k,
      z k 2 ≥ kipchogeInitGlycogen - (k : ℝ) * (1 / 72) ∧
      z k 1 ≥ kipchogeInitFat - (k : ℝ) * (1 / 72) := by
    intro k
    induction k with
    | zero => simp [z, runnerEulerRollout_zero]
    | succ k ih =>
        obtain ⟨hsG, hsF⟩ := h_energy_step k
        push_cast
        exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  refine ⟨hh, fun k hk ↦ ⟨(hbounds k).1, hV_top k, (hbounds k).2.2, ?_, ?_⟩⟩
  · have hkR : (k : ℝ) ≤ 7200 := by exact_mod_cast hk
    have hG := (h_energy_lb k).1
    rw [kipchogeInitGlycogen_def] at hG
    linarith
  · have hkR : (k : ℝ) ≤ 7200 := by exact_mod_cast hk
    have hF := (h_energy_lb k).2
    rw [kipchogeInitFat_def] at hF
    linarith

/-- **Coarse-grid steady-pace Kipchoge witness (`M = 121`, `h = 120/121`, `V_k = 357` m/min).**
Matches Section 5 & Table 2: starting from `V₀ = 0` with initial ramp
`f₀ = 357 * 121 / 120` and steady force `f_k = 357 / τ = 21420` for `k ≥ 1`, the Forward Euler
rollout maintains exact constant pace `V_k = 357` for `1 ≤ k ≤ 121` and yields total discrete
distance `120 * 357 * (120 / 121) ≈ 42486` meters (`> 42.4` km). -/
theorem kipchoge_discrete_steady_pace_distance :
    let f : ℕ → ℝ := fun k ↦ if k = 0 then (357 * 121 / 120 : ℝ) else 21420
    let z := runnerEulerRollout kipchogeTau kipchogeUnitConv kipchogeMassConv
      kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitFat kipchogeInitGlycogen 0
      kipchogeHorizon 121 (glycGood kipchogeVVO2Max) f 0
    (∀ k, k ≠ 0 → z k 0 = 357) ∧
      runnerDiscreteDistance kipchogeHorizon 121 (fun k ↦ z k 0) =
        42840 * (120 / 121 : ℝ) := by
  intro f z
  have hh : Dynamics.timeGridStep 0 kipchogeHorizon 121 = 120 / 121 := by
    simp [Dynamics.timeGridStep_apply, kipchogeHorizon_def]
  have hstep : ∀ k, k ≠ 0 → z k 0 = 357 := by
    intro k hk
    induction k with
    | zero => exact absurd rfl hk
    | succ k ih =>
        dsimp only [z]; rw [runnerEulerRollout_velocity_succ, hh]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [f, kipchogeTau_def]
        · have ih' : runnerEulerRollout kipchogeTau kipchogeUnitConv kipchogeMassConv
              kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitFat kipchogeInitGlycogen 0
              kipchogeHorizon 121 (glycGood kipchogeVVO2Max) f 0 k 0 = 357 := ih hk0
          rw [ih', kipchogeTau_def]; simp [f, hk0]; ring
  refine ⟨hstep, ?_⟩
  rw [runnerDiscreteDistance_apply, hh, Finset.sum_range_succ', show z 0 0 = 0 by simp [z]]
  have hsum : ∑ k ∈ Finset.range 120, z (k + 1) 0 = 120 * 357 := by
    rw [Finset.sum_congr rfl fun k _ ↦ hstep (k + 1) (Nat.succ_ne_zero k)]
    simp
  rw [hsum, add_zero]; ring

end DiscreteWitnesses

end Papers.arxiv_2208_10927
