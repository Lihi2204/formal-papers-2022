module

/- Source paper attribution (adapted work):
   Title: Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat equation
   Creators: A. J. A. Ramos, R. Kovács, M. M. Freitas, and D. S. Almeida Júnior
   Source: arXiv:2207.05716 (2022-07-12), https://arxiv.org/abs/2207.05716
   Copyright: Copyright © 2022 A. J. A. Ramos, R. Kovács, M. M. Freitas, D. S. Almeida Júnior
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2207_05716.DiscreteScheme
public import Papers.arxiv_2207_05716.UniformStabilization
public import Papers.arxiv_2207_05716.WellPosedness

import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Counterexamples and Sharp Formulations for Source Discrepancies (`GK_model_V10.tex`)

Formalization of explicit counterexamples on genuine Section 3, Section 5, and Section 6 carriers
for the strict-inequality, index-range, and matrix-formulation discrepancies in
`GK_model_V10.tex`:

1. **Continuous dissipation strictness ( line 234,
   line 283)**:
   the spatially constant equilibrium `(15, 0) ∈ D(𝒜)` satisfies `𝒜 U₀ = 0`, `⟪𝒜 U₀, U₀⟫_ℋ = 0`,
   and `(d/dt) E(e^{t 𝒜} U₀) = 0` for all `t ≥ 0`.
2. **Discrete dissipation strictness (Theorem  line 531)**:
   for constant initial temperature `T₀ ≡ 15`, zero flux `q₀ ≡ 0`, on `GKParams.section6` with
   `Δx = 2e-4`, `Δt = 1.2e-2` (`Δx, Δt ∈ (0, 1)`), the unique discrete solution stays constant and
   satisfies `(E^1 - E^0) / Δt = 0`.
3. **Printed index omission (– line 503)**:
   under `IsPrintedDiscreteSolution` (which updates only `j = 1..J` and `n = 1..N`), `T_0^1` and
   `n = N + 1` are unconstrained, permitting strictly increasing discrete energy `E^1 > E^0` and
   `E^{N+1} > E^N`.
4. **Printed matrix recursion ( lines 617–628)**:
   the printed formulas using `\mathbf{C}` (missing one `Δt` factor) and explicit `\mathbb{T}^{n-1}`
   fail `IsDiscreteSolution` on `GKParams.section6` and can increase discrete energy (`E^1 > E^0`)
   both in the Section 6 Fourier limit and for positive Guyer–Krumhansl parameters.
5. **Sign of `C_T(t)` in  (line 403)**:
   at the stationary equilibrium `U₀ = (15, 0) ∈ D(𝒜)` on `GKParams.section6`, `(d/dt) F(t) = 0`
   and `C_T(0) = -k · 15² · l < 0`, so the printed right-hand side `-k ‖T‖² + (τ_q/(ρ c)) ‖q‖² +
   C_T(t)` equals `-2 k · 15² · l < 0 ≠ 0`, whereas the repaired sign `- C_T(t)` vanishes.

## Main declarations

* `Papers.arxiv_2207_05716.constTempGKState`,
  `Papers.arxiv_2207_05716.constTempGKState_mem_domain`,
  `Papers.arxiv_2207_05716.erratum_continuous_dissipation_strict_false`.
* `Papers.arxiv_2207_05716.erratum_discrete_energy_strict_false`.
* `Papers.arxiv_2207_05716.erratum_printed_index_range_energy_increase_j0`,
  `Papers.arxiv_2207_05716.erratum_printed_index_range_energy_increase_N_succ`.
* `Papers.arxiv_2207_05716.erratum_printed_matrix_not_discrete_solution_section6`,
  `Papers.arxiv_2207_05716.erratum_printed_matrix_energy_increase_fourier`,
  `Papers.arxiv_2207_05716.erratum_printed_matrix_energy_increase_gk`.
* `Papers.arxiv_2207_05716.erratum_lyapunovF_sign_false`.

## Source correspondence

Anchored to `GK_model_V10.tex`:
*  (line 234) and  (line 283);
*  (line 403);
* – (line 503) and Theorem  (line 531);
* `\mathbf{B}, \mathbf{C}, \mathbf{D}` (line 617) and  (lines 621–629).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2207_05716

local instance instIsFiniteMeasure_gkInterval_errata (l : ℝ) :
    IsFiniteMeasure (volume.restrict (gkInterval l : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 l

/-! ### 1. Continuous Energy Dissipation Strictness -/

/-- Spatially uniform equilibrium state `U_c = (c, 0) ∈ PhaseSpace p` (`T ≡ c`, `q ≡ 0`). -/
def constTempGKState (p : GKParams) (c : ℝ) : PhaseSpace p :=
  ⟨Lp.const 2 (volume.restrict (gkInterval p.l : Set ℝ)) c, 0⟩

theorem constTempGKState_def (p : GKParams) (c : ℝ) :
    constTempGKState p c =
      ⟨Lp.const 2 (volume.restrict (gkInterval p.l : Set ℝ)) c, 0⟩ := rfl

private lemma lp_const_neg_mul {l : ℝ} (k c : ℝ) :
    Lp.const 2 (volume.restrict (gkInterval l : Set ℝ)) (-k * c) =
      (-k) • Lp.const 2 (volume.restrict (gkInterval l : Set ℝ)) c := by
  apply Lp.ext
  have h1 := Lp.coeFn_const 2 (volume.restrict (gkInterval l : Set ℝ)) (-k * c)
  have h2 := Lp.coeFn_smul (-k) (Lp.const 2 (volume.restrict (gkInterval l : Set ℝ)) c)
  have h3 := Lp.coeFn_const 2 (volume.restrict (gkInterval l : Set ℝ)) c
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3]
  simp [smul_eq_mul]

/-- Every spatially constant equilibrium state `U_c = (c, 0)` belongs to `D(𝒜)`, since `0 ∈ H₀¹`
and `-k c ∈ H¹(0, l)` with weak derivative `0`. -/
theorem constTempGKState_mem_domain (p : GKParams) (c : ℝ) :
    constTempGKState p c ∈ (gkOperator p).domain := by
  refine ⟨0, TauCeti.W1p.const (-p.k * c), by simp [constTempGKState_def], ?_⟩
  have h0g : TauCeti.W1p0.gradientL (0 : H10On p.l) = 0 := map_zero _
  rw [h0g, smul_zero, zero_sub, TauCeti.W1p.value_const, lp_const_neg_mul, neg_smul]
  rfl

/-- The operator `𝒜` annihilates `constTempGKState p c`. -/
theorem gkOperator_constTempGKState (p : GKParams) (c : ℝ) :
    gkOperator p ⟨constTempGKState p c, constTempGKState_mem_domain p c⟩ = 0 := by
  let U : (gkOperator p).domain := ⟨constTempGKState p c, constTempGKState_mem_domain p c⟩
  have hflux0 : gkDomainFlux U = 0 :=
    gkDomainFlux_eq_of_valueL U (by simp [U, constTempGKState_def])
  have hstress : gkDomainStress U = TauCeti.W1p.const (-p.k * c) :=
    gkDomainStress_eq_of_value U (by
      rw [hflux0, map_zero, smul_zero, zero_sub, TauCeti.W1p.value_const, lp_const_neg_mul,
        neg_smul]
      rfl)
  ext1
  · rw [gkOperator_apply_temp, hflux0, map_zero, smul_zero, PhaseSpace.zero_temp]
  · rw [gkOperator_apply_flux, hstress, TauCeti.W1p.gradient_const, add_zero]
    change p.tauQ⁻¹ • (-(constTempGKState p c).flux) = 0
    simp [constTempGKState_def]

/-- **Counterexample 1 ( line 234 and  line 283)**:
at the genuine Section 6 equilibrium state `U₀ = (15, 0) ∈ D(𝒜)`, `⟪𝒜 U₀, U₀⟫_ℋ = 0` and
`(d/dt) E(e^{t 𝒜} U₀) = 0` (violating strict `< 0`). -/
theorem erratum_continuous_dissipation_strict_false :
    let p : GKParams := GKParams.section6
    let U₀ : (gkOperator p).domain :=
      ⟨constTempGKState p 15, constTempGKState_mem_domain p 15⟩
    (U₀ : PhaseSpace p) ≠ 0 ∧
      ¬ (⟪gkOperator p U₀, (U₀ : PhaseSpace p)⟫_ℝ < 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        ¬ (HasDerivWithinAt (fun s ↦ functionalEnergy p (gkOrbit p (U₀ : PhaseSpace p) s))
            (-(1 / p.k) * ‖(gkOrbit p (U₀ : PhaseSpace p) t).flux‖ ^ 2 -
              (p.muSq / p.k) *
                ‖TauCeti.W1p0.gradientL
                  (gkDomainFlux ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)‖ ^ 2)
            (Ici 0) t ∧
          -(1 / p.k) * ‖(gkOrbit p (U₀ : PhaseSpace p) t).flux‖ ^ 2 -
            (p.muSq / p.k) *
              ‖TauCeti.W1p0.gradientL
                (gkDomainFlux ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)‖ ^ 2 <
            0) := by
  intro p U₀
  have hne : (U₀ : PhaseSpace p) ≠ 0 := by
    intro h
    have ht : (U₀ : PhaseSpace p).temp = 0 := congrArg PhaseSpace.temp h
    have hnorm : ‖(U₀ : PhaseSpace p).temp‖ = 0 := by rw [ht, norm_zero]
    have hpos : ‖Lp.const 2 (volume.restrict (gkInterval p.l : Set ℝ)) (15 : ℝ)‖ =
        15 * Real.sqrt p.l := by
      have hc := TauCeti.W1p.norm_const_Ioo (a := (0 : ℝ)) (b := p.l) p.l_pos.le (15 : ℝ)
      have hnorm_eq : ‖(TauCeti.W1p.const (15 : ℝ) : H1On p.l)‖ =
          ‖Lp.const 2 (volume.restrict (gkInterval p.l : Set ℝ)) (15 : ℝ)‖ := by
        have hsq : ‖(TauCeti.W1p.const (15 : ℝ) : H1On p.l)‖ ^ 2 =
            ‖Lp.const 2 (volume.restrict (gkInterval p.l : Set ℝ)) (15 : ℝ)‖ ^ 2 := by
          rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
            TauCeti.W1p.gradient_const, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
            add_zero, TauCeti.W1p.value_const]
        nlinarith [norm_nonneg (TauCeti.W1p.const (15 : ℝ) : H1On p.l),
          norm_nonneg (Lp.const 2 (volume.restrict (gkInterval p.l : Set ℝ)) (15 : ℝ))]
      rw [← hnorm_eq, hc, sub_zero, abs_of_pos (by norm_num)]
    change ‖Lp.const 2 (volume.restrict (gkInterval p.l : Set ℝ)) (15 : ℝ)‖ = 0 at hnorm
    rw [hpos] at hnorm
    have hlpos : 0 < Real.sqrt p.l := Real.sqrt_pos.mpr p.l_pos
    exact (mul_ne_zero (by norm_num) hlpos.ne') hnorm
  have hinner0 : ⟪gkOperator p U₀, (U₀ : PhaseSpace p)⟫_ℝ = 0 := by
    change ⟪gkOperator p ⟨constTempGKState p 15, constTempGKState_mem_domain p 15⟩,
      constTempGKState p 15⟫_ℝ = 0
    rw [gkOperator_constTempGKState, inner_zero_left]
  refine ⟨hne, by linarith, fun t ht ⟨_, hneg⟩ ↦ ?_⟩
  have hEconst : ∀ s : ℝ, gkOrbit p (U₀ : PhaseSpace p) s = U₀ := fun s ↦ by
    rcases le_or_gt 0 s with hs | hs
    · have htriv : TauCeti.Semigroups.IsClassicalSolution (gkOperator p) (U₀ : PhaseSpace p)
          (fun _ ↦ (U₀ : PhaseSpace p)) := by
        rw [TauCeti.Semigroups.isClassicalSolution_iff]
        refine ⟨rfl, fun _ ↦ (0 : PhaseSpace p), continuousOn_const, fun r _ ↦
          ⟨U₀.2, hasDerivWithinAt_const r (Ici 0) (U₀ : PhaseSpace p), ?_⟩⟩
        change (0 : PhaseSpace p) =
          gkOperator p ⟨constTempGKState p 15, constTempGKState_mem_domain p 15⟩
        rw [gkOperator_constTempGKState]
      exact ((gk_wellPosed_classical p U₀).2 (fun _ ↦ (U₀ : PhaseSpace p)) htriv hs).symm
    · rw [gkOrbit_def]
      have hnonpos := (gkSemigroup p).toStronglyContinuousSemigroup.realOperator_of_nonpos hs.le
      exact congrArg (· (U₀ : PhaseSpace p)) hnonpos
  have hflux0 : (gkOrbit p (U₀ : PhaseSpace p) t).flux = 0 := by
    rw [hEconst t]
    rfl
  have hgrad0 : TauCeti.W1p0.gradientL
      (gkDomainFlux ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩) = 0 := by
    have hfl : gkDomainFlux ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩ = 0 :=
      gkDomainFlux_eq_of_valueL _ (by rw [hflux0, map_zero])
    rw [hfl, map_zero]
  rw [hflux0, hgrad0, norm_zero] at hneg
  linarith

/-! ### 2. Discrete Energy Dissipation Strictness (Theorem , line 531) -/

/-- **Counterexample 2 (Theorem , line 531)**:
on the Section 6 parameters and mesh (`Δx = 2e-4 ∈ (0, 1)`, `Δt = 1.2e-2 ∈ (0, 1)`, `J = 499`),
with constant nonzero initial temperature `T₀ ≡ 15` and `q₀ ≡ 0`, the unique discrete solution is
stationary and satisfies `(E^1 - E^0) / Δt = 0`, contradicting strict `< 0`. -/
theorem erratum_discrete_energy_strict_false :
    let p : DiscreteGKParams := GKParams.section6.toDiscrete
    let dx : ℝ := meshDx p.l section6J
    let dt : ℝ := section6Dt
    let T₀ : Fin (section6J + 1) → ℝ := fun _ ↦ 15
    let q₀ : Fin (section6J + 2) → ℝ := fun _ ↦ 0
    let T : Fin 2 → Fin (section6J + 1) → ℝ := fun _ ↦ T₀
    let q : Fin 2 → Fin (section6J + 2) → ℝ := fun _ ↦ q₀
    dx ∈ Ioo 0 1 ∧ dt ∈ Ioo 0 1 ∧
      IsDiscreteSolution p dx dt T q ∧ IsDiscreteInitial T₀ q₀ T q ∧
      ¬ ((discreteEnergy p dx (T 1) (q 1) - discreteEnergy p dx (T 0) (q 0)) / dt < 0) := by
  intro p dx dt T₀ q₀ T q
  have hdx_val : dx = 2 / 10000 := meshDx_section6
  have hdt_val : dt = 12 / 1000 := section6Dt_def
  refine ⟨⟨by linarith [hdx_val], by linarith [hdx_val]⟩,
    ⟨by linarith [hdt_val], by linarith [hdt_val]⟩, ?_, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
  · refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun n ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · simp [T, q, T₀, q₀]
    · simp [T, q, T₀, q₀]
  · simp [T, q]

/-! ### 3. Omitted Indices `j = 0` and `n = N + 1` in –
(line 503) -/

/-- **Counterexample 3a (`j = 0` omission, line 503)**:
a solution of `IsPrintedDiscreteSolution` (for `J = 1`, `N = 1`, `unit` parameters,
`dx = dt = 1/2`) can freely inflate `T_0^1`, producing `E^1 > E^0`. -/
theorem erratum_printed_index_range_energy_increase_j0 :
    let p : DiscreteGKParams := GKParams.unit.toDiscrete
    let dx : ℝ := 1 / 2
    let dt : ℝ := 1 / 2
    let T : Fin 3 → Fin 2 → ℝ := fun n j ↦
      if n.1 = 1 then (if j.1 = 0 then 13 else 2) else 0
    let q : Fin 3 → Fin 3 → ℝ :=
      fun n j ↦ if n.1 = 1 ∧ j.1 = 1 then 2 else 0
    IsPrintedDiscreteSolution p dx dt T q ∧
      discreteEnergy p dx (T 0) (q 0) < discreteEnergy p dx (T 1) (q 1) := by
  intro p dx dt T q
  refine ⟨⟨fun n ↦ ?_, fun n ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩, ?_⟩
  · fin_cases n <;> simp [q]
  · fin_cases n; fin_cases j
    change p.ρ * p.c * ((T 1 1 - T 0 1) / dt) + (q 1 2 - q 1 1) / dx = 0
    have hT11 : T 1 1 = 2 := rfl
    have hT01 : T 0 1 = 0 := rfl
    have hq12 : q 1 2 = 0 := rfl
    have hq11 : q 1 1 = 2 := rfl
    rw [hT11, hT01, hq12, hq11]
    simp only [p, GKParams.toDiscrete_toBaseThermalParams, GKParams.unit_toBaseThermalParams,
      BaseThermalParams.unit_rho, BaseThermalParams.unit_c, dx, dt]
    norm_num
  · fin_cases n; fin_cases j
    change p.tauQ * ((q 1 1 - q 0 1) / dt) + q 1 1 -
        p.muSq * ((q 1 2 - 2 * q 1 1 + q 1 0) / dx ^ 2) +
      p.k * ((T 1 1 - T 1 0) / dx) = 0
    have hq10 : q 1 0 = 0 := rfl
    have hq12 : q 1 2 = 0 := rfl
    have hq01 : q 0 1 = 0 := rfl
    have hq11 : q 1 1 = 2 := rfl
    have hT11 : T 1 1 = 2 := rfl
    have hT10 : T 1 0 = 13 := rfl
    rw [hq10, hq12, hq01, hq11, hT11, hT10]
    simp only [p, GKParams.toDiscrete_tauQ, GKParams.toDiscrete_muSq,
      GKParams.toDiscrete_toBaseThermalParams, GKParams.unit_tauQ, GKParams.unit_muSq,
      GKParams.unit_toBaseThermalParams, BaseThermalParams.unit_k, dx, dt]
    norm_num
  · rw [discreteEnergy_def, discreteEnergy_def,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [p, GKParams.toDiscrete_tauQ, GKParams.toDiscrete_toBaseThermalParams,
      GKParams.unit_tauQ, GKParams.unit_toBaseThermalParams, BaseThermalParams.unit_rho,
      BaseThermalParams.unit_c, BaseThermalParams.unit_k, dx, T, q]
    norm_num

/-- **Counterexample 3b (`n = N + 1` omission, line 503)**:
a solution of `IsPrintedDiscreteSolution` leaves time level `n = N + 1` completely unconstrained,
permitting `E^{N+1} > E^N` even when `j = 0` holds at earlier steps. -/
theorem erratum_printed_index_range_energy_increase_N_succ :
    let p : DiscreteGKParams := GKParams.unit.toDiscrete
    let dx : ℝ := 1 / 2
    let dt : ℝ := 1 / 2
    let T : Fin 3 → Fin 2 → ℝ := fun n _ ↦ if n.1 = 2 then 2 else 0
    let q : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
    IsPrintedDiscreteSolution p dx dt T q ∧
      discreteEnergy p dx (T 1) (q 1) < discreteEnergy p dx (T 2) (q 2) := by
  intro p dx dt T q
  refine ⟨⟨fun _ ↦ ⟨rfl, rfl⟩, fun n ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩, ?_⟩
  · fin_cases n; fin_cases j; simp [T, q]
  · fin_cases n; fin_cases j; simp [T, q]
  · rw [discreteEnergy_def, discreteEnergy_def]
    simp only [p, GKParams.toDiscrete_tauQ, GKParams.toDiscrete_toBaseThermalParams,
      GKParams.unit_tauQ, GKParams.unit_toBaseThermalParams, BaseThermalParams.unit_rho,
      BaseThermalParams.unit_c, BaseThermalParams.unit_k, dx, T, q]
    norm_num

/-! ### 4. Printed Matrix Equations `\mathbf{C}` and  (lines 617–628) -/

/-- Padded printed discrete sequence generated by the literal Section 6 matrices `\mathbf{B}`,
`\mathbf{C}`, `\mathbf{D}` and explicit `\mathbb{T}^{n-1}` update (,
lines 617–628). -/
def printedStepBuild (p : DiscreteGKParams) (dx dt : ℝ) {J : ℕ}
    (T₀ : Fin (J + 1) → ℝ) (q₀ : Fin (J + 2) → ℝ) :
    ℕ → (Fin (J + 1) → ℝ) × (Fin (J + 2) → ℝ)
  | 0 => (T₀, q₀)
  | m + 1 =>
    let prev := printedStepBuild p dx dt T₀ q₀ m
    let Qprev : Fin J → ℝ := fun j ↦ prev.2 j.succ.castSucc
    let nextQ : Fin J → ℝ :=
      (p.tauQ / (p.tauQ + dt)) • ((gkMassB p dx dt J)⁻¹ *ᵥ Qprev) -
        (p.k / (p.tauQ + dt) * (dt / dx)) •
          ((gkMassB p dx dt J)⁻¹ *ᵥ (gkATMatrix J *ᵥ prev.1))
    let nextT : Fin (J + 1) → ℝ :=
      gkPrintedC p dx dt J *ᵥ prev.1 -
        (p.tauQ / (p.ρ * p.c * (p.tauQ + dt)) * (dt / dx)) •
          (gkPrintedD p dx dt J *ᵥ Qprev)
    let padNextQ : Fin (J + 2) → ℝ := fun j ↦
      if h0 : j.1 = 0 then 0
      else if hL : j.1 = J + 1 then 0
      else nextQ ⟨j.1 - 1, by omega⟩
    (nextT, padNextQ)

theorem printedStepBuild_zero (p : DiscreteGKParams) (dx dt : ℝ) {J : ℕ}
    (T₀ : Fin (J + 1) → ℝ) (q₀ : Fin (J + 2) → ℝ) :
    printedStepBuild p dx dt T₀ q₀ 0 = (T₀, q₀) := rfl

theorem printedStepBuild_one_temp_zeroFlux (p : DiscreteGKParams) (dx dt : ℝ) {J : ℕ}
    (T₀ : Fin (J + 1) → ℝ) :
    (printedStepBuild p dx dt T₀ (fun _ ↦ 0) 1).1 = gkPrintedC p dx dt J *ᵥ T₀ := by
  have hq0 : (fun _ : Fin J ↦ (0 : ℝ)) = 0 := rfl
  simp [printedStepBuild, hq0, Matrix.mulVec_zero, smul_zero, sub_zero]

theorem printedStepBuild_one_flux_zeroFlux (p : DiscreteGKParams) (dx dt : ℝ) {J : ℕ}
    (T₀ : Fin (J + 1) → ℝ) (j : Fin J) :
    (printedStepBuild p dx dt T₀ (fun _ ↦ 0) 1).2 j.succ.castSucc =
      (-(p.k / (p.tauQ + dt) * (dt / dx)) •
        ((gkMassB p dx dt J)⁻¹ *ᵥ (gkATMatrix J *ᵥ T₀))) j := by
  have hj1 : j.succ.castSucc.1 ≠ 0 := by simp
  have hj2 : j.succ.castSucc.1 ≠ J + 1 := by simp; omega
  have hsub : (⟨j.succ.castSucc.1 - 1, by simp⟩ : Fin J) = j := by ext; simp
  simp only [printedStepBuild, dite_eq_right_iff.mpr fun h ↦ absurd h hj1,
    dite_eq_right_iff.mpr fun h ↦ absurd h hj2, hsub]
  have hq0 : (fun _ : Fin J ↦ (0 : ℝ)) = 0 := rfl
  rw [hq0, Matrix.mulVec_zero, smul_zero, zero_sub, neg_smul]

/-- **Counterexample 4a ( lines 617–628 on Section 6 Case I)**:
the literal printed matrix update `(C, D)` starting from Section 6 initial data
`(section6TempInit, 0)` violates the finite difference scheme `IsDiscreteSolution` on
`GKParams.section6` (`J = 499`, `Δx = 2e-4`, `Δt = 1.2e-2`). -/
theorem erratum_printed_matrix_not_discrete_solution_section6 :
    let p : DiscreteGKParams := GKParams.section6.toDiscrete
    let dx : ℝ := meshDx p.l section6J
    let dt : ℝ := section6Dt
    let q₀ : Fin (section6J + 2) → ℝ := fun _ ↦ 0
    let T : Fin 2 → Fin (section6J + 1) → ℝ :=
      fun n ↦ (printedStepBuild p dx dt section6TempInit q₀ n.1).1
    let q : Fin 2 → Fin (section6J + 2) → ℝ :=
      fun n ↦ (printedStepBuild p dx dt section6TempInit q₀ n.1).2
    ¬ IsDiscreteSolution p dx dt T q := by
  intro p dx dt q₀ T q hsol
  have hdx : 0 < dx := meshDx_pos p.l_pos section6J
  have hdt : 0 < dt := by rw [show dt = 12 / 1000 from section6Dt_def]; norm_num
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hrc : p.ρ * p.c ≠ 0 := p.rho_mul_c_pos.ne'
  have htau_dt : p.tauQ + dt ≠ 0 := (add_pos_of_nonneg_of_pos p.tauQ_nonneg hdt).ne'
  have hk : p.k ≠ 0 := p.k_pos.ne'
  have hstep := (hsol.2 0).1
  have hbc1 := hsol.1 1
  let Q1 : Fin section6J → ℝ := fun j ↦ q 1 j.succ.castSucc
  have hQ1_def : Q1 = -(p.k / (p.tauQ + dt) * (dt / dx)) •
      ((gkMassB p dx dt section6J)⁻¹ *ᵥ (gkATMatrix section6J *ᵥ section6TempInit)) := by
    ext j
    exact printedStepBuild_one_flux_zeroFlux p dx dt section6TempInit j
  have hT1_printed : T 1 - section6TempInit =
      -(1 / (p.ρ * p.c * dx)) • (gkAqMatrix section6J *ᵥ Q1) := by
    have hT1_def : T 1 = gkPrintedC p dx dt section6J *ᵥ section6TempInit :=
      printedStepBuild_one_temp_zeroFlux p dx dt section6TempInit
    let v := (gkMassB p dx dt section6J)⁻¹ *ᵥ (gkATMatrix section6J *ᵥ section6TempInit)
    have hQ1_eq : Q1 = (-(p.k / (p.tauQ + dt) * (dt / dx))) • v := by
      rw [hQ1_def, neg_smul]
    have hmul : (gkAqMatrix section6J * (gkMassB p dx dt section6J)⁻¹ * gkATMatrix section6J) *ᵥ
        section6TempInit = gkAqMatrix section6J *ᵥ v := by
      dsimp only [v]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hT1_def, gkPrintedC_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      add_sub_cancel_left, hmul, hQ1_eq, Matrix.mulVec_smul, smul_smul]
    congr 1
    field_simp [hrc, htau_dt, hdx_ne]
  have hT1_step : T 1 - section6TempInit =
      -(dt / (p.ρ * p.c * dx)) • (gkAqMatrix section6J *ᵥ Q1) := by
    ext j
    have hj := hstep j
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      gkAqMatrix_mulVec_apply (q 1) hbc1.1 hbc1.2 j]
    have hT0 : T 0 = section6TempInit := by simp [T, printedStepBuild_zero]
    have hj' : p.ρ * p.c * ((T 1 j - T 0 j) / dt) + (q 1 j.succ - q 1 j.castSucc) / dx = 0 := hj
    have hmul : (dt / (p.ρ * p.c)) *
        (p.ρ * p.c * ((T 1 j - T 0 j) / dt) + (q 1 j.succ - q 1 j.castSucc) / dx) = 0 := by
      rw [hj', mul_zero]
    have h1 : (dt / (p.ρ * p.c)) *
        (p.ρ * p.c * ((T 1 j - T 0 j) / dt) + (q 1 j.succ - q 1 j.castSucc) / dx) =
        (T 1 j - section6TempInit j) + (dt / (p.ρ * p.c * dx)) *
          (q 1 j.succ - q 1 j.castSucc) := by
      have hp : p.ρ ≠ 0 := p.rho_pos.ne'
      have hc : p.c ≠ 0 := p.c_pos.ne'
      rw [hT0]
      field_simp [hp, hc, hdt_ne, hdx_ne]
    linarith
  have hdiff_Aq : ((1 - dt) / (p.ρ * p.c * dx)) • (gkAqMatrix section6J *ᵥ Q1) = 0 := by
    have h0 : -(1 / (p.ρ * p.c * dx)) • (gkAqMatrix section6J *ᵥ Q1) -
        -(dt / (p.ρ * p.c * dx)) • (gkAqMatrix section6J *ᵥ Q1) = 0 := by
      rw [← hT1_printed, ← hT1_step, sub_self]
    have h1 : -(1 / (p.ρ * p.c * dx)) • (gkAqMatrix section6J *ᵥ Q1) -
        -(dt / (p.ρ * p.c * dx)) • (gkAqMatrix section6J *ᵥ Q1) =
        -(((1 - dt) / (p.ρ * p.c * dx)) • (gkAqMatrix section6J *ᵥ Q1)) := by
      ext j
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1] at h0
    exact neg_eq_zero.mp h0
  have hcoef_ne : (1 - dt) / (p.ρ * p.c * dx) ≠ 0 := by
    have hdt1 : 1 - dt ≠ 0 := by rw [show dt = 12 / 1000 from section6Dt_def]; norm_num
    exact div_ne_zero hdt1 (mul_ne_zero hrc hdx_ne)
  have hAq_zero : gkAqMatrix section6J *ᵥ Q1 = 0 :=
    (smul_eq_zero.mp hdiff_Aq).resolve_left hcoef_ne
  have hL_zero : gkLaplacianMatrix section6J *ᵥ Q1 = 0 := by
    rw [← gkATMatrix_mul_gkAqMatrix, ← Matrix.mulVec_mulVec, hAq_zero, Matrix.mulVec_zero]
  have hQ1_zero : Q1 = 0 := by
    have hT_zero : Matrix.poissonTridiag section6J *ᵥ Q1 = 0 := by
      have h1 : (-Matrix.poissonTridiag section6J) *ᵥ Q1 = 0 := by
        simpa [gkLaplacianMatrix_def] using hL_zero
      rw [Matrix.neg_mulVec, neg_eq_zero] at h1
      exact h1
    have hinv : IsUnit (Matrix.poissonTridiag section6J).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.posDef_poissonTridiag section6J).isUnit
    calc Q1 = ((Matrix.poissonTridiag section6J)⁻¹ * Matrix.poissonTridiag section6J) *ᵥ Q1 := by
          rw [Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec]
      _ = (Matrix.poissonTridiag section6J)⁻¹ *ᵥ (Matrix.poissonTridiag section6J *ᵥ Q1) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hT_zero, Matrix.mulVec_zero]
  have hAT_zero : gkATMatrix section6J *ᵥ section6TempInit = 0 := by
    rw [hQ1_def, neg_smul, neg_eq_zero] at hQ1_zero
    have hc_ne : p.k / (p.tauQ + dt) * (dt / dx) ≠ 0 :=
      mul_ne_zero (div_ne_zero hk htau_dt) (div_ne_zero hdt_ne hdx_ne)
    have hBinv_zero : (gkMassB p dx dt section6J)⁻¹ *ᵥ (gkATMatrix section6J *ᵥ section6TempInit) =
        0 := (smul_eq_zero.mp hQ1_zero).resolve_left hc_ne
    have hB_pd := posDef_gkMassB p dx hdt section6J
    have hB_unit : IsUnit (gkMassB p dx dt section6J).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hB_pd.isUnit
    calc gkATMatrix section6J *ᵥ section6TempInit
        = (gkMassB p dx dt section6J * (gkMassB p dx dt section6J)⁻¹) *ᵥ
            (gkATMatrix section6J *ᵥ section6TempInit) := by
          rw [Matrix.mul_nonsing_inv _ hB_unit, Matrix.one_mulVec]
      _ = gkMassB p dx dt section6J *ᵥ
            ((gkMassB p dx dt section6J)⁻¹ *ᵥ (gkATMatrix section6J *ᵥ section6TempInit)) := by
          rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hBinv_zero, Matrix.mulVec_zero]
  let idx0 : Fin section6J := ⟨0, by rw [section6J_def]; omega⟩
  have h0_eq : (gkATMatrix section6J *ᵥ section6TempInit) idx0 = 0 := by rw [hAT_zero]; rfl
  rw [gkATMatrix_mulVec_apply] at h0_eq
  have hcos_eq : section6TempInit idx0.succ = section6TempInit idx0.castSucc :=
    sub_eq_zero.mp h0_eq
  rw [section6TempInit_def, section6TempInit_def, Fin.val_succ, Fin.val_castSucc] at hcos_eq
  have hidx0 : idx0.1 = 0 := rfl
  rw [hidx0, zero_add, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul,
    meshDx_section6, BaseThermalParams.section6_l] at hcos_eq
  have hcos_eq' : Real.cos (Real.pi / 500) = 1 := by
    have h0 : Real.pi * 0 / (1 / 10 : ℝ) = 0 := by ring
    have h1 : Real.pi * (2 / 10000) / (1 / 10 : ℝ) = Real.pi / 500 := by ring
    rw [h0, Real.cos_zero, h1] at hcos_eq
    linarith
  have hcos_lt : Real.cos (Real.pi / 500) < 1 := by
    have hpi : 0 < Real.pi / 500 := by positivity
    have hpi_lt : Real.pi / 500 < Real.pi := by linarith [Real.pi_pos]
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hpi.le, hpi_lt.le⟩ hpi
  linarith

private lemma gkPrintedC_one_mulVec_alt (p : DiscreteGKParams) {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) :
    let a : ℝ := p.k / (p.ρ * p.c * (p.tauQ + dt)) * (dt / dx ^ 2)
    let b : ℝ := 1 + 2 * (p.muSq / (p.tauQ + dt) * (dt / dx ^ 2))
    (gkPrintedC p dx dt 1 *ᵥ ![1, -1]) 0 = 1 - 2 * (a / b) ∧
      (gkPrintedC p dx dt 1 *ᵥ ![1, -1]) 1 = -(1 - 2 * (a / b)) := by
  intro a b
  have htau_dt : 0 < p.tauQ + dt := add_pos_of_nonneg_of_pos p.tauQ_nonneg hdt
  have hb_pos : 0 < b := by
    dsimp only [b]
    have hmu : 0 ≤ p.muSq := p.muSq_nonneg
    positivity
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hB_eq : gkMassB p dx dt 1 = !![b] := by
    ext i j
    fin_cases i; fin_cases j
    simp only [gkMassB_def, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      gkLaplacianMatrix_apply, ↓reduceIte, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    dsimp only [b]
    ring
  have hBinv_eq : (gkMassB p dx dt 1)⁻¹ = !![b⁻¹] := by
    rw [hB_eq]
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    simp [inv_mul_cancel₀ hb_ne]
  have hAq_eq : gkAqMatrix 1 = !![1; -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gkAqMatrix_apply]
  have hAT_eq : gkATMatrix 1 = !![-1, 1] := by
    ext i j
    fin_cases i; fin_cases j <;> simp [gkATMatrix_apply]
  have hAT_vec : gkATMatrix 1 *ᵥ ![1, -1] = ![-2] := by
    rw [hAT_eq]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
    norm_num
  have hBinv_vec : (gkMassB p dx dt 1)⁻¹ *ᵥ (gkATMatrix 1 *ᵥ ![1, -1]) = ![-2 * b⁻¹] := by
    rw [hAT_vec, hBinv_eq]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
    ring
  have hAq_vec : gkAqMatrix 1 *ᵥ ((gkMassB p dx dt 1)⁻¹ *ᵥ (gkATMatrix 1 *ᵥ ![1, -1])) =
      ![-2 * b⁻¹, 2 * b⁻¹] := by
    rw [hBinv_vec, hAq_eq]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have hmul : (gkAqMatrix 1 * (gkMassB p dx dt 1)⁻¹ * gkATMatrix 1) *ᵥ ![1, -1] =
      ![-2 * b⁻¹, 2 * b⁻¹] := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hAq_vec
  rw [gkPrintedC_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hmul]
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    dsimp only [a]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    dsimp only [a]
    ring

/-- **Counterexample 4b ( lines 617–628 in the Fourier limit)**:
evaluating the literal printed `(B, C, D)` recursion on `DiscreteGKParams.section6Fourier`
(`τ_q = 0`, `μ² = 0`, `Δx = 2e-4`, `Δt = 1.2e-2`, `J = 1`) with initial data `T₀ = ![1, -1]`,
`q₀ = 0` produces `E^1 > E^0` (contradicting discrete energy dissipation). -/
theorem erratum_printed_matrix_energy_increase_fourier :
    let p : DiscreteGKParams := DiscreteGKParams.section6Fourier
    let dx : ℝ := meshDx p.l section6J
    let dt : ℝ := section6Dt
    let T₀ : Fin 2 → ℝ := ![1, -1]
    let q₀ : Fin 3 → ℝ := fun _ ↦ 0
    let T1 : Fin 2 → ℝ := (printedStepBuild p dx dt T₀ q₀ 1).1
    let q1 : Fin 3 → ℝ := (printedStepBuild p dx dt T₀ q₀ 1).2
    discreteEnergy p dx T₀ q₀ < discreteEnergy p dx T1 q1 := by
  intro p dx dt T₀ q₀ T1 q1
  have hdx : 0 < dx := meshDx_pos p.l_pos section6J
  have hdt : 0 < dt := by rw [show dt = 12 / 1000 from section6Dt_def]; norm_num
  have hT1_eq : T1 = gkPrintedC p dx dt 1 *ᵥ ![1, -1] :=
    printedStepBuild_one_temp_zeroFlux p dx dt T₀
  have hvec := gkPrintedC_one_mulVec_alt p hdx hdt
  have ha_val : p.k / (p.ρ * p.c * (p.tauQ + dt)) * (dt / dx ^ 2) = 50000 := by
    have hdx_val : dx = 2 / 10000 := meshDx_section6
    have hdt_val : dt = 12 / 1000 := section6Dt_def
    rw [hdx_val, hdt_val]
    simp only [p, DiscreteGKParams.section6Fourier_tauQ,
      DiscreteGKParams.section6Fourier_toBaseThermalParams, BaseThermalParams.section6_k,
      BaseThermalParams.section6_rho, BaseThermalParams.section6_c]
    norm_num
  have hb_val : 1 + 2 * (p.muSq / (p.tauQ + dt) * (dt / dx ^ 2)) = 1 := by
    simp [p, DiscreteGKParams.section6Fourier_muSq]
  have hT1_0 : T1 0 = -99999 := by
    rw [hT1_eq, hvec.1, ha_val, hb_val]
    norm_num
  have hT1_1 : T1 1 = 99999 := by
    rw [hT1_eq, hvec.2, ha_val, hb_val]
    norm_num
  have hE0 : discreteEnergy p dx T₀ q₀ = 200 := by
    have hdx_val : dx = 2 / 10000 := meshDx_section6
    rw [discreteEnergy_def, hdx_val]
    have hsumT : ∑ j : Fin 2, T₀ j ^ 2 = (1 : ℝ) ^ 2 + (-1) ^ 2 := by
      rw [Fin.sum_univ_two]
      rfl
    have hsumQ : ∑ j : Fin 2, q₀ j.castSucc ^ 2 = 0 := by simp [q₀]
    rw [hsumT, hsumQ]
    simp only [p, DiscreteGKParams.section6Fourier_tauQ,
      DiscreteGKParams.section6Fourier_toBaseThermalParams, BaseThermalParams.section6_rho,
      BaseThermalParams.section6_c]
    norm_num
  have hE1 : 200 < discreteEnergy p dx T1 q1 := by
    have hdx_val : dx = 2 / 10000 := meshDx_section6
    rw [discreteEnergy_def, hdx_val]
    have hsum : ∑ j : Fin 2, T1 j ^ 2 = (-99999) ^ 2 + 99999 ^ 2 := by
      rw [Fin.sum_univ_two, hT1_0, hT1_1]
    rw [hsum]
    simp only [p, DiscreteGKParams.section6Fourier_tauQ,
      DiscreteGKParams.section6Fourier_toBaseThermalParams, BaseThermalParams.section6_rho,
      BaseThermalParams.section6_c]
    norm_num
  linarith

/-- **Counterexample 4c ( lines 617–628 with strictly positive
`GKParams`)**:
for strictly positive parameters `(l, ρ, c, k, τ_q, μ²) = (1, 1, 1, 1, 1, 1/4)`, `dx = 1/4`,
`dt = 1`, `J = 1`, `T₀ = ![1, -1]`, `q₀ = 0`, the literal printed matrix recursion yields
`E^1 > E^0`. -/
theorem erratum_printed_matrix_energy_increase_gk :
    let p : GKParams := BaseThermalParams.unit.withNonFourier (tauQ := 1) (muSq := 1 / 4)
      one_pos (by norm_num)
    let dx : ℝ := 1 / 4
    let dt : ℝ := 1
    let T₀ : Fin 2 → ℝ := ![1, -1]
    let q₀ : Fin 3 → ℝ := fun _ ↦ 0
    let T1 : Fin 2 → ℝ := (printedStepBuild p.toDiscrete dx dt T₀ q₀ 1).1
    let q1 : Fin 3 → ℝ := (printedStepBuild p.toDiscrete dx dt T₀ q₀ 1).2
    discreteEnergy p.toDiscrete dx T₀ q₀ < discreteEnergy p.toDiscrete dx T1 q1 := by
  intro p dx dt T₀ q₀ T1 q1
  have hdx : 0 < dx := by norm_num
  have hdt : 0 < dt := by norm_num
  have hT1_eq : T1 = gkPrintedC p.toDiscrete dx dt 1 *ᵥ ![1, -1] :=
    printedStepBuild_one_temp_zeroFlux p.toDiscrete dx dt T₀
  have hvec := gkPrintedC_one_mulVec_alt p.toDiscrete hdx hdt
  have ha_val : p.toDiscrete.k / (p.toDiscrete.ρ * p.toDiscrete.c *
      (p.toDiscrete.tauQ + dt)) * (dt / dx ^ 2) = 8 := by
    simp only [p, GKParams.toDiscrete_tauQ, GKParams.toDiscrete_toBaseThermalParams,
      BaseThermalParams.withNonFourier_tauQ, BaseThermalParams.withNonFourier_toBaseThermalParams,
      BaseThermalParams.unit_k, BaseThermalParams.unit_rho, BaseThermalParams.unit_c, dx, dt]
    norm_num
  have hb_val : 1 + 2 * (p.toDiscrete.muSq / (p.toDiscrete.tauQ + dt) * (dt / dx ^ 2)) = 5 := by
    simp only [p, GKParams.toDiscrete_tauQ, GKParams.toDiscrete_muSq,
      BaseThermalParams.withNonFourier_tauQ, BaseThermalParams.withNonFourier_muSq, dx, dt]
    norm_num
  have hT1_0 : T1 0 = -11 / 5 := by
    rw [hT1_eq, hvec.1, ha_val, hb_val]
    norm_num
  have hT1_1 : T1 1 = 11 / 5 := by
    rw [hT1_eq, hvec.2, ha_val, hb_val]
    norm_num
  have hE0 : discreteEnergy p.toDiscrete dx T₀ q₀ = 1 / 4 := by
    rw [discreteEnergy_def, Fin.sum_univ_two]
    simp only [p, GKParams.toDiscrete_tauQ, GKParams.toDiscrete_toBaseThermalParams,
      BaseThermalParams.withNonFourier_tauQ, BaseThermalParams.withNonFourier_toBaseThermalParams,
      BaseThermalParams.unit_rho, BaseThermalParams.unit_c, BaseThermalParams.unit_k,
      dx, T₀, q₀]
    norm_num
  have hq_nn : 0 ≤ (p.toDiscrete.tauQ / p.toDiscrete.k) * (dx / 2) *
      ∑ j : Fin 2, q1 j.castSucc ^ 2 := by
    have hp : 0 ≤ p.toDiscrete.tauQ / p.toDiscrete.k :=
      div_nonneg p.toDiscrete.tauQ_nonneg p.toDiscrete.k_pos.le
    exact mul_nonneg (mul_nonneg hp (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hE1 : 1 / 4 < discreteEnergy p.toDiscrete dx T1 q1 := by
    rw [discreteEnergy_def]
    have hT_val : p.toDiscrete.ρ * p.toDiscrete.c * (dx / 2) * ∑ j : Fin 2, T1 j ^ 2 =
        121 / 100 := by
      have hsum : ∑ j : Fin 2, T1 j ^ 2 = (-11 / 5) ^ 2 + (11 / 5) ^ 2 := by
        rw [Fin.sum_univ_two, hT1_0, hT1_1]
      rw [hsum]
      simp only [p, GKParams.toDiscrete_toBaseThermalParams,
        BaseThermalParams.withNonFourier_toBaseThermalParams,
        BaseThermalParams.unit_rho, BaseThermalParams.unit_c, dx]
      norm_num
    linarith
  linarith

/-! ### 5. Sign of `C_T(t)` in  (line 403) -/

/-- **Counterexample 5 ( line 403 sign of `C_T(t)`)**:
at the stationary Section 6 equilibrium state `U₀ = (15, 0) ∈ D(𝒜)`, the orbit is constant so
`(d/dt) F(e^{t 𝒜} U₀) = 0`, while `C_T(0) = -k · 15² · l < 0`. Hence the literal printed formula
`-k ‖T‖² + (τ_q / (ρ c)) ‖q‖² + C_T(t)` does not equal the right derivative of `F` at `t = 0`
(whereas the repaired sign `- C_T(t)` in `hasDerivWithinAt_gkLyapunovF` holds identically). -/
theorem erratum_lyapunovF_sign_false :
    let p : GKParams := GKParams.section6
    let U₀ : (gkOperator p).domain :=
      ⟨constTempGKState p 15, constTempGKState_mem_domain p 15⟩
    ¬ HasDerivWithinAt (fun s ↦ gkLyapunovF p (gkOrbit p (U₀ : PhaseSpace p) s))
        (-p.k * ‖(gkOrbit p (U₀ : PhaseSpace p) 0).temp‖ ^ 2 +
          (p.tauQ / (p.ρ * p.c)) * ‖(gkOrbit p (U₀ : PhaseSpace p) 0).flux‖ ^ 2 +
          gkBoundaryTerm p U₀ 0) (Ici 0) 0 := by
  intro p U₀ hprint
  have hrep := hasDerivWithinAt_gkLyapunovF U₀ (le_refl (0 : ℝ))
  have huniq :
      -p.k * ‖(gkOrbit p (U₀ : PhaseSpace p) 0).temp‖ ^ 2 +
        (p.tauQ / (p.ρ * p.c)) * ‖(gkOrbit p (U₀ : PhaseSpace p) 0).flux‖ ^ 2 +
        gkBoundaryTerm p U₀ 0 =
      -p.k * ‖(gkOrbit p (U₀ : PhaseSpace p) 0).temp‖ ^ 2 +
        (p.tauQ / (p.ρ * p.c)) * ‖(gkOrbit p (U₀ : PhaseSpace p) 0).flux‖ ^ 2 -
        gkBoundaryTerm p U₀ 0 :=
    (hprint.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (hrep.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  have hCT0 : gkBoundaryTerm p U₀ 0 = 0 := by linarith
  have hU0_orbit : gkOrbit p (U₀ : PhaseSpace p) 0 = U₀ := by
    rw [gkOrbit_def]
    exact congrArg (· (U₀ : PhaseSpace p))
      ((gkSemigroup p).toStronglyContinuousSemigroup.realOperator_of_nonpos le_rfl)
  have hmean : meanIntegralCLM p.l (gkOrbit p (U₀ : PhaseSpace p) 0).temp = 15 * p.l := by
    rw [hU0_orbit, meanIntegralCLM_apply]
    change ∫ x in Ioo (0 : ℝ) p.l, (Lp.const 2 (volume.restrict (gkInterval p.l : Set ℝ)) 15) x =
      15 * p.l
    have hc := Lp.coeFn_const 2 (volume.restrict (gkInterval p.l : Set ℝ)) (15 : ℝ)
    rw [← coe_gkInterval p.l, MeasureTheory.integral_congr_ae hc]
    simp only [Function.const_apply, setIntegral_const, smul_eq_mul, measureReal_def,
      coe_gkInterval, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal p.l_pos.le, mul_comm]
  have hstress : gkDomainStress
      ⟨gkOrbit p (U₀ : PhaseSpace p) 0, gkOrbit_mem_domain U₀.2 0⟩ =
      TauCeti.W1p.const (-p.k * 15) := by
    refine gkDomainStress_eq_of_value _ ?_
    have hfl0 : gkDomainFlux ⟨gkOrbit p (U₀ : PhaseSpace p) 0, gkOrbit_mem_domain U₀.2 0⟩ = 0 := by
      refine gkDomainFlux_eq_of_valueL _ ?_
      change TauCeti.W1p0.valueL (0 : H10On p.l) = (gkOrbit p (U₀ : PhaseSpace p) 0).flux
      rw [hU0_orbit, map_zero]
      rfl
    rw [hfl0, map_zero, smul_zero, zero_sub]
    change TauCeti.W1p.value (TauCeti.W1p.const (-p.k * 15)) =
      -(p.k • (gkOrbit p (U₀ : PhaseSpace p) 0).temp)
    rw [hU0_orbit, TauCeti.W1p.value_const, lp_const_neg_mul, neg_smul]
    rfl
  have htrace : TauCeti.W1p.intervalRepresentativeL p.l_pos
      (gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) 0, gkOrbit_mem_domain U₀.2 0⟩)
      ⟨0, left_mem_Icc.mpr p.l_pos.le⟩ = -p.k * 15 := by
    rw [hstress, TauCeti.W1p.intervalRepresentativeL_const]
    rfl
  have hCT_val : gkBoundaryTerm p U₀ 0 = -p.k * 15 * (15 * p.l) := by
    rw [gkBoundaryTerm_def, htrace, hmean]
  have hneg : gkBoundaryTerm p U₀ 0 < 0 := by
    rw [hCT_val]
    have hk : 0 < p.k := p.k_pos
    have hl : 0 < p.l := p.l_pos
    nlinarith
  linarith

end Papers.arxiv_2207_05716
