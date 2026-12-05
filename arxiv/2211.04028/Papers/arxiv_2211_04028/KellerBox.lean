module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Sharma, Shilpa Sood, "Impact of
   Radiation and Slip Conditions on MHD Flow of Nanofluid Past an Exponentially Stretched
   Surface", arXiv:2211.04028, https://arxiv.org/abs/2211.04028. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04028.QualitativeODE
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-!
# Keller-Box First-Order Reformulation, Centered Scheme, and Newton Linearization

Formalizes the Keller-box numerical discretization from Section 3.2 of Sharma and Sood
(`arXiv:2211.04028`) under standard Lean axioms, including:

## Main declarations

* First-order Keller-box system: `IsKellerFirstOrderSol`,
  `IsKellerFirstOrderSol.isReducedODEBVPSol`, `isReducedODEBVPSol_iff_isKellerFirstOrderSol`,
  `paperKellerMomentumFirstOrder`, `paperKellerSlipBC`.
* Grid and state carrier: `KellerGrid`, `KellerGrid.node`, `KellerGrid.midpoint`, `KellerState`,
  `kF`, `kM`, `kN`, `kTheta`, `kO`, `sampleKellerState`.
* Centered finite-difference scheme: `kellerCellResidual`, `SatisfiesKellerBC`,
  `IsKellerDiscreteSol`, `paperKellerMomentumFD`.
* Second-order local truncation analysis: `abs_midpoint_avg_sub_le`,
  `abs_centered_diff_sub_deriv_le`, `kellerCellResidual_truncation_bound`,
  `kellerCellResidual_truncation_o_h2`.
* Exact Fréchet Newton linearization: `newtonD1`–`newtonD6`, `newtonE1`–`newtonE8`,
  `kellerCellLinearMap`, `kellerCellQuadError`, `kellerCellResidual_add_eq`,
  `kellerCellQuadError_bound`, `hasFDerivAt_kellerCellResidual`, `SatisfiesLinearizedKellerBC`,
  `satisfiesKellerBC_add_of_linearBC`, `paperKellerZeroIncrementBC`.

## Source correspondence

* Section 3.2, Eqs. (14)–(17): first-order reformulation (`IsKellerFirstOrderSol`) and
  equivalence with the reduced similarity BVP (`isReducedODEBVPSol_iff_isKellerFirstOrderSol`).
* Section 3.2, Eqs. (18)–(24): positive-step grid (`KellerGrid`), state vector (`KellerState`),
  repaired centered finite-difference residual (`kellerCellResidual`), and discrete boundary
  conditions (`SatisfiesKellerBC`).
* Section 3.2, Eqs. (25)–(27): Newton linearization coefficients (`newtonD1`–`newtonD6`,
  `newtonE1`–`newtonE8`), exact Fréchet derivative (`kellerCellLinearMap`), quadratic remainder
  bound (`kellerCellQuadError_bound`), and linearized boundary condition preservation
  (`satisfiesKellerBC_add_of_linearBC`).

## Formalization Notes

* Eq. (15) prints `- M n` instead of `- M m` (matching `- M f'` in Eq. (9));
  `paperKellerMomentumFirstOrder` records the printed expression.
* Eq. (17) prints `m(0) = 1 + λ n(0)` instead of `m(0) = 1 + A₁ λ n(0)`; `paperKellerSlipBC`
  records the printed expression.
* The discrete momentum equation (Eq. (22)) prints `(μ_{nf}/μ_f)/(ρ_{nf} ρ_f)` instead of
  `A₁ = (μ_{nf}/μ_f)/(ρ_{nf}/ρ_f)`, `- Fr [h_j/2] (m_j + m_{j-1})²` instead of `h_j/4`, and
  `- M [h_j/2] (n_j + n_{j-1})` instead of `m_j + m_{j-1}`; `paperKellerMomentumFD` records the
  printed expression.
* Eq. (26) and its coefficient displays print an inverted sign in `(d_5)_j = (d_6)_j` on the
  `(2 + Fr)` term, a minus sign on `(e_1)_j` (with `-2 C_θ` in `(e_2)_j`), an extra `h_j` and
  missing minus signs in `(e_5)_j` and `(e_7)_j`, and inverted signs/variables in `(R_4)_j` and
  `(R_5)_j`; `kellerCellLinearMap` gives the exact Fréchet derivative of `kellerCellResidual`.
* Eq. (27) sets all seven increments `δf₀ = δm₀ = δn₀ = δθ₀ = δo₀ = δm_J = δθ_J = 0`, which
  freezes boundary values instead of enforcing the linearized slip conditions
  `δm₀ = A₁ λ δn₀` and `δθ₀ = δ δo₀`; `paperKellerZeroIncrementBC` records the printed conditions.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2211_04028

/-! ### 1. First-Order Keller-Box ODE System -/

/-- Predicate asserting that `(f, m, n, θ, o)` is a classical solution of the five-component
first-order Keller-box ODE boundary-value problem on `[0, ∞)`. -/
def IsKellerFirstOrderSol (p : ODEParams) (f m n θ o : ℝ → ℝ) : Prop :=
  (∀ η ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt f (m η) (Set.Ici 0) η ∧
    HasDerivWithinAt m (n η) (Set.Ici 0) η ∧
    HasDerivWithinAt θ (o η) (Set.Ici 0) η ∧
    HasDerivWithinAt n (rayDeriv n η) (Set.Ici 0) η ∧
    HasDerivWithinAt o (rayDeriv o η) (Set.Ici 0) η ∧
    p.A1 * rayDeriv n η + f η * n η - 2 * (m η) ^ 2 - p.K * m η - p.Fr * (m η) ^ 2 -
      p.M * m η = 0 ∧
    p.Cθ * rayDeriv o η - m η * θ η + f η * o η = 0) ∧
  ContinuousOn (rayDeriv n) (Set.Ici 0) ∧
  ContinuousOn (rayDeriv o) (Set.Ici 0) ∧
  f 0 = p.S ∧
  m 0 = 1 + p.A1 * p.lam * n 0 ∧
  θ 0 = 1 + p.del * o 0 ∧
  Tendsto m atTop (𝓝 0) ∧
  Tendsto θ atTop (𝓝 0)

/-- Definitional characterization of `IsKellerFirstOrderSol`. -/
theorem isKellerFirstOrderSol_def (p : ODEParams) (f m n θ o : ℝ → ℝ) :
    IsKellerFirstOrderSol p f m n θ o ↔
      (∀ η ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt f (m η) (Set.Ici 0) η ∧
        HasDerivWithinAt m (n η) (Set.Ici 0) η ∧
        HasDerivWithinAt θ (o η) (Set.Ici 0) η ∧
        HasDerivWithinAt n (rayDeriv n η) (Set.Ici 0) η ∧
        HasDerivWithinAt o (rayDeriv o η) (Set.Ici 0) η ∧
        p.A1 * rayDeriv n η + f η * n η - 2 * (m η) ^ 2 - p.K * m η - p.Fr * (m η) ^ 2 -
          p.M * m η = 0 ∧
        p.Cθ * rayDeriv o η - m η * θ η + f η * o η = 0) ∧
      ContinuousOn (rayDeriv n) (Set.Ici 0) ∧
      ContinuousOn (rayDeriv o) (Set.Ici 0) ∧
      f 0 = p.S ∧ m 0 = 1 + p.A1 * p.lam * n 0 ∧ θ 0 = 1 + p.del * o 0 ∧
      Tendsto m atTop (𝓝 0) ∧ Tendsto θ atTop (𝓝 0) := Iff.rfl

/-- Componentwise equivalence characterizing `IsKellerFirstOrderSol`. -/
theorem isKellerFirstOrderSol_iff (p : ODEParams) (f m n θ o : ℝ → ℝ) :
    IsKellerFirstOrderSol p f m n θ o ↔
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (m η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt m (n η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt θ (o η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt n (rayDeriv n η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt o (rayDeriv o η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ),
        p.A1 * rayDeriv n η + f η * n η - 2 * (m η) ^ 2 - p.K * m η - p.Fr * (m η) ^ 2 -
          p.M * m η = 0) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), p.Cθ * rayDeriv o η - m η * θ η + f η * o η = 0) ∧
      ContinuousOn (rayDeriv n) (Set.Ici 0) ∧
      ContinuousOn (rayDeriv o) (Set.Ici 0) ∧
      f 0 = p.S ∧ m 0 = 1 + p.A1 * p.lam * n 0 ∧ θ 0 = 1 + p.del * o 0 ∧
      Tendsto m atTop (𝓝 0) ∧ Tendsto θ atTop (𝓝 0) := by
  rw [isKellerFirstOrderSol_def]
  exact ⟨fun ⟨h_ode, hcn, hco, hf0, hm0, hθ0, htm, htθ⟩ ↦
      ⟨fun η hη ↦ (h_ode η hη).1, fun η hη ↦ (h_ode η hη).2.1,
        fun η hη ↦ (h_ode η hη).2.2.1, fun η hη ↦ (h_ode η hη).2.2.2.1,
        fun η hη ↦ (h_ode η hη).2.2.2.2.1, fun η hη ↦ (h_ode η hη).2.2.2.2.2.1,
        fun η hη ↦ (h_ode η hη).2.2.2.2.2.2, hcn, hco, hf0, hm0, hθ0, htm, htθ⟩,
    fun ⟨hd1, hd2, hd3, hd4, hd5, hm, he, hcn, hco, hf0, hm0, hθ0, htm, htθ⟩ ↦
      ⟨fun η hη ↦ ⟨hd1 η hη, hd2 η hη, hd3 η hη, hd4 η hη, hd5 η hη, hm η hη, he η hη⟩,
        hcn, hco, hf0, hm0, hθ0, htm, htθ⟩⟩

namespace IsKellerFirstOrderSol

/-- First-derivative relation for `f` on `[0, ∞)`. -/
theorem hasDerivWithinAt_f {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt f (m η) (Set.Ici 0) η := (h.1 η hη).1

/-- First-derivative relation for `m` on `[0, ∞)`. -/
theorem hasDerivWithinAt_m {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt m (n η) (Set.Ici 0) η := (h.1 η hη).2.1

/-- First-derivative relation for `θ` on `[0, ∞)`. -/
theorem hasDerivWithinAt_theta {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt θ (o η) (Set.Ici 0) η := (h.1 η hη).2.2.1

/-- First-derivative relation for `n` on `[0, ∞)`. -/
theorem hasDerivWithinAt_n {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt n (rayDeriv n η) (Set.Ici 0) η := (h.1 η hη).2.2.2.1

/-- First-derivative relation for `o` on `[0, ∞)`. -/
theorem hasDerivWithinAt_o {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt o (rayDeriv o η) (Set.Ici 0) η := (h.1 η hη).2.2.2.2.1

/-- Pointwise vanishing of the first-order momentum equation on `[0, ∞)`. -/
theorem momentum_eq_zero {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    p.A1 * rayDeriv n η + f η * n η - 2 * (m η) ^ 2 - p.K * m η - p.Fr * (m η) ^ 2 -
      p.M * m η = 0 :=
  (h.1 η hη).2.2.2.2.2.1

/-- Pointwise vanishing of the first-order energy equation on `[0, ∞)`. -/
theorem energy_eq_zero {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    p.Cθ * rayDeriv o η - m η * θ η + f η * o η = 0 :=
  (h.1 η hη).2.2.2.2.2.2

/-- Continuity of `rayDeriv n` on `[0, ∞)`. -/
theorem continuousOn_rayDeriv_n {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) : ContinuousOn (rayDeriv n) (Set.Ici 0) :=
  h.2.1

/-- Continuity of `rayDeriv o` on `[0, ∞)`. -/
theorem continuousOn_rayDeriv_o {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) : ContinuousOn (rayDeriv o) (Set.Ici 0) :=
  h.2.2.1

/-- Wall suction/blowing boundary condition `f(0) = S`. -/
theorem f_zero {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) : f 0 = p.S := h.2.2.2.1

/-- Wall velocity-slip boundary condition `m(0) = 1 + A₁ λ n(0)`. -/
theorem m_zero {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) : m 0 = 1 + p.A1 * p.lam * n 0 := h.2.2.2.2.1

/-- Wall thermal-slip boundary condition `θ(0) = 1 + δ o(0)`. -/
theorem theta_zero {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) : θ 0 = 1 + p.del * o 0 := h.2.2.2.2.2.1

/-- Far-field decay `m(η) → 0` as `η → ∞`. -/
theorem tendsto_m {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) : Tendsto m atTop (𝓝 0) := h.2.2.2.2.2.2.1

/-- Far-field decay `θ(η) → 0` as `η → ∞`. -/
theorem tendsto_theta {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) : Tendsto θ atTop (𝓝 0) := h.2.2.2.2.2.2.2

/-- Identification `m = rayDeriv f` on `[0, ∞)`. -/
theorem rayDeriv_f_eq_m {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    rayDeriv f η = m η :=
  rayDeriv_eq_of_hasDerivWithinAt hη (h.hasDerivWithinAt_f hη)

/-- Identification `n = rayDeriv2 f` on `[0, ∞)`. -/
theorem rayDeriv2_f_eq_n {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    rayDeriv2 f η = n η := by
  rw [rayDeriv2_apply]
  exact rayDeriv_eq_of_hasDerivWithinAt hη
    ((h.hasDerivWithinAt_m hη).congr (fun _ hx ↦ h.rayDeriv_f_eq_m hx) (h.rayDeriv_f_eq_m hη))

/-- Identification `rayDeriv n = rayDeriv3 f` on `[0, ∞)`. -/
theorem rayDeriv3_f_eq_rayDeriv_n {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    rayDeriv3 f η = rayDeriv n η := by
  rw [rayDeriv3_apply]
  exact rayDeriv_eq_of_hasDerivWithinAt hη
    ((h.hasDerivWithinAt_n hη).congr (fun _ hx ↦ h.rayDeriv2_f_eq_n hx) (h.rayDeriv2_f_eq_n hη))

/-- Identification `o = rayDeriv θ` on `[0, ∞)`. -/
theorem rayDeriv_theta_eq_o {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    rayDeriv θ η = o η :=
  rayDeriv_eq_of_hasDerivWithinAt hη (h.hasDerivWithinAt_theta hη)

/-- Identification `rayDeriv o = rayDeriv2 θ` on `[0, ∞)`. -/
theorem rayDeriv2_theta_eq_rayDeriv_o {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    rayDeriv2 θ η = rayDeriv o η := by
  rw [rayDeriv2_apply]
  exact rayDeriv_eq_of_hasDerivWithinAt hη
    ((h.hasDerivWithinAt_o hη).congr (fun _ hx ↦ h.rayDeriv_theta_eq_o hx)
      (h.rayDeriv_theta_eq_o hη))

/-- Forward projection: any solution of the first-order Keller-box ODE system projects to a
classical solution of the reduced momentum-energy boundary-value problem on `[0, ∞)`. -/
theorem isReducedODEBVPSol {p : ODEParams} {f m n θ o : ℝ → ℝ}
    (h : IsKellerFirstOrderSol p f m n θ o) : IsReducedODEBVPSol p f θ := by
  rw [isReducedODEBVPSol_iff, isReducedMomentumSol_def, isReducedEnergySol_def]
  refine ⟨⟨fun η hη ↦ ⟨?_, ?_, ?_, ?_⟩, ?_, h.f_zero, ?_, ?_⟩,
    ⟨fun η hη ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, h.tendsto_theta⟩⟩
  · rw [h.rayDeriv_f_eq_m hη]; exact h.hasDerivWithinAt_f hη
  · rw [h.rayDeriv2_f_eq_n hη]
    exact (h.hasDerivWithinAt_m hη).congr (fun _ hx ↦ h.rayDeriv_f_eq_m hx) (h.rayDeriv_f_eq_m hη)
  · rw [h.rayDeriv3_f_eq_rayDeriv_n hη]
    exact (h.hasDerivWithinAt_n hη).congr (fun _ hx ↦ h.rayDeriv2_f_eq_n hx)
      (h.rayDeriv2_f_eq_n hη)
  · rw [momentumODEResidual_apply, h.rayDeriv3_f_eq_rayDeriv_n hη, h.rayDeriv2_f_eq_n hη,
      h.rayDeriv_f_eq_m hη]
    have hm := h.momentum_eq_zero hη
    linarith
  · exact h.continuousOn_rayDeriv_n.congr (fun _ hx ↦ h.rayDeriv3_f_eq_rayDeriv_n hx)
  · rw [h.rayDeriv_f_eq_m self_mem_Ici, h.rayDeriv2_f_eq_n self_mem_Ici]; exact h.m_zero
  · exact h.tendsto_m.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη using (h.rayDeriv_f_eq_m hη).symm)
  · rw [h.rayDeriv_theta_eq_o hη]; exact h.hasDerivWithinAt_theta hη
  · rw [h.rayDeriv2_theta_eq_rayDeriv_o hη]
    exact (h.hasDerivWithinAt_o hη).congr (fun _ hx ↦ h.rayDeriv_theta_eq_o hx)
      (h.rayDeriv_theta_eq_o hη)
  · rw [energyODEResidual_apply, h.rayDeriv2_theta_eq_rayDeriv_o hη, h.rayDeriv_theta_eq_o hη,
      h.rayDeriv_f_eq_m hη]
    exact h.energy_eq_zero hη
  · exact h.continuousOn_rayDeriv_o.congr (fun _ hx ↦ h.rayDeriv2_theta_eq_rayDeriv_o hx)
  · rw [h.rayDeriv_theta_eq_o self_mem_Ici]; exact h.theta_zero

end IsKellerFirstOrderSol

/-- Equivalence between classical solutions of the reduced momentum-energy BVP and solutions of
the five-component first-order Keller-box ODE system on `[0, ∞)`. -/
theorem isReducedODEBVPSol_iff_isKellerFirstOrderSol (p : ODEParams) (f θ : ℝ → ℝ) :
    IsReducedODEBVPSol p f θ ↔
      IsKellerFirstOrderSol p f (rayDeriv f) (rayDeriv2 f) θ (rayDeriv θ) := by
  refine ⟨fun hsol ↦ ?_, fun hk ↦ hk.isReducedODEBVPSol⟩
  rw [isReducedODEBVPSol_iff] at hsol
  rcases hsol with ⟨hf, hθ⟩
  rw [isKellerFirstOrderSol_def]
  refine ⟨fun η hη ↦ ⟨hf.hasDerivWithinAt_f hη, hf.hasDerivWithinAt_rayDeriv hη,
      hθ.hasDerivWithinAt_theta hη, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, hf.f_zero, hf.rayDeriv_zero, hθ.theta_zero, hf.tendsto_rayDeriv, hθ.tendsto_theta⟩
  · rw [← rayDeriv3_apply]; exact hf.hasDerivWithinAt_rayDeriv2 hη
  · rw [← rayDeriv2_apply]; exact hθ.hasDerivWithinAt_rayDeriv hη
  · have hres := hf.momentumODEResidual_eq_zero hη
    rw [momentumODEResidual_apply, rayDeriv3_apply] at hres
    linarith
  · have hres := hθ.energyODEResidual_eq_zero hη
    rw [energyODEResidual_apply, rayDeriv2_apply] at hres
    linarith
  · rw [← rayDeriv3_def]; exact hf.continuousOn_rayDeriv3
  · rw [← rayDeriv2_def]; exact hθ.continuousOn_rayDeriv2

/-- Literal first-order momentum residual printed in the Keller-box transformation section
(carrying `- p.M * n` instead of `- p.M * m`), recorded for errata comparison. -/
def paperKellerMomentumFirstOrder (p : ODEParams) (f m n n' : ℝ) : ℝ :=
  p.A1 * n' + f * n - 2 * m ^ 2 - p.K * m - p.Fr * m ^ 2 - p.M * n

/-- Definitional unfolding of `paperKellerMomentumFirstOrder`. -/
theorem paperKellerMomentumFirstOrder_def (p : ODEParams) (f m n n' : ℝ) :
    paperKellerMomentumFirstOrder p f m n n' =
      p.A1 * n' + f * n - 2 * m ^ 2 - p.K * m - p.Fr * m ^ 2 - p.M * n := rfl

/-- Pointwise evaluation of `paperKellerMomentumFirstOrder`. -/
@[simp, grind =]
theorem paperKellerMomentumFirstOrder_apply (p : ODEParams) (f m n n' : ℝ) :
    paperKellerMomentumFirstOrder p f m n n' =
      p.A1 * n' + f * n - 2 * m ^ 2 - p.K * m - p.Fr * m ^ 2 - p.M * n := rfl

/-- Literal wall velocity-slip expression printed in the Keller-box boundary conditions (omitting
the viscosity-density ratio `A₁`), recorded for errata comparison. -/
def paperKellerSlipBC (p : ODEParams) (n0 : ℝ) : ℝ :=
  1 + p.lam * n0

/-- Definitional unfolding of `paperKellerSlipBC`. -/
theorem paperKellerSlipBC_def (p : ODEParams) (n0 : ℝ) :
    paperKellerSlipBC p n0 = 1 + p.lam * n0 := rfl

/-- Pointwise evaluation of `paperKellerSlipBC`. -/
@[simp, grind =]
theorem paperKellerSlipBC_apply (p : ODEParams) (n0 : ℝ) :
    paperKellerSlipBC p n0 = 1 + p.lam * n0 := rfl

/-! ### 2. Grid and State Carrier -/

/-- One-dimensional computational grid on `[0, η_∞]` with `J` cells and strictly positive step
sizes `h j > 0`. -/
@[ext]
structure KellerGrid (J : ℕ) where
  /-- Cell step sizes `h j` for `j : Fin J`. -/
  h : Fin J → ℝ
  /-- Positivity of every step size. -/
  h_pos : ∀ j : Fin J, 0 < h j

namespace KellerGrid

/-- Cumulative grid node `η_k` for `k : Fin (J + 1)`, with `η_0 = 0` and
`η_{j+1} = η_j + h_j`. -/
def node {J : ℕ} (g : KellerGrid J) : Fin (J + 1) → ℝ :=
  Fin.induction 0 (fun j prev ↦ prev + g.h j)

/-- Initial grid node vanishes: `g.node 0 = 0`. -/
@[simp]
theorem node_zero {J : ℕ} (g : KellerGrid J) : g.node 0 = 0 := rfl

/-- Step-recurrence relation `g.node j.succ = g.node j.castSucc + g.h j`. -/
@[simp]
theorem node_succ {J : ℕ} (g : KellerGrid J) (j : Fin J) :
    g.node j.succ = g.node j.castSucc + g.h j :=
  Fin.induction_succ (motive := fun _ ↦ ℝ) 0 (fun i prev ↦ prev + g.h i) j

/-- Every grid node is nonnegative. -/
theorem node_nonneg {J : ℕ} (g : KellerGrid J) : ∀ k : Fin (J + 1), 0 ≤ g.node k := by
  refine Fin.induction le_rfl (fun j ih ↦ ?_)
  rw [node_succ]
  exact add_nonneg ih (g.h_pos j).le

/-- Adjacent cell strict ordering `g.node j.castSucc < g.node j.succ`. -/
theorem node_castSucc_lt_succ {J : ℕ} (g : KellerGrid J) (j : Fin J) :
    g.node j.castSucc < g.node j.succ := by
  rw [node_succ]
  linarith [g.h_pos j]

/-- Cell width identity `g.node j.succ - g.node j.castSucc = g.h j`. -/
theorem node_succ_sub_castSucc {J : ℕ} (g : KellerGrid J) (j : Fin J) :
    g.node j.succ - g.node j.castSucc = g.h j := by
  rw [node_succ]
  ring

/-- The grid node map `g.node` is strictly increasing. -/
theorem node_strictMono {J : ℕ} (g : KellerGrid J) : StrictMono g.node := by
  have hle : ∀ b : Fin (J + 1), ∀ a : Fin (J + 1), a < b → g.node a < g.node b := by
    refine Fin.induction (fun a ha ↦ absurd ha (Nat.not_lt_zero a.val)) (fun j ih a ha ↦ ?_)
    have ha_le : a ≤ j.castSucc := Fin.le_def.mpr (Nat.lt_succ_iff.mp ha)
    rcases ha_le.eq_or_lt with rfl | halt
    · exact g.node_castSucc_lt_succ j
    · exact (ih a halt).trans (g.node_castSucc_lt_succ j)
  exact fun a b hab ↦ hle b a hab

/-- Midpoint `η_{j - 1/2} = (η_j + η_{j+1}) / 2` of cell `j : Fin J`. -/
noncomputable def midpoint {J : ℕ} (g : KellerGrid J) (j : Fin J) : ℝ :=
  (g.node j.castSucc + g.node j.succ) / 2

/-- Definitional unfolding of `KellerGrid.midpoint`. -/
theorem midpoint_def {J : ℕ} (g : KellerGrid J) (j : Fin J) :
    g.midpoint j = (g.node j.castSucc + g.node j.succ) / 2 := rfl

/-- Left half-step strict inequality `g.node j.castSucc < g.midpoint j`. -/
theorem node_castSucc_lt_midpoint {J : ℕ} (g : KellerGrid J) (j : Fin J) :
    g.node j.castSucc < g.midpoint j := by
  rw [midpoint_def]
  linarith [g.node_castSucc_lt_succ j]

/-- Right half-step strict inequality `g.midpoint j < g.node j.succ`. -/
theorem midpoint_lt_node_succ {J : ℕ} (g : KellerGrid J) (j : Fin J) :
    g.midpoint j < g.node j.succ := by
  rw [midpoint_def]
  linarith [g.node_castSucc_lt_succ j]

/-- Cell membership of the midpoint in `[g.node j.castSucc, g.node j.succ]`. -/
theorem midpoint_mem_Icc {J : ℕ} (g : KellerGrid J) (j : Fin J) :
    g.midpoint j ∈ Set.Icc (g.node j.castSucc) (g.node j.succ) :=
  ⟨(g.node_castSucc_lt_midpoint j).le, (g.midpoint_lt_node_succ j).le⟩

/-- Nonnegativity of every cell midpoint. -/
theorem midpoint_nonneg {J : ℕ} (g : KellerGrid J) (j : Fin J) : 0 ≤ g.midpoint j :=
  (g.node_nonneg j.castSucc).trans (g.node_castSucc_lt_midpoint j).le

/-- Left half-width `g.midpoint j - g.node j.castSucc = g.h j / 2`. -/
theorem midpoint_sub_node_castSucc {J : ℕ} (g : KellerGrid J) (j : Fin J) :
    g.midpoint j - g.node j.castSucc = g.h j / 2 := by
  rw [midpoint_def, node_succ]
  ring

/-- Right half-width `g.node j.succ - g.midpoint j = g.h j / 2`. -/
theorem node_succ_sub_midpoint {J : ℕ} (g : KellerGrid J) (j : Fin J) :
    g.node j.succ - g.midpoint j = g.h j / 2 := by
  rw [midpoint_def, node_succ]
  ring

end KellerGrid

/-- Discrete nodal state array `(f_k, m_k, n_k, θ_k, o_k)` across `k : Fin (J + 1)`. -/
abbrev KellerState (J : ℕ) := Fin (J + 1) → Fin 5 → ℝ

/-- Nodal stream-function component `f_k` of a discrete Keller state. -/
def kF {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : ℝ := w k 0

/-- Nodal velocity component `m_k` of a discrete Keller state. -/
def kM {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : ℝ := w k 1

/-- Nodal shear-stress component `n_k` of a discrete Keller state. -/
def kN {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : ℝ := w k 2

/-- Nodal temperature component `θ_k` of a discrete Keller state. -/
def kTheta {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : ℝ := w k 3

/-- Nodal temperature-gradient component `o_k` of a discrete Keller state. -/
def kO {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : ℝ := w k 4

/-- Definitional unfolding of `kF`. -/
theorem kF_def {J : ℕ} (w : KellerState J) : kF w = fun k ↦ w k 0 := rfl

/-- Pointwise evaluation of `kF`. -/
@[simp, grind =]
theorem kF_apply {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : kF w k = w k 0 := rfl

/-- Definitional unfolding of `kM`. -/
theorem kM_def {J : ℕ} (w : KellerState J) : kM w = fun k ↦ w k 1 := rfl

/-- Pointwise evaluation of `kM`. -/
@[simp, grind =]
theorem kM_apply {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : kM w k = w k 1 := rfl

/-- Definitional unfolding of `kN`. -/
theorem kN_def {J : ℕ} (w : KellerState J) : kN w = fun k ↦ w k 2 := rfl

/-- Pointwise evaluation of `kN`. -/
@[simp, grind =]
theorem kN_apply {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : kN w k = w k 2 := rfl

/-- Definitional unfolding of `kTheta`. -/
theorem kTheta_def {J : ℕ} (w : KellerState J) : kTheta w = fun k ↦ w k 3 := rfl

/-- Pointwise evaluation of `kTheta`. -/
@[simp, grind =]
theorem kTheta_apply {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : kTheta w k = w k 3 := rfl

/-- Definitional unfolding of `kO`. -/
theorem kO_def {J : ℕ} (w : KellerState J) : kO w = fun k ↦ w k 4 := rfl

/-- Pointwise evaluation of `kO`. -/
@[simp, grind =]
theorem kO_apply {J : ℕ} (w : KellerState J) (k : Fin (J + 1)) : kO w k = w k 4 := rfl

/-- Sampled discrete state obtained by evaluating `(f, rayDeriv f, rayDeriv2 f, θ, rayDeriv θ)`
at the grid nodes `g.node k`. -/
noncomputable def sampleKellerState {J : ℕ} (g : KellerGrid J) (f θ : ℝ → ℝ) : KellerState J :=
  fun k ↦ ![f (g.node k), rayDeriv f (g.node k), rayDeriv2 f (g.node k),
    θ (g.node k), rayDeriv θ (g.node k)]

/-- Definitional unfolding of `sampleKellerState`. -/
theorem sampleKellerState_def {J : ℕ} (g : KellerGrid J) (f θ : ℝ → ℝ) :
    sampleKellerState g f θ = fun k ↦ ![f (g.node k), rayDeriv f (g.node k),
      rayDeriv2 f (g.node k), θ (g.node k), rayDeriv θ (g.node k)] := rfl

/-- Nodal evaluation of `sampleKellerState`. -/
theorem sampleKellerState_apply {J : ℕ} (g : KellerGrid J) (f θ : ℝ → ℝ) (k : Fin (J + 1)) :
    sampleKellerState g f θ k = ![f (g.node k), rayDeriv f (g.node k),
      rayDeriv2 f (g.node k), θ (g.node k), rayDeriv θ (g.node k)] := rfl

/-- Zeroth component (`f`) of `sampleKellerState`. -/
@[simp, grind =]
theorem sampleKellerState_apply_zero {J : ℕ} (g : KellerGrid J) (f θ : ℝ → ℝ)
    (k : Fin (J + 1)) : sampleKellerState g f θ k 0 = f (g.node k) := rfl

/-- First component (`m`) of `sampleKellerState`. -/
@[simp, grind =]
theorem sampleKellerState_apply_one {J : ℕ} (g : KellerGrid J) (f θ : ℝ → ℝ)
    (k : Fin (J + 1)) : sampleKellerState g f θ k 1 = rayDeriv f (g.node k) := rfl

/-- Second component (`n`) of `sampleKellerState`. -/
@[simp, grind =]
theorem sampleKellerState_apply_two {J : ℕ} (g : KellerGrid J) (f θ : ℝ → ℝ)
    (k : Fin (J + 1)) : sampleKellerState g f θ k 2 = rayDeriv2 f (g.node k) := rfl

/-- Third component (`θ`) of `sampleKellerState`. -/
@[simp, grind =]
theorem sampleKellerState_apply_three {J : ℕ} (g : KellerGrid J) (f θ : ℝ → ℝ)
    (k : Fin (J + 1)) : sampleKellerState g f θ k 3 = θ (g.node k) := rfl

/-- Fourth component (`o`) of `sampleKellerState`. -/
@[simp, grind =]
theorem sampleKellerState_apply_four {J : ℕ} (g : KellerGrid J) (f θ : ℝ → ℝ)
    (k : Fin (J + 1)) : sampleKellerState g f θ k 4 = rayDeriv θ (g.node k) := rfl

/-! ### 3. Centered Finite-Difference Scheme -/

/-- Centered finite-difference cell residual on cell `j : Fin J` for the repaired five-equation
Keller-box discretization. -/
noncomputable def kellerCellResidual (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : Fin 5 → ℝ :=
  ![(kF w j.succ - kF w j.castSucc) - g.h j * (kM w j.succ + kM w j.castSucc) / 2,
    (kM w j.succ - kM w j.castSucc) - g.h j * (kN w j.succ + kN w j.castSucc) / 2,
    (kTheta w j.succ - kTheta w j.castSucc) - g.h j * (kO w j.succ + kO w j.castSucc) / 2,
    p.A1 * (kN w j.succ - kN w j.castSucc) +
      (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kN w j.succ + kN w j.castSucc) -
      2 * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
      p.K * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) -
      p.Fr * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
      p.M * (g.h j / 2) * (kM w j.succ + kM w j.castSucc),
    p.Cθ * (kO w j.succ - kO w j.castSucc) -
      (g.h j / 4) * (kM w j.succ + kM w j.castSucc) * (kTheta w j.succ + kTheta w j.castSucc) +
      (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kO w j.succ + kO w j.castSucc)]

/-- Definitional unfolding of `kellerCellResidual`. -/
theorem kellerCellResidual_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) :
    kellerCellResidual p g w j =
      ![(kF w j.succ - kF w j.castSucc) - g.h j * (kM w j.succ + kM w j.castSucc) / 2,
        (kM w j.succ - kM w j.castSucc) - g.h j * (kN w j.succ + kN w j.castSucc) / 2,
        (kTheta w j.succ - kTheta w j.castSucc) - g.h j * (kO w j.succ + kO w j.castSucc) / 2,
        p.A1 * (kN w j.succ - kN w j.castSucc) +
          (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kN w j.succ + kN w j.castSucc) -
          2 * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
          p.K * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) -
          p.Fr * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
          p.M * (g.h j / 2) * (kM w j.succ + kM w j.castSucc),
        p.Cθ * (kO w j.succ - kO w j.castSucc) -
          (g.h j / 4) * (kM w j.succ + kM w j.castSucc) *
            (kTheta w j.succ + kTheta w j.castSucc) +
          (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kO w j.succ + kO w j.castSucc)] :=
  rfl

/-- Componentwise evaluation of `kellerCellResidual`. -/
theorem kellerCellResidual_apply (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) (i : Fin 5) :
    kellerCellResidual p g w j i =
      (![(kF w j.succ - kF w j.castSucc) - g.h j * (kM w j.succ + kM w j.castSucc) / 2,
        (kM w j.succ - kM w j.castSucc) - g.h j * (kN w j.succ + kN w j.castSucc) / 2,
        (kTheta w j.succ - kTheta w j.castSucc) - g.h j * (kO w j.succ + kO w j.castSucc) / 2,
        p.A1 * (kN w j.succ - kN w j.castSucc) +
          (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kN w j.succ + kN w j.castSucc) -
          2 * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
          p.K * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) -
          p.Fr * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
          p.M * (g.h j / 2) * (kM w j.succ + kM w j.castSucc),
        p.Cθ * (kO w j.succ - kO w j.castSucc) -
          (g.h j / 4) * (kM w j.succ + kM w j.castSucc) *
            (kTheta w j.succ + kTheta w j.castSucc) +
          (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kO w j.succ + kO w j.castSucc)] :
        Fin 5 → ℝ) i := rfl

/-- Zeroth component (`f' = m`) of `kellerCellResidual`. -/
@[simp, grind =]
theorem kellerCellResidual_apply_zero (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) :
    kellerCellResidual p g w j 0 =
      (kF w j.succ - kF w j.castSucc) - g.h j * (kM w j.succ + kM w j.castSucc) / 2 := rfl

/-- First component (`m' = n`) of `kellerCellResidual`. -/
@[simp, grind =]
theorem kellerCellResidual_apply_one (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) :
    kellerCellResidual p g w j 1 =
      (kM w j.succ - kM w j.castSucc) - g.h j * (kN w j.succ + kN w j.castSucc) / 2 := rfl

/-- Second component (`θ' = o`) of `kellerCellResidual`. -/
@[simp, grind =]
theorem kellerCellResidual_apply_two (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) :
    kellerCellResidual p g w j 2 =
      (kTheta w j.succ - kTheta w j.castSucc) - g.h j * (kO w j.succ + kO w j.castSucc) / 2 :=
  rfl

/-- Third component (momentum) of `kellerCellResidual`. -/
@[simp, grind =]
theorem kellerCellResidual_apply_three (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) :
    kellerCellResidual p g w j 3 =
      p.A1 * (kN w j.succ - kN w j.castSucc) +
        (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kN w j.succ + kN w j.castSucc) -
        2 * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
        p.K * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) -
        p.Fr * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
        p.M * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) := rfl

/-- Fourth component (energy) of `kellerCellResidual`. -/
@[simp, grind =]
theorem kellerCellResidual_apply_four (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) :
    kellerCellResidual p g w j 4 =
      p.Cθ * (kO w j.succ - kO w j.castSucc) -
        (g.h j / 4) * (kM w j.succ + kM w j.castSucc) * (kTheta w j.succ + kTheta w j.castSucc) +
        (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kO w j.succ + kO w j.castSucc) := rfl

/-- Discrete boundary conditions at the wall (`k = 0`) and truncated far-field boundary
(`k = Fin.last J`). -/
def SatisfiesKellerBC (p : ODEParams) {J : ℕ} (w : KellerState J) : Prop :=
  kF w 0 = p.S ∧
  kM w 0 = 1 + p.A1 * p.lam * kN w 0 ∧
  kTheta w 0 = 1 + p.del * kO w 0 ∧
  kM w (Fin.last J) = 0 ∧
  kTheta w (Fin.last J) = 0

/-- Definitional unfolding of `SatisfiesKellerBC`. -/
theorem satisfiesKellerBC_def (p : ODEParams) {J : ℕ} (w : KellerState J) :
    SatisfiesKellerBC p w ↔
      kF w 0 = p.S ∧ kM w 0 = 1 + p.A1 * p.lam * kN w 0 ∧
      kTheta w 0 = 1 + p.del * kO w 0 ∧ kM w (Fin.last J) = 0 ∧
      kTheta w (Fin.last J) = 0 := Iff.rfl

/-- Componentwise equivalence for `SatisfiesKellerBC`. -/
@[simp, grind =]
theorem satisfiesKellerBC_iff (p : ODEParams) {J : ℕ} (w : KellerState J) :
    SatisfiesKellerBC p w ↔
      kF w 0 = p.S ∧ kM w 0 = 1 + p.A1 * p.lam * kN w 0 ∧
      kTheta w 0 = 1 + p.del * kO w 0 ∧ kM w (Fin.last J) = 0 ∧
      kTheta w (Fin.last J) = 0 := Iff.rfl

/-- Predicate stating that `w` solves the centered Keller-box finite-difference equations on
every cell together with the discrete boundary conditions. -/
def IsKellerDiscreteSol (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) : Prop :=
  (∀ j : Fin J, kellerCellResidual p g w j = 0) ∧ SatisfiesKellerBC p w

/-- Definitional unfolding of `IsKellerDiscreteSol`. -/
theorem isKellerDiscreteSol_def (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) :
    IsKellerDiscreteSol p g w ↔
      (∀ j : Fin J, kellerCellResidual p g w j = 0) ∧ SatisfiesKellerBC p w := Iff.rfl

/-- Equivalence characterizing `IsKellerDiscreteSol`. -/
@[simp, grind =]
theorem isKellerDiscreteSol_iff (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) :
    IsKellerDiscreteSol p g w ↔
      (∀ j : Fin J, kellerCellResidual p g w j = 0) ∧ SatisfiesKellerBC p w := Iff.rfl

/-- Literal discrete momentum cell expression printed in the finite-difference scheme (with
`A₁ / ρ_f²`, `Fr h_j / 2`, and `- M (h_j / 2) (n_{j+1} + n_j)`), recorded for errata comparison. -/
noncomputable def paperKellerMomentumFD (p : ODEParams) (ρf : ℝ) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) : ℝ :=
  (p.A1 / ρf ^ 2) * (kN w j.succ - kN w j.castSucc) +
    (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kN w j.succ + kN w j.castSucc) -
    2 * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
    p.K * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) -
    p.Fr * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) ^ 2 -
    p.M * (g.h j / 2) * (kN w j.succ + kN w j.castSucc)

/-- Definitional unfolding of `paperKellerMomentumFD`. -/
theorem paperKellerMomentumFD_def (p : ODEParams) (ρf : ℝ) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) :
    paperKellerMomentumFD p ρf g w j =
      (p.A1 / ρf ^ 2) * (kN w j.succ - kN w j.castSucc) +
        (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kN w j.succ + kN w j.castSucc) -
        2 * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
        p.K * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) -
        p.Fr * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) ^ 2 -
        p.M * (g.h j / 2) * (kN w j.succ + kN w j.castSucc) := rfl

/-- Pointwise evaluation of `paperKellerMomentumFD`. -/
@[simp, grind =]
theorem paperKellerMomentumFD_apply (p : ODEParams) (ρf : ℝ) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) :
    paperKellerMomentumFD p ρf g w j =
      (p.A1 / ρf ^ 2) * (kN w j.succ - kN w j.castSucc) +
        (g.h j / 4) * (kF w j.succ + kF w j.castSucc) * (kN w j.succ + kN w j.castSucc) -
        2 * (g.h j / 4) * (kM w j.succ + kM w j.castSucc) ^ 2 -
        p.K * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) -
        p.Fr * (g.h j / 2) * (kM w j.succ + kM w j.castSucc) ^ 2 -
        p.M * (g.h j / 2) * (kN w j.succ + kN w j.castSucc) := rfl

/-! ### 4. Second-Order Local Truncation Error Analysis -/

private lemma abs_le_of_hasDerivAt_bound_pow {F F' : ℝ → ℝ} {C h : ℝ} (n : ℕ) (hn : 1 ≤ n)
    (hh : 0 < h) (hF0 : F 0 = 0) (hF_cont : ContinuousOn F (Set.Icc 0 h))
    (hF_deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt F (F' t) t)
    (h_bd : ∀ t ∈ Set.Ioo 0 h, |F' t| ≤ C * t ^ (n - 1)) :
    |F h| ≤ (C / n) * h ^ n := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h1 : AntitoneOn (fun t ↦ F t - (C / n) * t ^ n) (Set.Icc 0 h) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ F' t - C * t ^ (n - 1)) (convex_Icc 0 h)
      (hF_cont.sub (continuousOn_const.mul (continuousOn_id.pow n))) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hp : HasDerivAt (fun s ↦ (C / n) * s ^ n) (C * t ^ (n - 1)) t :=
        ((hasDerivAt_pow n t).const_mul (C / n)).congr_deriv (by field_simp [hn_ne])
      exact ((hF_deriv t ht).sub hp).hasDerivWithinAt
    · rw [interior_Icc] at ht
      linarith [(abs_le.mp (h_bd t ht)).2]
  have h2 : AntitoneOn (fun t ↦ -F t - (C / n) * t ^ n) (Set.Icc 0 h) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ -F' t - C * t ^ (n - 1)) (convex_Icc 0 h)
      (hF_cont.neg.sub (continuousOn_const.mul (continuousOn_id.pow n))) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hp : HasDerivAt (fun s ↦ (C / n) * s ^ n) (C * t ^ (n - 1)) t :=
        ((hasDerivAt_pow n t).const_mul (C / n)).congr_deriv (by field_simp [hn_ne])
      exact (((hF_deriv t ht).neg).sub hp).hasDerivWithinAt
    · rw [interior_Icc] at ht
      linarith [(abs_le.mp (h_bd t ht)).1]
  have hu := h1 (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh.le
  have hl := h2 (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh.le
  dsimp only at hu hl
  simp [hF0, zero_pow (by omega : n ≠ 0)] at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sub_le_of_abs_hasDerivAt_le {ψ ψ' : ℝ → ℝ} {c d B : ℝ} (hcd : c ≤ d)
    (hψ_cont : ContinuousOn ψ (Set.Icc c d))
    (hψ_deriv : ∀ x ∈ Set.Ioo c d, HasDerivAt ψ (ψ' x) x)
    (hB : ∀ x ∈ Set.Ioo c d, |ψ' x| ≤ B) :
    |ψ d - ψ c| ≤ B * (d - c) := by
  rcases hcd.eq_or_lt with rfl | hcd_lt
  · simp
  have hd_pos : 0 < d - c := sub_pos.mpr hcd_lt
  have hmaps : ∀ t ∈ Set.Icc 0 (d - c), c + t ∈ Set.Icc c d :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn (fun t ↦ ψ (c + t) - ψ c) (Set.Icc 0 (d - c)) :=
    (hψ_cont.comp (continuous_const.add continuous_id).continuousOn hmaps).sub continuousOn_const
  have hderiv : ∀ t ∈ Set.Ioo 0 (d - c), HasDerivAt (fun s ↦ ψ (c + s) - ψ c) (ψ' (c + t)) t :=
    fun t ht ↦ (((hψ_deriv (c + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t
      ((hasDerivAt_id t).const_add c)).sub_const (ψ c)).congr_deriv (by ring)
  have hbd : ∀ t ∈ Set.Ioo 0 (d - c), |ψ' (c + t)| ≤ B * t ^ (1 - 1) := fun t ht ↦ by
    simpa using hB (c + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa using abs_le_of_hasDerivAt_bound_pow 1 le_rfl hd_pos (by simp) hcont hderiv hbd

private lemma mid_pm_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc 0 ((b - a) / 2)) :
    (a + b) / 2 + t ∈ Set.Icc a b ∧ (a + b) / 2 - t ∈ Set.Icc a b :=
  ⟨⟨by linarith [ht.1, hab], by linarith [ht.2]⟩, ⟨by linarith [ht.2], by linarith [ht.1, hab]⟩⟩

private lemma mid_pm_mem_Ioo {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Ioo 0 ((b - a) / 2)) :
    (a + b) / 2 + t ∈ Set.Ioo a b ∧ (a + b) / 2 - t ∈ Set.Ioo a b ∧
      Set.Icc ((a + b) / 2 - t) ((a + b) / 2 + t) ⊆ Set.Ioo a b :=
  ⟨⟨by linarith [ht.1, hab], by linarith [ht.2]⟩, ⟨by linarith [ht.2], by linarith [ht.1, hab]⟩,
    fun _ hu ↦ ⟨by linarith [ht.2, hu.1], by linarith [ht.2, hu.2]⟩⟩

/-- Second-order midpoint averaging error bound `|(φ a + φ b) / 2 - φ ((a + b) / 2)| ≤
M2 * (b - a) ^ 2 / 8` on `[a, b]` when `|φ''| ≤ M2` on `(a, b)`. -/
theorem abs_midpoint_avg_sub_le {φ φ' φ'' : ℝ → ℝ} {a b M2 : ℝ} (hab : a ≤ b)
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφ_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt φ (φ' x) x)
    (hφ'_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt φ' (φ'' x) x)
    (hM2 : ∀ x ∈ Set.Ioo a b, |φ'' x| ≤ M2) :
    |(φ a + φ b) / 2 - φ ((a + b) / 2)| ≤ M2 * (b - a) ^ 2 / 8 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  let mid : ℝ := (a + b) / 2
  let h : ℝ := (b - a) / 2
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  let g : ℝ → ℝ := fun t ↦ (φ (mid + t) + φ (mid - t)) / 2 - φ mid
  have hg_cont : ContinuousOn g (Set.Icc 0 h) :=
    (((hφ_cont.comp (continuous_const.add continuous_id).continuousOn
      (fun t ht ↦ (mid_pm_mem_Icc hab_lt ht).1)).add
      (hφ_cont.comp (continuous_const.sub continuous_id).continuousOn
      (fun t ht ↦ (mid_pm_mem_Icc hab_lt ht).2))).div_const 2).sub continuousOn_const
  have hg_deriv : ∀ t ∈ Set.Ioo 0 h,
      HasDerivAt g ((φ' (mid + t) - φ' (mid - t)) / 2) t := fun t ht ↦ by
    have hp := (hφ_deriv (mid + t) (mid_pm_mem_Ioo hab_lt ht).1).comp t
      ((hasDerivAt_id t).const_add mid)
    have hm := (hφ_deriv (mid - t) (mid_pm_mem_Ioo hab_lt ht).2.1).comp t
      ((hasDerivAt_id t).const_sub mid)
    exact (((hp.add hm).div_const 2).sub_const (φ mid)).congr_deriv (by ring)
  have hg_bound : ∀ t ∈ Set.Ioo 0 h, |(φ' (mid + t) - φ' (mid - t)) / 2| ≤ M2 * t ^ (2 - 1) := by
    intro t ht
    have hsub := (mid_pm_mem_Ioo hab_lt ht).2.2
    have hdiff := abs_sub_le_of_abs_hasDerivAt_le (by linarith [ht.1] : mid - t ≤ mid + t)
      (fun u hu ↦ (hφ'_deriv u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ hφ'_deriv u (hsub (Ioo_subset_Icc_self hu)))
      (fun u hu ↦ hM2 u (hsub (Ioo_subset_Icc_self hu)))
    rw [abs_div, abs_two]; norm_num; linarith
  have hgh : g h = (φ a + φ b) / 2 - φ ((a + b) / 2) := by
    have ha_eq : mid - h = a := by dsimp only [mid, h]; ring
    have hb_eq : mid + h = b := by dsimp only [mid, h]; ring
    simp only [g, ha_eq, hb_eq, mid]; ring
  have h_pow := abs_le_of_hasDerivAt_bound_pow 2 (by decide) hh_pos
    (by simp only [g, add_zero, sub_zero]; ring) hg_cont hg_deriv hg_bound
  have h_eq : (M2 / (2 : ℕ)) * h ^ 2 = M2 * (b - a) ^ 2 / 8 := by dsimp only [h]; norm_num; ring
  rw [← hgh]; exact h_pow.trans_eq h_eq

/-- Second-order centered finite-difference error bound
`|(φ b - φ a) / (b - a) - φ' ((a + b) / 2)| ≤ M3 * (b - a) ^ 2 / 24` on `[a, b]` when
`|φ'''| ≤ M3` on `(a, b)`. -/
theorem abs_centered_diff_sub_deriv_le {φ φ' φ'' φ''' : ℝ → ℝ} {a b M3 : ℝ} (hab : a < b)
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφ_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt φ (φ' x) x)
    (hφ'_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt φ' (φ'' x) x)
    (hφ''_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt φ'' (φ''' x) x)
    (hM3 : ∀ x ∈ Set.Ioo a b, |φ''' x| ≤ M3) :
    |(φ b - φ a) / (b - a) - φ' ((a + b) / 2)| ≤ M3 * (b - a) ^ 2 / 24 := by
  let mid : ℝ := (a + b) / 2
  let h : ℝ := (b - a) / 2
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  let F : ℝ → ℝ := fun t ↦ φ (mid + t) - φ (mid - t) - 2 * t * φ' mid
  have hF_cont : ContinuousOn F (Set.Icc 0 h) :=
    ((hφ_cont.comp (continuous_const.add continuous_id).continuousOn
      (fun t ht ↦ (mid_pm_mem_Icc hab ht).1)).sub
      (hφ_cont.comp (continuous_const.sub continuous_id).continuousOn
      (fun t ht ↦ (mid_pm_mem_Icc hab ht).2))).sub
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  have hF_deriv : ∀ t ∈ Set.Ioo 0 h,
      HasDerivAt F (φ' (mid + t) + φ' (mid - t) - 2 * φ' mid) t := fun t ht ↦ by
    have hp := (hφ_deriv (mid + t) (mid_pm_mem_Ioo hab ht).1).comp t
      ((hasDerivAt_id t).const_add mid)
    have hm := (hφ_deriv (mid - t) (mid_pm_mem_Ioo hab ht).2.1).comp t
      ((hasDerivAt_id t).const_sub mid)
    have hlin : HasDerivAt (fun s ↦ 2 * s * φ' mid) (2 * φ' mid) t :=
      (((hasDerivAt_id t).const_mul 2).mul_const (φ' mid)).congr_deriv (by ring)
    exact ((hp.sub hm).sub hlin).congr_deriv (by ring)
  have hF_bound : ∀ t ∈ Set.Ioo 0 h,
      |φ' (mid + t) + φ' (mid - t) - 2 * φ' mid| ≤ M3 * t ^ (3 - 1) := fun t ht ↦ by
    have hsub := (mid_pm_mem_Ioo hab ht).2.2
    have havg := abs_midpoint_avg_sub_le (by linarith [ht.1] : mid - t ≤ mid + t)
      (fun u hu ↦ (hφ'_deriv u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ hφ'_deriv u (hsub (Ioo_subset_Icc_self hu)))
      (fun u hu ↦ hφ''_deriv u (hsub (Ioo_subset_Icc_self hu)))
      (fun u hu ↦ hM3 u (hsub (Ioo_subset_Icc_self hu)))
    have hmid_eq : (mid - t + (mid + t)) / 2 = mid := by ring
    rw [hmid_eq] at havg
    have h_eq : φ' (mid + t) + φ' (mid - t) - 2 * φ' mid =
        2 * ((φ' (mid - t) + φ' (mid + t)) / 2 - φ' mid) := by ring
    have hrhs : 2 * (M3 * (mid + t - (mid - t)) ^ 2 / 8) = M3 * t ^ (3 - 1) := by
      norm_num; ring
    rw [h_eq, abs_mul, abs_two]; linarith
  have hFh : F h = (b - a) * ((φ b - φ a) / (b - a) - φ' mid) := by
    have ha_eq : mid - h = a := by dsimp only [mid, h]; ring
    have hb_eq : mid + h = b := by dsimp only [mid, h]; ring
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    simp only [F, ha_eq, hb_eq, mid]; field_simp [hba]; ring
  have h_pow := abs_le_of_hasDerivAt_bound_pow 3 (by decide) hh_pos (by simp [F])
    hF_cont hF_deriv hF_bound
  have h_eq : (M3 / (3 : ℕ)) * h ^ 3 = (b - a) * (M3 * (b - a) ^ 2 / 24) := by
    dsimp only [h]; norm_num; ring
  have hFh_abs := h_pow.trans_eq h_eq
  rw [hFh, abs_mul, abs_of_pos (sub_pos.mpr hab)] at hFh_abs
  exact le_of_mul_le_mul_left hFh_abs (sub_pos.mpr hab)

private lemma abs_avg_mul_sub_le {x0 x1 xmid y0 y1 ymid M h : ℝ} (hM : 0 ≤ M)
    (hx_bd : |xmid| ≤ M) (hy_bd : |y0| ≤ M ∧ |y1| ≤ M)
    (hx : |(x0 + x1) / 2 - xmid| ≤ M * h ^ 2 / 8)
    (hy : |(y0 + y1) / 2 - ymid| ≤ M * h ^ 2 / 8) :
    |((x1 + x0) / 2) * ((y1 + y0) / 2) - xmid * ymid| ≤ M ^ 2 * h ^ 2 / 4 := by
  have hy_avg : |(y1 + y0) / 2| ≤ M := by
    rw [abs_div, abs_two]
    linarith [abs_add_le y1 y0]
  have hx' : |(x1 + x0) / 2 - xmid| ≤ M * h ^ 2 / 8 := by rwa [add_comm x1 x0]
  have hy' : |(y1 + y0) / 2 - ymid| ≤ M * h ^ 2 / 8 := by rwa [add_comm y1 y0]
  have h_split : ((x1 + x0) / 2) * ((y1 + y0) / 2) - xmid * ymid =
      ((x1 + x0) / 2 - xmid) * ((y1 + y0) / 2) + xmid * ((y1 + y0) / 2 - ymid) := by ring
  rw [h_split]
  have h1 : |((x1 + x0) / 2 - xmid) * ((y1 + y0) / 2)| ≤ (M * h ^ 2 / 8) * M := by
    rw [abs_mul]
    exact mul_le_mul hx' hy_avg (abs_nonneg _) (by positivity)
  have h2 : |xmid * ((y1 + y0) / 2 - ymid)| ≤ M * (M * h ^ 2 / 8) := by
    rw [abs_mul]
    exact mul_le_mul hx_bd hy' (abs_nonneg _) hM
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_trapezoid_err_le {u0 u1 d0 d1 dmid M h : ℝ} (hh : 0 < h)
    (hu : |(u1 - u0) / h - dmid| ≤ M * h ^ 2 / 24)
    (hd : |(d0 + d1) / 2 - dmid| ≤ M * h ^ 2 / 8) :
    |(u1 - u0) - h * (d1 + d0) / 2| ≤ (M / 6) * h ^ 3 := by
  have h_eq : (u1 - u0) - h * (d1 + d0) / 2 =
      h * ((u1 - u0) / h - dmid) - h * ((d0 + d1) / 2 - dmid) := by
    field_simp [hh.ne']
    ring
  rw [h_eq]
  have ht1 : |h * ((u1 - u0) / h - dmid)| ≤ h * (M * h ^ 2 / 24) := by
    rw [abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hu hh.le
  have ht2 : |h * ((d0 + d1) / 2 - dmid)| ≤ h * (M * h ^ 2 / 8) := by
    rw [abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hd hh.le
  exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

/-- Explicit cell-consistency constant bounding the local truncation error of the centered
Keller-box scheme in terms of the ODE parameters and `C^2`/`C^3` solution bounds. -/
def kellerTruncationConst (p : ODEParams) (M : ℝ) : ℝ :=
  (1 + |p.A1| + |p.Cθ| + |p.K + p.M|) * M + (1 + |2 + p.Fr|) * M ^ 2

/-- Definitional unfolding of `kellerTruncationConst`. -/
theorem kellerTruncationConst_def (p : ODEParams) (M : ℝ) :
    kellerTruncationConst p M =
      (1 + |p.A1| + |p.Cθ| + |p.K + p.M|) * M + (1 + |2 + p.Fr|) * M ^ 2 := rfl

/-- Local truncation error bound `O(h_j^3)` for the cell residual evaluated at a sampled classical
solution possessing bounded derivatives up to `f^{(5)}` and `θ^{(4)}` on the cell. -/
theorem kellerCellResidual_truncation_bound {p : ODEParams} {f θ f4 f5 θ3 θ4 : ℝ → ℝ}
    {J : ℕ} (g : KellerGrid J) (j : Fin J) {M : ℝ}
    (hsol : IsReducedODEBVPSol p f θ)
    (hf4 : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ),
      HasDerivAt (rayDeriv3 f) (f4 x) x)
    (hf5 : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ), HasDerivAt f4 (f5 x) x)
    (hθ3 : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ),
      HasDerivAt (rayDeriv2 θ) (θ3 x) x)
    (hθ4 : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ), HasDerivAt θ3 (θ4 x) x)
    (hf_bd : ∀ x ∈ Set.Icc (g.node j.castSucc) (g.node j.succ),
      |f x| ≤ M ∧ |rayDeriv f x| ≤ M ∧ |rayDeriv2 f x| ≤ M)
    (hθ_bd : ∀ x ∈ Set.Icc (g.node j.castSucc) (g.node j.succ),
      |θ x| ≤ M ∧ |rayDeriv θ x| ≤ M)
    (hder_bd : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ),
      |rayDeriv3 f x| ≤ M ∧ |f4 x| ≤ M ∧ |f5 x| ≤ M ∧
      |rayDeriv2 θ x| ≤ M ∧ |θ3 x| ≤ M ∧ |θ4 x| ≤ M) :
    ∀ i : Fin 5,
      |kellerCellResidual p g (sampleKellerState g f θ) j i| ≤
        kellerTruncationConst p M * g.h j ^ 3 := by
  let a : ℝ := g.node j.castSucc
  let b : ℝ := g.node j.succ
  let mid : ℝ := g.midpoint j
  let h : ℝ := g.h j
  have hab : a < b := g.node_castSucc_lt_succ j
  have hba : b - a = h := g.node_succ_sub_castSucc j
  have hmid : (a + b) / 2 = mid := (g.midpoint_def j).symm
  have hh_pos : 0 < h := g.h_pos j
  have ha_nonneg : 0 ≤ a := g.node_nonneg j.castSucc
  have hM : 0 ≤ M := (abs_nonneg (f a)).trans (hf_bd a (left_mem_Icc.mpr hab.le)).1
  have hsub_ici : Set.Icc a b ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ ha_nonneg.trans hx.1
  have hd : ∀ (φ φ' : ℝ → ℝ),
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (φ' η) (Set.Ici 0) η) →
      ∀ x ∈ Set.Ioo a b, HasDerivAt φ (φ' x) x :=
    fun φ φ' hφ x hx ↦
      hasDerivAt_rayDeriv_of_pos (ha_nonneg.trans_lt hx.1) (hφ x (ha_nonneg.trans hx.1.le))
  have hf_d := hd f (rayDeriv f) (fun _ hη ↦ hsol.1.hasDerivWithinAt_f hη)
  have hm_d := hd (rayDeriv f) (rayDeriv2 f) (fun _ hη ↦ hsol.1.hasDerivWithinAt_rayDeriv hη)
  have hn_d := hd (rayDeriv2 f) (rayDeriv3 f) (fun _ hη ↦ hsol.1.hasDerivWithinAt_rayDeriv2 hη)
  have hθ_d := hd θ (rayDeriv θ) (fun _ hη ↦ hsol.2.hasDerivWithinAt_theta hη)
  have ho_d := hd (rayDeriv θ) (rayDeriv2 θ) (fun _ hη ↦ hsol.2.hasDerivWithinAt_rayDeriv hη)
  have hf_diff := abs_centered_diff_sub_deriv_le hab (hsol.1.continuousOn_f.mono hsub_ici)
    hf_d hm_d hn_d (fun x hx ↦ (hder_bd x hx).1)
  have hm_diff := abs_centered_diff_sub_deriv_le hab (hsol.1.continuousOn_rayDeriv.mono hsub_ici)
    hm_d hn_d hf4 (fun x hx ↦ (hder_bd x hx).2.1)
  have hn_diff := abs_centered_diff_sub_deriv_le hab (hsol.1.continuousOn_rayDeriv2.mono hsub_ici)
    hn_d hf4 hf5 (fun x hx ↦ (hder_bd x hx).2.2.1)
  have hθ_diff := abs_centered_diff_sub_deriv_le hab (hsol.2.continuousOn_theta.mono hsub_ici)
    hθ_d ho_d hθ3 (fun x hx ↦ (hder_bd x hx).2.2.2.2.1)
  have ho_diff := abs_centered_diff_sub_deriv_le hab (hsol.2.continuousOn_rayDeriv.mono hsub_ici)
    ho_d hθ3 hθ4 (fun x hx ↦ (hder_bd x hx).2.2.2.2.2)
  have hf_avg := abs_midpoint_avg_sub_le hab.le (hsol.1.continuousOn_f.mono hsub_ici)
    hf_d hm_d (fun x hx ↦ (hf_bd x (Ioo_subset_Icc_self hx)).2.2)
  have hm_avg := abs_midpoint_avg_sub_le hab.le (hsol.1.continuousOn_rayDeriv.mono hsub_ici)
    hm_d hn_d (fun x hx ↦ (hder_bd x hx).1)
  have hn_avg := abs_midpoint_avg_sub_le hab.le (hsol.1.continuousOn_rayDeriv2.mono hsub_ici)
    hn_d hf4 (fun x hx ↦ (hder_bd x hx).2.1)
  have hθ_avg := abs_midpoint_avg_sub_le hab.le (hsol.2.continuousOn_theta.mono hsub_ici)
    hθ_d ho_d (fun x hx ↦ (hder_bd x hx).2.2.2.1)
  have ho_avg := abs_midpoint_avg_sub_le hab.le (hsol.2.continuousOn_rayDeriv.mono hsub_ici)
    ho_d hθ3 (fun x hx ↦ (hder_bd x hx).2.2.2.2.1)
  rw [hba, hmid] at hf_diff hm_diff hn_diff hθ_diff ho_diff hf_avg hm_avg hn_avg hθ_avg ho_avg
  have hmid_mem : mid ∈ Set.Icc a b := g.midpoint_mem_Icc j
  have ha_mem : a ∈ Set.Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Set.Icc a b := right_mem_Icc.mpr hab.le
  have h_ode_m := hsol.1.momentumODEResidual_eq_zero (g.midpoint_nonneg j)
  rw [momentumODEResidual_apply] at h_ode_m
  have h_ode_e := hsol.2.energyODEResidual_eq_zero (g.midpoint_nonneg j)
  rw [energyODEResidual_apply] at h_ode_e
  have hC_ge : ∀ (cL cQ : ℝ),
      cL ≤ 1 + |p.A1| + |p.Cθ| + |p.K + p.M| → cQ ≤ 1 + |2 + p.Fr| →
      (cL * M + cQ * M ^ 2) * h ^ 3 ≤ kellerTruncationConst p M * h ^ 3 :=
    fun cL cQ hcL hcQ ↦ by
      rw [kellerTruncationConst_def]
      exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hcL hM)
        (mul_le_mul_of_nonneg_right hcQ (sq_nonneg M))) (pow_nonneg hh_pos.le 3)
  have h_sixth : (M / 6) * h ^ 3 ≤ kellerTruncationConst p M * h ^ 3 := by
    have hcL : (1 / 6 : ℝ) ≤ 1 + |p.A1| + |p.Cθ| + |p.K + p.M| := by
      linarith [abs_nonneg p.A1, abs_nonneg p.Cθ, abs_nonneg (p.K + p.M)]
    have hcQ : (0 : ℝ) ≤ 1 + |2 + p.Fr| := by linarith [abs_nonneg (2 + p.Fr)]
    exact (show (M / 6) * h ^ 3 = ((1 / 6 : ℝ) * M + 0 * M ^ 2) * h ^ 3 by ring) ▸
      hC_ge (1 / 6) 0 hcL hcQ
  have h_m1 : ∀ {c d bd : ℝ}, |d| ≤ bd → |c * (h * d)| ≤ |c| * (h * bd) := fun hc ↦ by
    rw [abs_mul, abs_mul, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hh_pos.le) (abs_nonneg _)
  have h_m2 : ∀ {c d bd : ℝ}, |d| ≤ bd → |h * c * d| ≤ h * |c| * bd := fun hc ↦ by
    rw [abs_mul, abs_mul, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_left hc (mul_nonneg hh_pos.le (abs_nonneg _))
  have h_m3 : ∀ {d bd : ℝ}, |d| ≤ bd → |h * d| ≤ h * bd := fun hc ↦ by
    rw [abs_mul, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_left hc hh_pos.le
  intro i
  fin_cases i
  · change |kellerCellResidual p g (sampleKellerState g f θ) j 0| ≤
      kellerTruncationConst p M * g.h j ^ 3
    simp only [kellerCellResidual_apply_zero, kF_apply, kM_apply, sampleKellerState_apply_zero,
      sampleKellerState_apply_one]
    exact (abs_trapezoid_err_le hh_pos hf_diff hm_avg).trans h_sixth
  · change |kellerCellResidual p g (sampleKellerState g f θ) j 1| ≤
      kellerTruncationConst p M * g.h j ^ 3
    simp only [kellerCellResidual_apply_one, kM_apply, kN_apply, sampleKellerState_apply_one,
      sampleKellerState_apply_two]
    exact (abs_trapezoid_err_le hh_pos hm_diff hn_avg).trans h_sixth
  · change |kellerCellResidual p g (sampleKellerState g f θ) j 2| ≤
      kellerTruncationConst p M * g.h j ^ 3
    simp only [kellerCellResidual_apply_two, kTheta_apply, kO_apply, sampleKellerState_apply_three,
      sampleKellerState_apply_four]
    exact (abs_trapezoid_err_le hh_pos hθ_diff ho_avg).trans h_sixth
  · change |kellerCellResidual p g (sampleKellerState g f θ) j 3| ≤
      kellerTruncationConst p M * g.h j ^ 3
    simp only [kellerCellResidual_apply_three, kF_apply, kM_apply, kN_apply,
      sampleKellerState_apply_zero, sampleKellerState_apply_one, sampleKellerState_apply_two]
    let f_avg := (f b + f a) / 2
    let m_avg := (rayDeriv f b + rayDeriv f a) / 2
    let n_avg := (rayDeriv2 f b + rayDeriv2 f a) / 2
    have h_ode0 : h * (p.A1 * rayDeriv3 f mid + f mid * rayDeriv2 f mid -
        (2 + p.Fr) * rayDeriv f mid ^ 2 - (p.K + p.M) * rayDeriv f mid) = 0 := by
      rw [h_ode_m, mul_zero]
    have h_eq : p.A1 * (rayDeriv2 f b - rayDeriv2 f a) +
        (h / 4) * (f b + f a) * (rayDeriv2 f b + rayDeriv2 f a) -
        2 * (h / 4) * (rayDeriv f b + rayDeriv f a) ^ 2 -
        p.K * (h / 2) * (rayDeriv f b + rayDeriv f a) -
        p.Fr * (h / 4) * (rayDeriv f b + rayDeriv f a) ^ 2 -
        p.M * (h / 2) * (rayDeriv f b + rayDeriv f a) =
        p.A1 * (h * ((rayDeriv2 f b - rayDeriv2 f a) / h - rayDeriv3 f mid)) +
          h * (f_avg * n_avg - f mid * rayDeriv2 f mid) -
          h * (2 + p.Fr) * (m_avg * m_avg - rayDeriv f mid * rayDeriv f mid) -
          h * (p.K + p.M) * ((rayDeriv f a + rayDeriv f b) / 2 - rayDeriv f mid) := by
      rw [← sub_zero (p.A1 * (rayDeriv2 f b - rayDeriv2 f a) + _), ← h_ode0]
      dsimp only [f_avg, m_avg, n_avg]; field_simp [hh_pos.ne']; ring
    have h_fn := abs_avg_mul_sub_le hM (hf_bd mid hmid_mem).1
      ⟨(hf_bd a ha_mem).2.2, (hf_bd b hb_mem).2.2⟩ hf_avg hn_avg
    have h_mm := abs_avg_mul_sub_le hM (hf_bd mid hmid_mem).2.1
      ⟨(hf_bd a ha_mem).2.1, (hf_bd b hb_mem).2.1⟩ hm_avg hm_avg
    have h_tri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (h_m1 (c := p.A1) hn_diff) (h_m3 h_fn)))
      (h_m2 (c := 2 + p.Fr) h_mm))) (h_m2 (c := p.K + p.M) hm_avg))
    have h_fac : |p.A1| * (h * (M * h ^ 2 / 24)) + h * (M ^ 2 * h ^ 2 / 4) +
        h * |2 + p.Fr| * (M ^ 2 * h ^ 2 / 4) + h * |p.K + p.M| * (M * h ^ 2 / 8) =
        ((|p.A1| / 24 + |p.K + p.M| / 8) * M + ((1 + |2 + p.Fr|) / 4) * M ^ 2) * h ^ 3 := by
      ring
    have hcL : |p.A1| / 24 + |p.K + p.M| / 8 ≤ 1 + |p.A1| + |p.Cθ| + |p.K + p.M| := by
      linarith [abs_nonneg p.A1, abs_nonneg p.Cθ, abs_nonneg (p.K + p.M)]
    have hcQ : (1 + |2 + p.Fr|) / 4 ≤ 1 + |2 + p.Fr| := by linarith [abs_nonneg (2 + p.Fr)]
    exact (h_eq ▸ h_tri).trans (h_fac ▸ hC_ge _ _ hcL hcQ)
  · change |kellerCellResidual p g (sampleKellerState g f θ) j 4| ≤
      kellerTruncationConst p M * g.h j ^ 3
    simp only [kellerCellResidual_apply_four, kF_apply, kM_apply, kTheta_apply, kO_apply,
      sampleKellerState_apply_zero, sampleKellerState_apply_one, sampleKellerState_apply_three,
      sampleKellerState_apply_four]
    let f_avg := (f b + f a) / 2
    let m_avg := (rayDeriv f b + rayDeriv f a) / 2
    let θ_avg := (θ b + θ a) / 2
    let o_avg := (rayDeriv θ b + rayDeriv θ a) / 2
    have h_ode0 : h * (p.Cθ * rayDeriv2 θ mid - rayDeriv f mid * θ mid + f mid * rayDeriv θ mid) =
        0 := by
      rw [h_ode_e, mul_zero]
    have h_eq : p.Cθ * (rayDeriv θ b - rayDeriv θ a) -
        (h / 4) * (rayDeriv f b + rayDeriv f a) * (θ b + θ a) +
        (h / 4) * (f b + f a) * (rayDeriv θ b + rayDeriv θ a) =
        p.Cθ * (h * ((rayDeriv θ b - rayDeriv θ a) / h - rayDeriv2 θ mid)) -
          h * (m_avg * θ_avg - rayDeriv f mid * θ mid) +
          h * (f_avg * o_avg - f mid * rayDeriv θ mid) := by
      rw [← sub_zero (p.Cθ * (rayDeriv θ b - rayDeriv θ a) - _ + _), ← h_ode0]
      dsimp only [f_avg, m_avg, θ_avg, o_avg]; field_simp [hh_pos.ne']; ring
    have h_mθ := abs_avg_mul_sub_le hM (hf_bd mid hmid_mem).2.1
      ⟨(hθ_bd a ha_mem).1, (hθ_bd b hb_mem).1⟩ hm_avg hθ_avg
    have h_fo := abs_avg_mul_sub_le hM (hf_bd mid hmid_mem).1
      ⟨(hθ_bd a ha_mem).2, (hθ_bd b hb_mem).2⟩ hf_avg ho_avg
    have h_tri := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (h_m1 (c := p.Cθ) ho_diff) (h_m3 h_mθ))) (h_m3 h_fo))
    have h_fac : |p.Cθ| * (h * (M * h ^ 2 / 24)) + h * (M ^ 2 * h ^ 2 / 4) +
        h * (M ^ 2 * h ^ 2 / 4) = ((|p.Cθ| / 24) * M + (1 / 2 : ℝ) * M ^ 2) * h ^ 3 := by ring
    have hcL : |p.Cθ| / 24 ≤ 1 + |p.A1| + |p.Cθ| + |p.K + p.M| := by
      linarith [abs_nonneg p.A1, abs_nonneg p.Cθ, abs_nonneg (p.K + p.M)]
    have hcQ : (1 / 2 : ℝ) ≤ 1 + |2 + p.Fr| := by linarith [abs_nonneg (2 + p.Fr)]
    exact (h_eq ▸ h_tri).trans (h_fac ▸ hC_ge _ _ hcL hcQ)

/-- Second-order consistency corollary `|(kellerCellResidual ... j i) / g.h j| ≤ C * g.h j ^ 2`
for the centered Keller-box discretization. -/
theorem kellerCellResidual_truncation_o_h2 {p : ODEParams} {f θ f4 f5 θ3 θ4 : ℝ → ℝ}
    {J : ℕ} (g : KellerGrid J) (j : Fin J) {M : ℝ}
    (hsol : IsReducedODEBVPSol p f θ)
    (hf4 : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ),
      HasDerivAt (rayDeriv3 f) (f4 x) x)
    (hf5 : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ), HasDerivAt f4 (f5 x) x)
    (hθ3 : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ),
      HasDerivAt (rayDeriv2 θ) (θ3 x) x)
    (hθ4 : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ), HasDerivAt θ3 (θ4 x) x)
    (hf_bd : ∀ x ∈ Set.Icc (g.node j.castSucc) (g.node j.succ),
      |f x| ≤ M ∧ |rayDeriv f x| ≤ M ∧ |rayDeriv2 f x| ≤ M)
    (hθ_bd : ∀ x ∈ Set.Icc (g.node j.castSucc) (g.node j.succ),
      |θ x| ≤ M ∧ |rayDeriv θ x| ≤ M)
    (hder_bd : ∀ x ∈ Set.Ioo (g.node j.castSucc) (g.node j.succ),
      |rayDeriv3 f x| ≤ M ∧ |f4 x| ≤ M ∧ |f5 x| ≤ M ∧
      |rayDeriv2 θ x| ≤ M ∧ |θ3 x| ≤ M ∧ |θ4 x| ≤ M) :
    ∀ i : Fin 5,
      |kellerCellResidual p g (sampleKellerState g f θ) j i / g.h j| ≤
        kellerTruncationConst p M * g.h j ^ 2 := by
  intro i
  have hbound := kellerCellResidual_truncation_bound g j hsol hf4 hf5 hθ3 hθ4 hf_bd hθ_bd hder_bd i
  rw [abs_div, abs_of_pos (g.h_pos j), div_le_iff₀ (g.h_pos j)]
  linarith [show kellerTruncationConst p M * g.h j ^ 2 * g.h j =
    kellerTruncationConst p M * g.h j ^ 3 by ring]

/-! ### 5. Exact Newton Linearization and Fréchet Derivative -/

/-- Momentum Newton coefficient `d₁` multiplying `δn_{j+1}` on cell `j`. -/
noncomputable def newtonD1 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : ℝ := p.A1 + (g.h j / 2) * ((kF w j.succ + kF w j.castSucc) / 2)

/-- Definitional unfolding of `newtonD1`. -/
theorem newtonD1_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonD1 p g w j = p.A1 + (g.h j / 2) * ((kF w j.succ + kF w j.castSucc) / 2) := rfl

/-- Momentum Newton coefficient `d₂` multiplying `δn_j` on cell `j`. -/
noncomputable def newtonD2 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : ℝ := newtonD1 p g w j - 2 * p.A1

/-- Definitional unfolding of `newtonD2`. -/
theorem newtonD2_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonD2 p g w j = newtonD1 p g w j - 2 * p.A1 := rfl

/-- Momentum Newton coefficient `d₃` multiplying `δf_{j+1}` on cell `j`. -/
noncomputable def newtonD3 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  (g.h j / 2) * ((kN w j.succ + kN w j.castSucc) / 2)

/-- Definitional unfolding of `newtonD3`. -/
theorem newtonD3_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonD3 g w j = (g.h j / 2) * ((kN w j.succ + kN w j.castSucc) / 2) := rfl

/-- Momentum Newton coefficient `d₄` multiplying `δf_j` on cell `j`. -/
noncomputable def newtonD4 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  newtonD3 g w j

/-- Definitional unfolding of `newtonD4`. -/
theorem newtonD4_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonD4 g w j = newtonD3 g w j := rfl

/-- Momentum Newton coefficient `d₅` multiplying `δm_{j+1}` on cell `j`. -/
noncomputable def newtonD5 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : ℝ :=
  -((2 + p.Fr) * g.h j * ((kM w j.succ + kM w j.castSucc) / 2) + (p.K + p.M) * (g.h j / 2))

/-- Definitional unfolding of `newtonD5`. -/
theorem newtonD5_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonD5 p g w j = -((2 + p.Fr) * g.h j * ((kM w j.succ + kM w j.castSucc) / 2) +
      (p.K + p.M) * (g.h j / 2)) := rfl

/-- Momentum Newton coefficient `d₆` multiplying `δm_j` on cell `j`. -/
noncomputable def newtonD6 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : ℝ := newtonD5 p g w j

/-- Definitional unfolding of `newtonD6`. -/
theorem newtonD6_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonD6 p g w j = newtonD5 p g w j := rfl

/-- Energy Newton coefficient `e₁` multiplying `δo_{j+1}` on cell `j`. -/
noncomputable def newtonE1 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : ℝ := p.Cθ + (g.h j / 2) * ((kF w j.succ + kF w j.castSucc) / 2)

/-- Definitional unfolding of `newtonE1`. -/
theorem newtonE1_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonE1 p g w j = p.Cθ + (g.h j / 2) * ((kF w j.succ + kF w j.castSucc) / 2) := rfl

/-- Energy Newton coefficient `e₂` multiplying `δo_j` on cell `j`. -/
noncomputable def newtonE2 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : ℝ := newtonE1 p g w j - 2 * p.Cθ

/-- Definitional unfolding of `newtonE2`. -/
theorem newtonE2_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonE2 p g w j = newtonE1 p g w j - 2 * p.Cθ := rfl

/-- Energy Newton coefficient `e₃` multiplying `δf_{j+1}` on cell `j`. -/
noncomputable def newtonE3 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  (g.h j / 2) * ((kO w j.succ + kO w j.castSucc) / 2)

/-- Definitional unfolding of `newtonE3`. -/
theorem newtonE3_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonE3 g w j = (g.h j / 2) * ((kO w j.succ + kO w j.castSucc) / 2) := rfl

/-- Energy Newton coefficient `e₄` multiplying `δf_j` on cell `j`. -/
noncomputable def newtonE4 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  newtonE3 g w j

/-- Definitional unfolding of `newtonE4`. -/
theorem newtonE4_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonE4 g w j = newtonE3 g w j := rfl

/-- Energy Newton coefficient `e₅` multiplying `δm_{j+1}` on cell `j`. -/
noncomputable def newtonE5 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  -(g.h j / 2) * ((kTheta w j.succ + kTheta w j.castSucc) / 2)

/-- Definitional unfolding of `newtonE5`. -/
theorem newtonE5_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonE5 g w j = -(g.h j / 2) * ((kTheta w j.succ + kTheta w j.castSucc) / 2) := rfl

/-- Energy Newton coefficient `e₆` multiplying `δm_j` on cell `j`. -/
noncomputable def newtonE6 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  newtonE5 g w j

/-- Definitional unfolding of `newtonE6`. -/
theorem newtonE6_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonE6 g w j = newtonE5 g w j := rfl

/-- Energy Newton coefficient `e₇` multiplying `δθ_{j+1}` on cell `j`. -/
noncomputable def newtonE7 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  -(g.h j / 2) * ((kM w j.succ + kM w j.castSucc) / 2)

/-- Definitional unfolding of `newtonE7`. -/
theorem newtonE7_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonE7 g w j = -(g.h j / 2) * ((kM w j.succ + kM w j.castSucc) / 2) := rfl

/-- Energy Newton coefficient `e₈` multiplying `δθ_j` on cell `j`. -/
noncomputable def newtonE8 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  newtonE7 g w j

/-- Definitional unfolding of `newtonE8`. -/
theorem newtonE8_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    newtonE8 g w j = newtonE7 g w j := rfl

private lemma abs_kellerState_le {J : ℕ} (δ : KellerState J) (k : Fin (J + 1)) (r : Fin 5) :
    |δ k r| ≤ ‖δ‖ := (norm_le_pi_norm (δ k) r).trans (norm_le_pi_norm δ k)

/-- Exact Fréchet derivative (Newton Jacobian operator) of the cell residual `kellerCellResidual`
at state `w` on cell `j`. -/
noncomputable def kellerCellLinearMap (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) : KellerState J →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦
        ![(kF δ j.succ - kF δ j.castSucc) - g.h j * (kM δ j.succ + kM δ j.castSucc) / 2,
          (kM δ j.succ - kM δ j.castSucc) - g.h j * (kN δ j.succ + kN δ j.castSucc) / 2,
          (kTheta δ j.succ - kTheta δ j.castSucc) - g.h j * (kO δ j.succ + kO δ j.castSucc) / 2,
          newtonD1 p g w j * kN δ j.succ + newtonD2 p g w j * kN δ j.castSucc +
            newtonD3 g w j * kF δ j.succ + newtonD4 g w j * kF δ j.castSucc +
            newtonD5 p g w j * kM δ j.succ + newtonD6 p g w j * kM δ j.castSucc,
          newtonE1 p g w j * kO δ j.succ + newtonE2 p g w j * kO δ j.castSucc +
            newtonE3 g w j * kF δ j.succ + newtonE4 g w j * kF δ j.castSucc +
            newtonE5 g w j * kM δ j.succ + newtonE6 g w j * kM δ j.castSucc +
            newtonE7 g w j * kTheta δ j.succ + newtonE8 g w j * kTheta δ j.castSucc]
      map_add' := fun δ₁ δ₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c δ ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Zeroth component of `kellerCellLinearMap`. -/
@[simp, grind =]
theorem kellerCellLinearMap_apply_zero (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w δ : KellerState J) (j : Fin J) : kellerCellLinearMap p g w j δ 0 =
      (kF δ j.succ - kF δ j.castSucc) - g.h j * (kM δ j.succ + kM δ j.castSucc) / 2 := rfl

/-- First component of `kellerCellLinearMap`. -/
@[simp, grind =]
theorem kellerCellLinearMap_apply_one (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w δ : KellerState J) (j : Fin J) : kellerCellLinearMap p g w j δ 1 =
      (kM δ j.succ - kM δ j.castSucc) - g.h j * (kN δ j.succ + kN δ j.castSucc) / 2 := rfl

/-- Second component of `kellerCellLinearMap`. -/
@[simp, grind =]
theorem kellerCellLinearMap_apply_two (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w δ : KellerState J) (j : Fin J) : kellerCellLinearMap p g w j δ 2 =
      (kTheta δ j.succ - kTheta δ j.castSucc) -
        g.h j * (kO δ j.succ + kO δ j.castSucc) / 2 := rfl

/-- Third component of `kellerCellLinearMap`. -/
@[simp, grind =]
theorem kellerCellLinearMap_apply_three (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w δ : KellerState J) (j : Fin J) : kellerCellLinearMap p g w j δ 3 =
      newtonD1 p g w j * kN δ j.succ + newtonD2 p g w j * kN δ j.castSucc +
        newtonD3 g w j * kF δ j.succ + newtonD4 g w j * kF δ j.castSucc +
        newtonD5 p g w j * kM δ j.succ + newtonD6 p g w j * kM δ j.castSucc := rfl

/-- Fourth component of `kellerCellLinearMap`. -/
@[simp, grind =]
theorem kellerCellLinearMap_apply_four (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w δ : KellerState J) (j : Fin J) : kellerCellLinearMap p g w j δ 4 =
      newtonE1 p g w j * kO δ j.succ + newtonE2 p g w j * kO δ j.castSucc +
        newtonE3 g w j * kF δ j.succ + newtonE4 g w j * kF δ j.castSucc +
        newtonE5 g w j * kM δ j.succ + newtonE6 g w j * kM δ j.castSucc +
        newtonE7 g w j * kTheta δ j.succ + newtonE8 g w j * kTheta δ j.castSucc := rfl

/-- Exact quadratic remainder of the cell residual under an increment `δ`. -/
noncomputable def kellerCellQuadError {J : ℕ} (p : ODEParams) (g : KellerGrid J)
    (δ : KellerState J) (j : Fin J) : Fin 5 → ℝ :=
  ![0, 0, 0,
    (g.h j / 4) * (kF δ j.succ + kF δ j.castSucc) * (kN δ j.succ + kN δ j.castSucc) -
      (2 + p.Fr) * (g.h j / 4) * (kM δ j.succ + kM δ j.castSucc) ^ 2,
    -(g.h j / 4) * (kM δ j.succ + kM δ j.castSucc) * (kTheta δ j.succ + kTheta δ j.castSucc) +
      (g.h j / 4) * (kF δ j.succ + kF δ j.castSucc) * (kO δ j.succ + kO δ j.castSucc)]

/-- Definitional unfolding of `kellerCellQuadError`. -/
theorem kellerCellQuadError_def {J : ℕ} (p : ODEParams) (g : KellerGrid J)
    (δ : KellerState J) (j : Fin J) : kellerCellQuadError p g δ j = ![0, 0, 0,
      (g.h j / 4) * (kF δ j.succ + kF δ j.castSucc) * (kN δ j.succ + kN δ j.castSucc) -
        (2 + p.Fr) * (g.h j / 4) * (kM δ j.succ + kM δ j.castSucc) ^ 2,
      -(g.h j / 4) * (kM δ j.succ + kM δ j.castSucc) * (kTheta δ j.succ + kTheta δ j.castSucc) +
        (g.h j / 4) * (kF δ j.succ + kF δ j.castSucc) * (kO δ j.succ + kO δ j.castSucc)] := rfl

/-- Zeroth component of `kellerCellQuadError`. -/
@[simp, grind =]
theorem kellerCellQuadError_apply_zero {J : ℕ} (p : ODEParams) (g : KellerGrid J)
    (δ : KellerState J) (j : Fin J) : kellerCellQuadError p g δ j 0 = 0 := rfl

/-- First component of `kellerCellQuadError`. -/
@[simp, grind =]
theorem kellerCellQuadError_apply_one {J : ℕ} (p : ODEParams) (g : KellerGrid J)
    (δ : KellerState J) (j : Fin J) : kellerCellQuadError p g δ j 1 = 0 := rfl

/-- Second component of `kellerCellQuadError`. -/
@[simp, grind =]
theorem kellerCellQuadError_apply_two {J : ℕ} (p : ODEParams) (g : KellerGrid J)
    (δ : KellerState J) (j : Fin J) : kellerCellQuadError p g δ j 2 = 0 := rfl

/-- Third component of `kellerCellQuadError`. -/
@[simp, grind =]
theorem kellerCellQuadError_apply_three {J : ℕ} (p : ODEParams) (g : KellerGrid J)
    (δ : KellerState J) (j : Fin J) : kellerCellQuadError p g δ j 3 =
      (g.h j / 4) * (kF δ j.succ + kF δ j.castSucc) * (kN δ j.succ + kN δ j.castSucc) -
        (2 + p.Fr) * (g.h j / 4) * (kM δ j.succ + kM δ j.castSucc) ^ 2 := rfl

/-- Fourth component of `kellerCellQuadError`. -/
@[simp, grind =]
theorem kellerCellQuadError_apply_four {J : ℕ} (p : ODEParams) (g : KellerGrid J)
    (δ : KellerState J) (j : Fin J) : kellerCellQuadError p g δ j 4 =
      -(g.h j / 4) * (kM δ j.succ + kM δ j.castSucc) * (kTheta δ j.succ + kTheta δ j.castSucc) +
        (g.h j / 4) * (kF δ j.succ + kF δ j.castSucc) * (kO δ j.succ + kO δ j.castSucc) := rfl

/-- Exact Taylor expansion of the cell residual into residual + Jacobian + quadratic error. -/
theorem kellerCellResidual_add_eq (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w δ : KellerState J) (j : Fin J) : kellerCellResidual p g (w + δ) j =
      kellerCellResidual p g w j + kellerCellLinearMap p g w j δ +
        kellerCellQuadError p g δ j := by
  ext i; fin_cases i
  · change kellerCellResidual p g (w + δ) j 0 = _ + _; simp; ring
  · change kellerCellResidual p g (w + δ) j 1 = _ + _; simp; ring
  · change kellerCellResidual p g (w + δ) j 2 = _ + _; simp; ring
  · change kellerCellResidual p g (w + δ) j 3 = _ + _
    simp [newtonD1_def, newtonD2_def, newtonD3_def, newtonD4_def, newtonD5_def, newtonD6_def]; ring
  · change kellerCellResidual p g (w + δ) j 4 = _ + _
    simp [newtonE1_def, newtonE2_def, newtonE3_def, newtonE4_def, newtonE5_def, newtonE6_def,
      newtonE7_def, newtonE8_def]; ring

/-- Quadratic norm bound on `kellerCellQuadError` in terms of `‖δ‖ ^ 2`. -/
theorem kellerCellQuadError_bound (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (δ : KellerState J) (j : Fin J) :
    ‖kellerCellQuadError p g δ j‖ ≤ g.h j * (2 + |2 + p.Fr|) * ‖δ‖ ^ 2 := by
  have hh4 : 0 < g.h j / 4 := by linarith [g.h_pos j]
  have hC : 0 ≤ g.h j * (2 + |2 + p.Fr|) :=
    mul_nonneg (g.h_pos j).le (by linarith [abs_nonneg (2 + p.Fr)])
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (sq_nonneg ‖δ‖))).mpr fun i ↦ ?_
  have hsum : ∀ (r : Fin 5), |δ j.succ r + δ j.castSucc r| ≤ 2 * ‖δ‖ := fun r ↦
    (abs_add_le _ _).trans (by
      linarith [abs_kellerState_le δ j.succ r, abs_kellerState_le δ j.castSucc r])
  have hprod : ∀ (r₁ r₂ : Fin 5),
      |(g.h j / 4) * (δ j.succ r₁ + δ j.castSucc r₁) * (δ j.succ r₂ + δ j.castSucc r₂)| ≤
        g.h j * ‖δ‖ ^ 2 := fun r₁ r₂ ↦ by
    rw [abs_mul, abs_mul, abs_of_pos hh4, mul_assoc]
    have h12 := mul_le_mul_of_nonneg_left
      (mul_le_mul (hsum r₁) (hsum r₂) (abs_nonneg _) (by positivity)) hh4.le
    have h_eq : (g.h j / 4) * (2 * ‖δ‖ * (2 * ‖δ‖)) = g.h j * ‖δ‖ ^ 2 := by ring
    exact h12.trans_eq h_eq
  have h0 : 0 ≤ g.h j * (2 + |2 + p.Fr|) * ‖δ‖ ^ 2 := mul_nonneg hC (sq_nonneg _)
  fin_cases i
  · change |kellerCellQuadError p g δ j 0| ≤ _; rwa [kellerCellQuadError_apply_zero, abs_zero]
  · change |kellerCellQuadError p g δ j 1| ≤ _; rwa [kellerCellQuadError_apply_one, abs_zero]
  · change |kellerCellQuadError p g δ j 2| ≤ _; rwa [kellerCellQuadError_apply_two, abs_zero]
  · change |kellerCellQuadError p g δ j 3| ≤ _
    rw [kellerCellQuadError_apply_three]; dsimp [kF, kM, kN]
    have ht2 : |(2 + p.Fr) * (g.h j / 4) * (δ j.succ 1 + δ j.castSucc 1) ^ 2| ≤
        |2 + p.Fr| * g.h j * ‖δ‖ ^ 2 := by
      have hsq : |g.h j / 4 * (δ j.succ 1 + δ j.castSucc 1) ^ 2| ≤ g.h j * ‖δ‖ ^ 2 := by
        rw [sq, ← mul_assoc]; exact hprod 1 1
      rw [mul_assoc (2 + p.Fr), abs_mul]
      exact (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)).trans_eq (by ring)
    have hle : g.h j * ‖δ‖ ^ 2 + |2 + p.Fr| * g.h j * ‖δ‖ ^ 2 ≤
        g.h j * (2 + |2 + p.Fr|) * ‖δ‖ ^ 2 := by
      have h1 : 0 ≤ g.h j * ‖δ‖ ^ 2 := mul_nonneg (g.h_pos j).le (sq_nonneg _)
      linarith
    exact ((abs_sub _ _).trans (add_le_add (hprod 0 2) ht2)).trans hle
  · change |kellerCellQuadError p g δ j 4| ≤ _
    rw [kellerCellQuadError_apply_four]; dsimp [kF, kM, kTheta, kO]
    have ht1 : |-(g.h j / 4) * (δ j.succ 1 + δ j.castSucc 1) * (δ j.succ 3 + δ j.castSucc 3)| ≤
        g.h j * ‖δ‖ ^ 2 := by rw [neg_mul, neg_mul, abs_neg]; exact hprod 1 3
    have hle : g.h j * ‖δ‖ ^ 2 + g.h j * ‖δ‖ ^ 2 ≤ g.h j * (2 + |2 + p.Fr|) * ‖δ‖ ^ 2 := by
      have h1 : 0 ≤ g.h j * |2 + p.Fr| * ‖δ‖ ^ 2 :=
        mul_nonneg (mul_nonneg (g.h_pos j).le (abs_nonneg _)) (sq_nonneg _)
      linarith
    exact ((abs_add_le _ _).trans (add_le_add ht1 (hprod 0 4))).trans hle

/-- Exact Fréchet differentiability of the cell residual `x ↦ kellerCellResidual p g x j` at
every state `w`, with Fréchet derivative `kellerCellLinearMap p g w j`. -/
theorem hasFDerivAt_kellerCellResidual (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) :
    HasFDerivAt (fun x ↦ kellerCellResidual p g x j) (kellerCellLinearMap p g w j) w := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := g.h j * (2 + |2 + p.Fr|)
  have hC_nonneg : 0 ≤ C := mul_nonneg (g.h_pos j).le (by linarith [abs_nonneg (2 + p.Fr)])
  have hC_pos : 0 < C + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : KellerState J) (div_pos hc hC_pos)] with δ hδ
  rw [Metric.mem_ball, dist_zero_right] at hδ
  have h_sub : kellerCellResidual p g (w + δ) j - kellerCellResidual p g w j -
      kellerCellLinearMap p g w j δ = kellerCellQuadError p g δ j := by
    rw [kellerCellResidual_add_eq]; abel
  rw [h_sub]
  have hCδ : C * ‖δ‖ ≤ c := by
    have h1 := (mul_le_mul_of_nonneg_left hδ.le hC_nonneg).trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (div_pos hc hC_pos).le)
    exact h1.trans_eq (mul_div_cancel₀ c hC_pos.ne')
  have h_mul := mul_le_mul_of_nonneg_right hCδ (norm_nonneg δ)
  rw [show C * ‖δ‖ * ‖δ‖ = C * ‖δ‖ ^ 2 by ring] at h_mul
  exact (kellerCellQuadError_bound p g δ j).trans h_mul

/-- Homogeneous linearized boundary conditions for Newton increments `δ`, preserving
`SatisfiesKellerBC p w` under `w ↦ w + δ`. -/
def SatisfiesLinearizedKellerBC (p : ODEParams) {J : ℕ} (δ : KellerState J) : Prop :=
  kF δ 0 = 0 ∧ kM δ 0 = p.A1 * p.lam * kN δ 0 ∧ kTheta δ 0 = p.del * kO δ 0 ∧
  kM δ (Fin.last J) = 0 ∧ kTheta δ (Fin.last J) = 0

/-- Definitional unfolding of `SatisfiesLinearizedKellerBC`. -/
theorem satisfiesLinearizedKellerBC_def (p : ODEParams) {J : ℕ} (δ : KellerState J) :
    SatisfiesLinearizedKellerBC p δ ↔
      kF δ 0 = 0 ∧ kM δ 0 = p.A1 * p.lam * kN δ 0 ∧ kTheta δ 0 = p.del * kO δ 0 ∧
      kM δ (Fin.last J) = 0 ∧ kTheta δ (Fin.last J) = 0 := Iff.rfl

/-- Componentwise equivalence characterizing `SatisfiesLinearizedKellerBC`. -/
@[simp, grind =]
theorem satisfiesLinearizedKellerBC_iff (p : ODEParams) {J : ℕ} (δ : KellerState J) :
    SatisfiesLinearizedKellerBC p δ ↔
      kF δ 0 = 0 ∧ kM δ 0 = p.A1 * p.lam * kN δ 0 ∧ kTheta δ 0 = p.del * kO δ 0 ∧
      kM δ (Fin.last J) = 0 ∧ kTheta δ (Fin.last J) = 0 := Iff.rfl

/-- Preservation of discrete boundary conditions under Newton updates satisfying
`SatisfiesLinearizedKellerBC`. -/
theorem satisfiesKellerBC_add_of_linearBC {p : ODEParams} {J : ℕ} {w δ : KellerState J}
    (hw : SatisfiesKellerBC p w) (hδ : SatisfiesLinearizedKellerBC p δ) :
    SatisfiesKellerBC p (w + δ) := by
  rw [satisfiesKellerBC_iff] at hw ⊢
  rw [satisfiesLinearizedKellerBC_iff] at hδ
  simp only [kF_apply, kM_apply, kN_apply, kTheta_apply, kO_apply, Pi.add_apply] at hw hδ ⊢
  exact ⟨by linarith [hw.1, hδ.1], by linarith [hw.2.1, hδ.2.1],
    by linarith [hw.2.2.1, hδ.2.2.1], by linarith [hw.2.2.2.1, hδ.2.2.2.1],
    by linarith [hw.2.2.2.2, hδ.2.2.2.2]⟩

/-- Literal seven-condition zero-increment boundary specification printed in the Newton
linearization section, recorded for errata comparison. -/
def paperKellerZeroIncrementBC {J : ℕ} (δ : KellerState J) : Prop :=
  kF δ 0 = 0 ∧ kM δ 0 = 0 ∧ kN δ 0 = 0 ∧ kTheta δ 0 = 0 ∧ kO δ 0 = 0 ∧
  kM δ (Fin.last J) = 0 ∧ kTheta δ (Fin.last J) = 0

/-- Definitional unfolding of `paperKellerZeroIncrementBC`. -/
theorem paperKellerZeroIncrementBC_def {J : ℕ} (δ : KellerState J) :
    paperKellerZeroIncrementBC δ ↔
      kF δ 0 = 0 ∧ kM δ 0 = 0 ∧ kN δ 0 = 0 ∧ kTheta δ 0 = 0 ∧ kO δ 0 = 0 ∧
      kM δ (Fin.last J) = 0 ∧ kTheta δ (Fin.last J) = 0 := Iff.rfl

/-- Componentwise equivalence characterizing `paperKellerZeroIncrementBC`. -/
@[simp, grind =]
theorem paperKellerZeroIncrementBC_iff {J : ℕ} (δ : KellerState J) :
    paperKellerZeroIncrementBC δ ↔
      kF δ 0 = 0 ∧ kM δ 0 = 0 ∧ kN δ 0 = 0 ∧ kTheta δ 0 = 0 ∧ kO δ 0 = 0 ∧
      kM δ (Fin.last J) = 0 ∧ kTheta δ (Fin.last J) = 0 := Iff.rfl

end Papers.arxiv_2211_04028
